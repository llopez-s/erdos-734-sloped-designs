"""Deterministic finite checks for mixed quadratic graphs, Python 3.10+ and NumPy.

Counts on blocks and fields are integral. The row operator checks use complex
floating point with tolerance 1e-10. No asymptotic inference uses this program.
"""
from collections import Counter
from itertools import product
import numpy as np
from cubic import field, require


class Tables:
    def __init__(self, q):
        self.q = q
        self.x = x = np.arange(q, dtype=np.int64)
        if q in (4, 8, 16, 32):
            mod = {4: 7, 8: 11, 16: 19, 32: 37}[q]
            _, _, self.mul, self.inv, self.sq, self.chi = field(q.bit_length()-1, mod)
            self.add = x[:, None] ^ x
            self.neg = x
            self.p = 2
        else:
            self.add = (x[:, None]+x) % q
            self.mul = x[:, None]*x % q
            self.neg = (-x) % q
            self.inv = (self.mul == 1).argmax(axis=1)
            self.sq = (x*x) % q
            self.chi = np.exp(2j*np.pi*x/q)
            self.p = q
        require(np.all(self.mul[x[1:], self.inv[1:]] == 1))


def row_operator(F, P):
    """Expand the conditional expectation directly and by its Fourier formula."""
    q, x, add, neg, mul = F.q, F.x, F.add, F.neg, F.mul
    phase = F.chi[mul]
    density = P.mean(axis=1)
    nz = density > 0
    a = P @ phase[:, 1:] / q
    offsum, maxerr = 0., 0.
    A = 2
    for t in x:
        shift = add[mul[A, F.sq], mul[t]]
        R = np.empty((q, q-1), dtype=complex)
        for i in x:
            row = phase[add[x, neg[shift[i]]], 1:]
            R[i] = row[P[i]].mean(axis=0) if nz[i] else 0
        direct = (R.T*density) @ R.conj()/q
        rows = (a * phase[neg[shift], 1:])[nz]
        gram = (rows.T/density[nz]) @ rows.conj()/q
        maxerr = max(maxerr, float(np.max(np.abs(direct-gram))))
        np.fill_diagonal(gram, 0)
        offsum += float(np.sum(abs(gram)**2))
    exact = 0.
    for i in x[nz]:
        w = np.abs(a[i])**2 / density[i]
        exact += (w.sum()**2 - w@w)/q
    require(maxerr < 1e-10 and abs(exact-offsum) < 1e-10 and offsum <= 1+1e-10)
    return maxerr, offsum, np.max(np.sum(abs(a[nz])**2 / density[nz, None], axis=0)/q)


def trial(F):
    q, x, add, neg, mul = F.q, F.x, F.add, F.neg, F.mul
    rng = np.random.default_rng(734 + q)
    P = rng.random((q, q)) < .83
    P[0] = False  # an empty row
    P[1] = True
    err, off, diag = row_operator(F, P)
    if F.p == 2:
        # Without the large-characteristic condition, a strict gap is false.
        subspace = np.broadcast_to(F.chi == 1, (q, q))
        _, _, worst = row_operator(F, subspace)
        require(abs(worst - .5) < 1e-10)
    else:
        require(diag < P.mean())
    # Test with two coefficient lines. Include overlapping fragments.
    layers = [1, 2]
    choices = list(product(layers, x, x))
    rng.shuffle(choices)
    seen, groups = set(), {}
    for A, t, c in choices:
        Y = add[add[mul[A, F.sq], mul[t]], c]
        ok = x[P[x, Y]]
        rng.shuffle(ok)
        pieces = []
        for j in range(2):
            B = []
            for r in ok:
                v = int(r*q + Y[r])
                if len(B) < (q+1)//2 and all((v, w) not in seen for w in B):
                    B.append(v)
            if len(B) >= 2:
                pieces.append(B)
                seen.update((v, w) for v in B for w in B if v != w)
            rng.shuffle(ok)
        if pieces:
            groups[A, t, c] = pieces

    # Compare sums before and after trimming. A is the chart of the block.
    # The reference vertical family is A_i=0. Normalizations n*q are omitted.
    d = {A: np.zeros((q*q, q), dtype=np.int64) for A in layers}
    H = {A: np.zeros(q, dtype=np.int64) for A in layers}
    G = {A: np.zeros(q, dtype=np.int64) for A in layers}
    loss, repeats, checks = 0, 0, 0
    partner = np.zeros((q*q, q), dtype=np.int64)
    for (A, t, c), pieces in groups.items():
        mult = Counter(v for B in pieces for v in B)
        for B in pieces:
            trimmed = [v for v in B if mult[v] == 1]
            repeats += len(B)-len(trimmed)
            loss += len(B)**2-len(trimmed)**2
            S = add[t, mul[A, np.array(B)//q]]
            for v in B:
                i = v//q
                G[A][add[t, mul[A, i]]] += len(B)
                for b in add[S, mul[A, i]]:
                    partner[v, b] += 1
                partner[v, add[add[t, mul[A, i]], mul[A, i]]] -= 1
            for v in trimmed:
                d[A][v, t] = len(trimmed)
                H[A][add[t, mul[A, v//q]]] += len(trimmed)
    for v, w in seen:
        i, Y = divmod(v, q)
        j, Z = divmod(w, q)
        b = mul[add[Z, neg[Y]], F.inv[add[j, neg[i]]]]
        partner[v, b] -= 1
    require(not np.any(partner), "wrong partner")
    require(sum((G[A]-H[A]).sum() for A in layers) == loss)
    for A in layers:
        for s in x:
            val = sum(d[A][v, add[s, neg[mul[A, v//q]]]] for v in range(q*q))
            require(H[A][s] == val and G[A][s] >= val)
    # Exact pattern identity. Enumerate the additive span in the statement.
    V = {0}
    for A in layers:
        for _ in range(F.p):
            V.update({int(add[v, F.inv[A]]) for v in V})
    vals = np.zeros((q, q), dtype=np.int64)
    for A in layers:
        vals += H[A][add[neg[mul[A]], :]]
    for h in x[1:]:
        rows = add[x[:, None], mul[h, sorted(V)]]
        total = vals[rows].sum(axis=1)
        require(np.array_equal(total, total[:, add[x, h]]), "pattern")
        checks += q*q
    return (q, len(groups), len(seen), repeats, loss, len(V), checks, err, off)


if __name__ == "__main__":
    print("q hosts pairs repeated loss span patterns Gram-error off-sum")
    total = np.zeros(7, dtype=np.int64)
    for size in (3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32):
        r = trial(Tables(size))
        print(*r[:7], f"{r[7]:.3g}", f"{r[8]:.6f}")
        total += r[:7]
    require(total[3] > 0 and total[4] > 0)
    print("ordered pairs", total[2], "patterns", total[6], "OK")
