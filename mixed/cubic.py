"""Cubic-layer witness for PBDs. Python 3.10+ and numpy, deterministic.

The normalized family is Y=a*x^2+a^3*x+c. For a scaled family
Y=a*x^2+s^2*a^3*x+c, multiply vertical coordinates by s.
Check all Fourier modes of all restrictions to quadratic graphs.
Uses a Walsh basis in binary coordinates, a permutation of the trace basis.
"""
import numpy as np


def require(cond, *data):
    if not cond:
        raise AssertionError(data)


def field(m, f):
    q = 2**m
    x = np.arange(q, dtype=np.int64)
    M = np.zeros((q, q), dtype=np.int64)
    v = x.copy()
    for i in range(m):
        M ^= ((x >> i) & 1)[:, None] * v
        v <<= 1
        v ^= (v >> m)*f
    inv = (M == 1).argmax(axis=1)
    require(np.all(M[x[1:], inv[1:]] == 1), "reducible")
    sq = M[x,x]
    t = x.copy()
    tr = x.copy()
    for _ in range(m-1):
        t = sq[t]
        tr ^= t
    require(tr.max() == 1 and tr[1] == (m % 2))
    return q, x, M, inv, sq, 1-2*tr


def fwht(arr):
    """Unnormalised, on last dimension."""
    z = np.ascontiguousarray(arr).copy()
    i = 1
    while i < z.shape[-1]:
        a,b = z.reshape(-1,2,i).transpose(1,0,2)
        a[:],b[:] = a+b, a-b
        i *= 2
    return z


def main(m, f, full=True):
    q,x,M,inv,sq,chi = field(m,f)
    cube = M[x,sq]
    require(len(set(cube)) == q)
    fifth = M[x,sq[sq]]
    delta = sq
    N = np.zeros_like(M)
    W = np.zeros_like(M)
    for t in x[1:]:
        r = delta[t]
        d = M[x,sq[r]] ^ M[cube,r]
        N[r] = np.bincount(d, minlength=q)
        W[r,1:] = chi[M[fifth[t],inv[1:]]]
    D = N + W - 1
    D[0] = 0
    require(np.all(N[1:,0] == 2))
    require(np.all(D[N>0] == 1), m,"on every graph")
    require(np.all(D[1:][N[1:]==0] == -2), m,"off every graph")
    require(np.all((N[1:]==0).sum(axis=1) == (q+1)//3))
    # Nontrivial frequencies for sum over the full plane.
    F = fwht(fwht(D).T)
    require(F[0,0] == 1-q)
    require(np.max(np.abs(F))**2 <= 16*q**3)
    # Check every mode of every quadratic graph, including both axes.
    worst = 0
    worst_n = worst_w = 0
    count = 0
    for a in x if full else [0,1,q-1]:
        d = M[a,sq] ^ M
        mask = x != cube[a]
        mixed = D[x,d]
        require(np.all(mixed[cube[a],1:] == 1))
        ns = N[x,d].copy()
        ns[:,1:] -= 1
        fs,gs = fwht(ns),fwht(W[x,d])
        require(np.array_equal(fs+gs,fwht(mixed)))
        require(np.all(fs[mask,0] == -1))
        require(np.max(np.maximum(0,np.abs(fs[mask])-2))**2 <= 4*q)
        # When b=0, W can have one large POSITIVE mode.
        h = mask & (x != 0)
        if np.any(h):
            require(np.max(np.maximum(0,np.abs(gs[h])-1))**2 <= 4*q)
            worst_w = max(worst_w, int(abs(gs[h]).max()))
        worst_n = max(worst_n, int(abs(fs[mask]).max()))
        worst = min(worst, int((fs+gs)[mask].min()))
        require(max(0,-worst-3)**2 <= 16*q)
        count += len(mask)*q
    print(q, count, int(F.min()),int(F.max()),worst_n,worst_w,worst)


if __name__ == "__main__":
    print("q graph-modes plane-min plane-max max-abs-N max-abs-W-nonzero-b min-witness")
    for args in [(3,0b1011),(5,0b100101),(7,0b10000011),(9,0b1000010001)]:
        main(*args)
