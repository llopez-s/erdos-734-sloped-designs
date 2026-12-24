"""Small independent pair-by-pair examples for the manuscript on problem 734.

Run with Python 3.10+ next to check.py. All calculations are exact.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from check import Field, require


def trace(F, a):
    """Absolute trace in a binary field, by Frobenius powers."""
    require(F.p == 2)
    s = 0
    for _ in range(F.q.bit_length()-1):
        s = F.add[s,a]
        a = F.mul[a,a]
    require(s in {0, 1})
    return s


def binary_code(F):
    """The repeated-layer trace example following the last corollary."""
    theta = next(x for x in F.elements if trace(F,x) == 1)
    layers = [(0,b) for b in (0,theta)]
    supports = [(i,a,{x for x in F.elements if trace(F,F.mul[a,x]) == bit})
                for i in range(2) for a in F.elements for bit in (0,1)]
    return layers,supports


def distinct_code(F):
    """Two distinct layers, moving a common coefficient to the second layer."""
    require(F.p == 2)
    # Restrict to a hyperplane so 1 is not a sum of distinct abscissae.
    A = {x for x in F.elements if x % 2 == 0}
    layers = [(0,0),(1,0)]
    supports = [(int(a == 0),a,A) for a in F.elements]
    return A,layers,supports


def prime_code(F):
    """A full primary family on a proper set of abscissae in odd characteristic."""
    A = set(range(1,(F.q+1)//2))
    layers = [(0,0),(0,1)]
    return A,layers,[(0,a,A) for a in F.elements]


def difference_test(F,A,layers,supports):
    scalar = F.elements
    s,t,m,d = F.add,F.sub,F.mul,F.div
    expected = Counter((x,y,u) for x,y in combinations(sorted(A),2) for u in scalar)
    counts = Counter()
    for i,a,S in supports:
        alpha,beta = layers[i]
        for x,y in combinations(sorted(S),2):
            denom = s[s[x,y],alpha]
            require(denom)
            u = s[m[a,denom],beta]
            require(d[t[u,beta],denom] == a)
            counts[x,y,u] += 1
    return counts == expected


def curves(F,layers):
    ans = {}
    s,m = F.add,F.mul
    for i,(alpha,beta) in enumerate(layers):
        for a,c in product(F.elements,repeat=2):
            ans[i,a,c] = frozenset((x,s[s[m[a,m[x,x]],m[s[m[a,alpha],beta],x]],c])
                                   for x in F.elements)
    return ans


def full_blocks(F,A,layers,supports):
    gs = curves(F,layers)
    P = set(product(A,F.elements))
    blocks = []
    for i,a,S in supports:
        if len(S) < 2:
            continue
        for c in F.elements:
            label = (i,a,c)
            B = frozenset(z for z in gs[label] if z[0] in S)
            blocks.append((label,B))
    return P,gs,blocks


def check_packing(F,P,gs,blocks,exact):
    q = F.q
    tally = Counter()
    labelled = defaultdict(list)
    deg = Counter()
    for label,B in blocks:
        require(B <= P and B <= gs[label] and len(B) >= 2)
        labelled[label].append(B)
        for z in B:
            deg[label,z] += len(B)-1
        for z,w in combinations(sorted(B),2):
            require(z[0] != w[0])
            tally[z,w] += 1
    require(all(v == 1 for v in tally.values()))
    missing = sum(1 for z,w in combinations(sorted(P),2)
                  if z[0] != w[0] and (z,w) not in tally)
    if exact:
        require(missing == 0)
    else:
        require(0 < 2*missing <= len(P)**2//4)
    require(sum(deg.values()) == 2*len(tally))
    require(max(deg.values()) <= q-1)
    hist = Counter(len(B) for _,B in blocks)
    overlaps = 0
    for label,pieces in labelled.items():
        by_z = Counter(z for B in pieces for z in B)
        r = len(pieces)
        require(sum(by_z.values()) <= q+r*(r-1)//2)
        double = sum(b for b in by_z.values() if b >= 2)
        require(double <= r*(r-1))
        overlaps += double
    for i in sorted({i for i,a,c in gs}):
        for U in (P,{z for z in P if z[0] % 3 != 1 and z[1] % 5 == 2}):
            sizes = [len(v & U) for (j,a,c),v in gs.items() if j == i]
            require(sum(sizes) == q*len(U))
            require(sum((q*k-len(U))**2 for k in sizes) <= 2*q**3*len(U))
    return len(P),2*len(tally),2*missing,overlaps,sorted(hist.items())


def clipped(F):
    """Small packing with a nonempty leave and fragments sharing a point."""
    A = set(F.elements)
    layers = [(0,0),(1,0),(0,1)]
    P,gs,blocks = full_blocks(F,A,layers,[(int(not a),a,A) for a in A])
    P = {z for z in P if (7*z[0]+z[1]) % 11}
    new = []
    for label,B in blocks:
        B = B & P
        if label[1] == 1 and len(B) >= 4:
            seq = sorted(B)
            parts = [seq[:3],seq[2:]]
        else:
            parts = [B]
        new.extend((label,frozenset(S)) for S in parts if len(S) > 1)
    return check_packing(F,P,gs,new,False)


def trimmed(F):
    """Exactly q unrecovered graphs in the first layer, none recovered in the second."""
    q = F.q
    A = set(F.elements)
    layers = [(0,0),(0,1)]
    supports = [(0,a,(A if a else A-{0})) for a in A]
    supports.extend((1,F.inv[y],{0,y}) for y in A-{0})
    require(difference_test(F,A,layers,supports))
    P,gs,blocks = full_blocks(F,A,layers,supports)
    report = check_packing(F,P,gs,blocks,True)
    require(len(dict(blocks)) == len(blocks))
    kept = Counter(k[0] for k,B in blocks if B == gs[k] & P)
    require(kept == {0:q*q-q})
    require(dict(report[-1]) == {q:q*q-q, q-1:q, 2:q*(q-1)})
    return report


def density_check(F):
    """Repeated images and the graph-union bound in the density consequence."""
    s,t,m = F.add,F.sub,F.mul
    tested = 0
    for alpha,beta in [(0,0),(1,0),(1,1)]:
        gs = curves(F,[(alpha,beta)])
        fibres = defaultdict(set)
        for x,y in product(F.elements,repeat=2):
            fibres[s[m[x,x],m[alpha,x]],t[y,m[beta,x]]].add((x,y))
        size = (F.q+1)//2 if F.p != 2 else (F.q//2 if alpha else F.q)
        require(len(fibres) == size*F.q)
        seen = set()
        k = 0
        for pts in fibres.values():
            require(1 <= len(pts) <= 2)
            if len(pts) == 1:
                continue
            tags = sorted(label for label,B in gs.items() if pts <= B)
            require(len(tags) == F.q)
            seen.update(tags[1:])
            k += 1
            require(len(seen) >= k*(F.q-1)-k*(k-1)//2)
        tested += k
    return tested


def exact_edits(F):
    """Check edits, including both signs, and final coverage on small sets."""
    from random import Random
    rng = Random(734)
    q = F.q
    rows = F.elements if F.p == 2 else sorted({min(x,F.neg[x]) for x in F.elements})
    universe = set(product(rows,F.elements))
    require(len({F.mul[x,x] for x in rows}) == len(rows))
    gs = {idx:g & universe for idx,g in curves(F,[(0,0)]).items()}
    require(all(len(B)==len(rows) for B in gs.values()))
    parts = [{(x,F.add[x,b]) for x in rows} for b in F.elements]
    require(set.union(*parts) == universe)
    require(max(len(g & T) for g in gs.values() for T in parts) <= 2)
    signs = Counter()
    lo,hi = ((q*q//8+1,q*q//2) if F.p == 2 else
             (q*q//(4*F.p**2)+1,q*q//4))
    for n in range(max(q+1,lo),hi+1):
        P0 = {z for z in sorted(universe) if rng.randrange(len(universe))<n}
        delta = n-len(P0)
        eligible = P0 if delta < 0 else universe-P0
        signs[(delta>0)-(delta<0)] += 1
        ranked = sorted((sorted(T & eligible) for T in parts),key=len,reverse=True)
        edit = set()
        r = 0
        while len(edit) < abs(delta):
            edit.update(ranked[r][:abs(delta)-len(edit)])
            r += 1
        require(r == 0 or (r-1)*len(eligible) < q*abs(delta))
        P = P0 ^ edit
        require(len(P) == n)
        require(all(abs(len(g & P)-len(g & P0))<=2*r for g in gs.values()))
        N0 = Counter(len(g & P0) for g in gs.values())
        N = Counter(len(g & P) for g in gs.values())
        require(max(N.values()) <= (4*r+1)*max(N0.values()))
        blocks = [g & P for g in gs.values() if len(g & P)>=2]
        blocks.extend(row for x in F.elements if len(row:={z for z in P if z[0]==x})>=2)
        hits = Counter(pair for B in blocks for pair in combinations(sorted(B),2))
        require(all(2 <= len(B) < n for B in blocks))
        require(hits == Counter(combinations(sorted(P),2)))
    return signs


def covariance4(F):
    """Exhaust all 2^16 subsets. Check the full variance identity at p=1/2."""
    from fractions import Fraction
    from math import comb
    require(F.q == 4)
    graphs = list(curves(F,[(0,0)]).values())
    masks = [sum(1 << (4*x+y) for x,y in g) for g in graphs]
    pairs = sum(bool(g & h) for g,h in combinations(graphs,2))
    Nsum,Nsq = Counter(),Counter()
    for sample in range(1<<16):
        N = Counter((g & sample).bit_count() for g in masks)
        for k,v in N.items():
            Nsum[k] += v
            Nsq[k] += v*v
    b = [Fraction(comb(3,k),8) for k in range(4)]+[Fraction(0)]
    for k in range(5):
        mu = Fraction(comb(4,k),16)
        require(Fraction(Nsum[k],1<<16) == 16*mu)
        var = Fraction(Nsq[k],1<<16) - (16*mu)**2
        require(var == 16*mu*(1-mu)+2*pairs*(b[k]-b[k-1])**2/4)
    return 1<<16


def run():
    print("case q points ordered-covered ordered-uncovered repeated-incidences histogram")
    for p,poly in [(2,[1,1,1]),(2,[1,1,0,1]),(2,[1,1,0,0,1]),(7,[0,1]),(13,[0,1])]:
        F = Field(p,poly)
        forms = []
        if p == 2:
            forms.append(("trace", (set(F.elements),*binary_code(F))))
            forms.append(("shared", distinct_code(F)))
        else:
            forms.append(("prime", prime_code(F)))
        for tag,(A,layers,supports) in forms:
            require(difference_test(F,A,layers,supports))
            P,gs,blocks = full_blocks(F,A,layers,supports)
            report = check_packing(F,P,gs,blocks,True)
            require(dict(report[-1]) == {k:F.q*v for k,v in
                    Counter(len(S) for i,a,S in supports if len(S)>=2).items()})
            # Negative controls for missed and duplicated code constraints.
            pos = next(i for i,(_,_,S) in enumerate(supports) if len(S)>=2)
            require(not difference_test(F,A,layers,supports[:pos]+supports[pos+1:]))
            require(not difference_test(F,A,layers,supports+[supports[pos]]))
            if tag == "trace":
                require(sum(S == A for i,a,S in supports) == 2)
                require(max(map(len, (S for i,a,S in supports if a))) == F.q//2)
            print(tag,F.q,*report)
        if p == 2 and F.q >= 8:
            print("fragments",F.q,*clipped(F))
        if p == 2:
            print("trimmed",F.q,*trimmed(F))
        print("double images",F.q,density_check(F))
        if F.q >= 7:
            signs = exact_edits(F)
            if F.q >= 8:
                require(signs[1] and signs[-1])
            print("exact edits (sign, count)",F.q,sorted(signs.items()))
        if F.q == 4:
            print("covariance subsets",F.q,covariance4(F))


if __name__ == "__main__":
    run()
