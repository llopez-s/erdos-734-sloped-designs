"""Exact finite checks for the two nonvertical-pencil families.

Python 3.10+ and the standard library. Run 'python check.py' from anywhere.
No floating point calculations. These tests are separate from the proof.
"""
from collections import Counter
from itertools import combinations, product
from fractions import Fraction


def require(condition, *details):
    if not condition:
        raise AssertionError(details)


class Field:
    """Small extension by a monic polynomial. Integers label base-p digit vectors."""
    def __init__(self, p, modulus):
        d = len(modulus) - 1
        self.q = q = p ** d
        self.p = p
        self.elements = range(q)
        require(modulus[-1] == 1)
        def dig(n):
            return [(n // p**i) % p for i in range(d)]
        def number(s):
            return sum((x % p) * p**i for i, x in enumerate(s[:d]))
        def mul(x, y):
            tmp = [0] * (2*d-1)
            for i, a in enumerate(dig(x)):
                for j, b in enumerate(dig(y)):
                    tmp[i+j] += a*b
            for i in reversed(range(d, len(tmp))):
                scale = tmp[i]
                for j, b in enumerate(modulus):
                    tmp[i-d+j] -= scale*b
            return number(tmp)
        self.add = {(x,y): number([a+b for a,b in zip(dig(x),dig(y))])
                    for x,y in product(self.elements,repeat=2)}
        self.neg = {x:number([-t for t in dig(x)]) for x in self.elements}
        self.mul = {(x,y):mul(x,y) for x,y in product(self.elements,repeat=2)}
        self.inv = {x:y for (x,y),z in self.mul.items() if z == 1}
        require(len(self.inv) == q-1, "polynomial is reducible", p, modulus)
        self.sub = {(x,y):self.add[x,self.neg[y]] for x,y in self.add}
        self.div = {(x,y):self.mul[x,self.inv[y]] for x,y in self.add if y}

    def times(self, U, V):
        a,b,c,d = U
        e,f,g,h = V
        s, m = self.add, self.mul
        return s[m[a,e],m[b,g]], s[m[a,f],m[b,h]], s[m[c,e],m[d,g]], s[m[c,f],m[d,h]]

    def inverse(self, U):
        a,b,c,d = U
        require(self.sub[self.mul[a,d],self.mul[b,c]] == 1, "det", U)
        return d,self.neg[b],self.neg[c],a

    def act(self, U, x):
        a,b,c,d = U
        s,m = self.add, self.mul
        top,bot = (a,c) if x is None else (s[m[a,x],b],s[m[c,x],d])
        require(top or bot)
        return self.div[top,bot] if bot else None

    def transvection(self, a, r):
        m,s,t = self.mul, self.add, self.sub
        u = m[a,r]
        return s[1,u], self.neg[m[a,u]], r, t[1,u]


def check_fibres(F):
    """Count good and bad triples by their actual product, and invert all good pairs."""
    s,t,m,d = F.add,F.sub,F.mul,F.div
    q = F.q
    tested = bad = largest_good = 0
    for case in ("constant","reciprocal"):
        for k in range(1,q):
            if case == "constant":
                G = {x:F.transvection(x,k) for x in F.elements}
            else:
                if k in (1,F.neg[1]):
                    continue
                G = {x:F.transvection(x,d[k,x]) for x in range(1,q)}
            nbad = 0
            counts = Counter()
            for a,b in product(G,repeat=2):
                U = F.times(G[a],F.inverse(G[b]))
                h,j,l,r = U
                if case == "constant":
                    require(s[h,r] == s[s[1,1],d[m[l,l],m[k,k]]])
                    if a != b:
                        diff = d[l,m[k,k]]
                        rec = d[t[t[h,1],m[k,diff]],l]
                        require((rec,t[rec,diff]) == (a,b), "pair C", U)
                else:
                    A,B,C,D = s[1,k],F.neg[k],k,t[1,k]
                    ad,bc = m[A,D],m[B,C]
                    require(m[t[h,ad],t[r,ad]] == m[bc,bc])
                    if a != b:
                        ratio = d[t[ad,h],bc]
                        diff = d[j,m[A,B]]
                        rec = d[diff,t[ratio,1]]
                        require((s[rec,diff],rec) == (a,b), "pair R", U)
                for c in G:
                    V = F.times(U,G[c])
                    tested += 1
                    u,v,w,z = V
                    if case == "constant":
                        require(w == s[k,m[m[k,l],t[c,b]]])
                        coeff = m[w,t[k,w]]
                    else:
                        require(t[u,A] == m[m[m[A,bc],t[a,b]],t[F.inv[c],F.inv[b]]])
                        coeff = m[m[F.neg[D],B],m[t[u,A],w]]
                    if a == b or not coeff:
                        nbad += 1
                    else:
                        counts[V] += 1
            require(nbad <= 3*q*q, "bad triples", q,k,case,nbad)
            largest = max(counts.values(),default=0)
            require(largest <= 2, "fibre", q,k,case,largest)
            largest_good = max(largest_good,largest)
            bad += nbad
    return tested,bad,largest_good


def check_pencils(F):
    """Reconstruct slope transport on the projective line, including poles."""
    q = F.q
    s,t,m,d = F.add,F.sub,F.mul,F.div
    total = 0
    for L,B in product(F.elements,repeat=2):
        if not (L or B):
            continue
        for a in F.elements:
            D = s[m[L,a],B]
            if not D:
                continue
            for step in range(1,q):
                M = F.transvection(a,d[step,D])
                if L:
                    k = d[step,L]
                    z = d[B,L]
                    T = (1,z,0,1)
                    conj = F.times(T,F.times(M,F.inverse(T)))
                    require(conj == F.transvection(s[a,z],d[k,s[a,z]]))
                def slope(r):
                    return s[a,d[D,r]] if r else None
                for r in F.elements:
                    require(F.act(M,slope(r)) == slope(s[r,step]))
                    total += 1
                require(F.act(M,a) == a)
    return total


def check_growth():
    # Exponents are in q. Four Cauchy factors, a threefold product and a square root.
    saving = Fraction(1,2*3*4)
    require(saving == Fraction(1,24))
    # M <= q^(1+s), threshold q^(2/3), and # ordered pairs asymptotic to rho^2 q^4.
    require(1+saving+3*Fraction(2,3) < 4-saving)
    require(2+2*(1-Fraction(2,3))+1 < 4-saving)
    require((1+saving)/2 == Fraction(25,48))


if __name__ == "__main__":
    check_growth()
    print("q   triples   discarded   largest-good-fibre   transports")
    for p,poly in [(2,[0,1]),(3,[0,1]),(2,[1,1,1]),(5,[0,1]),(7,[0,1]),
                   (2,[1,1,0,1]),(3,[1,0,1]),(11,[0,1]),(13,[0,1]),(2,[1,1,0,0,1])]:
        F = Field(p,poly)
        triples,bad,worst = check_fibres(F)
        transports = check_pencils(F)
        print(f"{F.q:2}  {triples:8}  {bad:10}  {worst:19}  {transports:11}")
