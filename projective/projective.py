"""Finite checks for projective.tex. Python 3.10+ standard library.

All identities and counts below use exact arithmetic. The tests do not
establish an asymptotic estimate. Run with assertions enabled.
"""

from collections import Counter
from itertools import combinations, product
from random import Random


class Field:
    """Prime or quadratic extension. Integers a+p*b represent a+b*t."""

    def __init__(self, q):
        if q in (4, 9, 25, 49):
            # t^2=a+b*t for irreducible quadratics.
            p, a, b = {4: (2, 1, 1), 9: (3, -1, 0),
                       25: (5, 2, 0), 49: (7, 3, 0)}[q]
        else:
            assert q in (2, 3, 5, 7, 11)
            p, a, b = q, 0, 0
        self.q, self.p, self.F = q, p, range(q)
        self.add, self.mul = [], []
        for i in self.F:
            self.add.append([])
            self.mul.append([])
            x, y = i % p, i // p
            for j in self.F:
                z, w = j % p, j // p
                self.add[i].append((x+z) % p + p*((y+w) % p))
                self.mul[i].append((x*z+a*y*w) % p + p*((x*w+y*z+b*y*w) % p))
        self.neg = [row.index(0) for row in self.add]
        self.inv = [None] + [row.index(1) for row in self.mul[1:]]
        for x, y, z in product(self.F, repeat=3):
            s, m = self.add, self.mul
            assert m[x][s[y][z]] == s[m[x][y]][m[x][z]]
            assert m[x][m[y][z]] == m[m[x][y]][z]

    def projective(self, n):
        for i in range(n):
            for tail in product(self.F, repeat=n-1-i):
                yield (0,)*i + (1,) + tail

    def unit(self, x):
        a = self.inv[next(t for t in x if t)]
        return tuple(self.mul[a][t] for t in x)

    def dot(self, x, y):
        m, s = self.mul, self.add
        return s[m[x[0]][y[0]]][s[m[x[1]][y[1]]][m[x[2]][y[2]]]]

    def cross(self, x, y):
        m, s, n = self.mul, self.add, self.neg
        return tuple(
            s[m[x[i-2]][y[i-1]]][n[m[x[i-1]][y[i-2]]]] for i in range(3)
        )

    def project(self, line, point):
        """Columns of V, scaled by a nonzero factor."""
        w = self.dot(line, point)
        assert w
        return tuple(tuple(self.add[w if i == j else 0][
            self.neg[self.mul[line[i]][point[j]]]] for i in range(3))
            for j in range(3))

    def determinant_zero(self, u, v, w):
        """Test the formal polynomial in three variables, not a function table."""
        polynomial = {}
        for i, j, k in product(range(len(u)), range(3), range(3)):
            powers = tuple(sorted((i, j, k) if len(u) == 3 else (j, k)))
            coefficient = self.dot(u[i], self.cross(v[j], w[k]))
            polynomial[powers] = self.add[polynomial.get(powers, 0)][coefficient]
        return not any(polynomial.values())


def determinant_checks(q):
    """For selected pairs of first rays, exhaust possibilities for the third."""
    f = Field(q)
    pts = list(f.projective(3))
    p0, p1, p2 = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    r = (1, f.neg[1], 0)
    cases = [
        # P0 and P1 with noncollinear base intersection
        (p0, p1, "triangle"),
        # P0 and P1 collinear with the base intersection
        (r, (1, f.neg[1], 1), "collinear"),
    ]
    total, identities = 0, 0
    for a0, a1, case in cases:
        v0, v1 = f.project(a0, p0), f.project(a1, p1)
        for a, p in product(pts, repeat=2):
            if a in (a0, a1) or p in (p0, p1) or not f.dot(a, p):
                continue
            total += 1
            vanishes = f.determinant_zero(v0, v1, f.project(a, p))
            assert vanishes == (case == "triangle" and a == p2 and
                               p == p2 and f.p == 2)
            identities += vanishes
    # A constant first ray, with the other two points off that line.
    constant = (p0,)
    v1 = f.project(p1, (1, 1, 0))
    for a, p in product(pts, repeat=2):
        if a in (p0, p1) or not p[0] or not f.dot(a, p):
            continue
        total += 1
        assert not f.determinant_zero(constant, v1, f.project(a, p))
    print("determinants", q, total, "formal identities", identities)


def exhaustive_triangles(q):
    """Fix only the first ray, then exhaust distinct non-repeated cases."""
    f = Field(q)
    pts = list(f.projective(3))
    a0 = p0 = (1, 0, 0)
    total = identities = 0
    for constant in (False, True):
        # A constant source only needs its line. Otherwise the source point
        # and line are nonincident and may both be represented by e_1.
        v0 = (a0,) if constant else f.project(a0, p0)
        neighbors = [(a, p, f.project(a, p)) for a in pts for p in pts
                     if a != a0 and f.dot(a, p) and
                     (f.dot(a0, p) if constant else p != p0)]
        for (a, p, v), (b, r, w) in combinations(neighbors, 2):
            if a == b or p == r:
                continue
            total += 1
            triangle = (not constant and f.p == 2 and
                        not f.dot(a0, p) and not f.dot(a0, r) and
                        not f.dot(a, p0) and not f.dot(a, r) and
                        not f.dot(b, p0) and not f.dot(b, p))
            # A nonzero pure coefficient already proves nonvanishing.
            if any(f.dot(v0[0 if constant else i], f.cross(v[i], w[i]))
                   for i in range(3)):
                assert not triangle
                continue
            vanishes = f.determinant_zero(v0, v, w)
            assert vanishes == triangle
            identities += vanishes
    print("exhaustive triples", q, total, "formal identities", identities)
    return total, identities


def torus_checks(q):
    """Enumerate PGL, all nonsplit tori and the quadratic subfield action."""
    f = Field(q)
    points = list(f.projective(2))
    loc = {p: i for i, p in enumerate(points)}
    identity = tuple(range(q+1))
    m, s = f.mul, f.add

    def entry(a, b, x, y):
        return s[m[a][x]][m[b][y]]

    def compose(g, h):
        return tuple(g[i] for i in h)

    permutations, subfield = set(), set()
    for a, b, c, d in f.projective(4):
        if m[a][d] == m[b][c]:
            continue
        g = tuple(loc[f.unit((entry(a, b, x, y), entry(c, d, x, y)))]
                  for x, y in points)
        assert len(set(g)) == q+1
        permutations.add(g)
        if q != f.p and max(a, b, c, d) < f.p:
            det = (a*d-b*c) % f.p
            if det in {i*i % f.p for i in range(1, f.p)}:
                subfield.add(g)
    assert len(permutations) == q*(q*q-1)
    tori = set()
    for g in permutations:
        if any(x == y for x, y in enumerate(g)):
            continue
        powers = {identity}
        h = g
        while h != identity:
            powers.add(h)
            h = compose(g, h)
        if len(powers) == q+1:
            tori.add(frozenset(powers))
    assert len(tori) == q*(q-1)//2
    for torus in tori:
        for i in range(q+1):
            assert len({g[i] for g in torus}) == q+1
    for left, right in combinations(tori, 2):
        assert left & right == {identity}
        products = {compose(x, y) for x in left for y in right}
        assert len(products) == (q+1)**2
        for i in range(q+1):
            assert set(Counter(g[i] for g in products).values()) == {q+1}
    orbits = set()
    if subfield:
        orbits = {frozenset(g[i] for g in subfield) for i in range(q+1)}
        assert sorted(map(len, orbits)) == sorted([f.p+1, q-f.p])
    print("tori", q, len(tori), "subfield orbits", sorted(map(len, orbits)))


def flag_checks(q):
    """Use a seeded random permutation of lines with bounded integer weights."""
    f, rng = Field(q), Random(734000+q)
    points = list(f.projective(3))
    lines = points  # dual columns
    on = {a: tuple(p for p in points if not f.dot(a, p)) for a in lines}
    assert all(len(v) == q+1 for v in on.values())
    join = {(x, y): f.unit(f.cross(x, y)) for x in points for y in points if x != y}
    shuffled = list(lines)
    rng.shuffle(shuffled)
    B = {a: b for a, b in zip(lines, shuffled) if a != b}
    u = {a: {x: rng.choice((-1, 0, 1)) for x in on[a]} for a in B}
    v = {}
    for a in B:
        values = [1, -1]*((q+1)//2)+[0]*((q+1) % 2)
        rng.shuffle(values)
        v[a] = dict(zip(on[B[a]], values))
    direct, diagonal = 0, 0
    for x in points:
        for line in on[x]:
            terms = [u[a][x]*v[a][join[line, B[a]]] for a in on[x]
                     if a in B and f.dot(x, B[a])]
            direct += sum(terms)**2
            diagonal += sum(t*t for t in terms)
    maps, inverse, correlations = {}, {}, {}
    expanded = diagonal
    for a, c in product(B, repeat=2):
        if a == c:
            continue
        x = join[a, c]
        if not (f.dot(x, B[a]) and f.dot(x, B[c])):
            continue
        h = {p: join[join[x, p], B[c]] for p in on[B[a]]}
        assert set(h.values()) == set(on[B[c]])
        maps[a, c] = h
        inverse[a, c] = {y: p for p, y in h.items()}
        dot = sum(v[a][p]*v[c][h[p]] for p in h)
        correlations[a, c] = dot
        expanded += u[a][x]*u[c][x]*dot
    assert expanded == direct
    signed_norm, triple_sum, max_count = 0, 0, 0
    counts = {}
    for c in B:
        sources = [a for a in B if (a, c) in maps]
        for y in on[B[c]]:
            signed_norm += sum((1 if correlations[a, c] >= 0 else -1)
                               *v[a][inverse[a, c][y]] for a in sources)**2
        for a, d in product(sources, repeat=2):
            g = tuple(inverse[d, c][maps[a, c][p]] for p in on[B[a]])
            triple_sum += abs(sum(v[a][p]*v[d][y] for p, y in zip(on[B[a]], g)))
            if a == d:
                continue
            counts.setdefault((a, d), Counter())[g] += 1
            p, y = join[c, B[a]], join[c, B[d]]
            assert g[on[B[a]].index(p)] == y
            if p != y:
                assert join[p, y] == c
    max_count = max((max(counter.values()) for counter in counts.values()), default=0)
    assert max_count <= 2*(q+1)
    assert sum(map(abs, correlations.values()))**2 <= (
        sum(x*x for row in v.values() for x in row.values())*signed_norm
    )
    assert signed_norm <= triple_sum
    print("flags", q, "valid projections", len(maps), "sum squares", direct,
          "largest multiplicity", max_count)


def affine_checks(q):
    """The inverse incidence proof on all affine conjugates of AGL(1,p)."""
    f = Field(q)
    m, s, n, p = f.mul, f.add, f.neg, f.p

    def compose(g, h):
        a, b = g
        c, d = h
        return (m[a][c], s[m[a][d]][b])

    def inverse(g):
        a, b = g
        return (f.inv[a], n[m[f.inv[a]][b]])

    base = {(a, b) for a in range(1, p) for b in range(p)}
    ambient = {(a, b) for a in range(1, q) for b in range(q)}
    matched, conjugates = 0, set()
    for change in ambient:
        H = frozenset(compose(compose(change, g), inverse(change)) for g in base)
        conjugates.add(H)
        slopes = {a for a, _ in H}
        shifts = {b for a, b in H if a == 1}
        ratios = {m[s[a][n[b]]][f.inv[s[c][n[d]]]]
                  for a, b, c, d in product(slopes, repeat=4) if c != d}
        assert ratios == set(range(p)) == {0} | slopes
        assert {z for z in f.F if len({s[a][m[z][b]] for a, b in
                                       product(slopes, repeat=2)}) < len(slopes)**2} == ratios
        t = min(shifts-{0})
        assert {m[t][a] for a in slopes} <= shifts
        a, b = min(g for g in H if g[0] != 1)
        origin = m[b][f.inv[s[1][n[a]]]]
        undo = inverse((t, origin))
        assert {compose(compose(undo, g), (t, origin)) for g in H} == base
        for d, e in H:
            x = compose(compose((a, 0), (d, e)),
                        compose(inverse((a, 0)), inverse((d, e))))
            assert x == (1, m[s[a][n[1]]][e])
        for z in f.F:
            freq = Counter(s[m[a][z]][b] for a, b in base)
            if z not in ratios:
                assert max(freq.values()) == 1
            else:
                assert set(freq) == ratios and set(freq.values()) == {p-1}
        matched += 1
    print("affine", q, "changes", matched, "distinct conjugates", len(conjugates))


def incidence_checks(q):
    """Relabel a proper design and reconstruct all partner counts on a subset."""
    f, rng = Field(q), Random(20261224+q)
    plane = list(f.projective(3))
    n = len(plane)
    on = {a: {p for p in plane if not f.dot(a, p)} for a in plane}
    join = {(x, y): f.unit(f.cross(x, y)) for x in plane for y in plane if x != y}
    shuffled = plane[:]
    rng.shuffle(shuffled)
    perm = dict(zip(plane, shuffled))
    # Replace the first line by its pairs to get a non-uniform PBD.
    first = on[plane[0]]
    blocks = [{perm[p] for p in on[a]} for a in plane[1:]]
    blocks.extend({perm[x], perm[y]} for x, y in combinations(sorted(first), 2))
    degree = Counter(x for block in blocks for x in block)
    assert sum(d*d for d in degree.values()) <= len(blocks)**2+sum(degree.values())
    P = set(shuffled[:(3*n)//4])
    for subset in list(on.values())+[P]:
        k = len(subset)
        left = sum((n*len(subset & b)-k*len(b))**2 for b in blocks)
        right = sum((degree[x]-1)*(n*(x in subset)-k)**2 for x in plane)
        assert left == right
        assert left <= n*n*sum(degree[x] for x in subset)+k*k*sum(degree.values())
    same, other, exceptional = Counter(), Counter(), Counter()
    for block in blocks:
        remaining, pieces = P & block, []
        while remaining:
            a = max(plane, key=lambda a: len(remaining & on[a]))
            U = remaining & on[a]
            pieces.append((a, U))
            remaining = remaining - U
        for a, U in pieces:
            for x in U:
                same[x, a] += len(U)-1
                for c, V in pieces:
                    if a == c:
                        continue
                    if x in on[c]:
                        exceptional[x, c] += len(V)
                    else:
                        for line in on[x]:
                            other[x, line] += int(join[line, c] in V)
    for x in P:
        for a in on[x]:
            assert (same[x, a] + other[x, a] + exceptional[x, a] ==
                    len(P & on[a])-1)
    assert sum(same.values())+sum(other.values())+sum(exceptional.values()) == len(P)*(len(P)-1)
    print("incidences", q, "ordered pairs by type", sum(same.values()),
          sum(other.values()), sum(exceptional.values()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the checks are enabled.")
    for order in (2, 3, 4, 5, 7, 9, 11):
        determinant_checks(order)
        torus_checks(order)
        if order <= 7:
            flag_checks(order)
        incidence_checks(order)
    counts = [exhaustive_triangles(q) for q in (2, 3, 4, 5)]
    assert tuple(map(sum, zip(*counts))) == (487659, 13)
    for order in (9, 25, 49):
        affine_checks(order)
