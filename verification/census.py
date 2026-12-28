#!/usr/bin/env python3
"""Finite enumerations used in Part II of "The Full 3D Theory" (definitive edition).

Pure Python, exact integer arithmetic.  Run:  python3 census.py

1. Gram signatures of independent triples of cubic axis vectors.
2. Census of simple vertices: integer Gram matrices of four scaled rays (Proposition 10.3).
   The 105 matrices that satisfy (N1) and (N2) are listed with the total angles at their
   four rays, so that condition (N3) can be checked by inspection.
3. Vertices with five to eight edges: degree and fibre conditions (Proposition 10.2).
4. Coverings of degree six of the thrice punctured sphere with branching (3,3 | 2,2,2 | 2,2,2)
   (Proposition 10.4).
"""
from itertools import product, permutations, combinations, combinations_with_replacement
from math import isqrt, atan2, pi, sqrt
from collections import Counter

ok = True
def check(name, cond):
    global ok
    ok = ok and bool(cond)
    print(("PASS  " if cond else "FAIL  ") + name)

# ---------------------------------------------------------------- 1. signatures
V = [v for v in product((-1, 0, 1), repeat=3) if any(v)]
def dot(a, b): return sum(x * y for x, y in zip(a, b))
def det3(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))
signatures = set()
for a in V:
    for b in V:
        for c in V:
            if det3(a, b, c) != 0:
                signatures.add((dot(a, a), dot(b, b), dot(c, c), dot(a, b), dot(a, c), dot(b, c)))
print("axis vectors:", len(V), "  Gram signatures of independent ordered triples:", len(signatures))
check("26 axis vectors and 240 signatures", len(V) == 26 and len(signatures) == 240)

# ---------------------------------------------------------------- 2. census of four rays
def det4(M):
    def minor(i, j):
        rows = [r for r in range(4) if r != i]; cols = [c for c in range(4) if c != j]
        a, b, c = ([M[r][cc] for cc in cols] for r in rows)
        return (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0])
                + a[2] * (b[0] * c[1] - b[1] * c[0]))
    return sum((-1) ** j * M[0][j] * minor(0, j) for j in range(4))

def gram3(M, i, j, k):
    return (M[i][i], M[j][j], M[k][k], M[i][j], M[i][k], M[j][k])
def det_gram3(M, i, j, k):
    a, b, c, x, y, z = gram3(M, i, j, k)
    return a * b * c + 2 * x * y * z - a * z * z - b * y * y - c * x * x

def cmul(z1, z2, d):                 # (a + b sqrt(-d)) (c + e sqrt(-d))
    return (z1[0] * z2[0] - d * z1[1] * z2[1], z1[0] * z2[1] + z1[1] * z2[0])

def deficit_units(M, i):
    """Deficit at ray i in units of pi/6, or None if the angle condition (N3) fails.
    Exact test in Z[sqrt(-d_i)], float value used only to fix the branch."""
    d = M[i][i]
    others = [j for j in range(4) if j != i]
    prodz = (1, 0); theta = 0.0
    for j, k in combinations(others, 2):
        X = d * M[j][k] - M[i][j] * M[i][k]
        Y2 = det_gram3(M, *sorted((i, j, k)))
        Y = isqrt(Y2)
        assert Y * Y == Y2 and Y > 0
        prodz = cmul(prodz, (X, Y), d)
        theta += atan2(sqrt(d) * Y, X)
    a, b = prodz
    if theta >= 2 * pi - 1e-9:
        return None
    if d == 1:        # theta in {3pi/2, pi, pi/2}  ->  deficit 3, 6, 9
        if a == 0 and b < 0 and abs(theta - 1.5 * pi) < 1e-6: return 3
        if b == 0 and a < 0 and abs(theta - pi) < 1e-6: return 6
        if a == 0 and b > 0 and abs(theta - 0.5 * pi) < 1e-6: return 9
    elif d == 2:      # theta = pi -> deficit 6
        if b == 0 and a < 0 and abs(theta - pi) < 1e-6: return 6
    else:             # d == 3: theta in {4pi/3, 2pi/3} -> deficit 4, 8
        if a < 0 and b == a and abs(theta - 4 * pi / 3) < 1e-6: return 4
        if a < 0 and b == -a and abs(theta - 2 * pi / 3) < 1e-6: return 8
    return None

def total_angle_units(M, i):
    """Total angle Theta_i at ray i in units of pi/6 (floating point, for the listing only)."""
    d = M[i][i]
    others = [j for j in range(4) if j != i]
    theta = 0.0
    for j, k in combinations(others, 2):
        X = d * M[j][k] - M[i][j] * M[i][k]
        Y = sqrt(det_gram3(M, *sorted((i, j, k))))
        theta += atan2(sqrt(d) * Y, X)
    return theta / (pi / 6)

total = 0; positive = []; per_diag = Counter(); survivors = []; listing = []
for diag in combinations_with_replacement((1, 2, 3), 4):
    pairs = list(combinations(range(4), 2))
    bounds = [isqrt(diag[i] * diag[j] - 1) for i, j in pairs]
    for entries in product(*[range(-bnd, bnd + 1) for bnd in bounds]):
        total += 1
        M = [[0] * 4 for _ in range(4)]
        for i in range(4): M[i][i] = diag[i]
        for (i, j), e in zip(pairs, entries): M[i][j] = M[j][i] = e
        if any(gram3(M, *t) not in signatures for t in combinations(range(4), 3)):
            continue                                         # (N1)
        if det4(M) <= 0:
            continue                                         # (N2)
        positive.append(M); per_diag[diag] += 1
        defs = [deficit_units(M, i) for i in range(4)]
        listing.append((diag, entries, det4(M), [total_angle_units(M, i) for i in range(4)],
                        all(x is not None for x in defs)))
        if all(x is not None for x in defs):                 # (N3)
            survivors.append((diag, entries, det4(M), tuple(defs)))
print("matrices within the Cauchy-Schwarz bounds:", total)
print("satisfying (N1) and (N2):", len(positive), dict(sorted(("".join(map(str, k)), v) for k, v in per_diag.items())))
print("satisfying (N1)-(N3):")
for s in survivors:
    print("   diagonal", s[0], " off-diagonal (12,13,14,23,24,34) =", s[1], " det =", s[2], " deficits/(pi/6) =", s[3])
check("55341 matrices, 105 after (N1),(N2)", total == 55341 and len(positive) == 105)
print("the 105 matrices satisfying (N1) and (N2); Theta = total angles at the four rays in units of pi/6;")
print("(N3) requires Theta = 9, 6 or 3 at a ray of type 1, Theta = 6 at type 2, Theta = 8 or 4 at type 3")
for diag, entries, dt, th, keep in listing:
    print("   %s  %-26s det %3d  Theta = (%s)%s" % ("".join(map(str, diag)), str(entries), dt,
          ", ".join("%7.4f" % x for x in th), "   <-- satisfies (N3)" if keep else ""))
expected = {((1, 1, 1, 1), (0, 0, 0, 0, 0, 0)), ((1, 2, 2, 2), (1, 1, 1, 1, 1, 1)), ((1, 2, 3, 3), (0, 1, 1, 0, 0, 1))}
check("exactly the three matrices M_a, M_b, M_c survive", {(s[0], s[1]) for s in survivors} == expected)
check("their deficits are (3,3,3,3), (3,6,6,6), (3,6,4,4) in units of pi/6",
      sorted(s[3] for s in survivors) == [(3, 3, 3, 3), (3, 6, 4, 4), (3, 6, 6, 6)])

# ---------------------------------------------------------------- 3. higher valence
# ray kinds: (type d, deficit b in units pi/6, local degree k over the cone point of order m)
kinds = [(1, 3, 3, 4), (1, 6, 2, 4), (1, 9, 1, 4), (2, 6, 1, 2), (3, 4, 2, 3), (3, 8, 1, 3)]
found = []
for k in (5, 6, 7, 8):
    for combo in combinations_with_replacement(range(len(kinds)), k):
        rays = [kinds[c] for c in combo]
        deg = 24 - sum(r[1] for r in rays)
        if deg < 1:
            continue
        if all(sum(r[2] for r in rays if r[3] == m) <= deg for m in (2, 3, 4)):
            found.append((k, tuple(sorted(r[1] for r in rays)), tuple(sorted(r[0] for r in rays)), deg))
print("admissible ray lists with 5 to 8 rays:", found)
check("only five rays with deficits (3,3,4,4,4), types (1,1,3,3,3), degree 6", found == [(5, (3, 3, 4, 4, 4), (1, 1, 3, 3, 3), 6)])

# ---------------------------------------------------------------- 4. the covering of degree six
def compose(p, q): return tuple(p[q[i]] for i in range(6))          # p after q
def inverse(p):
    r = [0] * 6
    for i, x in enumerate(p): r[x] = i
    return tuple(r)
def cycle_type(p):
    seen = set(); out = []
    for i in range(6):
        if i not in seen:
            n = 0; j = i
            while j not in seen:
                seen.add(j); j = p[j]; n += 1
            out.append(n)
    return tuple(sorted(out))
S6 = list(permutations(range(6)))
fpf = [p for p in S6 if cycle_type(p) == (2, 2, 2)]
pairs = [(a, b) for a in fpf for b in fpf if cycle_type(compose(a, b)) == (3, 3)]
classes = set()
for a, b in pairs:
    classes.add(min((compose(compose(g, a), inverse(g)), compose(compose(g, b), inverse(g))) for g in S6))
def transitive(gens):
    orbit = {0}; frontier = [0]
    while frontier:
        x = frontier.pop()
        for g in gens:
            if g[x] not in orbit:
                orbit.add(g[x]); frontier.append(g[x])
    return len(orbit) == 6
print("fixed-point-free involutions:", len(fpf), "  ordered pairs with product of type (3,3):", len(pairs),
      "  classes under simultaneous conjugation:", len(classes))
check("15 involutions, 120 pairs, one class, transitive", len(fpf) == 15 and len(pairs) == 120
      and len(classes) == 1 and all(transitive(p) for p in pairs))

print("\nALL CHECKS PASSED" if ok else "\nSOME CHECK FAILED")
raise SystemExit(0 if ok else 1)
