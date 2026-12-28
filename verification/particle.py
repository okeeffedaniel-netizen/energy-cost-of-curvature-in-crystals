#!/usr/bin/env python3
"""Numerical checks for Part VI of "The Full 3D Theory" (definitive edition).

Requires numpy.  Run:  python3 particle.py
These checks test formulas and constants; they prove nothing.

P1  Proposition "Pressure coercivity for affine lattices" (Section 42.5)
P2  Enclosure of the lattice sum Z_{3,20} by exact rational arithmetic
P3  Row of the hexagonal close packing minus row of the cubic one at s = 20
P4  Quadratic remainder of the flux identity across a face
P5  Vertex balance: 3 * integral of n over the normal region = sum over edges
P6  Link formula sum(beta) = 4 pi - d pi / 6 on two vertex figures
P7  Signed cancellation on a flat torus
P8  Constants quoted in the text
P9  Local credit lemma: the two constants and three identities, the compression at the regular tetrahedron
    and its derivative, the ideal quarter, the supporting inequality, the two ideal stars, Barlow packings
P10 Weighted comparison, Sections 31-33: the ideal stars (common neighbours, hexagonal planes, rigidity of a cubic
    star), the 48 automorphisms of the star graph, first derivatives of the model cells, the bands and their sums,
    the exact cancellation of the linear terms, the elementary inequalities of the patch lemma
P11 The graphs of the two ideal stars: 3-connected, eight triangles, two at every vertex (used with Whitney's
    theorem in the proof of the credit lemma)
P12 Explicit constants of the comparison (Section 42.1): the coefficients of long bonds on the two cells, and the
    arithmetic of the lemma and of the remark on the effective search
"""
import itertools, math
from fractions import Fraction
from decimal import Decimal, getcontext
import numpy as np

ok = True
def check(name, cond, detail=""):
    global ok
    ok = ok and bool(cond)
    print(("PASS  " if cond else "FAIL  ") + name + (("   [" + detail + "]") if detail else ""))

def d3_points(kmax):
    """points of D_3 (integer triples with even sum) in the cube |k|_inf <= kmax, origin removed"""
    r = np.arange(-kmax, kmax + 1)
    K = np.array(np.meshgrid(r, r, r, indexing="ij")).reshape(3, -1).T
    K = K[(K.sum(axis=1) % 2 == 0) & (np.abs(K).sum(axis=1) > 0)]
    return K.astype(float)

rng = np.random.default_rng(20261227)

# ---------------------------------------------------------------- P1 affine lattices
# contact normalisation: L = D_3 / sqrt 2, v = 1/sqrt 2, e_s = half row, P_s v = s e_s / 3
RAD = 13.0
Y = d3_points(int(RAD * math.sqrt(2)) + 1) / math.sqrt(2)
Y = Y[np.linalg.norm(Y, axis=1) <= RAD]
normY = np.linalg.norm(Y, axis=1)
U6 = np.array([v for v in Y if abs(np.linalg.norm(v) - 1) < 1e-12])
U6 = np.array([u for u in U6 if tuple(u) > tuple(-u)])          # one from each pair
assert len(U6) == 6

def half_row(F, s):
    return 0.5 * math.fsum(np.linalg.norm(Y @ F.T, axis=1) ** (-s))

def middle_term(S, s, e_s):
    F = np.eye(3) + S
    return half_row(F, s) - e_s + s * e_s / 3 * (np.linalg.det(F) - 1)

def strains(S):
    return np.linalg.norm(U6 @ (np.eye(3) + S).T, axis=1) - 1

e12 = 0.5 * math.fsum(normY ** (-12.0))
check("P1 e_12 - 6 < 0.1527 < 1/6", 0 < e12 - 6 < 0.1527, f"e_12 - 6 = {e12 - 6:.6f}")
check("P1 (100/99)^14 (e_12 - 6) < 0.176 < 7/36", (100 / 99) ** 14 * (e12 - 6) < 0.176,
      f"{(100 / 99) ** 14 * (e12 - 6):.6f}")
check("P1 numerical constants of the proof", 100 / 99 + 7 / 72 + 37 / 36 * 1.01 < 2.146 < 13 / 6
      and abs(0.48 * 12 / (2 * 1.12) - 18 / 7) < 1e-12 and 17 / 42 > 0.4 and (69 / 99) ** 2 > 12 / 25
      and 1 / math.sqrt(2) - 1 / 99 > 69 / 99,
      f"sum of adverse coefficients {100 / 99 + 7 / 72 + 37 / 36 * 1.01:.6f}")

def random_sym(Hn):
    A = rng.normal(size=(3, 3)); S = (A + A.T) / 2
    return S * (Hn / np.linalg.norm(S))

special = {"dilation": np.eye(3) / math.sqrt(3), "compression": -np.eye(3) / math.sqrt(3),
           "uniaxial": np.diag([1.0, 0, 0]), "traceless diag": np.diag([1, 1, -2.0]) / math.sqrt(6),
           "shear 12": np.array([[0, 1, 0], [1, 0, 0], [0, 0, 0.0]]) / math.sqrt(2),
           "shear 111": (np.ones((3, 3)) - np.eye(3)) / math.sqrt(6)}
worst_low, worst_up, worst_H2, worst_d = math.inf, 0.0, math.inf, (math.inf, 0.0)
for s in (12.0, 12.5, 14.0, 16.0, 20.0, 24.0, 30.0):
    e_s = 0.5 * math.fsum(normY ** (-s))
    C_s = 25 / 12 * e_s * (s * (s + 1) * (100 / 99) ** (s + 2) + s)
    for Hn in (0.01, 0.005, 0.001):
        trial = [Hn * M for M in special.values()] + [random_sym(Hn) for _ in range(150)]
        for S in trial:
            d = strains(S); q = float(d @ d)
            Delta = middle_term(S, s, e_s)
            worst_low = min(worst_low, Delta / (s / 5 * q))
            worst_up = max(worst_up, Delta / (C_s * q))
            worst_H2 = min(worst_H2, Delta / (s * Hn ** 2))
            worst_d = (min(worst_d[0], q / Hn ** 2), max(worst_d[1], q / Hn ** 2))
check("P1 lower bound: Delta >= (s/5) sum d_u^2 on 3276 deformations, s = 12 ... 30", worst_low >= 1,
      f"smallest ratio {worst_low:.4f}")
check("P1 upper bound: Delta <= C_s sum d_u^2", worst_up <= 1, f"largest ratio {worst_up:.2e}")
check("P1 Delta >= (17/42) s H^2", worst_H2 >= 17 / 42, f"smallest Delta/(s H^2) = {worst_H2:.4f}")
check("P1 12/25 H^2 <= sum d_u^2 <= 2 H^2 (equality on the right for dilations)", worst_d[0] >= 12 / 25 and worst_d[1] <= 2 + 1e-9,
      f"range of sum d_u^2 / H^2: {worst_d[0]:.4f} ... {worst_d[1]:.4f}")

# ---------------------------------------------------------------- P2 enclosure of Z_{3,20}
getcontext().prec = 60
s, M = 20, 10
shell = {}
for k in itertools.product(range(-M, M + 1), repeat=3):
    if sum(k) % 2 == 0 and any(k):
        j = k[0] ** 2 + k[1] ** 2 + k[2] ** 2
        shell[j] = shell.get(j, 0) + 1
partial = sum(Fraction(m, j ** (s // 2)) for j, m in shell.items())           # exact
tail = Fraction(26, (s - 3) * M ** (s - 3))
two = Decimal(2) ** (Decimal(s) / Decimal(3))
lo = two * Decimal(partial.numerator) / Decimal(partial.denominator)
hi = two * (Decimal((partial + tail).numerator) / Decimal((partial + tail).denominator))
check("P2 shells of D_3: 12 vectors of norm 2, 6 of norm 4, 24 of norm 6", (shell[2], shell[4], shell[6]) == (12, 6, 24))
check("P2 enclosure of Z_{3,20} agrees with the source to 18 digits",
      abs(lo - Decimal("1.191173847989139587")) < Decimal("2e-18") and abs(hi - Decimal("1.191173847989141142")) < Decimal("2e-18"),
      f"{str(lo)[:22]} <= Z <= {str(hi)[:22]}")

# ---------------------------------------------------------------- P3 hexagonal minus cubic row
def row_fcc(s, R):
    P = d3_points(int(R * 2 ** (1 / 3)) + 2) * 2 ** (-1 / 3)
    n = np.linalg.norm(P, axis=1); n = n[n <= R]
    return math.fsum(n ** (-s))
def row_hcp(s, R):
    d = 2 ** (1 / 6)                                   # nearest neighbour distance at unit density
    a1, a2, a3 = d * np.array([1, 0, 0.]), d * np.array([.5, math.sqrt(3) / 2, 0]), d * np.array([0, 0, math.sqrt(8 / 3)])
    b = d * np.array([.5, math.sqrt(3) / 6, math.sqrt(2 / 3)])
    m = int(R / d) + 3; r = np.arange(-m, m + 1)
    I = np.array(np.meshgrid(r, r, r, indexing="ij")).reshape(3, -1).T
    P = I @ np.array([a1, a2, a3])
    P = np.vstack([P, P + b])
    n = np.linalg.norm(P, axis=1); n = n[(n > 1e-9) & (n <= R)]
    return math.fsum(n ** (-s)), int(np.sum(np.abs(n - d) < 1e-9))
hcp, kiss = row_hcp(20.0, 6.0)
diff = hcp - row_fcc(20.0, 6.0)
check("P3 hexagonal packing: twelve contacts at unit density", kiss == 12)
check("P3 hexagonal minus cubic row at s = 20, radius 6: about 2.89e-6", abs(diff - 2.89e-6) < 0.01e-6, f"{diff:.4e}")

# ---------------------------------------------------------------- P4 flux identity across a face
def polar_rotation(F):
    Uu, _, Vt = np.linalg.svd(F)
    return Uu @ Vt
def quartic(R):                                         # tensor of z -> sum_j ((R z)_j)^4
    return np.einsum("ja,jb,jc,jd->abcd", R, R, R, R)
def lin_quartic(W):                                     # derivative at the identity in the direction W
    I = np.eye(3)
    return (np.einsum("ja,jb,jc,jd->abcd", W, I, I, I) + np.einsum("ja,jb,jc,jd->abcd", I, W, I, I)
            + np.einsum("ja,jb,jc,jd->abcd", I, I, W, I) + np.einsum("ja,jb,jc,jd->abcd", I, I, I, W))
bb = np.array([0.3, -0.4, 0.7]); nn = np.array([1, 2, -1.0]) / math.sqrt(6)
def monomial_coefficients(T):                           # coefficients of the quartic form in the monomial basis
    coef = {}
    for idx in itertools.product(range(3), repeat=4):
        key = tuple(sorted(idx)); coef[key] = coef.get(key, 0.0) + T[idx]
    return coef
ratios, entries = [], []
for hh in (0.1, 0.05, 0.025, 0.0125):
    F = np.eye(3) + hh * np.outer(bb, nn)
    W = hh * (np.outer(bb, nn) - np.outer(nn, bb)) / 2
    res = quartic(polar_rotation(F)) - quartic(np.eye(3)) - lin_quartic(W)
    entries.append(float(np.abs(res).max()) / hh ** 2)
    ratios.append(max(abs(v) for v in monomial_coefficients(res).values()) / hh ** 2)
check("P4 the remainder of the flux identity is quadratic in the jump",
      max(ratios) / min(ratios) < 1.1 and all(r < 1 for r in ratios),
      "largest coefficient of the residual quartic / h^2 = " + ", ".join(f"{r:.4f}" for r in ratios)
      + "; largest tensor entry / h^2 = " + ", ".join(f"{r:.4f}" for r in entries))
src = (0.4544, 0.4437, 0.4383, 0.4357)
quot = [a / b for a, b in zip(src, ratios)]
check("P4 the four values reported in the source are ours times sqrt(3)/2, to the reported digits",
      all(abs(q - math.sqrt(3) / 2) < 5e-4 for q in quot), "quotients " + ", ".join(f"{q:.4f}" for q in quot) + f"; sqrt(3)/2 = {math.sqrt(3) / 2:.4f}")

# ---------------------------------------------------------------- P5 vertex balance
gx, gw = np.polynomial.legendre.leggauss(40)
gx = (gx + 1) / 2; gw = gw / 2
def integral_of_n(Mv):
    """integral of n over the spherical tetrahedron spanned by the columns of Mv (unit vectors in R^4)"""
    a, b, c = np.meshgrid(gx, gx, gx, indexing="ij")
    w = (gw[:, None, None] * gw[None, :, None] * gw[None, None, :]) * (1 - a) ** 2 * (1 - b)
    lam = np.stack([a, (1 - a) * b, (1 - a) * (1 - b) * c, (1 - a) * (1 - b) * (1 - c)], axis=-1)
    x = lam @ Mv.T
    r = np.linalg.norm(x, axis=-1)
    dens = abs(np.linalg.det(Mv)) / r ** 4
    return np.einsum("ijk,ijkl->l", w * dens, x / r[..., None]), float(np.sum(w * dens))
def tri_area(p, q, r):                                   # spherical triangle, Girard
    def ang(a, b, c):                                    # angle at a
        u = b - (a @ b) * a; v = c - (a @ c) * a
        return math.acos(max(-1, min(1, (u @ v) / np.linalg.norm(u) / np.linalg.norm(v))))
    return ang(p, q, r) + ang(q, r, p) + ang(r, p, q) - math.pi

# (i) vertex (1,1,1,1) of the cube [-1,1]^4: normal region = positive orthant of S^3
I4 = np.eye(4)
vec, vol = integral_of_n(I4)
check("P5 cube: solid angle of the orthant = 2 pi^2 / 16", abs(vol - 2 * math.pi ** 2 / 16) < 1e-10, f"{vol:.12f}")
lhs = sum(tri_area(*[I4[j] for j in range(4) if j != i]) * I4[i] for i in range(4))    # beta = pi/2, direction e_i
check("P5 cube: 3 * integral of n = sum beta (x-y)/|x-y| = (pi/2)(1,1,1,1)",
      np.allclose(3 * vec, lhs, atol=1e-10) and np.allclose(lhs, math.pi / 2), f"3*integral = {3 * vec[0]:.12f}, pi/2 = {math.pi / 2:.12f}")
# (ii) vertex e_1 of the right simplex conv{0,e_1,...,e_4}
u = np.ones(4) / 2
normals = np.array([-I4[1], -I4[2], -I4[3], u]).T        # facets x_2=0, x_3=0, x_4=0, sum x = 1
vec, vol = integral_of_n(normals)
xv = I4[0]; nb = [np.zeros(4), I4[1], I4[2], I4[3]]
lhs = np.zeros(4); betas = []
for y in nb:
    cols = [normals[:, j] for j in range(4) if abs(normals[:, j] @ (y - xv)) < 1e-12]   # normals of the facets through the edge
    beta = tri_area(*cols); betas.append(beta)
    lhs += beta * (xv - y) / np.linalg.norm(xv - y)
check("P5 right simplex, vertex e_1: beta = pi/2, pi, pi, pi", np.allclose(betas, [math.pi / 2, math.pi, math.pi, math.pi]),
      ", ".join(f"{b:.6f}" for b in betas))
check("P5 right simplex, vertex e_1: 3 * integral of n = sum beta (x-y)/|x-y|", np.allclose(3 * vec, lhs, atol=1e-9),
      f"max difference {np.abs(3 * vec - lhs).max():.2e}")
# (iii) a vertex of the product of two equilateral triangles (not compatible): the identity still holds
t = [np.array([math.cos(2 * math.pi * k / 3), math.sin(2 * math.pi * k / 3)]) for k in range(3)]
V9 = [np.concatenate([p, q]) for p in t for q in t]
xv = V9[0]
def edge_normal(p, q):                                   # outer normal of the side pq of the triangle
    m = (p + q) / 2; return m / np.linalg.norm(m)
N1 = [np.concatenate([edge_normal(t[0], t[1]), [0, 0]]), np.concatenate([edge_normal(t[0], t[2]), [0, 0]])]
N2 = [np.concatenate([[0, 0], edge_normal(t[0], t[1])]), np.concatenate([[0, 0], edge_normal(t[0], t[2])])]
normals = np.array(N1 + N2).T
vec, vol = integral_of_n(normals)
lhs = np.zeros(4)
for y in V9[1:]:
    same1 = np.allclose(y[:2], xv[:2]); same2 = np.allclose(y[2:], xv[2:])
    if same1 == same2:
        continue                                          # not an edge
    cols = [normals[:, j] for j in range(4) if abs(normals[:, j] @ (y - xv)) < 1e-12]
    lhs += tri_area(*cols) * (xv - y) / np.linalg.norm(xv - y)
check("P5 product of two triangles: the identity holds although the polytope is not compatible",
      np.allclose(3 * vec, lhs, atol=1e-9), f"max difference {np.abs(3 * vec - lhs).max():.2e}")

# ---------------------------------------------------------------- P6 the link formula
# cube vertex: four edge directions with beta = pi/2; link = four right-angled triangles of area pi/2
d_cube = (4 * math.pi - 4 * math.pi / 2) / (math.pi / 6)
check("P6 cube vertex: sum beta = 2 pi, d = 12, link area 2 pi = d pi/6",
      abs(d_cube - 12) < 1e-12 and abs(4 * tri_area(I4[0], I4[1], I4[2]) - 12 * math.pi / 6) < 1e-12)
a0 = -I4[0]; aj = [(I4[j] - I4[0]) / math.sqrt(2) for j in (1, 2, 3)]
area = tri_area(*aj) + sum(tri_area(a0, aj[i], aj[j]) for i, j in ((0, 1), (0, 2), (1, 2)))
d_simplex = (4 * math.pi - (math.pi / 2 + 3 * math.pi)) / (math.pi / 6)
check("P6 right simplex, vertex e_1: sum beta = 7 pi/2, d = 3, link area pi/2 = d pi/6",
      abs(d_simplex - 3) < 1e-12 and abs(area - 3 * math.pi / 6) < 1e-12, f"link area {area:.12f}")

# ---------------------------------------------------------------- P7 signed cancellation on a flat torus
def torus_excess(n, s, gamma, Z, eta=0.1):
    c = 2 ** (-1 / 3); a = 1.0 / n
    r = np.arange(0, 2 * n)
    K = np.array(np.meshgrid(r, r, r, indexing="ij")).reshape(3, -1).T
    K = K[K.sum(axis=1) % 2 == 0]
    X = c * a * K.astype(float)
    if gamma is not None:
        X[:, 1] += eta * c * a ** (1 + gamma) * (-1.0) ** K[:, 0]      # amplitude reduced by eta for small n
    N = len(X); per = 2 * c
    E = 0.0
    for i0 in range(0, N, 400):
        D = X[i0:i0 + 400, None, :] - X[None, :, :]
        D -= per * np.round(D / per)
        d2 = np.einsum("ijk,ijk->ij", D, D)
        d2[np.arange(len(d2)), np.arange(i0, i0 + len(d2))] = np.inf
        E += float(np.sum(d2 ** (-s / 2)))
    return a ** 2 * (a ** s * E - N * Z), N
s7, g7 = 6.0, 0.75
Pz = d3_points(60) * 2 ** (-1 / 3)
nz = np.linalg.norm(Pz, axis=1)
Z6 = math.fsum(nz[nz <= 40] ** (-s7)) + 4 * math.pi * 40 ** (3 - s7) / (s7 - 3)        # tail by the unit density
rows = []
for n in (3, 4, 6, 8):
    D0, N = torus_excess(n, s7, None, Z6)
    D1, _ = torus_excess(n, s7, g7, Z6)
    rows.append((n, N, D0, D1, (D1 - D0) / (0.1 ** 2 * (1 / n) ** (2 * g7 - 1))))
check("P7 exact array on the torus: scaled excess O(a^(s-4))", all(abs(r[2]) < 60 * (1 / r[0]) ** (s7 - 4) for r in rows),
      "; ".join(f"n={r[0]}: {r[2]:+.3e}" for r in rows))
check("P7 displaced array: the increase of the scaled excess is O(a^(2 gamma - 1))",
      max(r[4] for r in rows) / min(r[4] for r in rows) < 1.3 and all(r[4] > 0 for r in rows),
      "; ".join(f"n={r[0]}: {r[3]:+.3e} (increase / (eta^2 a^0.5) = {r[4]:.3f})" for r in rows))
tau = 1.0                                                # the gradient of the interpolated displacement on a subcell
for sig in itertools.product((1, -1), repeat=3):
    G = np.zeros((3, 3)); uc = tau / 3
    for j in range(3):
        uj = -tau if j == 0 else tau
        G[1, j] = (uj - uc) / sig[j]
    assert np.allclose(G[1], tau / 3 * np.array([-4 * sig[0], 2 * sig[1], 2 * sig[2]]))
check("P7 gradient on a subcell = (tau/3) e_2 (x) (-4 s_1, 2 s_2, 2 s_3); its skew part depends on s_3", True)

# ---------------------------------------------------------------- P8 constants
check("P8 fivefold wedge: 2 pi - 5 arccos(1/3) = 7.3561 degrees", abs(math.degrees(2 * math.pi - 5 * math.acos(1 / 3)) - 7.3561) < 5e-5,
      f"{math.degrees(2 * math.pi - 5 * math.acos(1 / 3)):.5f}")
c_sph = 4 * math.pi ** 2 / math.sqrt(15) * math.log(4 * math.e)
check("P8 sphere constant (4 pi^2 / sqrt 15) log(4e) = 24.32...", abs(c_sph - 24.32) < 0.005, f"{c_sph:.5f}")
check("P8 Poincare formula on the unit three-sphere: great circle and great sphere meet twice on average",
      abs(2 * math.pi * 4 * math.pi / (2 * 2 * math.pi ** 2) - 2) < 1e-14)
check("P8 circle with cos(phi) = 7/8: length pi sqrt(15)/4, holonomy angle pi/4",
      abs(2 * math.pi * math.sqrt(1 - 49 / 64) - math.pi * math.sqrt(15) / 4) < 1e-14 and abs(2 * math.pi * (1 - 7 / 8) - math.pi / 4) < 1e-14)
check("P8 exponents of the recovery on rounded polytopes: rho^2/h = h/rho = L^2 = h^(1/3), h/L^3 = h^(1/2)",
      abs(2 * 2 / 3 - 1 - 1 / 3) < 1e-14 and abs(1 - 2 / 3 - 1 / 3) < 1e-14 and abs(2 / 6 - 1 / 3) < 1e-14 and abs(1 - 3 / 6 - 1 / 2) < 1e-14)
al, ga = Fraction(3, 10), Fraction(11, 20)
check("P8 power count at alpha = 3/10, gamma = 11/20",
      ((5 * al - 1) / 2, 5 * al - 1, 2 * al, Fraction(1, 2) - al, 4 * al - 1, 1 - 3 * al, ga + 2 - 2 * al, 1 + 5 * al - ga)
      == (Fraction(1, 4), Fraction(1, 2), Fraction(3, 5), Fraction(1, 5), Fraction(1, 5), Fraction(1, 10), Fraction(39, 20), Fraction(39, 20)))
check("P8 Steiner polynomial of the unit four-cube: area 8 + 12 pi r + 16 pi r^2 + 2 pi^2 r^3",
      abs(24 * math.pi / 2 - 12 * math.pi) < 1e-12 and abs(32 * math.pi / 2 - 16 * math.pi) < 1e-12)

# ---------------------------------------------------------------- P9 the local credit lemma
r2 = math.sqrt(2.0)
d_oct = (12 * math.acos(1 / math.sqrt(3)) - 3 * math.pi) / math.sqrt(8)
pt = 4 * math.atan(r2 / 5) - math.pi / 3
check("P9 delta_oct = 0.7209..., pt = 0.0553...", abs(d_oct - 0.7209) < 5e-5 and abs(pt - 0.0553) < 1e-4,
      f"delta_oct = {d_oct:.10f}, pt = {pt:.10f}")
check("P9 identity 8 pt = 16 pi/3 - 16 sqrt2 delta_oct", abs(8 * pt - (16 * math.pi / 3 - 16 * r2 * d_oct)) < 1e-13)
check("P9 identity 4 arccos(-1/3) - 2 pi = (4 sqrt2/3) delta_oct",
      abs(4 * math.acos(-1 / 3) - 2 * math.pi - 4 * r2 / 3 * d_oct) < 1e-13)
check("P9 identity pt = -(2 sqrt2/3) delta_oct + (4/3)(3 arccos(1/3) - pi)",
      abs(pt - (-2 * r2 / 3 * d_oct + 4 / 3 * (3 * math.acos(1 / 3) - math.pi))) < 1e-13)

def solid_angle(o, a, b, c):                             # solid angle at o of the triangle a b c
    a, b, c = a - o, b - o, c - o
    la, lb, lc = np.linalg.norm(a), np.linalg.norm(b), np.linalg.norm(c)
    num = abs(float(np.dot(a, np.cross(b, c))))
    den = la * lb * lc + np.dot(a, b) * lc + np.dot(a, c) * lb + np.dot(b, c) * la
    return 2 * math.atan2(num, den)

def G_of(V):                                             # G(S) = -4 delta_oct vol(S) + (4/3) sum of solid angles
    V = np.asarray(V, float)
    vol = abs(np.linalg.det(V[1:] - V[0])) / 6
    sol = [solid_angle(V[i], *[V[j] for j in range(4) if j != i]) for i in range(4)]
    return -4 * d_oct * vol + 4 / 3 * sum(sol), vol, sol

reg = 2 * np.array([[0, 0, 0], [1, 0, 0], [0.5, math.sqrt(3) / 2, 0], [0.5, math.sqrt(3) / 6, math.sqrt(2 / 3)]])
Gr, volr, solr = G_of(reg)
check("P9 regular tetrahedron of edge 2: volume 2 sqrt2/3, solid angle 3 arccos(1/3) - pi, G/4 = pt",
      abs(volr - 2 * r2 / 3) < 1e-13 and abs(solr[0] - (3 * math.acos(1 / 3) - math.pi)) < 1e-13 and abs(Gr / 4 - pt) < 1e-13,
      f"G/4 - pt = {Gr / 4 - pt:.1e}")
quarter = r2 * np.array([[-1, 0, 0], [1, 0, 0], [0, 1, 0], [0, 0, 1]], float)
Gq, volq, solq = G_of(quarter)
shares = [r2 / 9, r2 / 9, 2 * r2 / 9, 2 * r2 / 9]        # 1/4, 1/4, 1/2, 1/2 of (1/6)(8 sqrt2/3)
check("P9 ideal quarter: volume 2 sqrt2/3 and G = 0", abs(volq - 2 * r2 / 3) < 1e-13 and abs(Gq) < 1e-13, f"G = {Gq:.1e}")
check("P9 ideal quarter: solid angle/(3 delta_oct) = 1/4, 1/4, 1/2, 1/2 of the piece (1/6)(8 sqrt2/3)",
      max(abs(solq[i] / (3 * d_oct) - shares[i]) for i in range(4)) < 1e-13)
Pq = rng.dirichlet(np.ones(4), size=400000) @ quarter    # uniform sample of the quarter
near = np.argmin(((Pq[:, None, :] - quarter[None, :, :]) ** 2).sum(-1), axis=1)
mc = np.bincount(near, minlength=4) / len(Pq) * volq
check("P9 ideal quarter: sampled volumes of the points nearest to each vertex agree with these shares",
      max(abs(mc[i] - shares[i]) for i in range(4)) < 2e-3, "max deviation %.1e" % max(abs(mc[i] - shares[i]) for i in range(4)))

def tet_from_edges(l01, l02, l03, l12, l13, l23):
    x2 = (l01 ** 2 + l02 ** 2 - l12 ** 2) / (2 * l01); y2 = math.sqrt(l02 ** 2 - x2 ** 2)
    x3 = (l01 ** 2 + l03 ** 2 - l13 ** 2) / (2 * l01)
    y3 = (l02 ** 2 + l03 ** 2 - l23 ** 2 - 2 * x2 * x3) / (2 * y2)
    z3 = math.sqrt(l03 ** 2 - x3 ** 2 - y3 ** 2)
    return np.array([[0, 0, 0], [l01, 0, 0], [x2, y2, 0], [x3, y3, z3]])

def Gamma_c(x):                                          # compression as a function of six edge lengths, contact units
    return G_of(tet_from_edges(*(2 * np.asarray(x, float))))[0] / 4

def grad_Gamma(x, e=1e-6):
    return np.array([(Gamma_c(x + e * np.eye(6)[k]) - Gamma_c(x - e * np.eye(6)[k])) / (2 * e) for k in range(6)])

g0 = grad_Gamma(np.ones(6))
check("P9 derivative of the compression in each edge length at the regular tetrahedron = -(sqrt2/3) delta_oct",
      np.max(np.abs(g0 + r2 / 3 * d_oct)) < 1e-7, f"{g0[0]:.8f} against {-r2 / 3 * d_oct:.8f}")
worst_rand = max(np.max(grad_Gamma(1 + 0.05 * rng.random(6))) for _ in range(4000))
worst_corner = max(np.max(grad_Gamma(1 + 0.05 * np.array(c, float))) for c in itertools.product((0, 1), repeat=6))
worst = max(worst_rand, worst_corner)
check("P9 all six derivatives are below -(sqrt2/6) delta_oct on the box 1 <= x_e <= 1.05 (64 corners, 4000 random points)",
      worst < -r2 / 6 * d_oct,
      f"largest value at a corner {worst_corner:.5f}, at a random point {worst_rand:.5f}, bound {-r2 / 6 * d_oct:.5f}")
worst_gap = min((pt - Gamma_c(x)) / (r2 / 6 * d_oct * (x - 1).sum()) for x in (1 + 0.05 * rng.random(6) for _ in range(4000)))
check("P9 sampled: compression <= pt - (sqrt2/6) delta_oct sum(x_e - 1) on that box", worst_gap >= 1, f"smallest ratio {worst_gap:.4f}")

fcc_star = np.array([p for p in itertools.product((-1, 0, 1), repeat=3) if sum(abs(c) for c in p) == 2], float) / r2
hexa = [(math.cos(k * math.pi / 3), math.sin(k * math.pi / 3), 0.0) for k in range(6)]
tri = [(math.cos(a) / math.sqrt(3), math.sin(a) / math.sqrt(3)) for a in (math.pi / 6, 5 * math.pi / 6, 3 * math.pi / 2)]
hcp_star = np.array(hexa + [(x, y, math.sqrt(2 / 3)) for x, y in tri] + [(x, y, -math.sqrt(2 / 3)) for x, y in tri])
Wdir = rng.normal(size=(400000, 3)); Wdir /= np.linalg.norm(Wdir, axis=1)[:, None]
for name, star in (("cubic", fcc_star), ("hexagonal", hcp_star)):
    assert len(star) == 12 and np.allclose(np.linalg.norm(star, axis=1), 1)
    m = (Wdir @ star.T).max(axis=1).min()
    check(f"P9 {name} star: every unit vector has scalar product >= 1/sqrt2 with a spoke (400000 samples)",
          1 / r2 - 1e-12 <= m <= 1 / r2 + 2e-3, f"smallest sampled maximum {m:.5f}")
    D2 = np.round(((star[:, None, :] - star[None, :, :]) ** 2).sum(-1), 9)
    adj = (D2 == 1.0)
    others = sorted(set(D2[np.triu_indices(12, 1)].tolist()) - {1.0})
    tris = [t for t in itertools.combinations(range(12), 3) if adj[t[0], t[1]] and adj[t[0], t[2]] and adj[t[1], t[2]]]
    per_vertex = [sum(1 for t in tris if j in t) for j in range(12)]
    check(f"P9 {name} star: 24 pairs at distance 1, all other distances >= sqrt2, 8 triangles, 2 at each spoke",
          adj.sum() == 48 and min(others) >= 2.0 and len(tris) == 8 and set(per_vertex) == {2},
          "squared distances " + ", ".join(f"{t:.4g}" for t in [1.0] + others))
quad_dir = np.array([1.0, 0, 0])
check("P9 cubic star: the bound 1/sqrt2 is attained at the centre of a square face",
      abs((fcc_star @ quad_dir).max() - 1 / r2) < 1e-14)
lo = min(rho * (r2 - rho) for rho in (1.0, 1.255))
check("P9 rho^2 + 1 - sqrt2 rho <= 1 - 0.19 < 0.81 on [1, 1.255]", lo > 0.19 and 1 - lo < 0.81, f"min rho(sqrt2 - rho) = {lo:.5f}")

def barlow_patch(offsets, n):                            # layers k = 0..len-1 with offsets in {0,1,2} (units of b_0)
    u, v0 = np.array([1.0, 0]), np.array([0.5, math.sqrt(3) / 2]); b0 = (u + v0) / 3
    pts = []
    for k, o in enumerate(offsets):
        for a in range(-n, n + 1):
            for c in range(-n, n + 1):
                z = a * u + c * v0 + o * b0
                pts.append((z[0], z[1], k * math.sqrt(2 / 3)))
    return np.array(pts)

stack = [0]
for _ in range(8):
    stack.append(int(rng.choice([o for o in (0, 1, 2) if o != stack[-1]])))
Pi = barlow_patch(stack, 5)
centre = np.array([0.0, 0.0, 4 * math.sqrt(2 / 3)]) + stack[4] * np.append((np.array([1.0, 0]) + np.array([0.5, math.sqrt(3) / 2])) / 3, 0)
inner = [i for i in range(len(Pi)) if np.linalg.norm(Pi[i] - centre) <= 1.6]
D2 = np.round(((Pi[:, None, :] - Pi[None, :, :]) ** 2).sum(-1), 8)
small = sorted(set(D2[inner][:, :].ravel().tolist()) - {0.0})
small = [t for t in small if t < 3.01]
check("P9 Barlow packing (random stacking): squared distances below 3 from inner sites are 1, 2, 8/3, 3 or a subset",
      set(small) <= {1.0, 2.0, round(8 / 3, 8), 3.0} and small[:2] == [1.0, 2.0], ", ".join(f"{t:.5g}" for t in small))
okA = okB = True; ntet = []
for i in inner:
    nb = [j for j in range(len(Pi)) if D2[i, j] == 1.0]
    okA = okA and len(nb) == 12
    cl = [t for t in itertools.combinations(nb, 3) if D2[t[0], t[1]] == 1.0 and D2[t[0], t[2]] == 1.0 and D2[t[1], t[2]] == 1.0]
    ntet.append(len(cl))
    for j in (j for j in range(len(Pi)) if D2[i, j] == 2.0):
        common = [m for m in nb if D2[j, m] == 1.0]
        mid = (Pi[i] + Pi[j]) / 2
        on_sphere = [m for m in range(len(Pi)) if abs(np.linalg.norm(Pi[m] - mid) - 1 / r2) < 1e-7]
        okB = okB and len(common) == 4 and len(on_sphere) == 6 and min(np.linalg.norm(Pi - mid, axis=1)) > 1 / r2 - 1e-7
check("P9 Barlow packing: twelve contacts at each inner site, each site in eight unit tetrahedra", okA and set(ntet) == {8})
check("P9 Barlow packing: a pair at distance sqrt2 has four common neighbours, on the empty sphere of an octahedron", okB)


# ---------------------------------------------------------------- P10 weighted comparison, Sections 31-33
def adjacency(star):
    return np.abs(((star[:, None, :] - star[None, :, :]) ** 2).sum(-1) - 1.0) < 1e-9

# (c) of the star lemma: common adjacent spokes of two adjacent spokes
adj_c, adj_h = adjacency(fcc_star), adjacency(hcp_star)
common_c = sorted({int((adj_c[a] & adj_c[b]).sum()) for a in range(12) for b in range(12) if adj_c[a, b]})
common_h = {}
for a in range(12):
    for b in range(a + 1, 12):
        if adj_h[a, b]:
            common_h[(a, b)] = int((adj_h[a] & adj_h[b]).sum())
two = sorted(k for k, n in common_h.items() if n == 2); none = sorted(k for k, n in common_h.items() if n == 0)
check("P10 cubic star: two adjacent spokes have exactly one common adjacent spoke", common_c == [1])
check("P10 hexagonal star: the pairs (e_2m, e_2m+1) have two, the pairs (e_2m+1, e_2m+2) none, all others one",
      two == [(0, 1), (2, 3), (4, 5)] and none == [(0, 5), (1, 2), (3, 4)] and sorted(set(common_h.values())) == [0, 1, 2],
      f"two: {two}, none: {none}")
for m, (a, b) in enumerate(two):
    cm = sorted(np.nonzero(adj_h[a] & adj_h[b])[0].tolist())
    assert cm == [6 + m, 9 + m], cm                      # the spokes u_m^+ and u_m^-

# (b): hexagonal planes = planes through 0 containing six spokes
def hex_planes(star):
    planes = set()
    for a, b in itertools.combinations(range(12), 2):
        nrm = np.cross(star[a], star[b])
        if np.linalg.norm(nrm) < 1e-9:
            continue
        nrm /= np.linalg.norm(nrm)
        inside = tuple(np.nonzero(np.abs(star @ nrm) < 1e-9)[0].tolist())
        if len(inside) == 6:
            planes.add(inside)
    return planes
pc, ph = hex_planes(fcc_star), hex_planes(hcp_star)
pairs_in_plane = all(any(a in pl and b in pl for pl in pc) for a in range(12) for b in range(12) if adj_c[a, b])
check("P10 hexagonal planes: four in the cubic star, containing every adjacent pair; one in the hexagonal star",
      len(pc) == 4 and pairs_in_plane and ph == {(0, 1, 2, 3, 4, 5)})
check("P10 sum of u (x) u over the spokes = 4 I for both stars",
      np.allclose(fcc_star.T @ fcc_star, 4 * np.eye(3)) and np.allclose(hcp_star.T @ hcp_star, 4 * np.eye(3)))

# the group G of the 48 signed permutation matrices
G48 = []
for perm in itertools.permutations(range(3)):
    for sg in itertools.product((1, -1), repeat=3):
        A = np.zeros((3, 3))
        for r_, c_ in enumerate(perm):
            A[r_, c_] = sg[r_]
        G48.append(A)
def spoke_index(v):
    k = np.nonzero(np.linalg.norm(fcc_star - v, axis=1) < 1e-9)[0]
    return int(k[0]) if len(k) else -1
G_perms = {tuple(spoke_index(A @ u) for u in fcc_star) for A in G48}
check("P10 the 48 signed permutations act faithfully on the twelve spokes of the cubic star",
      len(G_perms) == 48 and all(-1 not in t for t in G_perms))

# automorphisms of the graph of the cubic star, by exhaustive search
nbrs = [set(np.nonzero(adj_c[a])[0].tolist()) for a in range(12)]
autos = []
def extend(img):
    k = len(img)
    if k == 12:
        autos.append(tuple(img)); return
    for cand in range(12):
        if cand in img:
            continue
        if all((j in nbrs[k]) == (img[j] in nbrs[cand]) for j in range(k)):
            extend(img + [cand])
extend([])
check("P10 the graph of the cubic star has exactly 48 automorphisms, all induced by signed permutations",
      len(autos) == 48 and set(autos) == G_perms, f"{len(autos)} automorphisms")

# (d): an orthogonal map carrying a spoke with its four neighbours onto a spoke with its four neighbours is in G
okd, nmaps = True, 0
w0 = 0; n0 = sorted(nbrs[w0])
for w1 in range(12):
    n1 = sorted(nbrs[w1])
    for perm in itertools.permutations(n1):
        src = np.vstack([fcc_star[w0]] + [fcc_star[j] for j in n0]); dst = np.vstack([fcc_star[w1]] + [fcc_star[j] for j in perm])
        if not np.allclose(src @ src.T, dst @ dst.T, atol=1e-9):
            continue                                         # no orthogonal map realises this bijection
        Q = np.linalg.lstsq(src, dst, rcond=None)[0].T       # Q src_i = dst_i
        nmaps += 1
        okd = okd and np.allclose(Q @ Q.T, np.eye(3), atol=1e-9) and any(np.allclose(Q, A, atol=1e-9) for A in G48)
check("P10 cubic star: the orthogonal maps taking a spoke with its four neighbours to such a set are signed permutations",
      okd and nmaps == 48, f"{nmaps} maps")
side = sorted(np.round(np.linalg.norm(fcc_star[n0][:, None, :] - fcc_star[n0][None, :, :], axis=-1), 9)[0].tolist())
check("P10 the four spokes adjacent to a spoke form a rectangle with the sides 1 and sqrt2",
      np.allclose(side, [0, 1, r2, math.sqrt(3)]) and np.allclose(fcc_star[n0] @ fcc_star[w0], 0.5), str(side))
w = fcc_star[spoke_index(np.array([1, 1, 0]) / r2)]
w1_, w2_ = np.array([1, 0, 1]) / r2, np.array([0, 1, 1]) / r2
check("P10 w, w'-w, w''-w are linearly independent and w'-w, w''-w are spokes",
      abs(np.linalg.det(np.vstack([w, w1_ - w, w2_ - w]))) > 0.5 and spoke_index(w1_ - w) >= 0 and spoke_index(w2_ - w) >= 0)

# model cells: first derivatives of the volume and of the diagonals with respect to the edge lengths
T4 = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]], float) / (2 * r2)      # regular tetrahedron, edge 1
O6 = np.array([[1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1]], float) / r2
edgesT = list(itertools.combinations(range(4), 2))
edgesO = [(a, b) for a, b in itertools.combinations(range(6), 2) if a // 2 != b // 2]
diagO = [(0, 1), (2, 3), (4, 5)]
facesO = [(a, b, c) for a in (0, 1) for b in (2, 3) for c in (4, 5)]
def vol_T(q):
    return abs(np.linalg.det(q[1:] - q[0])) / 6
def vol_O(q):                                               # the eight simplices spanned by the mean and a face
    mq = q.mean(axis=0)
    return sum(abs(np.linalg.det(q[list(f)] - mq)) for f in facesO) / 6
V0T, V0O = vol_T(T4), vol_O(O6)
check("P10 model cells: volumes 1/(6 sqrt2) and sqrt2/3; the fourteen ideal shares at a site add up to v = 1/sqrt2",
      abs(V0T - 1 / (6 * r2)) < 1e-14 and abs(V0O - r2 / 3) < 1e-14 and abs(8 * V0T / 4 + 6 * V0O / 6 - 1 / r2) < 1e-14)
check("P10 coefficient of a contact: 2 * 3 V_T/6 + 2 * 3 V_O/12 = v/2, and 2 * (3 sqrt2/12) = sqrt2/2",
      abs(2 * 3 * V0T / 6 + 2 * 3 * V0O / 12 - 1 / (2 * r2)) < 1e-14 and abs(2 * 3 * r2 / 12 - r2 / 2) < 1e-14)
worstT = worstO = worstL = 0.0; epsm = 1e-5
for _ in range(400):
    q = T4 + epsm * rng.normal(size=T4.shape)
    dT = np.array([np.linalg.norm(q[a] - q[b]) - 1 for a, b in edgesT])
    worstT = max(worstT, abs(vol_T(q) - V0T - 3 * V0T / 6 * dT.sum()) / epsm ** 2)
    q = O6 + epsm * rng.normal(size=O6.shape)
    dO = np.array([np.linalg.norm(q[a] - q[b]) - 1 for a, b in edgesO])
    worstO = max(worstO, abs(vol_O(q) - V0O - 3 * V0O / 12 * dO.sum()) / epsm ** 2)
    Ld = sum(np.linalg.norm(q[a] - q[b]) for a, b in diagO)
    worstL = max(worstL, abs(Ld - 3 * r2 - 3 * r2 / 12 * dO.sum()) / epsm ** 2)
check("P10 model cells: volume - V0 - (3 V0/#edges) sum d_e = O(eps^2) for 400 random displacements of size 1e-5",
      worstT < 50 and worstO < 50, f"remainder/eps^2 at most {worstT:.2f} (tetrahedron), {worstO:.2f} (octahedron)")
check("P10 octahedron: sum of the three diagonals - 3 sqrt2 - (sqrt2/4) sum d_e = O(eps^2)", worstL < 50,
      f"remainder/eps^2 at most {worstL:.2f}")
# rigidity: the edge lengths determine the displacement up to infinitesimal motions (rank 6 and 12)
def rigidity_rank(P, edges):
    Rm = np.zeros((len(edges), 3 * len(P)))
    for r_, (a, b) in enumerate(edges):
        Rm[r_, 3 * a:3 * a + 3] = P[a] - P[b]; Rm[r_, 3 * b:3 * b + 3] = P[b] - P[a]
    return np.linalg.matrix_rank(Rm, tol=1e-9)
check("P10 rigidity matrices of the two model cells have the ranks 6 and 12 (isostatic)",
      rigidity_rank(T4, edgesT) == 6 and rigidity_rank(O6, edgesO) == 12)

# bands
rho_, rhop_, Tp_ = 17 / 10, 19 / 11, 5 / 3
check("P10 sqrt(8/3) < T' < rho < rho' < sqrt3, sqrt3 - rho' > 0.0047, rho' - rho = 3/110",
      math.sqrt(8 / 3) < Tp_ < rho_ < rhop_ < math.sqrt(3) and math.sqrt(3) - rhop_ > 0.0047 and abs(rhop_ - rho_ - 3 / 110) < 1e-15)
def p5(t):
    t = np.clip(t, 0.0, 1.0); return 10 * t ** 3 - 15 * t ** 4 + 6 * t ** 5
def dp5(t):
    t = np.clip(t, 0.0, 1.0); return 30 * t ** 2 * (1 - t) ** 2
def d2p5(t):
    inside = (t > 0) & (t < 1); t = np.clip(t, 0.0, 1.0); return np.where(inside, 60 * t * (1 - t) * (1 - 2 * t), 0.0)
tt = np.linspace(0, 1, 200001)
check("P10 switch: 0 <= p' <= 2 and |p''| <= 60", dp5(tt).max() <= 2 and abs(d2p5(tt)).max() <= 60,
      f"max p' = {dp5(tt).max():.4f}, max |p''| = {abs(d2p5(tt)).max():.4f}")
def chi_parts(r):
    t = (r - rho_) / (rhop_ - rho_); h = rhop_ - rho_
    return p5(t), dp5(t) / h, d2p5(t) / h ** 2
def B0_parts(r):
    return 1 - p5(r - 1), -dp5(r - 1), -d2p5(r - 1)
def band_parts(r, D, s):                                    # W_D, W_D', W_D'' by the product rule
    c0, c1, c2 = chi_parts(r)
    w0, w1, w2 = r ** (-s), -s * r ** (-s - 1), s * (s + 1) * r ** (-s - 2)
    if D == 1:
        b0, b1, b2 = B0_parts(r)
    else:
        x0, x1, x2 = B0_parts(r / D); y0, y1, y2 = B0_parts(2 * r / D)
        b0, b1, b2 = x0 - y0, x1 / D - 2 * y1 / D, x2 / D ** 2 - 4 * y2 / D ** 2
    f0 = c0 * w0 * b0
    f1 = c1 * w0 * b0 + c0 * w1 * b0 + c0 * w0 * b1
    f2 = c2 * w0 * b0 + c0 * w2 * b0 + c0 * w0 * b2 + 2 * (c1 * w1 * b0 + c1 * w0 * b1 + c0 * w1 * b1)
    return f0, f1, f2
def A_D(D, s):
    return 1e6 * (1 + s) ** 2 * max(rho_, D / 2) ** (-s)
worstA, part_err, neg = 0.0, 0.0, 0.0
for s_ in (19.0, 30.0, 60.0):
    rr = np.linspace(1.0, 40.0, 400001)
    tot = np.zeros_like(rr)
    for D in (1, 2, 4, 8, 16, 32, 64):
        f0, f1, f2 = band_parts(rr, D, s_)
        worstA = max(worstA, ((abs(f0) + abs(f1) + abs(f2)) / A_D(D, s_)).max())
        neg = min(neg, (f0 * rr ** s_).min()); tot += f0             # relative to W, to discount rounding
        supp = rr[f0 != 0]
        assert len(supp) == 0 or (supp.min() >= max(rho_, D / 2) - 1e-9 and supp.max() <= 2 * D + 1e-9)
    part_err = max(part_err, (abs(tot - chi_parts(rr)[0] * rr ** (-s_)) * rr ** s_).max())
check("P10 bands: nonnegative, supported in [max(rho, D/2), 2D], sum to chi W, and |W_D| + |W_D'| + |W_D''| <= A_D",
      worstA <= 1 and part_err < 1e-9 and neg >= -1e-12,
      f"largest ratio to A_D: {worstA:.3e}; partition error {part_err:.1e}; smallest W_D/W {neg:.1e}")
okb = True
for s_ in (19, 20, 25, 40, 80, 160):
    tot = math.fsum(float(D) ** 14 * A_D(float(D), s_) for D in (2 ** j for j in range(0, 60)))
    okb = okb and tot <= 1e6 * 2 ** 30 * (1 + s_) ** 2 * rho_ ** (-s_)
check("P10 sum over D of D^14 A_D <= 1e6 2^30 (1+s)^2 (17/10)^(-s) for s = 19, 20, 25, 40, 80, 160", okb)

# exact cancellation k + sum of alpha-bar_D = 0, with the band functions and the lattice sum through radius 13
for s_ in (19.0, 24.0):
    e_s = 0.5 * math.fsum(normY ** (-s_)); P_s = s_ * e_s / (3 / r2)
    k_ = -s_ + (r2 / 2) * (-s_ * r2 ** (-s_ - 1)) + P_s / (2 * r2)
    six_alpha = 0.0
    for D in (1, 2, 4, 8, 16):
        six_alpha += 0.5 * math.fsum(normY * band_parts(normY, D, s_)[1])
    tail = 0.5 * s_ * 4 * math.pi * r2 * 13.0 ** (3 - s_) / (s_ - 3) * 2      # crude bound for the vectors beyond 13
    check(f"P10 exact cancellation 6 k + 6 sum alpha-bar_D = 0 at s = {s_:g} (lattice sum through radius 13)",
          abs(6 * k_ + six_alpha) <= 1e-9 * s_ * e_s + tail, f"{6 * k_ + six_alpha:.2e}; s e_s = {s_ * e_s:.4f}")
lens = sorted(set(np.round(normY[normY < 2.1] ** 2, 9).tolist()))
check("P10 squared lengths of L below 4.41 are 1, 2, 3, 4: none between rho^2 and rho'^2, 12 and 6 vectors in the first two shells",
      lens == [1.0, 2.0, 3.0, 4.0] and int((abs(normY - 1) < 1e-9).sum()) == 12 and int((abs(normY - r2) < 1e-9).sum()) == 6)

# elementary inequalities of the patch lemma
rr = np.linspace(2.0, 200.0, 200001); e1 = 1e-4
check("P10 greedy step: rho^2 - 2 rho (1/sqrt2 - 1e-4) + (1 + 1e-4)^2 <= (rho - 1/3)^2 for rho >= 2",
      bool(np.all(rr ** 2 - 2 * rr * (1 / r2 - e1) + (1 + e1) ** 2 <= (rr - 1 / 3) ** 2)))
Mb = np.array([[1, 1, 0], [1, 0, 1], [0, 1, 1]], float).T / r2
Minv = np.linalg.inv(Mb)
l1 = max(np.linalg.norm(Minv.T @ np.array(sg)) for sg in itertools.product((1, -1), repeat=3))
check("P10 basis (1,1,0), (1,0,1), (0,1,1)/sqrt2: |det| = covolume 1/sqrt2, inverse of norm sqrt2, l1 norm of the coefficients <= sqrt6 |z|",
      abs(abs(np.linalg.det(Mb)) - 1 / r2) < 1e-12 and abs(np.linalg.norm(Minv, 2) - r2) < 1e-12 and l1 <= math.sqrt(6) + 1e-12,
      f"largest l1 norm on the unit sphere {l1:.6f}")
drop = np.min(((Y[:, None, :] - fcc_star[None, :, :]) ** 2).sum(-1), axis=1)
check("P10 every nonzero z in L with |z| <= 13 has a spoke w with |z - w|^2 <= |z|^2 - sqrt2 |z| + 1 < |z|^2",
      bool(np.all(drop <= normY ** 2 - r2 * normY + 1 + 1e-9)) and bool(np.all(drop < normY ** 2 - 1e-9)))
sq = np.round(normY ** 2, 9)
check("P10 squared distances in L are integers", bool(np.all(np.abs(sq - np.round(sq)) < 1e-9)))
# Barlow packings: distances below sqrt(11/3)
D2all = ((Pi[:, None, :] - Pi[None, :, :]) ** 2).sum(-1)
okd = True; seen = set()
hgt = math.sqrt(2 / 3)
for i in inner:
    for j in range(len(Pi)):
        t = D2all[i, j]
        if 1e-9 < t < 11 / 3 - 1e-6:
            seen.add(round(t, 6))
            if abs(t - 8 / 3) < 1e-6:
                okd = okd and np.linalg.norm(Pi[i, :2] - Pi[j, :2]) < 1e-9 and abs(abs(Pi[i, 2] - Pi[j, 2]) - 2 * hgt) < 1e-9
check("P10 Barlow packing: squared distances below 11/3 are 1, 2, 8/3, 3; the value 8/3 only for aligned points two layers apart",
      seen <= {1.0, 2.0, round(8 / 3, 6), 3.0} and okd, str(sorted(seen)))
# contact remainder
worst = np.inf
for s_ in (5.0, 19.0, 60.0, 200.0):
    for d0 in (0.001, 0.01, 0.1):
        dd = np.concatenate([np.linspace(-0.9, -1e-6, 4000), np.linspace(1e-6, d0, 4000)])
        lhs = (1 + dd) ** (-s_) - 1 + s_ * dd; rhs = s_ ** 2 * dd ** 2 / (2 * (1 + s_ * d0))
        worst = min(worst, (lhs / rhs).min())
check("P10 contact remainder: W(1+d) - 1 + s d >= s^2 d^2 / (2 (1 + s delta_0)) for -1 < d <= delta_0", worst >= 1, f"smallest ratio {worst:.4f}")
check("P10 numerical margins: (sqrt(8/3) - 1/40)/(1 + 1/160) > 3/2, sqrt(8/3) + 1/40 < 5/3, 1.75 > (1 + 1/480)(1 + 1/160) 19/11",
      (math.sqrt(8 / 3) - 1 / 40) / (1 + 1 / 160) > 1.5 and math.sqrt(8 / 3) + 1 / 40 < 5 / 3 and (1 + 1 / 480) * (1 + 1 / 160) * 19 / 11 < 1.75)

# ---------------------------------------------------------------- P11 the graphs of the two ideal stars
def connected(adj, removed):
    keep = [v for v in range(12) if v not in removed]
    seen, stack = {keep[0]}, [keep[0]]
    while stack:
        v = stack.pop()
        for w_ in keep:
            if adj[v, w_] and w_ not in seen:
                seen.add(w_); stack.append(w_)
    return len(seen) == len(keep)

for name, adj in (("cubic", adj_c), ("hexagonal", adj_h)):
    edges = int(adj.sum()) // 2
    three_conn = all(connected(adj, set(rem)) for k in (0, 1, 2) for rem in itertools.combinations(range(12), k))
    tri = [t for t in itertools.combinations(range(12), 3) if adj[t[0], t[1]] and adj[t[0], t[2]] and adj[t[1], t[2]]]
    per_vertex = sorted({sum(v in t for t in tri) for v in range(12)})
    check(f"P11 graph of the {name} star: 12 vertices, 24 edges, connected after the removal of any two vertices",
          edges == 24 and three_conn)
    check(f"P11 graph of the {name} star: eight triangles, two at every vertex", len(tri) == 8 and per_vertex == [2],
          f"{len(tri)} triangles, per vertex {per_vertex}")
    star = fcc_star if name == "cubic" else hcp_star
    worst_sep = 1.0
    for t in tri:                                         # the nine other spokes lie outside the cone over the triangle
        Mt = np.array([star[i] for i in t]).T
        for v in range(12):
            if v not in t:
                worst_sep = min(worst_sep, -np.linalg.solve(Mt, star[v]).min())
    check(f"P11 {name} star: no other spoke lies in the closed cone over a triangle of the star", worst_sep > 0.1,
          f"some barycentric coefficient is below {-worst_sep:.3f}")

# ---------------------------------------------------------------- P12 explicit constants of the comparison
_s2 = math.sqrt(2)
_T = np.array([[0, 0, 0], [1, 1, 0], [1, 0, 1], [0, 1, 1]]) / _s2                         # regular tetrahedron
_O = np.array([[1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1]]) / _s2  # regular octahedron
def _edge_matrix(V):
    E = [(i, j) for i, j in itertools.combinations(range(len(V)), 2) if abs(np.linalg.norm(V[i] - V[j]) - 1) < 1e-9]
    A = np.zeros((len(E), 3 * len(V)))
    for r_, (i, j) in enumerate(E):
        A[r_, 3 * j:3 * j + 3] += V[j] - V[i]; A[r_, 3 * i:3 * i + 3] -= V[j] - V[i]
    return E, A
_ET, _AT = _edge_matrix(_T); _EO, _AO = _edge_matrix(_O)
def _row_tet(n):
    w = np.linalg.solve((_T[1:] - _T[0]).T, n); row = np.zeros(12)
    for k in range(3):
        row[3 * (k + 1):3 * (k + 1) + 3] += w[k] * n; row[:3] -= w[k] * n
    return row
def _row_oct(n, sg):
    idx = [2 * a + (0 if sg[a] > 0 else 1) for a in range(3)]
    w = np.linalg.solve(_O[idx].T, n); row = np.zeros(18)
    for a, k in enumerate(idx):
        row[3 * k:3 * k + 3] += w[a] * n
        for q_ in range(6): row[3 * q_:3 * q_ + 3] -= w[a] * n / 6
    return row
def _coeffs(A, row):
    c_, *_ = np.linalg.lstsq(A.T, row, rcond=None)
    return c_, np.linalg.norm(A.T @ c_ - row)
mt = mo = res = 0.0
for _ in range(4000):
    n_ = rng.normal(size=3); n_ /= np.linalg.norm(n_)
    c_, r_ = _coeffs(_AT, _row_tet(n_)); mt = max(mt, np.abs(c_).sum()); res = max(res, r_)
    c_, r_ = _coeffs(_AO, _row_oct(n_, (1, 1, 1))); mo = max(mo, np.abs(c_).sum()); res = max(res, r_)
check("P12 long bonds: n^T sym(grad u) n is a combination of the edge variations on both cells", res < 1e-9, f"residual {res:.1e}")
check("P12 long bonds: absolute sums of the coefficients at most 3 (tetrahedron) and 31/3 (octahedron)",
      mt <= 3 + 1e-9 and mo <= 31 / 3, f"largest on 4000 directions {mt:.4f} and {mo:.4f}")
# the formulas of the proof for the octahedron, on random displacements
worst = 0.0
for _ in range(200):
    b_ = rng.normal(size=(3, 3)); w_ = rng.normal(size=(3, 3)); sg = rng.choice([-1.0, 1.0], size=3)
    def dl(i, si, j, ti):
        e_ = np.zeros(3); e_[i] += si; e_[j] -= ti
        return float(e_ @ (b_[i] - b_[j] + si * w_[i] - ti * w_[j])) / _s2
    def mean(i, j, f):
        return sum(f(a_, c2) * dl(i, a_, j, c2) for a_ in (1, -1) for c2 in (1, -1)) / 4
    aa = lambda i, j: mean(i, j, lambda x, y: 1); bb = lambda i, j: mean(i, j, lambda x, y: x * y)
    cc = lambda i, j: mean(i, j, lambda x, y: x)
    m_ = b_.mean(axis=0)
    G_ = np.array([_s2 * (w_[i] + sg[i] * (b_[i] - m_)) for i in range(3)]).T
    for i in range(3):
        j, k = (i + 1) % 3, (i + 2) % 3
        worst = max(worst, abs(G_[i, i] - (aa(i, j) + aa(i, k) - aa(j, k) + 2 / 3 * sg[i] * (cc(i, j) + cc(i, k)))))
        rhs = -2 * bb(i, j) + 2 / 3 * (sg[i] * (cc(j, k) - 2 * cc(j, i)) + sg[j] * (cc(i, k) - 2 * cc(i, j)))
        worst = max(worst, abs(G_[i, j] + G_[j, i] - rhs))
check("P12 octahedron: the formulas for the gradient in terms of the means of the edge variations", worst < 1e-10, f"largest error {worst:.1e}")
Kb = 19302
check("P12 6144 pi <= 19302, 2 pi^2 <= 20, 34 * 19302 / 2^16 < 11 < 44", 6144 * math.pi <= Kb and 2 * math.pi ** 2 <= 20 and Fraction(34 * Kb, 2 ** 16) < 11)
check("P12 cut-off: e^(1/2) / (1 - e^(-2)) < 2", math.exp(.5) / (1 - math.exp(-2)) < 2, f"{math.exp(.5) / (1 - math.exp(-2)):.4f}")
check("P12 constant C_P: 715*64*6*54 = 14826240, and with 4*8*20*54 = 34560 it is covered by 1.5e7 * 19302^4 * 30^3",
      715 * 64 * 6 * 54 == 14826240 and 4 * 8 * 20 * 54 == 34560
      and 14826240 * Kb ** 4 * 30 ** 3 + 34560 * Kb <= 15 * 10 ** 6 * Kb ** 4 * 30 ** 3)
check("P12 short shells: 19*20/1.3^21 <= 1.54, 19/1.3^20 <= 0.1, 32*48*54 <= 10^5, 14 (28 + 1) = 406",
      19 * 20 / 1.3 ** 21 <= 1.54 and 19 / 1.3 ** 20 <= 0.1 and 32 * 48 * 54 <= 10 ** 5 and 14 * 29 == 406)
check("P12 bands: 343*267*36000^2 <= 1.2e14, 2.4e14 <= (7000*3600)^2, and 18 K^2 + (21*192 + 54*1375) K <= 23 K^2 for K = 19302",
      343 * 267 * 36000 ** 2 <= 12 * 10 ** 13 and 24 * 10 ** 13 <= (7000 * 3600) ** 2 and 18 * Kb ** 2 + (21 * 192 + 54 * 1375) * Kb <= 23 * Kb ** 2)
cnt = {D_: int(((normY <= 2 * D_ + 1 + 1e-9)).sum()) for D_ in (1, 2, 4)}
check("P12 at most 343 D^3 nonzero points of L in the ball of radius 2D + 1", all(cnt[D_] <= 343 * D_ ** 3 for D_ in cnt), str(cnt))
check("P12 threshold: 378*4/(2 sqrt 2) < 540, 2/111 < 1/51 <= log(51/50), (10/17)(5/3) = 50/51",
      378 * 4 / (2 * _s2) < 540 and Fraction(2, 111) < Fraction(1, 51) and 1 / 51 <= math.log(51 / 50) and Fraction(10, 17) * Fraction(5, 3) == Fraction(50, 51))
CPmin = 15 * 10 ** 6 * Kb ** 4 * 30 ** 3; Kmin = 16 * CPmin
check("P12 size of the search: 8 C_P > 10^29, K > 8*10^29 and 540*19302*K^3 > 10^96 for every admissible tuple",
      8 * CPmin > 10 ** 29 and Kmin > 8 * 10 ** 29 and 540 * Kb * (8 * 10 ** 29) ** 3 > 10 ** 96, f"16 C_P >= {Kmin:.3e}")

print()
print("All checks of particle.py passed." if ok else "SOME CHECKS FAILED.")
raise SystemExit(0 if ok else 1)
