#!/usr/bin/env python3
"""Numerical checks for Part VII of "The Full 3D Theory" (definitive edition).

Requires numpy and scipy.  Run:  python3 planar.py
These checks test formulas, constants and inequalities on examples; they prove nothing.

Q1  Lattice constants: Z_s = 6 zeta(s/2) L_{-3}(s/2) against direct and periodic (Ewald) summation, the pressure as a
    derivative, Poisson summation for the theta function, the number B_v
Q2  One bond: the inequality for the area of the lens of two discs used for steep Gaussians
Q3  Periodic arrangements: the sum of the local energies is at least a positive multiple of the strain, for thermal
    noise, vacancies, interstitials and quenched polycrystals; the strict estimate for steep Gaussians
Q4  The strip problem without a cutoff at s = 3: the rows in the window decrease like - W log W
Q5  The sphere: finite-part potential, reference correction R_H, and the coefficient of N^2
Q6  The sphere: numerically minimised energies against the lattice and continuum terms, for s = 2.5, 3 and 5
"""
import itertools, math
import numpy as np
from scipy.optimize import minimize
from scipy.spatial import Delaunay, Voronoi
from scipy.special import gamma, gammaincc, zeta

ok = True
def check(name, cond, detail=""):
    global ok
    ok = ok and bool(cond)
    print(("PASS  " if cond else "FAIL  ") + name + (("   [" + detail + "]") if detail else ""))

rng = np.random.default_rng(20261228)
b = math.sqrt(3) / 2                                  # cell area of the triangular lattice with unit spacing
A1, A2 = np.array([1.0, 0.0]), np.array([0.5, b])

def lattice(R):
    m = int(R / b) + 3
    I, J = np.meshgrid(np.arange(-m, m + 1), np.arange(-m, m + 1))
    P = I.ravel()[:, None] * A1 + J.ravel()[:, None] * A2
    r = np.linalg.norm(P, axis=1)
    return P[(r <= R) & (r > 1e-9)]

def Z(s):
    a = s / 2
    return 6 * zeta(a) * 3 ** (-a) * (zeta(a, 1 / 3) - zeta(a, 2 / 3))

class Ewald:
    """sum over ordered pairs and over all periods of |x_i - x_j + t|^{-s}, s > 2, on the torus R^2 / C Z^2"""
    def __init__(self, s, C, v0=3.0, Rr=4.4):
        self.s, self.v0, self.Rr = s, v0, Rr
        area = abs(np.linalg.det(C))
        m = int(Rr / np.linalg.svd(C)[1].min()) + 2
        I, J = np.meshgrid(np.arange(-m, m + 1), np.arange(-m, m + 1))
        self.T = (C @ np.array([I.ravel(), J.ravel()])).T
        Rec = 2 * np.pi * np.linalg.inv(C).T
        Gc = math.sqrt(4 * v0 * 36)
        m = int(Gc / np.linalg.svd(Rec)[1].min()) + 2
        I, J = np.meshgrid(np.arange(-m, m + 1), np.arange(-m, m + 1))
        G = (Rec @ np.array([I.ravel(), J.ravel()])).T
        g2 = (G ** 2).sum(1); keep = (g2 > 1e-12) & (g2 <= Gc ** 2)
        x, w = np.polynomial.laguerre.laggauss(60)
        g = g2[keep]; u = 1 / v0 + 4 * x[None, :] / g[:, None]
        self.G = G[keep]
        self.cG = np.pi / area * np.exp(-g / (4 * v0)) * 4 / g * (u ** (-s / 2) * w).sum(1) / gamma(s / 2)
        self.c0 = np.pi / area * v0 ** (s / 2 - 1) / (s / 2 - 1) / gamma(s / 2)
        self.own = v0 ** (s / 2) / (s / 2) / gamma(s / 2)
    def energy(self, X):
        n = len(X); d = X[:, None, :] - X[None, :, :]; e = 0.0
        for t in self.T:
            r2 = ((d + t) ** 2).sum(-1); q = r2[(r2 > 1e-12) & (r2 <= self.Rr ** 2)]
            if q.size: e += (gammaincc(self.s / 2, self.v0 * q) * q ** (-self.s / 2)).sum()
        S = np.exp(1j * (X @ self.G.T)).sum(0)
        return e + (self.cG * np.abs(S) ** 2).sum() + self.c0 * n * n - self.own * n

# ---------------------------------------------------------------- Q1 lattice constants
La = lattice(60.0); nl = np.linalg.norm(La, axis=1)
worst = max(abs((nl ** (-s)).sum() + 2 * np.pi / b * 60 ** (2 - s) / (s - 2) - Z(s)) / Z(s) for s in (3.5, 5.0, 8.0, 12.0))
check("Q1 lattice sum = 6 zeta(s/2) L_{-3}(s/2), direct summation to radius 60", worst < 1e-6, f"largest relative difference {worst:.1e}")
m = 8; C = m * np.array([A1, A2]).T; N0 = m * m
X0 = np.array(list(itertools.product(range(m), range(m)))) @ np.array([A1, A2])
Es = {s: Ewald(s, C) for s in (3.0, 3.5, 5.0, 8.0)}
worst = max(abs(Es[s].energy(X0) / N0 - Z(s)) for s in Es)
check("Q1 periodic (Ewald) summation of the lattice agrees with the closed form for s = 3, 3.5, 5, 8", worst < 1e-10, f"{worst:.1e}")
worst = 0.0
for s in (3.5, 6.0):
    D0 = rng.normal(size=(2, 2)); f = lambda t: (np.linalg.norm(La @ (np.eye(2) + t * D0).T, axis=1) ** (-s)).sum()
    der = (f(1e-5) - f(-1e-5)) / 2e-5; Rcut = -np.trace(D0) * s / 2 * (nl ** (-s)).sum()
    worst = max(worst, abs(der - Rcut) / abs(Rcut))
check("Q1 first variation of the lattice sum = -(s Z_s / 2) tr C_0", worst < 1e-3, f"relative difference {worst:.1e} (truncated sums)")
Ld = lattice(12.0); n2 = (Ld ** 2).sum(1); d2 = n2 / b ** 2          # squared lengths of the dual lattice: |z|^2 / b^2
worst = max(abs(1 + np.exp(-v * n2).sum() - np.pi / (b * v) * (1 + np.exp(-np.pi ** 2 * d2 / v).sum())) for v in (0.3, 1.0, 3.0, 9.0))
check("Q1 Poisson summation: Theta(v) = (pi / (b v)) sum over the dual lattice", worst < 1e-10, f"{worst:.1e}")
dev = max(abs((v * n2 * np.exp(-v * n2)).sum() - 6 * v * math.exp(-v)) / (v * math.exp(-3 * v)) for v in (4.0, 6.0, 8.0, 12.0))
check("Q1 B_v = 6 v e^{-v} + O(v e^{-3v})", dev < 20, f"constant {dev:.2f}")

# ---------------------------------------------------------------- Q2 one bond
a0 = 2 / math.sqrt(3)
def lens(t):
    F = lambda u: 0.5 * (u * np.sqrt(np.maximum(a0 * a0 - u * u, 0)) + a0 * a0 * np.arcsin(np.clip(u / a0, -1, 1)))
    return F(a0) - F(np.minimum(t, a0))
check("Q2 lens: 3 h(1) = pi/3 - b and h'(1) = -1/sqrt 3",
      abs(3 * lens(1.0) - math.pi / 3 + b) < 1e-12 and abs((lens(1 + 1e-6) - lens(1 - 1e-6)) / 2e-6 + 1 / math.sqrt(3)) < 1e-6)
t = np.concatenate([np.linspace(0.3, 0.9999, 4000), np.linspace(1.0001, 3.0, 8000)])
g = {v: (((np.exp(v * (1 - t * t)) - 1) / (2 * v) - math.sqrt(3) * (lens(t) - lens(1.0))) / (t - 1) ** 2).min() for v in (4.0, 5.0, 6.0, 10.0, 20.0)}
check("Q2 one-bond inequality on 0.3 <= t <= 3 for v = 5, 6, 10, 20 (it fails for v = 4)", min(g[v] for v in (5.0, 6.0, 10.0, 20.0)) > 0 and g[4.0] < 0,
      ", ".join(f"v={v:g}: {g[v]:.4f}" for v in g))

# ---------------------------------------------------------------- Q3 periodic arrangements
Tl = np.array([C @ np.array([i, j]) for i in (-1, 0, 1) for j in (-1, 0, 1)])
def strain(X):
    n = len(X); P = np.concatenate([X + t_ for t_ in Tl]); ed = set()
    for tr in Delaunay(P).simplices:
        for p, q in ((0, 1), (1, 2), (0, 2)): ed.add(tuple(sorted((int(tr[p]), int(tr[q])))))
    S = cnt = 0.0
    for i, j in ed:
        w = 0.5 * (int(i // n == 4) + int(j // n == 4))
        if w: S += w * (np.linalg.norm(P[i] - P[j]) - 1) ** 2; cnt += w
    return S, cnt
def relax(X, s=6.0, cut=4.0):
    n = len(X)
    def f(x):
        Y = x.reshape(n, 2); d = Y[:, None, None, :] - Y[None, :, None, :] + Tl[None, None, :, :]
        r2 = (d ** 2).sum(-1); k = (r2 > 1e-12) & (r2 < cut ** 2); r2 = np.where(k, r2, 1.0)
        return np.where(k, r2 ** (-s / 2) - cut ** (-s), 0).sum(), 2 * (np.where(k, -s * r2 ** (-s / 2 - 1), 0)[..., None] * d).sum((1, 2)).ravel()
    return minimize(f, X.ravel(), jac=True, method="L-BFGS-B", options=dict(maxiter=400)).x.reshape(n, 2)
confs = [X0 + a * rng.uniform(-1, 1, X0.shape) for a in (0.02, 0.08, 0.15, 0.25) for _ in range(6)]
for k in (1, 2, 4):
    keep = rng.permutation(N0)[k:]
    confs.append(relax(X0[keep] + 0.02 * rng.normal(size=(N0 - k, 2))))
    confs.append(relax(np.concatenate([X0, (C @ rng.uniform(size=(2, k))).T])))
for _ in range(14): confs.append(relax((C @ rng.uniform(size=(2, N0 + rng.integers(-3, 4)))).T))
P_ = {s: s * Z(s) / (2 * b) for s in Es}
low = {s: 9e9 for s in Es}; steep = {v: 9e9 for v in (6.0, 8.0, 12.0)}; edges = True; used = 0
for X in confs:
    n = len(X); S, cnt = strain(X); edges = edges and abs(cnt - 3 * n) < 1e-9
    if S < 1e-6: continue
    used += 1
    for s in Es: low[s] = min(low[s], (Es[s].energy(X) - n * Z(s) + P_[s] * b * (N0 - n)) / S)
    for v in steep:
        e = 0.0
        for i, j in itertools.product(range(-2, 3), repeat=2):
            r2 = ((X[:, None] - X[None] + C @ np.array([i, j])) ** 2).sum(-1); e += np.exp(-v * r2)[r2 > 1e-12].sum()
        Bv = (v * n2 * np.exp(-v * n2)).sum()
        steep[v] = min(steep[v], (e - n * np.exp(-v * n2).sum() - Bv * (n - N0)) / (v * math.exp(-v) * S))
check("Q3 periodic Delaunay triangulations have 3 n edges", edges)
check(f"Q3 sum of the local energies / strain is positive on {used} periodic arrangements", min(low.values()) > 0,
      ", ".join(f"s={s:g}: at least {low[s]:.2f}" for s in low))
check("Q3 strict estimate for steep Gaussians: (sum - n (Theta - 1) - B_v (n - N)) / (v e^{-v} S) is positive", min(steep.values()) > 0,
      ", ".join(f"v={v:g}: at least {steep[v]:.2f}" for v in steep))

# ---------------------------------------------------------------- Q4 the strip problem without a cutoff at s = 3
def window(W, s=3.0):
    """sum over the sites 0 <= x_1 < 2W of the full lattice, |x_2| < W, of the interactions with the missing points z_1 < 0, |z_2| < W/2"""
    m = int(3 * W) + 4; I, J = np.meshgrid(np.arange(-m, m + 1), np.arange(-m, m + 1))
    x = I + 0.5 * J; y = b * J; miss = ~((I % 2 == 0) & (J % 2 == 0))
    left = (x < 0) & (x > -2 * W) & (np.abs(y) < W / 2) & miss
    right = (x >= 0) & (x < 2 * W) & (np.abs(y) < W)
    zs = np.c_[x[left], y[left]]; xs = np.c_[x[right], y[right]]; tot = 0.0
    for k in range(0, len(zs), 400):
        d = ((xs[:, None, :] - zs[None, k:k + 400, :]) ** 2).sum(-1); tot += (d ** (-s / 2)).sum()
    return tot
Ws = [b * (2 * k + 1) for k in (4, 8, 16, 32)]             # bands that contain 2k + 1 rows of the lattice
vals = [window(W) / W for W in Ws]
inc = [(vals[i + 1] - vals[i]) / math.log(Ws[i + 1] / Ws[i]) for i in range(3)]
check("Q4 the interactions with the missing points, divided by W, grow like log W, with a coefficient near the continuum value 3/(2 b^2) = 2",
      all(1.9 < x < 2.3 for x in inc) and inc[0] > inc[1] > inc[2],
      "values " + ", ".join(f"{x:.3f}" for x in vals) + "; increments per unit of log W " + ", ".join(f"{x:.3f}" for x in inc))

# ---------------------------------------------------------------- Q5, Q6 the unit sphere with chords
worst = 0.0
for s in (2.5, 3.0, 3.5):
    for dl in (1e-2,):
        fin = 2 * np.pi * (dl ** (2 - s) - 2 ** (2 - s)) / (s - 2) - 2 * np.pi * dl ** (2 - s) / (s - 2)
        worst = max(worst, abs(fin + 2 * np.pi * 2 ** (2 - s) / (s - 2)))
x_, w_ = np.polynomial.legendre.leggauss(400)
for u in (1.0, 7.0, 40.0):                              # area of the sphere in terms of the chord: 2 pi t dt on (0, 2)
    tt = 1 + x_; quad = (2 * np.pi * tt * np.exp(-u * tt * tt) * w_).sum(); worst = max(worst, abs(quad - np.pi / u * (1 - math.exp(-4 * u))))
check("Q5 sphere: V_s[1] = -2 pi 2^(2-s)/(s-2) and the Gaussian potential (pi/u)(1 - e^{-4u})", worst < 1e-10, f"{worst:.1e}")
H = 40.0; v, wv = np.polynomial.legendre.leggauss(4000); y = 0.5 * (v + 1)       # v = y^2 on (0, 1)
RH = -(4 * np.pi * H * H / b) * np.pi / b * (0.5 * wv * 2 * np.exp(-4 * y * y * H * H)).sum() / gamma(1.5)
check("Q5 sphere, s = 3: R_H = -4 pi^2 H / b^2 up to exponentially small terms, that is -N^2/4 in unscaled energy",
      abs(RH / (-4 * np.pi ** 2 * H / b ** 2) - 1) < 1e-9, f"quotient {RH / (-4 * np.pi ** 2 * H / b ** 2):.12f}")

def sphere_min(N, s, starts):
    best = 9e99
    def f(x):
        Y = x.reshape(N, 3); r = np.linalg.norm(Y, axis=1, keepdims=True); U = Y / r
        D = np.maximum(2 - 2 * (U @ U.T), 1e-9); np.fill_diagonal(D, 1.0)
        e = D ** (-s / 2); np.fill_diagonal(e, 0.0); w = e / D
        g_ = 2 * s * (w @ U); g_ = g_ - (g_ * U).sum(1, keepdims=True) * U
        return e.sum(), (g_ / r).ravel()
    for k in range(starts):
        if k == 0:
            i = np.arange(N) + 0.5; ph = np.arccos(1 - 2 * i / N); th = np.pi * (1 + 5 ** 0.5) * i
            Y = np.c_[np.cos(th) * np.sin(ph), np.sin(th) * np.sin(ph), np.cos(ph)]
        else:
            Y = rng.normal(size=(N, 3)); Y /= np.linalg.norm(Y, axis=1, keepdims=True)
        best = min(best, minimize(f, Y.ravel(), jac=True, method="L-BFGS-B", options=dict(maxiter=600, maxfun=1200)).fun)
    return best
for s in (2.5, 3.0, 5.0):
    out = []; good = True
    for N in (32, 72, 132, 212):
        H2 = b * N / (4 * np.pi); E = sphere_min(N, s, 5); cont = -2 ** (1 - s) / (s - 2) if s < 4 else 0.0
        c2 = (E - N * Z(s) * H2 ** (s / 2)) / N ** 2; ex = (c2 - cont) * N ** 2 / H2 ** ((s + 1) / 2)
        good = good and ex > 0; out.append(f"N={N}: {c2:.5f}, {ex:.2f}")
    check(f"Q6 sphere, s = {s:g}: energy above the lattice and continuum terms (coefficient of N^2 without them {cont:.5f})", good, "; ".join(out))

print()
print("All checks of planar.py passed." if ok else "SOME CHECKS FAILED.")
raise SystemExit(0 if ok else 1)
