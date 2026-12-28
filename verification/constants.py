#!/usr/bin/env python3
"""Numerical checks of constants and identities quoted in "The Full 3D Theory" (definitive edition).

Requires numpy and scipy.  Run:  python3 constants.py
These checks test formulas; they prove nothing.
"""
import itertools, math
import numpy as np
from scipy import integrate, optimize
from scipy.spatial import ConvexHull

ok = True
def check(name, cond, detail=""):
    global ok
    ok = ok and bool(cond)
    print(("PASS  " if cond else "FAIL  ") + name + (("   [" + detail + "]") if detail else ""))

# ---------------------------------------------------------------- angles and the disphenoid
alpha = math.acos(1 / math.sqrt(3)); gamma = math.acos(1 / 3)
check("gamma = pi - 2 alpha", abs(gamma + 2 * alpha - math.pi) < 1e-14,
      f"alpha = {math.degrees(alpha):.4f} deg, gamma = {math.degrees(gamma):.4f} deg")
T = np.array([[0, 0, 0], [0, 0, 1], [.5, .5, .5], [.5, -.5, .5]])
hull = ConvexHull(T)
check("disphenoid T: volume 1/12 and area sqrt 2", abs(hull.volume - 1 / 12) < 1e-12 and abs(hull.area - math.sqrt(2)) < 1e-12,
      f"volume {hull.volume:.6f}, area {hull.area:.6f}")
dihedral = {}
for i, j in itertools.combinations(range(4), 2):
    k, l = [m for m in range(4) if m not in (i, j)]
    e = T[j] - T[i]; e = e / np.linalg.norm(e)
    a = T[k] - T[i]; a = a - (a @ e) * e
    b = T[l] - T[i]; b = b - (b @ e) * e
    dihedral[(i, j)] = (round(float(np.linalg.norm(T[j] - T[i])), 6),
                        round(math.degrees(math.acos(a @ b / np.linalg.norm(a) / np.linalg.norm(b))), 6))
lengths = sorted(v for v in dihedral.values())
check("T: two edges of length 1 with dihedral angle 90, four of length sqrt(3)/2 with 60",
      lengths == sorted([(1.0, 90.0)] * 2 + [(round(math.sqrt(3) / 2, 6), 60.0)] * 4), str(lengths))

# ---------------------------------------------------------------- volume ratios
R = lambda L: (L / 12) / (1 / 6 + math.sqrt(2) * L) ** (4 / 3)
res = optimize.minimize_scalar(lambda L: -R(L), bounds=(1e-3, 5), method="bounded", options={"xatol": 1e-12})
check("prism ratio maximal at L = 1/(2 sqrt 2) with value (3/2)^(1/3)/(16 sqrt 2)",
      abs(res.x - 1 / (2 * math.sqrt(2))) < 1e-6 and abs(-res.fun - 1.5 ** (1 / 3) / (16 * math.sqrt(2))) < 1e-12,
      f"L* = {res.x:.6f}, ratio = {-res.fun:.7f}")
simplex_ratio = (1 / 24) / (4 * (1 / 6) + 1 / 3) ** (4 / 3)
check("ratios: cube 1/16, right simplex 1/24", abs(simplex_ratio - 1 / 24) < 1e-15 and abs(1 / 8 ** (4 / 3) - 1 / 16) < 1e-15,
      f"simplex {simplex_ratio:.6f}, cube {1 / 8 ** (4 / 3):.6f}, prism {-res.fun:.6f}")

# ---------------------------------------------------------------- the round three-sphere
omega = lambda t: 0.0 if t <= 0 else t * math.log(math.e * math.pi / t)
angles = (0.0, math.pi / 2, 2 * math.pi / 3, math.pi)
def delta(rho):
    a = min(2 * math.pi * rho, 2 * math.pi * (1 - rho))
    return min(abs(a - x) for x in angles)
breaks = sorted({k / 24 for k in range(25)})
c_omega = 2 * math.pi * integrate.quad(lambda r: r * omega(delta(r)), 0, 1, points=breaks, limit=400)[0]
c_theta = 2 * math.pi * integrate.quad(lambda r: r * delta(r), 0, 1, points=breaks, limit=400)[0]
check("elementary lower bound for the unit 3-sphere: 2 pi int rho omega(delta) = 2.9559...", abs(c_omega - 2.955987) < 2e-6,
      f"{c_omega:.6f}; with weight theta: {c_theta:.6f}; max delta = {max(delta(k / 4800) for k in range(4801)):.6f}")
check("constant quoted from the source: (4 pi^2/sqrt 15) log(4e) = 24.32...",
      abs(4 * math.pi ** 2 / math.sqrt(15) * math.log(4 * math.e) - 24.3242) < 1e-4,
      f"{4 * math.pi ** 2 / math.sqrt(15) * math.log(4 * math.e):.4f}")
q = 0.37
lhs = sum(2 ** k * omega(q * 4.0 ** (-k)) for k in range(200))
check("dyadic sum: sum 2^k omega(q 4^-k) = q (2 log(e pi/q) + 2 log 4)",
      abs(lhs - q * (2 * math.log(math.e * math.pi / q) + 2 * math.log(4))) < 1e-12, f"q = {q}: {lhs:.10f}")

# ---------------------------------------------------------------- lattice sums
def fcc_points(n):
    pts = np.array([v for v in itertools.product(range(-n, n + 1), repeat=3) if sum(v) % 2 == 0 and any(v)], float)
    return pts * 2 ** (-1 / 3)
P = fcc_points(14)
r2 = np.round((P ** 2).sum(1) * 2 ** (2 / 3)).astype(int)
shells = [int((r2 == m).sum()) for m in (2, 4, 6, 8, 10, 12)]
check("FCC shells 12, 6, 24, 12, 24, 8", shells == [12, 6, 24, 12, 24, 8], str(shells))
def Z(S, s, pts):
    return float((np.linalg.norm(pts @ S.T, axis=1) ** (-s)).sum())
rng = np.random.default_rng(1)
B = rng.normal(size=(3, 3)); s = 12.0
Pbig = fcc_points(20)
eps = 1e-5
deriv = (Z(np.eye(3) + eps * B, s, Pbig) - Z(np.eye(3) - eps * B, s, Pbig)) / (2 * eps)
check("pressure identity d/dt Z(I+tB) = -(s/3) Z tr B at s = 12", abs(deriv + s / 3 * Z(np.eye(3), s, Pbig) * np.trace(B)) < 1e-5 * abs(deriv),
      f"numerical {deriv:.6f}, formula {-s / 3 * Z(np.eye(3), s, Pbig) * np.trace(B):.6f}")
# second variation at fixed volume (affine coercivity, cf. Proposition 11.3 of the source)
def energy_fixed_volume(Bsym, s):
    S = np.eye(3) + Bsym
    S = S / np.linalg.det(S) ** (1 / 3)
    return Z(S, s, Pbig)
worst = {}
for s in (12, 19, 30, 60):
    z0 = Z(np.eye(3), s, Pbig); ratios = []
    for _ in range(40):
        A = rng.normal(size=(3, 3)); A = (A + A.T) / 2; A -= np.trace(A) / 3 * np.eye(3); A /= np.linalg.norm(A)
        t = 1e-3
        second = (energy_fixed_volume(t * A, s) + energy_fixed_volume(-t * A, s) - 2 * z0) / t ** 2
        ratios.append(second / z0)
    worst[s] = min(ratios)
check("second variation of the FCC energy under trace-free strain is positive (s = 12, 19, 30, 60)", all(v > 0 for v in worst.values()),
      ", ".join(f"s={s}: min E''/Z = {v:.1f}" for s, v in worst.items()))
# HCP against FCC at equal density (contact length one)
def hcp_row(s, n=12):
    a1 = np.array([1.0, 0, 0]); a2 = np.array([.5, math.sqrt(3) / 2, 0]); c = np.array([0, 0, math.sqrt(8 / 3)])
    shift = (a1 + a2) / 3 + c / 2
    tot = 0.0
    for i, j, k in itertools.product(range(-n, n + 1), repeat=3):
        v = i * a1 + j * a2 + k * c
        if i or j or k: tot += np.linalg.norm(v) ** (-s)
        tot += np.linalg.norm(v + shift) ** (-s)
    return tot
def fcc_row(s, n=16):
    pts = np.array([v for v in itertools.product(range(-n, n + 1), repeat=3) if sum(v) % 2 == 0 and any(v)], float) / math.sqrt(2)
    return float((np.linalg.norm(pts, axis=1) ** (-s)).sum())
gaps = {s: hcp_row(s) - fcc_row(s) for s in (12, 20, 30)}
check("HCP row exceeds FCC row at equal density (s = 12, 20, 30)", all(g > 0 for g in gaps.values()),
      ", ".join(f"s={s}: {g:.3e}" for s, g in gaps.items()))

# ---------------------------------------------------------------- the six-point probe
def energy6(x, s):
    X = x.reshape(6, 3)
    D = np.linalg.norm(X[:, None] - X[None], axis=2)[np.triu_indices(6, 1)]
    return 2 * float((D ** (-s)).sum())
def min6(s, tries=60):
    best = np.inf
    cons = [{"type": "ineq", "fun": (lambda x, i=i: 1 - (x.reshape(6, 3)[i] ** 2).sum())} for i in range(6)]
    for _ in range(tries):
        x0 = rng.normal(size=18); x0 = (x0.reshape(6, 3) / np.linalg.norm(x0.reshape(6, 3), axis=1)[:, None]).ravel()
        r = optimize.minimize(energy6, x0, args=(s,), constraints=cons, method="SLSQP", options={"maxiter": 500, "ftol": 1e-13})
        if r.success and max(np.linalg.norm(r.x.reshape(6, 3), axis=1)) < 1 + 1e-7:
            best = min(best, r.fun)
    return best
for s in (1, 4, 12):
    t = 2 ** (-s / 2); val = min6(s)
    check(f"six points in the unit ball, s = {s}: numerical minimum equals 6t(4+t)", abs(val - 6 * t * (4 + t)) < 1e-6 * 6 * t * (4 + t),
          f"numerical {val:.8f}, formula {6 * t * (4 + t):.8f}")
# curvature coefficient on the unit 3-sphere with the octahedral trial configuration
def trial_ratio(rho, s):
    d_orth = math.acos(math.cos(rho) ** 2); d_anti = 2 * rho
    vol = 2 * math.pi * (rho - math.sin(rho) * math.cos(rho))          # geodesic ball in the unit 3-sphere
    a = (vol / 6) ** (1 / 3)
    E = 24 * (a / d_orth) ** s + 6 * (a / d_anti) ** s
    t = 2 ** (-s / 2)
    return E / ((2 * math.pi / 9) ** (s / 3) * 6 * t * (4 + t))
for s in (4, 12):
    t = 2 ** (-s / 2); alpha_s = s * (1 - t) / (90 * (4 + t)); rho = 1e-2
    est = (trial_ratio(rho, s) - 1) / rho ** 2
    check(f"octahedral trial on the unit 3-sphere, s = {s}: (E/E0 - 1)/rho^2 -> 6 alpha_s", abs(est - 6 * alpha_s) < 1e-3,
          f"estimate {est:.6f}, 6 alpha_s = {6 * alpha_s:.6f}")

# ---------------------------------------------------------------- torus family (Part V)
n = lambda r, e=0.05: 1 + e * dB(r)
def Bump(r):
    t = (r - 1.1) / 0.8
    return math.exp(4 - 1 / (t * (1 - t))) if 0 < t < 1 else 0.0
def dB(r, h=1e-6):
    return (Bump(r + h) - Bump(r - h)) / (2 * h)
chi2 = integrate.quad(lambda r: (n(r) - 1) ** 2 / n(r), 1.1, 1.9, limit=400)[0]
lead = integrate.quad(lambda r: (1 / n(r) - 1), 1.1, 1.9, limit=400)[0]
check("torus family: derivative of the action along H equals chi^2(P||T) for the bump lapse of the source",
      abs(chi2 - lead) < 1e-9 and abs(chi2 - 0.021523) < 1e-5, f"chi^2 = {chi2:.6f}, -int q H' = {lead:.6f}")

# ---------------------------------------------------------------- the curved hinge of the source (Section 10 there)
def normal_area(lam):
    # Spherical area of the set of unit vectors (A,C,D) with
    #     A + 2 lam C >= 2 lam sqrt(C^2 + D^2/(1+4 lam^2)),
    # the unit normals of K_lambda at X(0).  In polar coordinates (theta, phi) about the
    # A-axis the set is {cot(theta) >= c(phi)}, c = 2 lam (sqrt(cos^2 + sin^2/(1+4 lam^2)) - cos),
    # so the area is the integral of 1 - c/sqrt(1+c^2) over phi.
    def f(phi):
        c = 2 * lam * (math.sqrt(math.cos(phi) ** 2 + math.sin(phi) ** 2 / (1 + 4 * lam * lam)) - math.cos(phi))
        return 1 - c / math.sqrt(1 + c * c)
    return integrate.quad(f, 0, 2 * math.pi, limit=400, points=[math.pi / 2, math.pi, 3 * math.pi / 2])[0]
def normal_area_grid(lam, m=400):
    # the same area by counting grid points, as an independent check of the formula above
    tot = 0.0
    for i in range(m):
        th = (i + .5) * math.pi / m
        st, ct = math.sin(th), math.cos(th)
        cnt = 0
        for j in range(2 * m):
            ph = (j + .5) * math.pi / m
            C = st * math.cos(ph); D = st * math.sin(ph)
            cnt += ct + 2 * lam * C >= 2 * lam * math.sqrt(C * C + D * D / (1 + 4 * lam * lam))
        tot += st * cnt
    return tot * (math.pi / m) ** 2
a_small, a_large = normal_area(1e-6), normal_area(1e6)
lam_star = optimize.brentq(lambda l: normal_area(l) - 1.5 * math.pi, 0.05, 0.3, xtol=1e-10)
lam_pi = optimize.brentq(lambda l: normal_area(l) - math.pi, 0.3, 0.7, xtol=1e-10)
res_min = optimize.minimize_scalar(normal_area, bounds=(0.5, 5.0), method="bounded", options={"xatol": 1e-8})
vals = {l: normal_area(l) for l in (0.05, 0.138, 0.5, 1 / math.sqrt(2), 1.4, 5.0, 25.0)}
grid_err = max(abs(normal_area(l) - normal_area_grid(l)) for l in (0.138, 1 / math.sqrt(2), 5.0))
check("curved hinge: the normal area tends to 2 pi as lambda -> 0 and to pi as lambda -> infinity, and equals 3 pi/2 at lambda = 0.1385",
      abs(a_small - 2 * math.pi) < 1e-3 and abs(a_large - math.pi) < 1e-3 and abs(lam_star - 0.1385) < 5e-4,
      f"area(1e-6) = {a_small:.5f}, area(1e6) = {a_large:.5f}, lambda* = {lam_star:.5f}")
check("curved hinge: the normal area is not monotone; it falls below pi and has a minimum",
      vals[1 / math.sqrt(2)] < math.pi and res_min.fun < vals[25.0] < math.pi and grid_err < 2e-2,
      "area(lambda): " + ", ".join(f"{l:.3f}: {v:.4f}" for l, v in vals.items())
      + f"; equals pi at lambda = {lam_pi:.4f}; minimum {res_min.fun:.4f} at lambda = {res_min.x:.3f}; grid check within {grid_err:.1e}")

print("\nALL CHECKS PASSED" if ok else "\nSOME CHECK FAILED")
raise SystemExit(0 if ok else 1)
