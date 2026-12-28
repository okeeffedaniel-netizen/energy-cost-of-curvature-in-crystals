#!/usr/bin/env python3
"""
transport.py -- numerical checks for Section 16 of "The Full 3D Theory"
(spherical transport, Lemma 16.1; Corollary 16.4).

  T1  Stability of the spherical transport (Lemma 16.1(b)):
      |R_1(T) - R_2(T)| <= 32 eps (L_1 + L_2) for closed curves on S^3.
  T2  Lemma 16.1(a) on an ellipsoid in R^4: the holonomy computed from the
      Gauss image equals the holonomy computed from the Christoffel symbols
      of the induced metric, and both approach pi u^2 k_1 k_2 for small loops.
  T3  The hulls K_lambda of X(t) = (cos t, sin t, lambda cos 2t, lambda sin 2t):
      support property of the vector v(s,t), immersion of the chord map,
      rank two of the Gauss map and of the second fundamental form.
  T4  The product of a disc and a square: the transport around the three
      great arcs of the proof of Corollary 16.4(d), and the holonomy of the
      corresponding loops on smooth convex approximants.

Only numpy is used.  All checks are checks: they can expose an error and
prove nothing when they pass.
"""
import sys
import numpy as np

rng = np.random.default_rng(20261227)
FAIL = []


def check(name, ok):
    print(("PASS  " if ok else "FAIL  ") + name)
    if not ok:
        FAIL.append(name)


def step_rotation(a, b):
    """Rotation of R^4 in the plane span(a,b) taking the unit vector a to b."""
    K = np.outer(b, a) - np.outer(a, b)
    c = float(a @ b)
    return np.eye(len(a)) + K + K @ K / (1.0 + c)


def transport(curve):
    """Solution R(T) of R' = (n' n^T - n n'^T) R along the closed polygon."""
    R = np.eye(curve.shape[1])
    m = len(curve)
    for i in range(m):
        R = step_rotation(curve[i], curve[(i + 1) % m]) @ R
    return R


def length(curve):
    d = np.roll(curve, -1, axis=0) - curve
    return float(np.sum(np.linalg.norm(d, axis=1)))


def opnorm(M):
    return float(np.linalg.norm(M, 2))


# ----------------------------------------------------------------------
print("T1  stability of the spherical transport")
m = 6000
t = np.linspace(0.0, 2 * np.pi, m, endpoint=False)
worst = 0.0
ntrial = 0
for trial in range(400):
    # a random closed trigonometric curve on S^3
    deg = rng.integers(1, 6)
    size = rng.uniform(0.05, 1.5)
    base = rng.normal(size=4)
    base /= np.linalg.norm(base)
    c1 = np.tile(base, (m, 1))
    for k in range(1, deg + 1):
        c1 = c1 + size / k * (np.outer(np.cos(k * t), rng.normal(size=4))
                              + np.outer(np.sin(k * t), rng.normal(size=4)))
    nrm = np.linalg.norm(c1, axis=1)
    if nrm.min() < 0.2:
        continue
    c1 = c1 / nrm[:, None]
    # a perturbation of sup-norm eps, possibly oscillating rapidly
    eps_target = 10 ** rng.uniform(-4, np.log10(0.25))
    freq = rng.integers(1, 40)
    pert = (np.outer(np.cos(freq * t), rng.normal(size=4))
            + np.outer(np.sin(freq * t), rng.normal(size=4)))
    c2 = c1 + pert
    c2 = c2 / np.linalg.norm(c2, axis=1)[:, None]
    # scale the perturbation so that sup|c1 - c2| = eps_target
    lo, hi = 0.0, 1.0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        cc = c1 + mid * pert
        cc = cc / np.linalg.norm(cc, axis=1)[:, None]
        if np.max(np.linalg.norm(cc - c1, axis=1)) > eps_target:
            hi = mid
        else:
            lo = mid
    c2 = c1 + lo * pert
    c2 = c2 / np.linalg.norm(c2, axis=1)[:, None]
    eps = float(np.max(np.linalg.norm(c2 - c1, axis=1)))
    if eps == 0.0 or eps > 0.25:
        continue
    L1, L2 = length(c1), length(c2)
    diff = opnorm(transport(c1) - transport(c2))
    worst = max(worst, diff / (eps * (L1 + L2)))
    ntrial += 1
print("    trials: %d   largest |R1-R2| / (eps (L1+L2)): %.4f   (bound 32)" % (ntrial, worst))
check("T1 stability bound holds in all trials", worst <= 32.0)

# R(T) n(0) = n(0) and R(T) in SO(4)
R = transport(c1)
check("T1 R(T) is a rotation fixing n(0)",
      opnorm(R.T @ R - np.eye(4)) < 1e-9 and abs(np.linalg.det(R) - 1) < 1e-9
      and np.linalg.norm(R @ c1[0] - c1[0]) < 1e-6)

# ----------------------------------------------------------------------
print("T2  holonomy on an ellipsoid: Gauss image against Christoffel symbols")
ax = np.array([1.0, 1.3, 1.7, 0.8])
k = ax[3] / ax[:3] ** 2          # principal curvatures at the pole (0,0,0,a4)


def g_fun(z):
    return ax[3] * np.sqrt(1.0 - np.sum((z / ax[:3]) ** 2))


def grad_hess(z):
    w = 1.0 - np.sum((z / ax[:3]) ** 2)
    s = np.sqrt(w)
    q = z / ax[:3] ** 2
    grad = -ax[3] * q / s
    hess = -ax[3] * (np.diag(1.0 / ax[:3] ** 2) / s + np.outer(q, q) / s ** 3)
    return grad, hess


def normal(z):
    grad, _ = grad_hess(z)
    n = np.append(-grad, 1.0)
    return n / np.linalg.norm(n)


def holonomy_gauss(u, centre, m=20000):
    psi = np.linspace(0, 2 * np.pi, m, endpoint=False)
    zs = centre[None, :] + u * np.stack([np.cos(psi), np.sin(psi), 0 * psi], axis=1)
    curve = np.array([normal(z) for z in zs])
    R = transport(curve)
    return 2 * np.arcsin(min(1.0, opnorm(R - np.eye(4)) / 2))


def holonomy_christoffel(u, centre, m=20000):
    """Parallel transport in the graph coordinates z with the induced metric
    g_ab = delta_ab + g_a g_b, Gamma^c_ab = g_c g_ab / (1 + |grad g|^2)."""
    def rhs(psi, W):
        z = centre + u * np.array([np.cos(psi), np.sin(psi), 0.0])
        zd = u * np.array([-np.sin(psi), np.cos(psi), 0.0])
        grad, hess = grad_hess(z)
        coef = np.outer(grad, hess @ zd) / (1.0 + grad @ grad)   # Gamma^c_ab zd^a
        return -coef @ W
    W = np.eye(3)
    h = 2 * np.pi / m
    psi = 0.0
    for _ in range(m):
        k1 = rhs(psi, W)
        k2 = rhs(psi + h / 2, W + h / 2 * k1)
        k3 = rhs(psi + h / 2, W + h / 2 * k2)
        k4 = rhs(psi + h, W + h * k3)
        W = W + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
        psi += h
    z0 = centre + u * np.array([1.0, 0.0, 0.0])
    grad, _ = grad_hess(z0)
    G = np.eye(3) + np.outer(grad, grad)
    Lc = np.linalg.cholesky(G)              # G = Lc Lc^T
    Hmat = Lc.T @ W @ np.linalg.inv(Lc.T)   # holonomy in an orthonormal frame
    tr = np.trace(Hmat)
    return float(np.arccos(max(-1.0, min(1.0, (tr - 1) / 2)))), opnorm(Hmat.T @ Hmat - np.eye(3))


ok_same = True
ok_limit = True
centre = np.array([0.0, 0.0, 0.0])
print("    loop radius u, angle from Gauss image, angle from Christoffel symbols, pi u^2 k1 k2")
ratios = []
for u in [0.2, 0.1, 0.05, 0.025]:
    a1 = holonomy_gauss(u, centre)
    a2, orth = holonomy_christoffel(u, centre)
    pred = np.pi * u * u * k[0] * k[1]
    ratios.append(a1 / pred)
    print("    %.3f   %.9f   %.9f   %.9f   ratio %.5f" % (u, a1, a2, pred, a1 / pred))
    ok_same = ok_same and abs(a1 - a2) < 2e-7 and orth < 1e-7
check("T2 the two computations of the holonomy angle agree", ok_same)
check("T2 the angle tends to pi u^2 k1 k2", abs(ratios[-1] - 1) < 2e-3 and abs(ratios[-1] - 1) < abs(ratios[0] - 1))
# an off-centre loop, where the normal is not close to the chart direction
a1 = holonomy_gauss(0.15, np.array([0.3, -0.2, 0.25]))
a2, orth = holonomy_christoffel(0.15, np.array([0.3, -0.2, 0.25]))
print("    off-centre loop: %.9f  %.9f" % (a1, a2))
check("T2 agreement for an off-centre loop", abs(a1 - a2) < 2e-7)

# ----------------------------------------------------------------------
print("T3  the hulls K_lambda")


def X(tau, lam):
    return np.array([np.cos(tau), np.sin(tau), lam * np.cos(2 * tau), lam * np.sin(2 * tau)])


def dX(tau, lam):
    return np.array([-np.sin(tau), np.cos(tau), -2 * lam * np.sin(2 * tau), 2 * lam * np.cos(2 * tau)])


def vvec(s, t_, lam):
    sig, dlt = 0.5 * (s + t_), 0.5 * (s - t_)
    return np.array([2 * np.cos(dlt) * np.cos(sig), 2 * np.cos(dlt) * np.sin(sig),
                     -np.cos(2 * sig) / (2 * lam), -np.sin(2 * sig) / (2 * lam)])


def unit_normal(s, t_, lam):
    v = vvec(s, t_, lam)
    return v / np.linalg.norm(v)


taus = np.linspace(0, 2 * np.pi, 4001)
ok_support = ok_perp = ok_imm = ok_rank = ok_sff = True
min_gram = np.inf
max_gram_err = 0.0
min_sv = np.inf
min_k = np.inf
max_k0 = 0.0
for lam in [0.138, 0.5, 2.0]:
    Xall = np.array([X(tt, lam) for tt in taus])
    for s in np.linspace(0.1, 6.1, 13):
        for t_ in np.linspace(0.25, 6.0, 12):
            dlt = 0.5 * (s - t_)
            if abs(np.sin(dlt)) < 0.05:
                continue
            v = vvec(s, t_, lam)
            vals = Xall @ v
            top = max(v @ X(s, lam), v @ X(t_, lam))
            ok_support = ok_support and abs(v @ X(s, lam) - v @ X(t_, lam)) < 1e-12 and vals.max() <= top + 1e-12
            B = np.array([dX(s, lam), dX(t_, lam), X(t_, lam) - X(s, lam)])
            ok_perp = ok_perp and np.max(np.abs(B @ v)) < 1e-12
            gram = np.linalg.det(B @ B.T)
            min_gram = min(min_gram, gram)
            # closed form: 16 lam^2 sin^6(d) (4 sin^2(d) + 16 lam^2 sin^2(2d)), d = (s-t)/2
            closed = 16 * lam ** 2 * np.sin(dlt) ** 6 * (4 * np.sin(dlt) ** 2 + 16 * lam ** 2 * np.sin(2 * dlt) ** 2)
            max_gram_err = max(max_gram_err, abs(gram - closed) / closed)
            ok_imm = ok_imm and gram > 0
            # rank of the Gauss map (s,t) -> v/|v|
            h = 1e-6
            J = np.stack([(unit_normal(s + h, t_, lam) - unit_normal(s - h, t_, lam)) / (2 * h),
                          (unit_normal(s, t_ + h, lam) - unit_normal(s, t_ - h, lam)) / (2 * h)], axis=1)
            sv = np.linalg.svd(J, compute_uv=False)
            min_sv = min(min_sv, sv[1])
            ok_rank = ok_rank and sv[1] > 1e-4
            # second fundamental form of F(s,t,mu) = (1-mu) X(s) + mu X(t) at mu = 0.4
            mu = 0.4
            n = unit_normal(s, t_, lam)

            def F(p):
                return (1 - p[2]) * X(p[0], lam) + p[2] * X(p[1], lam)
            p0 = np.array([s, t_, mu])
            hh = 1e-4
            E = np.eye(3)
            dF = np.stack([(F(p0 + hh * E[a]) - F(p0 - hh * E[a])) / (2 * hh) for a in range(3)])
            I1 = dF @ dF.T
            II = np.zeros((3, 3))
            for a in range(3):
                for b in range(3):
                    d2 = (F(p0 + hh * E[a] + hh * E[b]) - F(p0 + hh * E[a] - hh * E[b])
                          - F(p0 - hh * E[a] + hh * E[b]) + F(p0 - hh * E[a] - hh * E[b])) / (4 * hh * hh)
                    II[a, b] = -n @ d2
            shape = np.linalg.solve(I1, II)
            ev = np.sort(np.real(np.linalg.eigvals(shape)))
            # K lies on the side -n, so the principal curvatures are >= 0
            max_k0 = max(max_k0, abs(ev[0]))
            min_k = min(min_k, ev[1])
            ok_sff = ok_sff and abs(ev[0]) < 1e-5 and ev[1] > 1e-6
print("    smallest Gram determinant of (X'(s), X'(t), X(t)-X(s)): %.3e" % min_gram)
print("    largest relative deviation of the Gram determinant from its closed form: %.1e" % max_gram_err)
print("    smallest second singular value of the differential of the Gauss map: %.3e" % min_sv)
print("    principal curvatures on the chords: |k_0| <= %.1e, smallest of the other two %.3e" % (max_k0, min_k))
check("T3 v(s,t) supports K_lambda exactly along the chord", ok_support)
check("T3 v(s,t) is orthogonal to the chord and to both tangents", ok_perp)
check("T3 the chord map is an immersion", ok_imm and max_gram_err < 1e-6)
check("T3 the Gauss map has rank two", ok_rank)
check("T3 two principal curvatures are positive on the chords", ok_sff)
# determinant identity used in the text
u_ = 0.7
lam = 0.5
chord = X(u_, lam) - X(-u_, lam)
ssum = dX(u_, lam) + dX(-u_, lam)
det24 = chord[1] * ssum[3] - chord[3] * ssum[1]
check("T3 determinant -8 lambda sin^3 u", abs(det24 + 8 * lam * np.sin(u_) ** 3) < 1e-12)

# ----------------------------------------------------------------------
print("T4  the product of a disc and a square (Corollary 16.4(d))")
# chart of the text: x0 = (1,0,0,1/2), e = (e1-e3)/sqrt2, coordinates (a,b,s)
# with respect to (e1+e3)/sqrt2, e2, e4; ridge a = a_*(b).
x0 = np.array([1.0, 0.0, 0.0, 0.5])
e_dir = np.array([1.0, 0.0, -1.0, 0.0]) / np.sqrt(2)
e_a = np.array([1.0, 0.0, 1.0, 0.0]) / np.sqrt(2)
e_b = np.array([0.0, 1.0, 0.0, 0.0])


def a_star(b):
    return (np.sqrt(1 - b * b) - 1) / np.sqrt(2)


def crossing(u):
    lo, hi = 0.0, np.pi
    f = lambda q: u * np.cos(q) - a_star(u * np.sin(q))
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if f(mid) > 0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def soft_body(points, eps):
    """F_eps and its gradient for the smooth convex approximant
    {eps log sum exp(g_i/eps) <= 0} of the product of the unit disc and [0,1]^2."""
    x1, x2, x3, x4 = points.T
    g = np.stack([(x1 * x1 + x2 * x2 - 1) / 2, -x3, x3 - 1, -x4, x4 - 1], axis=1)
    gmax = g.max(axis=1, keepdims=True)
    w = np.exp((g - gmax) / eps)
    sw = w.sum(axis=1, keepdims=True)
    F = (gmax + eps * np.log(sw))[:, 0]
    w = w / sw
    grad = np.zeros_like(points)
    grad[:, 0] = w[:, 0] * x1
    grad[:, 1] = w[:, 0] * x2
    grad[:, 2] = -w[:, 1] + w[:, 2]
    grad[:, 3] = -w[:, 3] + w[:, 4]
    return F, grad


def gauss_image(u, eps, m=40000):
    psi = np.linspace(0, 2 * np.pi, m, endpoint=False)
    base = x0[None, :] + u * (np.outer(np.cos(psi), e_a) + np.outer(np.sin(psi), e_b))
    tau = np.full(m, 0.5)                 # start outside the body, above it
    for _ in range(200):
        F, grad = soft_body(base + tau[:, None] * e_dir[None, :], eps)
        step = F / (grad @ e_dir)
        tau = tau - step
        if np.max(np.abs(step)) < 1e-14:
            break
    F, grad = soft_body(base + tau[:, None] * e_dir[None, :], eps)
    return grad / np.linalg.norm(grad, axis=1)[:, None], float(np.max(np.abs(F)))


ok_ridge = True
print("    u, b_u, predicted angle 2 arcsin(b_u), angle of the three great arcs")
for u in [0.1, 0.3, 0.5]:
    q1 = crossing(u)
    b_u = u * np.sin(q1)
    pred = 2 * np.arcsin(b_u)
    # the closed path -e3 -> rho(-phi) -> rho(phi) -> -e3 as a fine polygon
    phi = np.arcsin(b_u)
    rho = lambda f: np.array([np.cos(f), np.sin(f), 0.0, 0.0])
    me3 = np.array([0.0, 0.0, -1.0, 0.0])
    ss = np.linspace(0, 1, 2001)[:-1]
    arc1 = [np.cos(q * np.pi / 2) * me3 + np.sin(q * np.pi / 2) * rho(-phi) for q in ss]
    arc2 = [rho(-phi + 2 * phi * q) for q in ss]
    arc3 = [np.cos(q * np.pi / 2) * rho(phi) + np.sin(q * np.pi / 2) * me3 for q in ss]
    tri = np.array(arc1 + arc2 + arc3)
    Rt = transport(tri)
    ang = 2 * np.arcsin(min(1.0, opnorm(Rt - np.eye(4)) / 2))
    print("    %.2f  %.9f  %.9f  %.9f" % (u, b_u, pred, ang))
    ok_ridge = ok_ridge and abs(ang - pred) < 1e-9 and 0 < pred < np.pi / 2
check("T4 the transport around the three arcs is the rotation by 2 arcsin(b_u)", ok_ridge)

u = 0.3
pred = 2 * np.arcsin(u * np.sin(crossing(u)))
print("    smooth convex approximants, loop radius u = 0.3: eps, holonomy angle, length of the Gauss image")
last = None
errs = []
for eps in [0.02, 0.01, 0.005, 0.0025]:
    curve, res = gauss_image(u, eps)
    Rg = transport(curve)
    ang = 2 * np.arcsin(min(1.0, opnorm(Rg - np.eye(4)) / 2))
    errs.append(abs(ang - pred))
    print("    %.4f  %.9f  %.6f   (residual %.1e)" % (eps, ang, length(curve), res))
print("    limit predicted by the loop law in the limit: %.9f" % pred)
check("T4 holonomy angles of the approximants converge to the predicted angle",
      errs[-1] < 2e-3 and errs[-1] < errs[0])
check("T4 the predicted angle is not a cubic angle", min(pred, abs(pred - np.pi / 2)) > 0.1)

print()
if FAIL:
    print("FAILED: %d check(s)" % len(FAIL))
    sys.exit(1)
print("All checks of transport.py passed.")
