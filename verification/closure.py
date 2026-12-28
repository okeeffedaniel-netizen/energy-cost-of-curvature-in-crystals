"""closure.py -- numerical tests for the closure theorem in R^4 (Part III).

The program tests identities and inequalities that are used in the sections
"The zero set in R^4" to "From the atlas to a polytope II".  Floating point,
numpy only.  Every line of the output that starts with PASS or FAIL is one
test.  Passing tests prove nothing; a failing test would expose an error.
"""
import numpy as np
from itertools import permutations, product

rng = np.random.default_rng(20261228)
results = []


def check(name, cond, info=""):
    results.append(bool(cond))
    print(("PASS  " if cond else "FAIL  ") + name + ("   [" + info + "]" if info else ""))


# ----------------------------------------------------------------- geometry of graphs
E4 = np.array([0.0, 0.0, 0.0, 1.0])


def X(q):
    return np.vstack([np.eye(3), q[None, :]])


def nu(q):
    return np.append(-q, 1.0) / np.sqrt(1 + q @ q)


def rot(a, b):
    """rotation of R^4 in span(a,b) that takes the unit vector a to b, b != -a"""
    K = np.outer(b, a) - np.outer(a, b)
    return np.eye(4) + K + K @ K / (1 + a @ b)


def unit(v):
    return v / np.linalg.norm(v)


class Gauge:
    """the gauge q -> Gamma_C(nu(q)) b of a great circle C, given by an affine line of slopes"""

    def __init__(self, q0, e):
        self.q0, self.e = q0, unit(e)
        self.n0 = nu(q0)
        w = np.append(-self.e, 0.0)
        self.c2 = unit(w - (w @ self.n0) * self.n0)
        M = np.column_stack([self.n0, self.c2, rng.normal(size=(4, 2))])
        Q, _ = np.linalg.qr(M)
        b = np.column_stack([self.c2, Q[:, 2], Q[:, 3]])
        if np.linalg.det(np.column_stack([b, self.n0])) < 0:
            b[:, 2] *= -1
        self.b = b

    def J(self, q):
        n = nu(q)
        x, y = n @ self.n0, n @ self.c2
        r = np.hypot(x, y)
        c, s = x / r, y / r
        p = c * self.n0 + s * self.c2
        P = np.outer(self.n0, self.n0) + np.outer(self.c2, self.c2)
        K = np.outer(self.c2, self.n0) - np.outer(self.n0, self.c2)
        RC = np.eye(4) - P + c * P + s * K
        return rot(p, n) @ RC @ self.b

    def E(self, q):
        return self.J(q).T @ X(q)

    def Omega(self, q, dq, h=1e-5):
        return self.J(q).T @ (self.J(q + h * dq) - self.J(q - h * dq)) / (2 * h)

    def DE(self, q, dq, h=1e-5):
        return (self.E(q + h * dq) - self.E(q - h * dq)) / (2 * h)

    def dist(self, q):
        v = q - self.q0
        return np.linalg.norm(v - (v @ self.e) * self.e)


def random_slope(g, tube):
    """a slope at a distance less than tube from the line of the gauge g"""
    v = rng.normal(size=3)
    v -= (v @ g.e) * g.e
    return g.q0 + rng.uniform(-3, 3) * g.e + tube * rng.uniform() * unit(v)


# ----------------------------------------------------------------- 1. gauge calculus
e1 = e2 = e3 = e4 = e5 = 0.0
ratio = 0.0
for _ in range(400):
    g = Gauge(rng.normal(size=3), rng.normal(size=3))
    q, dq = random_slope(g, 0.95), rng.normal(size=3)
    J, E = g.J(q), g.E(q)
    e1 = max(e1, np.abs(J.T @ J - np.eye(3)).max(), np.abs(J.T @ nu(q)).max())
    e2 = max(e2, np.abs(E.T @ E - np.eye(3) - np.outer(q, q)).max(),
             abs(np.linalg.det(E) - np.sqrt(1 + q @ q)))
    e3 = max(e3, np.abs(g.Omega(q, dq) @ E + g.DE(q, dq) - np.outer(J.T @ E4, dq)).max())
    q2 = random_slope(g, 0.95)
    Q = g.J(q2).T @ rot(nu(q), nu(q2)) @ J
    a = np.cross(q2 - q, rng.normal(size=3))
    e4 = max(e4, np.abs(Q @ E @ a - g.E(q2) @ a).max(), np.abs(Q @ Q.T - np.eye(3)).max())
    q3 = g.q0 + rng.uniform(-3, 3) * g.e
    e5 = max(e5, np.abs(g.Omega(q3, dq)).max())
    d = g.dist(q)
    if d > 1e-2:
        nrm = np.sqrt(sum(np.sum(g.Omega(q, f) ** 2) for f in np.eye(3)))
        ratio = max(ratio, nrm / d)
check("gauge: J is a frame of the normal's complement", e1 < 1e-12, "%.1e" % e1)
check("coframe: E^T E = I + q q^T, det E = (1+|q|^2)^(1/2)", e2 < 1e-10, "%.1e" % e2)
check("identity Omega E + DE = J^T e_4 dq^T", e3 < 1e-7, "%.1e" % e3)
check("unfolding: Q is a rotation and Q E(q-) a = E(q+) a for a orthogonal to the jump", e4 < 1e-10, "%.1e" % e4)
check("line gauge: the connection vanishes on the line", e5 < 1e-8, "%.1e" % e5)
check("line gauge: |Omega(q)| / dist(q, l) is bounded for dist < 0.95", ratio < 10, "largest value %.3f" % ratio)

# ----------------------------------------------------------------- 2. the coframe of a parallel field is closed
# f(y) = max_t ( q(t).y - h(t) ) has a Hessian of rank one; its slopes run along the curve q(t), which is not a line.


def q_of(t):
    return np.array([0.9 * np.cos(t), 0.7 * np.sin(1.3 * t), 0.5 * t + 0.2 * np.cos(2 * t)])


def dq_of(t, h=1e-5):
    return (q_of(t + h) - q_of(t - h)) / (2 * h)


def ddq_of(t, h=1e-4):
    return (q_of(t + h) - 2 * q_of(t) + q_of(t - h)) / h ** 2


kap = 6.0            # h(t) = kap t^2 / 2


def t_of(y):
    t = 0.0
    for _ in range(60):
        F, dF = dq_of(t) @ y - kap * t, ddq_of(t) @ y - kap
        s = F / dF
        t -= s
        if abs(s) < 1e-14:
            break
    return t


g = Gauge(q_of(0.0), dq_of(0.0))
ts = np.linspace(-0.6, 0.6, 2401)
h = ts[1] - ts[0]
mid = len(ts) // 2
Rs = [None] * len(ts)
Rs[mid] = np.eye(3)


def rhs(t, R):
    return R @ g.Omega(q_of(t), dq_of(t))


def step(t, R, k):
    k1 = rhs(t, R)
    k2 = rhs(t + k / 2, R + k / 2 * k1)
    k3 = rhs(t + k / 2, R + k / 2 * k2)
    k4 = rhs(t + k, R + k * k3)
    return R + k / 6 * (k1 + 2 * k2 + 2 * k3 + k4)


for i in range(mid, len(ts) - 1):
    Rs[i + 1] = step(ts[i], Rs[i], h)
for i in range(mid, 0, -1):
    Rs[i - 1] = step(ts[i], Rs[i], -h)


def R_at(t):
    i = int(np.clip(round((t - ts[0]) / h), 0, len(ts) - 1))
    return step(ts[i], Rs[i], t - ts[i])


def A_at(y):
    t = t_of(y)
    return R_at(t) @ g.E(q_of(t))


worst, worstc, worstD = 0.0, 0.0, 0.0
k = 1e-4
for _ in range(40):
    y = rng.uniform(-1, 1, size=3)
    D = np.array([(A_at(y + k * d) - A_at(y - k * d)) / (2 * k) for d in np.eye(3)])      # D[a][:, b]
    H = np.array([(q_of(t_of(y + k * d)) - q_of(t_of(y - k * d))) / (2 * k) for d in np.eye(3)])
    curl = max(np.abs(D[a][:, b] - D[b][:, a]).max() for a in range(3) for b in range(3))
    p, A = q_of(t_of(y)), A_at(y)
    c = np.linalg.solve(A.T, p)
    worst = max(worst, curl)
    worstc = max(worstc, abs(c @ c - p @ p / (1 + p @ p)))
    worstD = max(worstD, max(np.abs(D[a][:, b] - c * H[a, b]).max() for a in range(3) for b in range(3)))
check("rank-one graph, field transported along the slopes: the coframe R E(p) is closed", worst < 1e-5, "%.1e" % worst)
check("second derivatives of the development: D_a A_b = c D_a p_b", worstD < 1e-5, "%.1e" % worstD)
check("|c|^2 = |p|^2 / (1+|p|^2)", worstc < 1e-10, "%.1e" % worstc)

# ----------------------------------------------------------------- 3. the same relation at a ridge
w1 = w2 = 0.0
viol = -np.inf
flipped = 0.0
for _ in range(2000):
    xi = unit(rng.normal(size=3))
    pt = rng.normal(size=3)
    pt -= (pt @ xi) * xi
    sm, sp = np.sort(rng.normal(size=2) * 2)
    pm, pp = pt + sm * xi, pt + sp * xi
    g = Gauge(pm, xi)
    Rm, _ = np.linalg.qr(rng.normal(size=(3, 3)))
    if np.linalg.det(Rm) < 0:
        Rm[:, 0] *= -1
    Q = g.J(pp).T @ rot(nu(pm), nu(pp)) @ g.J(pm)
    Rp = Rm @ Q.T                                   # R^+ Q = R^-
    Am, Ap = Rm @ g.E(pm), Rp @ g.E(pp)
    cp = (Ap - Am) @ xi
    w1 = max(w1, np.abs(Ap - Am - np.outer(cp, xi)).max())
    c = cp / (sp - sm)
    m = lambda q: np.sqrt(q @ q / (1 + q @ q))
    viol = max(viol, np.linalg.norm(c) - max(m(pm), m(pp)))
    b = 1 + pt @ pt
    f = lambda s: np.sqrt(1 + s * s / b)
    pred = (1 - 1 / b) + ((f(sp) - f(sm)) / (sp - sm)) ** 2
    w2 = max(w2, abs(c @ c - pred))
    flipped = max(flipped, np.sqrt((1 - 1 / b) + ((f(sp) + f(sm)) / (sp - sm)) ** 2))
check("ridge: the jump of the coframe is c' (x) xi", w1 < 1e-9, "%.1e" % w1)
check("ridge: formula for |c'|^2 / (jump of the slope)^2", w2 < 1e-9, "%.1e" % w2)
check("ridge: |c| is at most the largest value of |q|(1+|q|^2)^(-1/2) at the end points", viol < 1e-12,
      "largest excess %.1e" % viol)
print("      with the wrong side of the ridge the quotient would reach %.2f; the choice of the side matters" % flipped)

# ----------------------------------------------------------------- 4. the quadratic form
lo = np.inf
for _ in range(20000):
    U, V = rng.normal(size=(3, rng.integers(1, 4))), rng.normal(size=(3, rng.integers(1, 4)))
    A, B = U @ U.T, V @ V.T
    lo = min(lo, 0.5 * (np.trace(A) * np.trace(B) - np.trace(A @ B)) / (np.trace(A) * np.trace(B)))
check("s(A,B) >= 0 for positive semidefinite A, B", lo > -1e-14, "smallest normalised value %.1e" % lo)

# ----------------------------------------------------------------- 5. semiconcavity of the squared distance on a cone
a = 1.3
Lam = np.sqrt(1 + a * a)


def d2half(y, z):
    r, s = Lam * np.linalg.norm(y), Lam * np.linalg.norm(z)
    if r * s == 0:
        return 0.5 * (r + s) ** 2
    c = np.clip(y @ z / (np.linalg.norm(y) * np.linalg.norm(z)), -1, 1)
    return 0.5 * (r * r + s * s - 2 * r * s * np.cos(min(np.arccos(c) / Lam, np.pi)))


low = np.inf
D1 = 2 * Lam
for _ in range(4000):
    z = unit(rng.normal(size=2)) * np.sqrt(rng.uniform())
    p0, p1 = [unit(rng.normal(size=2)) * np.sqrt(rng.uniform()) for _ in range(2)]
    F = [0.5 * Lam ** 2 * (y @ y) + D1 * a * np.linalg.norm(y) - d2half(y, z) for y in (p0, (p0 + p1) / 2, p1)]
    low = min(low, F[0] + F[2] - 2 * F[1])
check("cone over a circle: Lambda^2|y|^2/2 + D_1 f - d(.,z)^2/2 is midpoint convex", low > -1e-10,
      "smallest second difference %.1e" % low)
# a flat disc with a steep conical wall, f(y) = a (|y|-1)_+, seen from its centre: the squared distance has a convex
# kink at |y| = 1, and only the term D_1 f makes up for it
t = np.linspace(0, 2, 4001)
dist0 = np.where(t < 1, t, 1 + Lam * (t - 1))
withf = 0.5 * Lam ** 2 * t ** 2 + dist0.max() * a * np.maximum(t - 1, 0) - 0.5 * dist0 ** 2
without = 0.5 * Lam ** 2 * t ** 2 - 0.5 * dist0 ** 2
s2 = lambda u: np.min(u[2:] + u[:-2] - 2 * u[1:-1])
check("disc with a wall: convex with the term D_1 f, not convex without it", s2(withf) > -1e-12 and s2(without) < -1e-4,
      "smallest second differences %.1e and %.1e" % (s2(withf), s2(without)))

# ----------------------------------------------------------------- 6. a line of rank three carries curvature
r = np.concatenate([np.linspace(0, 20, 200001), np.geomspace(20, 1e7, 400001)[1:]])
f1, f2 = a * r / np.sqrt(1 + r * r), a / (1 + r * r) ** 1.5
trap = lambda y: np.sum((y[1:] + y[:-1]) * np.diff(r)) / 2
mass_hess = 2 * np.pi * trap(f1 * f2)
mass_curv = 2 * np.pi * trap(f1 * f2 / (1 + f1 ** 2) ** 1.5)
beta = 2 * np.pi * (1 - 1 / Lam)
check("smoothed R x cone: integral of sigma_2(D^2 f) = pi a^2", abs(mass_hess - np.pi * a * a) < 1e-6,
      "%.7f, %.7f" % (mass_hess, np.pi * a * a))
check("smoothed R x cone: integral of sigma_2 of the graph = area of the normal region", abs(mass_curv - beta) < 1e-6,
      "%.7f, %.7f" % (mass_curv, beta))
check("the curvature of the graph is at most that of the Hessian", mass_curv <= mass_hess)

# ----------------------------------------------------------------- 7. angles of the group, ratio of the ball
angles = set()
for s in product([1, -1], repeat=3):
    for perm in permutations(range(3)):
        M = np.zeros((3, 3))
        for i in range(3):
            M[i, perm[i]] = s[i]
        if np.linalg.det(M) > 0:
            angles.add(round(float(np.degrees(np.arccos(np.clip((np.trace(M) - 1) / 2, -1, 1)))), 6))
taus = sorted(x for x in angles | {360 - x for x in angles} if 0 < x < 360)
check("cone angles tau with a rotation by tau in G_3", taus == [90.0, 120.0, 180.0, 240.0, 270.0], str(taus))
ball = (np.pi ** 2 / 2) / (2 * np.pi ** 2) ** (4 / 3)
check("volume ratio of the ball exceeds 1/16", ball > 1 / 16, "%.6f" % ball)

print("%d tests, %d passed" % (len(results), sum(results)))
raise SystemExit(0 if all(results) else 1)
