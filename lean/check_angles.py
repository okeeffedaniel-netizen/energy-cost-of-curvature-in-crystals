"""Independent finite arithmetic cross-check for the weighted-angle proof.

Run with Python 3. No packages, floating point or network access are used.
The Lean proof in CubicAngles and WeightedTriangle separately derives the
angle identities and verifies the inequality by exact kernel computation.
"""
from fractions import Fraction as Q
from itertools import product
from collections import Counter


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


def gram(u, v, w):
    return dot(u, u), dot(v, v), dot(w, w), dot(u, v), dot(u, w), dot(v, w)


def independent(a, b, c, x, y, z):
    return a*b*c + 2*x*y*z > a*z*z + b*y*y + c*x*x


weight = {1: 9, 2: 6, 3: 8}
acute_values = {
    Q(0): 90, Q(1, 2): 45, Q(3, 4): 30, Q(1, 4): 60,
    Q(1, 3): 52, Q(2, 3): 38, Q(1, 9): 76, Q(8, 9): 14,
}


def corner(a, b, c, x, y, z):
    p = a*z - x*y
    d = (a*b-x*x)*(a*c-y*y)
    assert d > 0
    value = acute_values[Q(p*p, d)]
    return 180-value if p < 0 else value


def main():
    axes = [u for u in product((-1, 0, 1), repeat=3) if any(u)]
    counts = Counter(g for g in (gram(*tri) for tri in product(axes, repeat=3))
                     if independent(*g))
    assert len(axes) == 26 and len(counts) == 240
    scores = Counter()
    equal = []
    for a, b, c, x, y, z in sorted(counts):
        A = corner(a, b, c, x, y, z)
        B = corner(b, c, a, z, x, y)
        C = corner(c, a, b, y, z, x)
        score = Q(A, weight[a]) + Q(B, weight[b]) + Q(C, weight[c])
        assert score >= 25
        scores[score] += 1
        if score == 25:
            assert A+B+C == 210 and 2 not in (a, b, c)
            assert x == int(a != 1 or b != 1)
            assert y == int(a != 1 or c != 1)
            assert z == int(b != 1 or c != 1)
            equal.append((a, b, c, x, y, z))
    print(f"{sum(counts.values())} independent ordered triples, {len(counts)} Gram signatures")
    print(f"Minimum {min(scores)}, next distinct value {sorted(scores)[1]}")
    print(f"{len(equal)} equality signatures in the order a b c x y z")
    for row in equal:
        print(*row)


if __name__ == "__main__":
    main()

