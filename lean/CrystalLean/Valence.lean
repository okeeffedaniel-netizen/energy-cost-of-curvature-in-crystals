module

public import Std

@[expose] public section
set_option autoImplicit false
/-!
Part II. Discrete conclusions from the link degree constraints in §10.
The six counts correspond to (axis square, deficit in units of π/6)
(1,3), (1,6), (1,9), (2,6), (3,4), (3,8). The link geometry
giving the degree and fibre bounds (Lemma 8.6) is separate.
-/
namespace CrystalLean.Valence

/-- Arithmetic implication in Proposition 10.2. No a priori valence cutoff. -/
theorem ray_counts (a b c d e f k deg : Nat)
    (size : k = a+b+c+d+e+f) (lower : 4 ≤ k)
    (area : deg + 3*a + 6*b + 9*c + 6*d + 4*e + 8*f = 24)
    (positive : 0 < deg)
    (four : 3*a + 2*b + c ≤ deg) (two : d ≤ deg) (three : 2*e + f ≤ deg) :
    k = 4 ∨ (k = 5 ∧ a = 2 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 3 ∧ f = 0 ∧ deg = 6) := by
  omega

/-- Lemma 10.5. Coefficients of the triangle-angle sum after separating
    the irrational α/π from its rational part, in units of π/12.
    p, q, r, x, y count π/4, π/3, π/2, α, π−2α respectively. -/
theorem triangle_counts (p q r x y : Nat)
    (num : p+q+r+x+y = 3) (irr : x = 2*y)
    (rat : 3*p + 4*q + 6*r + 12*y = 12) :
    (p = 2 ∧ q = 0 ∧ r = 1 ∧ x = 0 ∧ y = 0) ∨
    (p = 0 ∧ q = 3 ∧ r = 0 ∧ x = 0 ∧ y = 0) ∨
    (p = 0 ∧ q = 0 ∧ r = 0 ∧ x = 2 ∧ y = 1) := by
  omega

/-- Counting core of Lemma 8.4 and the surface case. A convex polyhedron
    with positive deficits divisible by π/3 has at most 12 vertices
    when the sum of all deficits is 4π. -/
theorem vertex_bound (xs : List Nat) (positive : ∀ x ∈ xs, 0 < x)
    (total : xs.sum = 12) : xs.length ≤ 12 := by
  suffices h : ∀ ys : List Nat, (∀ x ∈ ys, 0 < x) → ys.length ≤ ys.sum by
    exact total ▸ h xs positive
  intro ys
  induction ys with
  | nil => simp
  | cons y ys ih =>
    intro hp
    have hy := hp y (by simp)
    have hi := ih (fun x hx => hp x (by simp [hx]))
    simp only [List.length_cons, List.sum_cons]
    omega
end CrystalLean.Valence
