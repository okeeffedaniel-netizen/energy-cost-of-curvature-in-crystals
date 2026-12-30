module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.NumberTheory.Niven
public import CrystalLean.Valence
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# §10, proof of Theorem 10.1, Step 1

The two equilateral triples forced by the five-edge configuration cannot exist
in Euclidean four-space. We use five independent difference vectors instead of
the circumcentre argument. The combinatorial step forcing the distances from
incidences of two-faces is separate.
-/

noncomputable section
namespace CrystalLean.Bridges
open scoped RealInnerProductSpace

/-- The Gram matrix of the differences from the first point, scaled by 3/c². -/
def gram : Fin 5 → Fin 5 → ℝ :=
  ![![4,2,2,2,2], ![2,4,2,2,2], ![2,2,3,1,1], ![2,2,1,3,1], ![2,2,1,1,3]]

set_option maxHeartbeats 800000 in
theorem gram_kernel (a : Fin 5 → ℝ) (h : ∀ j, (∑ i, a i * gram i j) = 0) :
    ∀ i, a i = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  norm_num [Fin.sum_univ_succ, gram] at h0 h1 h2 h3 h4
  intro i
  fin_cases i <;> norm_num <;> linarith only [h0,h1,h2,h3,h4]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem gram_independent (v : Fin 5 → E) {c : ℝ} (hc : 0 < c)
    (hg : ∀ i j, 3 * ⟪v i, v j⟫ = c^2 * gram i j) : LinearIndependent ℝ v := by
  refine Fintype.linearIndependent_iff.mpr fun a ha => gram_kernel a ?_
  intro j
  apply (mul_eq_zero.mp (show c^2 * (∑ i, a i * gram i j) = 0 from ?_)).resolve_left
    (pow_ne_zero 2 hc.ne')
  calc
    _ = ∑ i, 3 * (a i * ⟪v i, v j⟫) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, mul_comm (c^2), mul_assoc, ← hg]
      ring
    _ = 3 * ⟪∑ i, a i • v i, v j⟫ := by
      simp only [sum_inner, real_inner_smul_left, Finset.mul_sum]
    _ = 0 := by simp [ha]

private theorem scaled_inner (x y z : E) :
    3 * ⟪x-z, y-z⟫ = (3/2 : ℝ) * (dist x z ^ 2 + dist y z ^ 2 - dist x y ^ 2) := by
  have h := norm_sub_sq_real (x-z) (y-z)
  rw [sub_sub_sub_cancel_right] at h
  simp only [dist_eq_norm]
  linarith

set_option maxHeartbeats 1500000 in
/-- Full distance obstruction, valid in any real inner product space. -/
theorem dimension_bound [FiniteDimensional ℝ E] (p q : Fin 3 → E) {c : ℝ} (hc : 0 < c)
    (hp : ∀ i j, i ≠ j → dist (p i) (p j) = 2*c/Real.sqrt 3)
    (hq : ∀ i j, i ≠ j → dist (q i) (q j) = 2*c/Real.sqrt 3)
    (hx : ∀ i j, dist (p i) (q j) = c) : 5 ≤ Module.finrank ℝ E := by
  let x : Fin 5 → E := ![p 1, p 2, q 0, q 1, q 2]
  have hrev (i j) : dist (q i) (p j) = c := by rw [dist_comm, hx]
  have hs : (2*c/Real.sqrt 3)^2 = 4*c^2/3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    ring
  have hg : ∀ i j, 3 * ⟪x i - p 0, x j - p 0⟫ = c^2 * gram i j := by
    intro i j
    rw [scaled_inner]
    fin_cases i <;> fin_cases j <;>
      norm_num [x, gram, hp, hq, hx, hrev, hs] <;> ring
  simpa using (gram_independent (fun i => x i - p 0) hc hg).fintype_card_le_finrank

theorem no_two_triangles (p q : Fin 3 → EuclideanSpace ℝ (Fin 4)) {c : ℝ} (hc : 0 < c)
    (hp : ∀ i j, i ≠ j → dist (p i) (p j) = 2*c/Real.sqrt 3)
    (hq : ∀ i j, i ≠ j → dist (q i) (q j) = 2*c/Real.sqrt 3)
    (hx : ∀ i j, dist (p i) (q j) = c) : False := by
  have h := dimension_bound p q hc hp hq hx
  norm_num [finrank_euclideanSpace] at h

/-! ## The irrational angle argument in Lemma 10.5

The counts of angles in an actual triangle are the input. The incidence
information forcing its corner labels is separate.
-/

open Real

def angleA : ℝ := arccos (1 / √3)
def angleG : ℝ := arccos (1 / 3)

theorem double_angle : cos (2 * angleA) = -1 / 3 := by
  have h : 1 ≤ √3 := by
    have h' := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    nlinarith [Real.sqrt_nonneg 3]
  have hl : -1 ≤ 1 / √3 := by
    have : (0:ℝ) ≤ 1 / √3 := by positivity
    linarith
  have hu : 1 / √3 ≤ 1 := (div_le_iff₀ (by positivity : (0:ℝ) < √3)).mpr (by simp)
  rw [Real.cos_two_mul, angleA, Real.cos_arccos hl hu, div_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  norm_num

theorem angle_relation : angleG = π - 2 * angleA := by
  have h : angleA ≤ π / 2 := Real.arccos_le_pi_div_two.mpr (by positivity)
  have h' : 0 ≤ angleA := Real.arccos_nonneg _
  have he : cos (π - 2 * angleA) = 1/3 := by
    rw [Real.cos_pi_sub, double_angle]
    norm_num
  rw [angleG, ← he, Real.arccos_cos (by linarith) (by linarith)]

theorem angle_not_rat (q : ℚ) : angleA ≠ q * π := by
  intro he
  have h := niven (θ := 2 * angleA)
    ⟨2*q, by push_cast; rw [he]; ring⟩
    ⟨-1/3, by rw [double_angle]; norm_num⟩
  norm_num [double_angle] at h

theorem separate {a b : ℚ} (h : (a:ℝ) * angleA = (b:ℝ) * π) : a = 0 ∧ b = 0 := by
  have ha : a = 0 := by
    by_contra hn
    apply angle_not_rat (b/a)
    rw [Rat.cast_div, div_mul_eq_mul_div, eq_div_iff (by exact_mod_cast hn : (a:ℝ) ≠ 0)]
    rw [mul_comm, h]
  rw [ha, Rat.cast_zero, zero_mul] at h
  have hb := (mul_eq_zero.mp h.symm).resolve_right Real.pi_pos.ne'
  exact ⟨ha, by exact_mod_cast hb⟩

theorem triangle_angles (p q r x y : ℕ) (num : p+q+r+x+y = 3)
    (h : p*(π/4) + q*(π/3) + r*(π/2) + x*angleA + y*angleG = π) :
    (p = 2 ∧ q = 0 ∧ r = 1 ∧ x = 0 ∧ y = 0) ∨
    (p = 0 ∧ q = 3 ∧ r = 0 ∧ x = 0 ∧ y = 0) ∨
    (p = 0 ∧ q = 0 ∧ r = 0 ∧ x = 2 ∧ y = 1) := by
  rw [angle_relation] at h
  have hs := separate (a := 12*((x:ℚ)-2*y)) (b := 12-(3*(p:ℚ)+4*q+6*r+12*y))
    (by push_cast; linarith)
  apply CrystalLean.Valence.triangle_counts p q r x y num
  · have hx : (x:ℚ) = 2*y := by linarith [hs.1]
    exact_mod_cast hx
  · have hb : 3*(p:ℚ)+4*q+6*r+12*y = 12 := by linarith [hs.2]
    exact_mod_cast hb

/-- All possible polygon angle multisets, with no upper bound assumed on n. -/
theorem polygon_angles (p q r x y n : ℕ) (hn : 3 ≤ n) (num : p+q+r+x+y = n)
    (h : p*(π/4) + q*(π/3) + r*(π/2) + x*angleA + y*angleG = ((n:ℝ)-2)*π) :
    (n = 4 ∧ p = 0 ∧ q = 0 ∧ r = 4 ∧ x = 0 ∧ y = 0) ∨
    (n = 3 ∧ ((p = 2 ∧ q = 0 ∧ r = 1 ∧ x = 0 ∧ y = 0) ∨
    (p = 0 ∧ q = 3 ∧ r = 0 ∧ x = 0 ∧ y = 0) ∨
    (p = 0 ∧ q = 0 ∧ r = 0 ∧ x = 2 ∧ y = 1))) := by
  by_cases ht : n = 3
  · rw [ht] at h num ⊢
    right
    exact ⟨rfl, triangle_angles p q r x y num (by norm_num at h; exact h)⟩
  rw [angle_relation] at h
  have hs := separate (a := 12*((x:ℚ)-2*y)) (b := 12*((n:ℚ)-2)-(3*p+4*q+6*r+12*y))
    (by push_cast; linarith)
  have hx : x = 2*y := by
    have hx' : (x:ℚ) = 2*y := by linarith [hs.1]
    exact_mod_cast hx'
  have hb : 3*p+4*q+6*r+12*y+24 = 12*n := by
    have hb' : 3*(p:ℚ)+4*q+6*r+12*y+24 = 12*n := by linarith [hs.2]
    exact_mod_cast hb'
  left
  omega

/-- Side length factor for the non-equilateral acute triangle of Lemma 10.5. -/
theorem opposite_side (c : ℝ) : 2 * c * sin (angleG / 2) = 2 * c / √3 := by
  have hs : angleG / 2 = π / 2 - angleA := by rw [angle_relation]; ring
  rw [hs, Real.sin_pi_div_two_sub, angleA, Real.cos_arccos _ _]
  · ring
  · have : (0:ℝ) ≤ 1 / √3 := by positivity
    linarith
  · rw [div_le_iff₀ (by positivity : (0:ℝ) < √3)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]

end CrystalLean.Bridges
