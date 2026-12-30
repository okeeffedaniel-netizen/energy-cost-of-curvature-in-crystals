module
public import CrystalLean.Angular
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
@[expose] public section

/-! §2. The angular distance on real 3D rotations.
The trace bound is proved by an identity involving the antisymmetric
part. This will also rule out reversing the orientation when matching
columns with the nearest signed coordinate axes. -/

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Comparison
open Real Matrix CrystalLean.Faithfulness CrystalLean.Angular
open scoped Matrix

abbrev SO (P : Mat) := P ∈ Matrix.specialOrthogonalGroup Axis ℝ

theorem ortho {P : Mat} (h : SO P) : Pᵀ * P = 1 :=
  (Matrix.mem_orthogonalGroup_iff' Axis ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp h).1

theorem ortho' {P : Mat} (h : SO P) : P * Pᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff Axis ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp h).1

theorem det_one {P : Mat} (h : SO P) : P.det = 1 :=
  (Matrix.mem_specialOrthogonalGroup_iff.mp h).2

theorem make_so {P : Mat} (h : Pᵀ * P = 1) (d : P.det = 1) : SO P :=
  Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff' Axis ℝ).mpr h,d⟩

theorem SO_transpose {P : Mat} (h : SO P) : SO Pᵀ := by
  apply make_so
  · rw [transpose_transpose,ortho' h]
  · rw [det_transpose,det_one h]

theorem SO_mul {P Q : Mat} (h : SO P) (hq : SO Q) : SO (P * Q) :=
  (Matrix.specialOrthogonalGroup Axis ℝ).mul_mem h hq

theorem SO_rel {P Q : Mat} (h : SO P) (hq : SO Q) : SO (Pᵀ * Q) :=
  SO_mul (SO_transpose h) hq

theorem col_norm {P : Mat} (h : SO P) (j : Axis) : ∑ i, P i j ^ 2 = 1 := by
  have e := congrArg (fun M : Mat => M j j) (ortho h)
  simpa [Matrix.mul_apply, pow_two] using e

theorem row_norm {P : Mat} (h : SO P) (j : Axis) : ∑ i, P j i ^ 2 = 1 :=
  col_norm (SO_transpose h) j

theorem entry_sq {P : Mat} (h : SO P) (i j : Axis) : P i j ^ 2 ≤ 1 :=
  (Finset.single_le_sum (f := fun k => P k j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq (col_norm h j)

theorem entry_upper {P : Mat} (h : SO P) (i j : Axis) : P i j ≤ 1 := by
  nlinarith [entry_sq h i j]

theorem trace_upper {P : Mat} (h : SO P) : P.trace ≤ 3 := by
  calc
    P.trace = ∑ i, P i i := rfl
    _ ≤ ∑ _ : Axis, (1:ℝ) := Finset.sum_le_sum fun i _ => entry_upper h i i
    _ = 3 := by simp [Axis]

theorem cofactor {P : Mat} (h : SO P) : P.adjugate = Pᵀ := by
  calc
    P.adjugate = (Pᵀ * P) * P.adjugate := by rw [ortho h, one_mul]
    _ = Pᵀ := by rw [Matrix.mul_assoc,mul_adjugate,det_one h,one_smul,mul_one]

theorem skew_identity {P : Mat} (h : SO P) :
    (P 0 1 - P 1 0)^2 + (P 0 2 - P 2 0)^2 + (P 1 2 - P 2 1)^2 =
      (3-P.trace)*(P.trace+1) := by
  have cn : (Pᵀ * P).trace = 3 := by rw [ortho h]; simp [Axis]
  have e := congrArg Matrix.trace (cofactor h)
  rw [Matrix.trace_transpose,Matrix.adjugate_fin_three] at e
  simp [Matrix.trace,Axis,Fin.sum_univ_succ,Matrix.mul_apply] at cn e ⊢
  linear_combination cn + 2 * e

theorem trace_lower {P : Mat} (h : SO P) : -1 ≤ P.trace := by
  by_contra! he
  have hn := mul_neg_of_pos_of_neg (by linarith : 0 < 3-P.trace)
    (by linarith : P.trace+1 < 0)
  rw [← skew_identity h] at hn
  exact hn.not_ge (by positivity)

theorem cos_angle {P : Mat} (h : SO P) : cos (angle3 P) = (P.trace - 1)/2 :=
  Real.cos_arccos (by linarith [trace_lower h]) (by linarith [trace_upper h])

theorem near_proper {P : Mat} (ho : Pᵀ*P = 1) (ht : 1 < P.trace) : P.det = 1 := by
  have e := congrArg Matrix.det ho
  rw [det_mul,det_transpose,Matrix.det_one] at e
  have f : (P.det-1)*(P.det+1) = 0 := by linarith only [e]
  rcases mul_eq_zero.mp f with hp|hn
  · exact sub_eq_zero.mp hp
  have hn' : SO (-P) := by
    apply make_so
    · rw [transpose_neg,neg_mul_neg,ho]
    · rw [det_neg]
      norm_num [Axis]
      linarith
  have he := trace_lower hn'
  rw [trace_neg] at he
  linarith

end CrystalLean.Comparison
end
