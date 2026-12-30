module

public import CrystalLean.Faithfulness
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# The concrete angular gaps in §2 before Lemma 2.3

The planar angle is the arccosine of the real part of the unit complex multiplier
(half the trace of its rotation matrix). The spatial angle is given by the trace
formula for a matrix in SO(3). Both lower bounds are attained.
-/

noncomputable section
namespace CrystalLean.Angular
open CrystalLean.Faithfulness
open Matrix
open scoped Matrix

def angle2 (g : Circle) : ℝ := Real.arccos (g : ℂ).re
def angle3 (g : Mat) : ℝ := Real.arccos ((g.trace - 1) / 2)

theorem angle2_eq_abs_arg (g : Circle) : angle2 g = |(g : ℂ).arg| := by
  have h : Real.cos |(g : ℂ).arg| = (g : ℂ).re := by
    rw [Real.cos_abs, Complex.cos_arg g.coe_ne_zero, Circle.norm_coe, div_one]
  rw [angle2, ← h, Real.arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi _)]

theorem triangular_gap {g : Circle} (hg : G2 g) (hne : g ≠ 1) :
    Real.pi / 3 ≤ angle2 g := by
  have h := (triangular_stabilizer g).mpr hg
  rw [← Circle.exp_arg g, ← Circle.exp_natCast_mul, Circle.exp_eq_one] at h
  obtain ⟨k, hk⟩ := h
  norm_num at hk
  have hk0 : k ≠ 0 := by
    intro hek
    rw [hek, Int.cast_zero, zero_mul] at hk
    have arg0 : (g : ℂ).arg = 0 := by linarith only [hk]
    exact hne ((Circle.exp_arg g).symm.trans (by rw [arg0, Circle.exp_zero]))
  rw [angle2_eq_abs_arg]
  rcases lt_or_gt_of_ne hk0 with hn | hp
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have hn' := mul_le_mul_of_nonneg_right hk' Real.pi_pos.le
    linarith only [hk, hn', neg_le_abs (g : ℂ).arg]
  · have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have hp' := mul_le_mul_of_nonneg_right hk' Real.pi_pos.le
    linarith only [hk, hp', le_abs_self (g : ℂ).arg]

theorem triangular_least :
    IsLeast {a : ℝ | ∃ g : Circle, G2 g ∧ g ≠ 1 ∧ angle2 g = a} (Real.pi / 3) := by
  have h : angle2 (Circle.exp (Real.pi/3)) = Real.pi/3 := by
    rw [angle2_eq_abs_arg, Circle.arg_exp (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]), abs_of_pos (by linarith [Real.pi_pos])]
  refine ⟨⟨Circle.exp (Real.pi/3), ⟨1, by simp⟩, ?_, h⟩, ?_⟩
  · intro he
    rw [he, angle2_eq_abs_arg] at h
    simp at h
    linarith [Real.pi_pos]
  · rintro _ ⟨g, hg, hn, rfl⟩
    exact triangular_gap hg hn

/-- Signed permutation and determinant conditions really imply membership in SO(3). -/
theorem cubic_is_rotation {g : Mat} (hg : G3 g) :
    g ∈ Matrix.specialOrthogonalGroup Axis ℝ := by
  obtain ⟨hd, σ, s, hs, h⟩ := hg
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff' Axis ℝ]
  refine ⟨?_, hd⟩
  ext i j
  by_cases hij : i = j
  · subst j
    simp [Matrix.mul_apply, h, ← pow_two, hs]
  · simp [Matrix.mul_apply, h, ite_mul, hij, Ne.symm hij]

/-- At least two units of trace are lost, either by one negative sign
or by the two or more coordinates moved by a nontrivial permutation. -/
theorem cubic_trace {g : Mat} (hg : G3 g) (hne : g ≠ 1) : g.trace ≤ 1 := by
  obtain ⟨_, σ, s, hs, h⟩ := hg
  have upper (i : Axis) : g i i ≤ 1 := by
    rw [h]
    split
    · nlinarith [hs i]
    · norm_num
  suffices hdef : 2 ≤ ∑ i, (1 - g i i) by
    rw [Finset.sum_sub_distrib] at hdef
    have ht : (∑ _i : Axis, (1:ℝ)) = 3 := by simp [Axis]
    rw [ht] at hdef
    simp only [Matrix.trace, Matrix.diag_apply]
    linarith only [hdef]
  by_cases fixed : ∀ i, σ i = i
  · have neg : ∃ i, s i ≠ 1 := by
      by_contra! h1
      apply hne
      ext i j
      rw [h, fixed, h1, Matrix.one_apply]
    obtain ⟨k, hk⟩ := neg
    have hneg : s k = -1 := by
      have hp : (s k - 1) * (s k + 1) = 0 := by linarith only [hs k]
      linarith only [(mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hk)]
    have eq : 2 = 1 - g k k := by rw [h, fixed, hneg]; norm_num
    rw [eq]
    exact Finset.single_le_sum (f := fun i => 1 - g i i)
      (fun i _ => sub_nonneg.mpr (upper i)) (Finset.mem_univ k)
  · obtain ⟨k, hk⟩ := not_forall.mp fixed
    have hk' := σ.injective.ne hk
    have hm : (∑ i : Axis, ((if i = k then (1:ℝ) else 0) +
        (if i = σ k then 1 else 0))) = 2 := by
      rw [Finset.sum_add_distrib]
      simp
      norm_num
    rw [← hm]
    apply Finset.sum_le_sum
    intro i _
    by_cases hik : i = k
    · subst i
      simp [h, Ne.symm hk]
    by_cases hiσ : i = σ k
    · subst i
      simp [h, hk, hk'.symm]
    simp [hik, hiσ, upper i]

theorem cubic_gap {g : Mat} (hg : G3 g) (hne : g ≠ 1) :
    Real.pi / 2 ≤ angle3 g := by
  rw [angle3, Real.pi_div_two_le_arccos]
  linarith only [cubic_trace hg hne]

def quarterTurn : Mat := !![0,-1,0; 1,0,0; 0,0,1]

theorem quarterTurn_cubic : G3 quarterTurn := by
  refine ⟨by norm_num [quarterTurn, Matrix.det_fin_three],
    Equiv.swap 0 1, ![1,-1,1], ?_, ?_⟩
  · intro j
    fin_cases j <;> norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [quarterTurn, Equiv.swap_apply_def]

theorem cubic_least :
    IsLeast {a : ℝ | ∃ g : Mat, G3 g ∧ g ≠ 1 ∧ angle3 g = a} (Real.pi / 2) := by
  refine ⟨⟨quarterTurn, quarterTurn_cubic, ?_, ?_⟩, ?_⟩
  · intro h
    have he := congrArg (fun M : Mat => M 0 0) h
    norm_num [quarterTurn] at he
  · rw [angle3, Real.arccos_eq_pi_div_two]
    norm_num [quarterTurn, Matrix.trace, Fin.sum_univ_succ, Axis]
  · rintro _ ⟨g, hg, hn, rfl⟩
    exact cubic_gap hg hn

end CrystalLean.Angular
