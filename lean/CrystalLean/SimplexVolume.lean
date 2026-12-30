module
public import CrystalLean.SimplexModelHull
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
/-! # Volume of the coordinate simplex

Cutting at first coordinate `t` gives a simplex with bound `r - t`. Fubini and
integration of a power give the exact formula in every finite dimension. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open MeasureTheory Set
open scoped ENNReal

namespace StandardSimplex

def region (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

private def simplex (n : ℕ) (r : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ r}

private theorem meas (n : ℕ) (r : ℝ) : MeasurableSet (simplex n r) := by
  unfold simplex
  rw [ofPred_and, ofPred_forall]
  exact (isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))).measurableSet.inter
    (isClosed_le (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const).measurableSet

theorem measurable (n : ℕ) : MeasurableSet (region n) :=
  (PiLp.volume_preserving_ofLp (Fin n)).measurable (meas n 1)

private theorem integral_step (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (∫⁻ t in Icc 0 r, ENNReal.ofReal ((r - t) ^ n / n.factorial)) =
      ENNReal.ofReal (r ^ (n+1) / (n+1).factorial) := by
  have hc : Continuous (fun t : ℝ => (r - t) ^ n / (n.factorial : ℝ)) := by fun_prop
  have hn : 0 ≤ᵐ[volume.restrict (Icc 0 r)]
      (fun t : ℝ => (r - t) ^ n / (n.factorial : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact div_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _) (by positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc) hn,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ n),
    sub_self, sub_zero, integral_pow, zero_pow (Nat.succ_ne_zero n),
    sub_zero, div_div, Nat.factorial_succ]
  simp

private theorem vol (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    volume (simplex n r) = ENNReal.ofReal (r ^ n / n.factorial) := by
  induction n generalizing r with
  | zero =>
    have h : simplex 0 r = univ := by ext x; simp [simplex,hr]
    rw [h, volume_pi, Measure.pi_empty_univ]
    simp
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
    have hp : MeasurePreserving e :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm _
    rw [← hp.measure_preimage (meas (n+1) r).nullMeasurableSet]
    change (volume.prod volume) (e ⁻¹' simplex (n+1) r) = _
    rw [Measure.prod_apply (hp.measurable (meas (n+1) r)), ← integral_step n hr,
      ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr (fun t => ?_)
    have hslice : Prod.mk t ⁻¹' (e ⁻¹' simplex (n+1) r) =
        {x | 0 ≤ t ∧ x ∈ simplex n (r-t)} := by
      ext x
      simp [simplex, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.forall_fin_succ, Fin.sum_univ_succ, and_assoc, le_sub_iff_add_le']
    rw [hslice]
    by_cases ht : t ∈ Icc 0 r
    · rw [indicator_of_mem ht]
      simpa [ht.1] using ih (sub_nonneg.mpr ht.2)
    · rw [indicator_of_notMem ht]
      have he : {x | 0 ≤ t ∧ x ∈ simplex n (r-t)} = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro x ⟨ht0, hx, hs⟩
        exact ht ⟨ht0, sub_nonneg.mp ((Finset.sum_nonneg (fun i _ => hx i)).trans hs)⟩
      rw [he, measure_empty]

theorem volume_region (n : ℕ) : volume (region n) = 1 / (n.factorial : ℝ≥0∞) := by
  change volume (WithLp.ofLp ⁻¹' simplex n 1 : Set (EuclideanSpace ℝ (Fin n))) = _
  rw [(PiLp.volume_preserving_ofLp (Fin n)).measure_preimage (meas n 1).nullMeasurableSet,
      vol n zero_le_one, one_pow, ENNReal.ofReal_div_of_pos (by positivity)]
  simp

theorem volume_two : volume (region 2) = 1 / 2 := by
  norm_num [volume_region, Nat.factorial]

theorem volume_three : volume (region 3) = 1 / 6 := by
  norm_num [volume_region, Nat.factorial]

theorem volume_four : volume (region 4) = 1 / 24 := by
  norm_num [volume_region, Nat.factorial]

end StandardSimplex

theorem SimplexModelHull.volume_region : volume SimplexModelHull.region = 1 / 24 :=
  StandardSimplex.volume_four

end CrystalLean.Classification
end
