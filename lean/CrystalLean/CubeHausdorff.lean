module

public import CrystalLean.ShellModel
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

abbrev W3 := EuclideanSpace ℝ (Fin 3)

/-!
Hausdorff normalization for flat three-dimensional faces in §22.
The Besicovitch theorem gives a countable cover of the entire set by
arbitrarily small balls, with total volume at most its volume plus ε.
This proves the upper bound needed for a rescaled cube without assuming
an isodiametric inequality.
-/

/-- Normalized cost of a closed ball in dimension three. -/
theorem normalized_cost_ball_le (x : W3) (r : ℝ) :
    ENNReal.ofReal (Real.pi/6) * ediam (closedBall x r) ^ (3 : ℝ) ≤
    volume (closedBall x r) := by
  rw [EuclideanSpace.volume_closedBall_fin_three, ENNReal.rpow_ofNat]
  have hc : ENNReal.ofReal (Real.pi * 4 / 3) =
      ENNReal.ofReal (Real.pi/6) * 2^3 := by
    rw [show Real.pi * 4 / 3 = Real.pi/6 * 2^3 by ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
    norm_num
  calc
    _ ≤ ENNReal.ofReal (Real.pi/6) * (2 * ENNReal.ofReal r)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bot_le ediam_closedBall_le 3) bot_le
    _ = _ := by rw [hc, mul_pow, ← mul_assoc, mul_comm]

/-- The fixed-scale Hausdorff outer measure is bounded by normalized volume. -/
theorem hausdorff3_pre_le (S : Set W3) {d : ℝ≥0∞} (hd : 0 < d) :
    ENNReal.ofReal (Real.pi/6) *
      OuterMeasure.mkMetric'.pre (fun T : Set W3 => ediam T ^ (3:ℝ)) d S ≤ volume S := by
  obtain ⟨a, -, ha, had⟩ := ENNReal.lt_iff_exists_real_btwn.mp hd
  have ha' := ENNReal.ofReal_pos.mp ha
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hf : ∀ _x ∈ S, ∀ δ > (0:ℝ), (Ioo 0 (a/2) ∩ Ioo 0 δ).Nonempty := by
    intro _ _ δ hδ
    obtain ⟨r,hr,h⟩ := exists_between (lt_min (by positivity : 0 < a/2) hδ)
    exact ⟨r, ⟨hr,(lt_min_iff.mp h).1⟩, hr, (lt_min_iff.mp h).2⟩
  obtain ⟨t,r,ht,_,hr,hcov,hsum⟩ :=
    Besicovitch.exists_closedBall_covering_tsum_measure_le volume
      (show (ε : ℝ≥0∞) ≠ 0 from by positivity) (fun _ => Ioo 0 (a/2)) S hf
  let μ := OuterMeasure.mkMetric'.pre (fun T : Set W3 => ediam T ^ (3:ℝ)) d
  have hb (x : t) : ediam (closedBall (x:W3) (r x)) ≤ d := by
    have hlt := (hr x x.property).2
    calc
      _ ≤ 2 * ENNReal.ofReal (r x) := ediam_closedBall_le
      _ = ENNReal.ofReal (2 * r x) := by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
      _ ≤ ENNReal.ofReal a := ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ d := had.le
  have hm := (measure_mono hcov).trans (measure_biUnion_le μ ht (fun x => closedBall x (r x)))
  apply (mul_le_mul_of_nonneg_left hm (show 0 ≤ ENNReal.ofReal (Real.pi/6) from bot_le)).trans
  rw [← ENNReal.tsum_mul_left]
  apply le_trans _ hsum
  refine tsum_le_tsum fun x => ?_
  exact (mul_le_mul_of_nonneg_left
    (OuterMeasure.mkMetric'.pre_le (m := fun T : Set W3 => ediam T ^ (3:ℝ)) (hb x))
    bot_le).trans (normalized_cost_ball_le x (r x))

/-- The bound holds even for nonmeasurable sets. -/
theorem hausdorff3_le_volume (S : Set W3) :
    ENNReal.ofReal (Real.pi/6) * (μH[3] : Measure W3) S ≤ volume S := by
  unfold Measure.hausdorffMeasure
  rw [← OuterMeasure.coe_mkMetric]
  simp only [OuterMeasure.mkMetric, OuterMeasure.mkMetric', OuterMeasure.iSup_apply,
    ENNReal.mul_iSup]
  exact iSup₂_le fun _ hd => hausdorff3_pre_le S hd

theorem hausdorff3_le (S : Set W3) (_hc : IsCompact S) :
    ENNReal.ofReal (Real.pi/6) * (μH[3] : Measure W3) S ≤ volume S :=
  hausdorff3_le_volume S

end CrystalLean.Shell
end
