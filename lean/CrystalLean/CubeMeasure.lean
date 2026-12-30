module
public import CrystalLean.CubeHausdorff
@[expose] public section
/-! The diameter-to-volume inequality implies equality of normalised Hausdorff
measure and Lebesgue volume on every three-dimensional Euclidean set. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace


theorem ball_cost (S : Set W3) (h : ediam S ≠ ⊤) :
    volume (closedBall (0 : W3) (diam S / 2)) =
      ENNReal.ofReal (Real.pi/6) * ediam S ^ (3:ℝ) := by
  have hd : ENNReal.ofReal (diam S) = ediam S := ENNReal.ofReal_toReal h
  rw [EuclideanSpace.volume_closedBall_fin_three,ENNReal.rpow_ofNat,← hd,
    ← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_pow diam_nonneg,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem measure_of_diameter_bound
    (iso : ∀ S : Set W3, IsCompact S → volume S ≤ volume (closedBall (0:W3) (diam S/2)))
    (T : Set W3) :
    ENNReal.ofReal (Real.pi/6) * (μH[3] : Measure W3) T = volume T := by
  let c := ENNReal.ofReal (Real.pi/6)
  have h₀ : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hh : c⁻¹ • (volume : Measure W3) ≤ μH[3] := by
    refine Measure.le_hausdorffMeasure _ _ 1 (by simp) ?_
    intro S hs
    have hf := (hs.trans_lt (by simp : (1:ℝ≥0∞) < ⊤)).ne
    have hc := (isBounded_iff_ediam_ne_top.mpr hf).isCompact_closure
    rw [smul_apply,smul_eq_mul,ENNReal.inv_mul_le_iff h₀ ENNReal.ofReal_ne_top]
    have hu := (measure_mono subset_closure).trans (iso _ hc)
    rwa [diam_closure,ball_cost S hf] at hu
  refine le_antisymm (hausdorff3_le_volume T) ?_
  have hy := hh T
  rwa [smul_apply,smul_eq_mul,ENNReal.inv_mul_le_iff h₀ ENNReal.ofReal_ne_top] at hy

end CrystalLean.Shell
end
