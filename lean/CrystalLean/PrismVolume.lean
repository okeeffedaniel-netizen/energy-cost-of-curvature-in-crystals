module
public import CrystalLean.PrismCoordinates
public import CrystalLean.SimplexVolume

@[expose] public section
/-! # Exact volumes for the disphenoid prism and its six parameter regions -/

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.PrismModelHull
open Set MeasureTheory
open scoped ENNReal

theorem volume_base : volume base = ENNReal.ofReal (1/12) := by
  rw [base_formula]
  change _ * volume (StandardSimplex.region 3) = _
  rw [StandardSimplex.volume_three,
    show (1/6 : ℝ≥0∞) = ENNReal.ofReal (1/6) by
      rw [ENNReal.ofReal_div_of_pos (by positivity)]; norm_num,
    ← ENNReal.ofReal_mul (by positivity)]
  norm_num

theorem volume_region {L : ℝ} (hL : 0 ≤ L) :
    volume (region L) = ENNReal.ofReal (L/12) := by
  rw [prism_product,volume_base,← ENNReal.ofReal_mul hL]
  congr 1
  ring

theorem volume_triangle : volume triangle = ENNReal.ofReal (Real.sqrt 2 / 4) := by
  rw [triangle_formula]
  change _ * volume (StandardSimplex.region 2) = _
  rw [StandardSimplex.volume_two,
    show (1/2 : ℝ≥0∞) = ENNReal.ofReal (1/2) by
      rw [ENNReal.ofReal_div_of_pos (by positivity)]; norm_num,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem volume_side {L : ℝ} (hL : 0 ≤ L) :
    volume (side L) = ENNReal.ofReal (Real.sqrt 2 * L / 4) := by
  rw [side_product,volume_triangle,← ENNReal.ofReal_mul hL]
  congr 1
  ring

end CrystalLean.Classification.PrismModelHull
end
