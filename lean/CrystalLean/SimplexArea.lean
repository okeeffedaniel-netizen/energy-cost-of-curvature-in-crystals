module
public import CrystalLean.SimplexCharts
public import CrystalLean.FacetArea

@[expose] public section
/-! # Surface area of the four-simplex in Proposition 11.1

Four coordinate facets have three-volume 1/6 each. The slanted facet
has twice this measure by the determinant computation in its triad.
Their overlaps have zero three-dimensional Hausdorff measure. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.SimplexModelHull
open MeasureTheory Set SimplexTriads CrystalLean.Shell
open scoped ENNReal RealInnerProductSpace

theorem coordinate_area (i : Fin 4) :
    area3 (patch region (normal (some i)) (bound (some i))) = 1 / 6 := by
  rw [patch, coordinate_patch, area3_image _ (faceMap_isometry i 0),
    StandardSimplex.volume_three]

theorem slant_area :
    area3 (patch region (normal none) (bound none)) = 2 * (1 / 6) := by
  obtain ⟨f,hf,e⟩ := slant_chart
  rw [patch, slant_patch, e, image_comp, area3_image f hf, slant_volume,
    StandardSimplex.volume_three]

theorem surface_region : surface region = 1 := by
  rw [surface_halfspaces region_halfspaces normal_unit strict_point normal_injective,
    Fintype.sum_option, slant_area]
  simp only [coordinate_area, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, ← add_mul, one_div]
  rw [show (2 : ℝ≥0∞) + 4 = 6 by norm_num, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

end CrystalLean.Classification.SimplexModelHull
end

