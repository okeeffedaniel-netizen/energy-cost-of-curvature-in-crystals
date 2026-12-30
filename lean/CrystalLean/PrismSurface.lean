module
public import CrystalLean.PrismVolume
public import CrystalLean.PrismEmbedding
public import CrystalLean.FacetArea

@[expose] public section
/-! # The three-dimensional surface measure of the disphenoid prism -/

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.PrismModelHull
open MeasureTheory PrismTriads CrystalLean.Shell
open scoped ENNReal

theorem area3_patch {L : ℝ} (hL : 0 ≤ L) (i : Fin 6) :
    area3 (patch (region L) (normal i) (offset L i)) =
      ENNReal.ofReal (if i.val < 4 then Real.sqrt 2 * L / 4 else 1/12) := by
  rw [patch, ← embed_image hL i, area3_image _ (embed_isometry _ _),parameter]
  split
  · exact volume_side hL
  · exact volume_base

theorem surface_region {L : ℝ} (hL : 0 < L) :
    surface (region L) = ENNReal.ofReal (1/6 + Real.sqrt 2 * L) := by
  rw [surface_halfspaces (region_halfspaces L) normal_unit (strict_point hL) normal_injective]
  simp_rw [area3_patch hL.le]
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · congr 1
    norm_num [Fin.sum_univ_succ]
    ring
  · intro i _
    split <;> positivity

end CrystalLean.Classification.PrismModelHull
end
