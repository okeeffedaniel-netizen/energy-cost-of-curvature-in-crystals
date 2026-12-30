module
public import CrystalLean.ShellModel

@[expose] public section
/-! §22.4. Surface under translations and positive homotheties. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

theorem surface_isometry (K : Set V) (e : V ≃ᵢ V) :
    surface (e '' K) = surface K := by
  have h : e '' frontier K = frontier (e '' K) := e.toHomeomorph.image_frontier _
  rw [surface,surface,← h,e.hausdorffMeasure_image]

theorem surface_translate (K : Set V) (v : V) :
    surface ((fun x => v+x) '' K) = surface K :=
  surface_isometry K (IsometryEquiv.addLeft v)

theorem frontier_homothety (K : Set V) (c : V) {a : ℝ} (ha : a ≠ 0) :
    frontier (AffineMap.homothety c a '' K) = AffineMap.homothety c a '' frontier K := by
  let e : V ≃ₜ V :=
    { toFun := AffineMap.homothety c a
      invFun := AffineMap.homothety c a⁻¹
      left_inv := fun x => by simp [← AffineMap.comp_apply, ← AffineMap.homothety_mul,ha]
      right_inv := fun x => by simp [← AffineMap.comp_apply, ← AffineMap.homothety_mul,ha]
      continuous_toFun := AffineMap.homothety_continuous c a
      continuous_invFun := AffineMap.homothety_continuous c a⁻¹ }
  exact (e.image_frontier K).symm

theorem surface_scale (K : Set V) (c : V) {a : ℝ} (ha : 0 < a) :
    surface (AffineMap.homothety c a '' K) = ENNReal.ofReal a ^ 3 * surface K := by
  have h₁ : (‖a‖₊ : ℝ≥0∞) = ENNReal.ofReal a := by
    exact (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg a)).symm.trans
      (congrArg ENNReal.ofReal ((Real.norm_eq_abs _).trans (abs_of_pos ha)))
  have h₂ : ‖a‖₊ ^ (3:ℝ) = ‖a‖₊ ^ (3:ℕ) := by
    simp
  rw [surface, surface, frontier_homothety K c ha.ne',
    hausdorffMeasure_homothety_image (by norm_num) c ha.ne',h₂,ENNReal.smul_def,
    smul_eq_mul,ENNReal.coe_pow,h₁,mul_left_comm]

end CrystalLean.Shell
end
