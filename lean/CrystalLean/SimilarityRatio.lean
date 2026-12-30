module
public import CrystalLean.Ratios
public import CrystalLean.ShellScale
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
open scoped Pointwise

/-! Similarity laws for four-dimensional Lebesgue volume
and normalized three-dimensional Hausdorff measure of the frontier. -/

def volumeRatio (P : Set V) : ℝ := Ratios.eta (volume P).toReal (surface P).toReal

theorem volume_similarity (P : Set V) (o : V) (Q : V ≃ₗᵢ[ℝ] V) {s : ℝ} (hs : 0 < s) :
    volume ((fun x => o + Q (s • x)) '' P) = ENNReal.ofReal s ^ 4 * volume P := by
  have ht (K : Set V) : volume ((fun x => o + x) '' K) = volume K := by
    rw [show (fun x => o + x) '' K = (fun x => -o + x) ⁻¹' K by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        simpa using hy
      · intro h
        exact ⟨-o + x,h,by simp⟩]
    exact measure_preimage_add volume (-o) K
  have hq (K : Set V) : volume (Q '' K) = volume K := by
    rw [show Q '' K = Q.symm ⁻¹' K by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        simpa using hy
      · intro h
        exact ⟨Q.symm x,h,Q.apply_symm_apply x⟩]
    exact Q.symm.measurePreserving.measure_preimage_emb Q.symm.toHomeomorph.measurableEmbedding K
  have e : (fun x => o + Q (s • x)) '' P = (fun x => o + x) '' (Q '' (s • P)) := by
    change _ = (fun x => o + x) '' (Q '' ((fun x : V => s • x) '' P))
    rw [image_image,image_image]
  rw [e,ht,hq,Measure.addHaar_smul_of_nonneg volume hs.le,
    show Module.finrank ℝ V = 4 by simp [V],ENNReal.ofReal_pow hs.le]

theorem surface_similarity (P : Set V) (o : V) (Q : V ≃ₗᵢ[ℝ] V) {s : ℝ} (hs : 0 < s) :
    surface ((fun x => o + Q (s • x)) '' P) = ENNReal.ofReal s ^ 3 * surface P := by
  have e : (fun x => o + Q (s • x)) '' P =
      (fun x => o + x) '' (Q '' (AffineMap.homothety (0 : V) s '' P)) := by
    rw [image_image,image_image]
    simp [AffineMap.homothety_apply]
  rw [e,surface_translate,show surface (Q '' (AffineMap.homothety (0 : V) s '' P)) = _
    from surface_isometry _ Q.toIsometryEquiv,surface_scale _ _ hs]

theorem volumeRatio_similarity (P : Set V) (o : V) (Q : V ≃ₗᵢ[ℝ] V) {s : ℝ} (hs : 0 < s) :
    volumeRatio ((fun x => o + Q (s • x)) '' P) = volumeRatio P := by
  rw [volumeRatio,volumeRatio,volume_similarity _ _ _ hs,surface_similarity _ _ _ hs,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hs.le]
  rcases (surface P).toReal_nonneg.eq_or_lt with h|h
  · simp [Ratios.eta,← h]
  exact Ratios.eta_scale _ h hs

end CrystalLean.Shell
end

