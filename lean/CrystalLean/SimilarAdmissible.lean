module
public import CrystalLean.SimilarityRatio
public import CrystalLean.ShellDilation

@[expose] public section
/-! # The similarity criterion of §11

For a body of finite positive area b the dilation with scale (A/b)^(1/3)
gives the prescribed surface area A. Invariance of the volume ratio
then converts the volume constraint
to an inequality involving only the original body. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell
open MeasureTheory Set
open scoped ENNReal

theorem volume_bound_iff (K : Body) {A v : ℝ} (hA : 0 < A)
    (ha : surface (K : Set V) = ENNReal.ofReal A) :
    ENNReal.ofReal v ≤ volume (K : Set V) ↔
      v / A ^ (4 / 3 : ℝ) ≤ volumeRatio (K : Set V) := by
  rw [volumeRatio, Ratios.eta, ha, ENNReal.toReal_ofReal hA.le,
    div_le_div_iff_of_pos_right (Real.rpow_pos_of_pos hA _),
    ENNReal.ofReal_le_iff_le_toReal K.isCompact.measure_lt_top.ne]

theorem similar_admissible_iff (P : Body) (hc : Convex ℝ (P : Set V))
    (hp : 0 < surface (P : Set V)) (hf : surface (P : Set V) < ⊤)
    {A v : ℝ} (hA : 0 < A) :
    (∃ (o : V) (Q : V ≃ₗᵢ[ℝ] V) (s : ℝ) (K : Body), 0 < s ∧
      (fun x : V => o + Q (s • x)) '' (P : Set V) = (K : Set V) ∧ admissible A v K) ↔
      v / A ^ (4 / 3 : ℝ) ≤ volumeRatio (P : Set V) := by
  constructor
  · rintro ⟨o,Q,s,K,hs,he,_,hv,ha⟩
    rw [← volumeRatio_similarity (P : Set V) o Q hs,he]
    exact (volume_bound_iff K hA ha).mp hv
  intro hv
  let b := (surface (P : Set V)).toReal
  have hb : 0 < b := ENNReal.toReal_pos hp.ne' hf.ne
  let s := (A / b) ^ ((3 : ℕ) : ℝ)⁻¹
  have hs : 0 < s := Real.rpow_pos_of_pos (div_pos hA hb) _
  have hscale : s ^ 3 * b = A := by
    rw [show s ^ 3 = A / b from Real.rpow_inv_natCast_pow (div_pos hA hb).le (by decide),
      div_mul_cancel₀ _ hb.ne']
  let Q := LinearIsometryEquiv.refl ℝ V
  let K := dilate 0 s P
  have he : (fun x : V => 0 + Q (s • x)) '' (P : Set V) = (K : Set V) := by
    rw [show (K : Set V) = _ from dilate_coe P 0 s]
    congr 1
    funext x
    simp [AffineMap.homothety_apply,Q]
  have ha : surface (K : Set V) = ENNReal.ofReal A := by
    rw [← he,surface_similarity _ _ _ hs, ← ENNReal.ofReal_pow hs.le,
      ← ENNReal.ofReal_toReal hf.ne, ← ENNReal.ofReal_mul (pow_nonneg hs.le _), hscale]
  refine ⟨0,Q,s,K,hs,he,hc.affine_image (AffineMap.homothety 0 s),?_,ha⟩
  rw [volume_bound_iff K hA ha, ← he, volumeRatio_similarity _ _ _ hs]
  exact hv

end CrystalLean.Shell
end
