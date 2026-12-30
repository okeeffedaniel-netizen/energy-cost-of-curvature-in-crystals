module
public import CrystalLean.CubeRatio
public import CrystalLean.CubeArea
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope
open MeasureTheory Set Shell
open scoped ENNReal

/-! Relating the similarity class of the unit cube to the fixed-area
competitor of B4. Rotations and reflections are both allowed. -/

variable {P : Set E} {A : ℝ}

theorem regularCube_dilate (A : ℝ) :
    (regularCube A : Set V) = (fun x : E => cubeSide A • x) '' solidCube 4 := by
  rw [regularCube,dilate_coe]
  have e : ⇑(AffineMap.homothety (0 : V) (cubeSide A)) = (fun x : E => cubeSide A • x) := by
    funext x
    simp [AffineMap.homothety_apply]
  exact congrArg (fun f : E → E => f '' solidCube 4) e

/-- The measured surface area determines the similarity scale uniquely. -/
theorem cube_congruence (hA : 0 < A) (ha : surface P = ENNReal.ofReal A)
    (hc : IsRegularCube P) :
    ∃ (o : E) (Q : E ≃ₗᵢ[ℝ] E), (fun x => o + Q x) '' (regularCube A : Set V) = P := by
  obtain ⟨o,Q,s,hs,rfl⟩ := hc
  rw [surface_similarity _ _ _ hs,surface_solidCube] at ha
  have ht := congrArg ENNReal.toReal ha
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hs.le,
    ENNReal.toReal_ofReal hA.le] at ht
  norm_num at ht
  have he : cubeSide A = s := by
    apply (pow_left_inj₀ (cubeSide_pos hA).le hs.le (by decide : (3:ℕ) ≠ 0)).mp
    rw [cubeSide_pow hA]
    linarith
  refine ⟨o,Q,?_⟩
  rw [regularCube_dilate,he,image_image]

theorem cube_congruence_iff (hA : 0 < A) :
    (∃ (o : E) (Q : E ≃ₗᵢ[ℝ] E), (fun x => o + Q x) '' (regularCube A : Set V) = P) ↔
      surface P = ENNReal.ofReal A ∧ IsRegularCube P := by
  refine ⟨?_,fun h => cube_congruence hA h.1 h.2⟩
  rintro ⟨o,Q,rfl⟩
  constructor
  · simpa [regularCube_area hA] using
      surface_similarity (regularCube A : Set V) o Q (show (0:ℝ) < 1 from one_pos)
  · refine ⟨o,Q,cubeSide A,cubeSide_pos hA,?_⟩
    rw [regularCube_dilate,image_image]

theorem IsRegularCube.volume_of_area (hc : IsRegularCube P) (hA : 0 < A)
    (ha : surface P = ENNReal.ofReal A) :
    volume P = ENNReal.ofReal (A ^ (4/3 : ℝ) / 16) := by
  obtain ⟨o,Q,rfl⟩ := cube_congruence hA ha hc
  simpa [regularCube_volume hA] using
    volume_similarity (regularCube A : Set V) o Q (show (0:ℝ) < 1 from one_pos)

end CrystalLean.Classification.Polytope
end
