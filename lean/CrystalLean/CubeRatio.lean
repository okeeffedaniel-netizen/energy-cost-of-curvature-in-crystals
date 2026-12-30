module
public import CrystalLean.SimilarityRatio
public import CrystalLean.BrickMeasure
public import CrystalLean.ThreeFamilies
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope
open MeasureTheory Set Shell
open scoped ENNReal RealInnerProductSpace

/-! The dilation factor of the unit cube is its side length. -/

def SimilarTo (M P : Set E) : Prop :=
  ∃ (o : E) (Q : E ≃ₗᵢ[ℝ] E) (s : ℝ), 0 < s ∧ (fun x : E => o + Q (s • x)) '' M = P

def IsBox (P : Set E) : Prop :=
  ∃ l : Fin 4 → ℝ, (∀ i, 0 < l i) ∧ SimilarTo (BoxGraph.brick l) P

def IsRegularCube (P : Set E) : Prop := SimilarTo (solidCube 4) P

variable {M P : Set E}

theorem SimilarTo.refl (M : Set E) : SimilarTo M M := by
  exact ⟨0,LinearIsometryEquiv.refl ℝ E,1,one_pos,by simp⟩

theorem SimilarTo.listed (h : SimilarTo M P) (hM : Model M) : Listed P := by
  obtain ⟨o,Q,s,hs,e⟩ := h
  exact ⟨M,o,Q,s,hM,hs,e⟩

theorem SimilarTo.ratio (h : SimilarTo M P) : volumeRatio P = volumeRatio M := by
  obtain ⟨o,Q,s,hs,rfl⟩ := h
  exact volumeRatio_similarity _ _ _ hs

theorem brick_ratio {l : Fin 4 → ℝ} (hl : ∀ i, 0 < l i) :
    volumeRatio (BoxGraph.brick l) = Ratios.boxRatio (l 0) (l 1) (l 2) (l 3) := by
  rw [volumeRatio,volume_brick_real hl,surface_brick_real hl]
  rfl

theorem IsRegularCube.ratio (h : IsRegularCube P) : volumeRatio P = 1/16 := by
  have h1 := (one_pos : (0:ℝ) < 1)
  rw [SimilarTo.ratio h]
  change volumeRatio (BoxGraph.brick (fun _ => 1)) = _
  rw [brick_ratio (fun _ => h1)]
  exact (Ratios.box_optimum h1 h1 h1 h1).2.mpr ⟨rfl,rfl,rfl⟩

theorem unit_dilate {a : ℝ} (ha : 0 < a) :
    (fun x : E => a • x) '' solidCube 4 = BoxGraph.brick (fun _ => a) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩ i
    change a * x i ∈ Icc (0:ℝ) a
    exact ⟨mul_nonneg ha.le (hx i).1, mul_le_of_le_one_right ha.le (hx i).2⟩
  · intro hy
    refine ⟨a⁻¹ • y,fun i => ?_,smul_inv_smul₀ ha.ne' y⟩
    change a⁻¹ * y i ∈ Icc (0:ℝ) 1
    exact ⟨mul_nonneg (by positivity) (hy i).1,(inv_mul_le_iff₀ ha).mpr (by
      rw [mul_one]; exact (hy i).2)⟩

theorem equal_sides_regular {a : ℝ} (ha : 0 < a)
    (h : SimilarTo (BoxGraph.brick (fun _ => a)) P) : IsRegularCube P := by
  obtain ⟨o,Q,s,hs,rfl⟩ := h
  refine ⟨o,Q,s*a,mul_pos hs ha,?_⟩
  rw [← unit_dilate ha,image_image]
  simp only [mul_smul]

theorem box_extremum {l : Fin 4 → ℝ} (hl : ∀ i, 0 < l i)
    (h : SimilarTo (BoxGraph.brick l) P) :
    volumeRatio P ≤ 1/16 ∧ (volumeRatio P = 1/16 ↔ IsRegularCube P) := by
  obtain ⟨hle,he⟩ := Ratios.box_optimum (hl 0) (hl 1) (hl 2) (hl 3)
  refine ⟨by rw [h.ratio,brick_ratio hl]; exact hle, ?_,IsRegularCube.ratio⟩
  intro heq
  rw [h.ratio,brick_ratio hl] at heq
  obtain ⟨h1,h2,h3⟩ := he.mp heq
  have e : l = fun _ => l 0 := by
    funext i
    fin_cases i
    · rfl
    · exact h1.symm
    · exact (h1.trans h2).symm
    · exact ((h1.trans h2).trans h3).symm
  refine equal_sides_regular (hl 0) ?_
  rwa [← e]

theorem greatest_box :
    IsGreatest (volumeRatio '' {P | IsBox P}) (1/16) := by
  have h : IsRegularCube (solidCube 4) := SimilarTo.refl _
  refine ⟨⟨solidCube 4,⟨fun _ => 1,fun _ => one_pos,h⟩,h.ratio⟩,?_⟩
  rintro _ ⟨P,⟨l,hl,h⟩,rfl⟩
  exact (box_extremum hl h).1

end CrystalLean.Classification.Polytope
end
