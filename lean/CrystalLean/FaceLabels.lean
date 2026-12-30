module
public import CrystalLean.PathClassification
@[expose] public section

/-! # Graph labels of the measured stars

The four-ray Gram census and the five-ray valence equality rule out
long rotations. Consequently each graph label gives the actual deficit
of its edge, including when the label arises from the last branch in
the definition of `fromAngle`. -/

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope
open scoped RealInnerProductSpace
open Set CornerCases FamilyGraph ModelUnfolding SimpleVertex CrystalLean.Census
variable {P : Set E} {F : Frames P} {t : Turns P}

theorem Measured.stars (he : Measured F t) (h : FiniteHull P)
    (hi : (interior P).Nonempty) (sy : SymmetricTurns t) (ha : FacetAxes t) :
    (h.graph (edgeLabel t) sy.labels).Stars := by
  intro v
  obtain ⟨n,g,s⟩ := Ordered.exists_ordered h t v
  have low := s.lower h hi
  have high := (s.valence h hi he).1
  have axes := ha.supported h hi v g s
  rcases (show n = 4 ∨ n = 5 by omega) with rfl | rfl
  · left
    apply s.direct_four h hi sy axes
    intro i
    rw [s.actual_deficit h hi,(he v (g i) (s.edge i)).1]
  · obtain ⟨ht,hs⟩ := s.sharp_five h hi he
    exact .inr (s.direct_five h hi sy axes ht hs)

private theorem four_labels (he : Measured F t) (h : FiniteHull P)
    (hi : (interior P).Nonempty) (ha : FacetAxes t)
    {v : Vertex P} {g : Fin 4 → Vertex P} (s : Ordered t v g) (i : Fin 4) :
    ∃ k : Label, beta (t v (g i)) = k.deficit := by
  have hl := h.four_independent hi v g _ s.cover s.aligned
  have hs : Monotone fun i => ‖(scaled t v ∘ g) i‖^2 := by
    intro i j hij
    simp only [Function.comp_apply, scaled_sq t (s.edge i), scaled_sq t (s.edge j)]
    exact_mod_cast sq_mono (s.sorted hij)
  have hc := (ha.supported h hi v g s).four hl
  have hd (j : Fin 4) : ∃ d : ℤ, ‖(scaled t v ∘ g) j‖^2 = (d:ℝ) ∧
      Allowed d (defects (scaled t v ∘ g) j) := by
    refine ⟨_,scaled_sq t (s.edge j),?_⟩
    rw [s.actual_deficit h hi,← (he v (g j) (s.edge j)).1]
    exact permitted _
  obtain ⟨M,_,hf,ht⟩ := recognize_charts hl hs hc hd
  refine ⟨label M i,?_⟩
  rw [(he v (g i) (s.edge i)).1,← s.actual_deficit h hi,← ht i,ticks_eq hf i,count_mul]

theorem Measured.edge_deficit (he : Measured F t) (h : FiniteHull P)
    (hi : (interior P).Nonempty) (ha : FacetAxes t) (v w : Vertex P) (e : Edge P v w) :
    edgeDeficit v w = (edgeLabel t v w).deficit := by
  suffices ∃ k : Label, beta (t v w) = k.deficit by
    obtain ⟨k,hk⟩ := this
    rw [← (he v w e).1,edgeLabel,hk,from_deficit]
  obtain ⟨n,g,s⟩ := Ordered.exists_ordered h t v
  obtain ⟨i,rfl⟩ := s.cover w e
  have low := s.lower h hi
  obtain ⟨high,hfive⟩ := s.valence h hi he
  rcases (show n = 4 ∨ n = 5 by omega) with rfl | rfl
  · exact four_labels he h hi ha s i
  · rcases (hfive rfl).1 i with ht | ht
    · exact ⟨.A,by rw [ht]; norm_num [beta,units,Label.deficit]; ring⟩
    · exact ⟨.C,by rw [ht]; norm_num [beta,units,Label.deficit]; ring⟩

end CrystalLean.Classification.Polytope
end
