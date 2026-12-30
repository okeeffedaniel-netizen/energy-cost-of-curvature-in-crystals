module
public import CrystalLean.ClassificationLinks
public import CrystalLean.EdgeCircuits
public import CrystalLean.FiveShort

@[expose] public section
/-! Classification using bounds on the actual measured stars. The
four-ray and five-ray constructors here take only their local data,
without a degree variable or fibre counts. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope
open scoped RealInnerProductSpace
open Set CornerCases FamilyGraph ModelUnfolding Real SimpleVertex CrystalLean.Census
variable {P : Set E}

namespace Ordered
variable {t : Turns P} {v : Vertex P}

/-- Package the four-ray census using the actual openings at this vertex. -/
theorem direct_four (h : FiniteHull P) (hi : (interior P).Nonempty)
    (sy : SymmetricTurns t) {g : Fin 4 → Vertex P} (s : Ordered t v g)
    (axes : SupportedAxes (scaled t v ∘ g))
    (measured : ∀ i, defects (scaled t v ∘ g) i = beta (t v (g i))) :
    Nonempty ((h.graph (edgeLabel t) sy.labels).FourStar v) := by
  have hl := h.four_independent hi v g _ s.cover s.aligned
  have hs : Monotone fun i => ‖(scaled t v ∘ g) i‖^2 := by
    intro i j hij
    simp only [Function.comp_apply, scaled_sq t (s.edge i), scaled_sq t (s.edge j)]
    exact_mod_cast sq_mono (s.sorted hij)
  obtain ⟨M,hr,ha⟩ := gram_of_charts hl hs (axes.four hl)
  refine ⟨g,s.inj,?_,_,s.aligned,hl,M,ha,hr,?_,?_⟩
  · rintro w ⟨_,e,_⟩
    exact s.cover w e
  · intro i
    have he := hr i i
    rw [real_inner_self_eq_norm_sq,Function.comp_apply,scaled_sq t (s.edge i),
      Int.cast_inj] at he
    rw [← he,measured]
    apply permitted
  · intro i k e
    refine ⟨s.edge i,?_⟩
    rw [measured] at e
    rw [edgeLabel,e,from_deficit]

/-- Package a five-ray star from its ordered types and cofacial angle
bounds. No fibre or degree certificate is needed. -/
theorem direct_five (h : FiniteHull P) (hi : (interior P).Nonempty)
    (sy : SymmetricTurns t) {g : Fin 5 → Vertex P} (s : Ordered t v g)
    (axes : SupportedAxes (scaled t v ∘ g))
    (ht : t v ∘ g = ![0,0,4,4,4]) (short : Short (scaled t v ∘ g)) :
    Nonempty ((h.graph (edgeLabel t) sy.labels).FiveStar v) := by
  let G := h.graph (edgeLabel t) sy.labels
  have ha (i : Fin 5) (hi : i < 2) : t v (g i) = 0 := by
    change (t v ∘ g) i = 0
    rw [ht]
    fin_cases i <;> first | rfl | revert hi; decide +kernel
  have hc (i : Fin 5) (hi : 2 ≤ i) : t v (g i) = 4 := by
    change (t v ∘ g) i = 4
    rw [ht]
    fin_cases i <;> first | rfl | revert hi; decide +kernel
  have he : G.fiveRays v g = scaled t v ∘ g := by
    funext i
    change ((if i < 2 then 1 else √3) / ‖(g i:E)-v‖) • ((g i:E)-v) = scaled t v (g i)
    unfold scaled scale
    split
    · rename_i hi
      rw [ha i hi]; norm_num [sq]
    · rename_i hi
      rw [hc i (le_of_not_gt hi)]; norm_num [sq]
  have hx := five_exposed v g _ s.inj s.edge s.aligned
  refine ⟨g,s.inj,?_,?_,?_,?_,?_,?_⟩
  · rintro w ⟨_,e,_⟩
    exact s.cover w e
  · intro i hi
    refine ⟨s.edge i,?_⟩
    rw [edgeLabel,ha i hi,show beta 0 = Label.A.deficit by norm_num [beta,units,Label.deficit]; ring,
      from_deficit]
  · intro i hi
    refine ⟨s.edge i,?_⟩
    rw [edgeLabel,hc i hi,show beta 4 = Label.C.deficit by norm_num [beta,units,Label.deficit]; ring,
      from_deficit]
  · rw [he]; exact h.span_rays hi v g _ s.cover s.aligned
  · rw [he]; exact hx
  · rw [he]
    refine axes.five hx ?_ ?_ short
    · intro i hi
      rw [Function.comp_apply,norm_scaled t (s.edge i),ha i hi]; norm_num [sq]
    · intro i hi
      rw [Function.comp_apply,norm_scaled t (s.edge i),hc i hi]; norm_num [sq]

end Ordered

/-- The only local inputs beyond the measured frame data are an upper
bound on the valence and the five-ray alternatives. -/
theorem Frames.direct_listed (F : Frames P) (h : FiniteHull P) (hi : (interior P).Nonempty)
    (upper : ∀ t : Turns P, Measured F t → ∀ v {n : ℕ} (g : Fin n → Vertex P),
      Ordered t v g → n ≤ 5)
    (five : ∀ t : Turns P, Measured F t → ∀ v (g : Fin 5 → Vertex P),
      Ordered t v g → t v ∘ g = ![0,0,4,4,4] ∧ Short (scaled t v ∘ g)) : Listed P := by
  obtain ⟨t,he,sy,ha⟩ := F.turns h hi (h.edgeFans hi).meridians
  apply h.listed_of_stars (edgeLabel t) sy.labels (hi.mono interior_subset)
  intro v
  obtain ⟨n,g,s⟩ := Ordered.exists_ordered h t v
  have low := s.lower h hi
  have high := upper t he v g s
  rcases (show n = 4 ∨ n = 5 by omega) with rfl | rfl
  · left
    apply s.direct_four h hi sy (ha.supported h hi v g s)
    intro i
    rw [s.actual_deficit h hi,(he v (g i) (s.edge i)).1]
  · obtain ⟨ht,hs⟩ := five t he v g s
    exact .inr (s.direct_five h hi sy (ha.supported h hi v g s) ht hs)

end CrystalLean.Classification.Polytope
end
