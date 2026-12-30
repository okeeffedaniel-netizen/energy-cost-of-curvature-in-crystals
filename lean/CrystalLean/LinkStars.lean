module
public import CrystalLean.OrderedRays
public import CrystalLean.PolyClassification
public import CrystalLean.SupportedAxes
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace
open Set

open CornerCases FamilyGraph
namespace Polytope
variable {P : Set E}

open Real SimpleVertex CrystalLean.Census

def SymmetricTurns (t : Turns P) :=
  ∀ v w, Edge P v w → beta (t v w) = beta (t w v)

theorem SymmetricTurns.labels {t : Turns P} (sy : SymmetricTurns t) :
    ∀ v w, Edge P v w → edgeLabel t v w = edgeLabel t w v :=
  fun v w e => congrArg fromAngle (sy v w e)

/-- The link inputs still needed from the geometry of compatibility.
The degree and local-degree bounds are required before knowing the
number of incident edges. No graph, polygon or vertex shape is supplied. -/
structure LinkData (t : Turns P) : Prop where
  sym : SymmetricTurns t
  count : ∀ v {n : ℕ} (g : Fin n → Vertex P), Ordered t v g → LinkCount (t v ∘ g)
  axes : ∀ v {n : ℕ} (g : Fin n → Vertex P), Ordered t v g → SupportedAxes (scaled t v ∘ g)
  simple : ∀ v (g : Fin 4 → Vertex P), Ordered t v g →
    ∀ i, defects (scaled t v ∘ g) i = beta (t v (g i))
  short : ∀ v (g : Fin 5 → Vertex P), Ordered t v g → Short (scaled t v ∘ g)

namespace LinkData
variable {t : Turns P} (d : LinkData t) (h : FiniteHull P) (hi : (interior P).Nonempty)
include hi

theorem four (v : Vertex P) (g : Fin 4 → Vertex P) (s : Ordered t v g) :
    Nonempty ((h.graph (edgeLabel t) d.sym.labels).FourStar v) := by
  have hl := h.four_independent hi v g _ s.cover s.aligned
  have hs : Monotone fun i => ‖(scaled t v ∘ g) i‖^2 := by
    intro i j hij
    simp only [Function.comp_apply, scaled_sq t (s.edge i), scaled_sq t (s.edge j)]
    exact_mod_cast sq_mono (s.sorted hij)
  obtain ⟨M,hr,ha⟩ := gram_of_charts hl hs ((d.axes v g s).four hl)
  refine ⟨g,s.inj,?_,_,s.aligned,hl,M,ha,hr,?_,?_⟩
  · rintro w ⟨_,e,_⟩
    exact s.cover w e
  · intro i
    have he := hr i i
    rw [real_inner_self_eq_norm_sq,Function.comp_apply,scaled_sq t (s.edge i),
      Int.cast_inj] at he
    rw [← he,d.simple v g s]
    apply permitted
  · intro i k e
    refine ⟨s.edge i,?_⟩
    rw [d.simple v g s] at e
    rw [edgeLabel,e,from_deficit]

theorem five (v : Vertex P) (g : Fin 5 → Vertex P) (s : Ordered t v g) :
    Nonempty ((h.graph (edgeLabel t) d.sym.labels).FiveStar v) := by
  let G := h.graph (edgeLabel t) d.sym.labels
  have ht := (d.count v g s).five s.sorted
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
    refine (d.axes v g s).five hx ?_ ?_ (d.short v g s)
    · intro i hi
      rw [Function.comp_apply,norm_scaled t (s.edge i),ha i hi]; norm_num [sq]
    · intro i hi
      rw [Function.comp_apply,norm_scaled t (s.edge i),hc i hi]; norm_num [sq]

theorem stars : (h.graph (edgeLabel t) d.sym.labels).Stars := by
  intro v
  obtain ⟨n,g,s⟩ := Ordered.exists_ordered h t v
  rcases (d.count v g s).cases (s.lower h hi) with rfl|rfl
  · exact Or.inl (d.four h hi v g s)
  · exact Or.inr (d.five h hi v g s)

include d h in
theorem listed : Listed P :=
  h.listed_of_stars (edgeLabel t) d.sym.labels
    (hi.mono interior_subset) (d.stars h hi)

end LinkData

end Polytope

end CrystalLean.Classification
end

