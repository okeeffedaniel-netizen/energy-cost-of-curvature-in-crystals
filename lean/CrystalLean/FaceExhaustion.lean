module
public import CrystalLean.PolygonDegree
public import CrystalLean.PolyCycle

@[expose] public section
/-! # Exhausting all two-faces of a nonobtuse vertex set

At any vertex of the polygon its two incident edges generate a cone
containing the polygon. Any fourth extreme point in that cone must be
the opposite corner of a rectangle, and is therefore unique. The final
result gives the entire exposed face as a convex hull and lifts each
of its sides to an edge of the ambient finite hull. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope
open Set
open scoped RealInnerProductSpace

variable {P S : Set E}

theorem FiniteHull.exposed_face (h : FiniteHull P) (he : IsExposed ℝ P S) :
    FiniteHull S := by
  have fin := h.vertices.subset he.isExtreme.extremePoints_subset_extremePoints
  have hull := closure_convexHull_extremePoints (he.isCompact h.compact) (he.convex h.convex)
  rw [(fin.isCompact_convexHull ℝ).isClosed.closure_eq] at hull
  exact ⟨_,fin,hull⟩

/-- Inclusion of the vertices of an exposed face among the original vertices. -/
def faceVertex (he : IsExposed ℝ P S) (x : Vertex S) : Vertex P :=
  ⟨x,he.isExtreme.extremePoints_subset_extremePoints x.property⟩

theorem faceVertex_injective (he : IsExposed ℝ P S) : Function.Injective (faceVertex he) :=
  fun _ _ h => Subtype.ext (congrArg (fun z : Vertex P => (z:E)) h)

/-- For a finite hull, perturb the outer supporting form to expose a side
of its face in the ambient polytope. -/
theorem FiniteHull.edge_in_face (h : FiniteHull P) (he : IsExposed ℝ P S)
    {a b : Vertex S} (hab : Edge S a b) : Edge P (faceVertex he a) (faceVertex he b) := by
  obtain ⟨l,hl⟩ := he ⟨a,a.property.1⟩
  have hs (x : E) (hx : x ∈ S) : x ∈ P ∧ ∀ y ∈ P, l y ≤ l x := by
    rwa [hl] at hx
  have ha := hs a a.property.1
  have hb := hs b b.property.1
  have hba : l b = l a := le_antisymm (ha.2 _ hb.1) (hb.2 _ ha.1)
  obtain ⟨g,hg,hpos⟩ := hab.exposing_form
  apply h.edge_of_subface (v := faceVertex he a) ((faceVertex_injective he).ne hab.1)
    (-l.toLinearMap) _ _ _ (-g.toContinuousLinearMap)
  · change -g b = -g a
    rw [map_sub] at hg
    exact congrArg Neg.neg (sub_eq_zero.mp hg)
  · intro w hw hwa hwb
    change -l ((w:E)-a) = 0 at hw
    rw [map_sub,neg_eq_zero,sub_eq_zero] at hw
    have hwS : (w:E) ∈ S := by
      rw [hl]
      exact ⟨w.property.1,fun z hz => (ha.2 z hz).trans_eq hw.symm⟩
    let u : Vertex S := ⟨w,he.isExtreme.extremePoints_eq.symm ▸
      (show (w:E) ∈ S ∩ P.extremePoints ℝ from ⟨hwS,w.property⟩)⟩
    have hp := hpos u (fun e => hwa (congrArg (faceVertex he) e))
      (fun e => hwb (congrArg (faceVertex he) e))
    change -g u < -g a
    rwa [neg_lt_neg_iff,← sub_pos,← map_sub]
  · intro w
    change 0 ≤ -l ((w:E)-a)
    rw [map_sub,neg_sub,sub_nonneg]
    exact ha.2 _ w.property.1
  · simp
  · change -l ((b:E)-a) = 0
    rw [map_sub,hba,sub_self,neg_zero]

theorem FiniteHull.exhaust_polygon (h : FiniteHull S)
    (hd : Module.finrank ℝ (vectorSpan ℝ S) = 2)
    (hn : ∀ a b c : Vertex S, 0 ≤ ⟪(b:E)-a,(c:E)-a⟫) :
    (∃ a b c : Vertex S, Edge S a b ∧ Edge S a c ∧ Edge S b c ∧
      S = convexHull ℝ ({(a:E),(b:E),(c:E)} : Set E)) ∨
    (∃ a b c d : Vertex S, Edge S a b ∧ Edge S a c ∧ Edge S b d ∧ Edge S c d ∧
      b ≠ c ∧ a ≠ d ∧ ⟪(b:E)-a,(c:E)-a⟫ = 0 ∧ (d:E)-c = (b:E)-a ∧
      S = convexHull ℝ ({(a:E),(b:E),(c:E),(d:E)} : Set E)) := by
  have hs : S.Nonempty := by
    by_contra! he
    rw [he,vectorSpan_empty] at hd
    simp at hd
  obtain ⟨x,hx⟩ := h.compact.extremePoints_nonempty hs
  let a : Vertex S := ⟨x,hx⟩
  obtain ⟨b,c,hbc,hab,hac,exhaust⟩ := h.degree_two hd a
  have extra (w : Vertex S) (hwa : w ≠ a) (hwb : w ≠ b) (hwc : w ≠ c) :
      ⟪(b:E)-a,(c:E)-a⟫ = 0 ∧ (w:E)-c = (b:E)-a := by
    obtain ⟨α,β,hα,hβ,e⟩ := h.pair_mem a b c 0 (by simp)
      (fun u hu _ => exhaust u hu) w.property.1 rfl
    exact h.nonobtuse_quad hab.1.symm hac.1.symm hwa hwb hwc hn hα hβ e
  by_cases hall : ∀ w : Vertex S, w = a ∨ w = b ∨ w = c
  · refine .inl ⟨a,b,c,hab,hac,h.triangle_edge hab.1 hac.1 hbc 0 (by simp) ?_,?_⟩
    · intro w
      exact ⟨fun _ => hall w, fun _ => rfl⟩
    have hset : S.extremePoints ℝ = ({(a:E),(b:E),(c:E)} : Set E) := by
      ext y
      simp only [mem_insert_iff,mem_singleton_iff]
      constructor
      · intro hy
        rcases hall ⟨y,hy⟩ with ha|hb|hc
        · exact .inl (congrArg Subtype.val ha)
        · exact .inr (.inl (congrArg Subtype.val hb))
        · exact .inr (.inr (congrArg Subtype.val hc))
      · rintro (rfl|rfl|rfl)
        · exact a.property
        · exact b.property
        · exact c.property
    rw [← hset,h.hull_extreme]
  push Not at hall
  obtain ⟨d,hda,hdb,hdc⟩ := hall
  obtain ⟨ho,he⟩ := extra d hda hdb hdc
  have all4 (w : Vertex S) : w = a ∨ w = b ∨ w = c ∨ w = d := by
    by_cases ha : w = a
    · exact .inl ha
    by_cases hb : w = b
    · exact .inr (.inl hb)
    by_cases hc : w = c
    · exact .inr (.inr (.inl hc))
    exact .inr (.inr (.inr (Subtype.ext (sub_left_inj.mp ((extra w ha hb hc).2.trans he.symm)))))
  refine .inr ⟨a,b,c,d,hab,hac,?_,?_,hbc,hda.symm,ho,he,?_⟩
  · apply h.rectangle_edge hab.1 hdb.symm he ho 0 (by simp)
    exact fun w => ⟨fun _ => all4 w,fun _ => rfl⟩
  · apply h.rectangle_edge (y := b) hac.1 hdc.symm _ _ 0 (by simp)
    · intro w
      exact ⟨fun _ => (all4 w).imp_right (fun u => u.elim (fun hb => .inr (.inl hb))
        (fun u => u.imp_right Or.inr)),fun _ => rfl⟩
    · rw [show (d:E)-b = ((d:E)-c) + ((c:E)-b) by abel,he]
      abel
    · rwa [real_inner_comm]
  have hset : S.extremePoints ℝ = ({(a:E),(b:E),(c:E),(d:E)} : Set E) := by
    ext y
    simp only [mem_insert_iff,mem_singleton_iff]
    constructor
    · intro hy
      rcases all4 ⟨y,hy⟩ with ha|hb|hc|hd
      · exact .inl (congrArg Subtype.val ha)
      · exact .inr (.inl (congrArg Subtype.val hb))
      · exact .inr (.inr (.inl (congrArg Subtype.val hc)))
      · exact .inr (.inr (.inr (congrArg Subtype.val hd)))
    · rintro (rfl|rfl|rfl|rfl)
      · exact a.property
      · exact b.property
      · exact c.property
      · exact d.property
  rw [← hset,h.hull_extreme]

theorem FiniteHull.exhaust_face (h : FiniteHull P) {S : Set E} (he : IsExposed ℝ P S)
    (hd : Module.finrank ℝ (vectorSpan ℝ S) = 2)
    (hn : ∀ a b c : Vertex P, 0 ≤ ⟪(b:E)-a,(c:E)-a⟫) :
    (∃ a b c : Vertex P, Edge P a b ∧ Edge P a c ∧ Edge P b c ∧
      S = convexHull ℝ ({(a:E),(b:E),(c:E)} : Set E)) ∨
    (∃ a b c d : Vertex P, Edge P a b ∧ Edge P a c ∧ Edge P b d ∧ Edge P c d ∧
      b ≠ c ∧ a ≠ d ∧ ⟪(b:E)-a,(c:E)-a⟫ = 0 ∧ (d:E)-c = (b:E)-a ∧
      S = convexHull ℝ ({(a:E),(b:E),(c:E),(d:E)} : Set E)) := by
  let j := faceVertex he
  have hj : Function.Injective j := faceVertex_injective he
  rcases (h.exposed_face he).exhaust_polygon hd (fun a b c => hn (j a) (j b) (j c)) with
    ⟨a,b,c,hab,hac,hbc,hull⟩ | ⟨a,b,c,d,hab,hac,hbd,hcd,hbc,had,ho,heq,hull⟩
  · exact .inl ⟨j a,j b,j c,h.edge_in_face he hab,h.edge_in_face he hac,
      h.edge_in_face he hbc,hull⟩
  · exact .inr ⟨j a,j b,j c,j d,h.edge_in_face he hab,h.edge_in_face he hac,
      h.edge_in_face he hbd,h.edge_in_face he hcd,hj.ne hbc,hj.ne had,ho,heq,hull⟩

end CrystalLean.Classification.Polytope
end
