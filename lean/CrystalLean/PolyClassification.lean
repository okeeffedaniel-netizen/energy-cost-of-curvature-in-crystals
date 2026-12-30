module
public import CrystalLean.PolyCycle
public import CrystalLean.StarPolygon
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace
open Set

open CornerCases FamilyGraph
namespace Polytope
variable {P : Set E}


namespace FiniteHull
variable (h : FiniteHull P) (l : Vertex P → Vertex P → Label)
  (sy : ∀ x y, Edge P x y → l x y = l y x)

theorem adjacent {x y : Vertex P} (e : Edge P x y) : (h.graph l sy).adj x y :=
  ⟨_,e,rfl⟩

/-- Nonobtuseness propagates from pairs of edges to all chords.
In particular, this applies to pairs which share no facet. -/
theorem all_angles (H : (h.graph l sy).Stars) (a b c : Vertex P) :
    0 ≤ ⟪(b:E)-a,(c:E)-a⟫ :=
  h.nonobtuse a (fun _ _ hx hy => H.nonneg (h.adjacent l sy hx) (h.adjacent l sy hy))
    b.property.1 c.property.1

theorem polygonal (H : (h.graph l sy).Stars) : (h.graph l sy).Polygonal := by
  refine ⟨H.census,?_⟩
  intro v x y i j hx hy hne hp
  obtain ⟨f,hf⟩ := H.support_pair hx hy hne hp
  have ex : Edge P v x := hx.1
  have ey : Edge P v y := hy.1
  obtain ⟨hn,hc⟩ := h.pair v x y f (fun w e => (hf w (h.adjacent l sy e)).1)
    (fun w e => (hf w (h.adjacent l sy e)).2.mp)
  obtain ⟨w,hw,hwx,hwy⟩ := H.third v x y
  have hpos : 0 < f ((w:E)-v) :=
    lt_of_le_of_ne (hn w) (fun he => ((hf w hw).2.mp he.symm).elim hwx hwy)
  let s : Support P v := ⟨f,hn,w,hpos⟩
  have sx : s.on x := (hf x ⟨_,hx⟩).2.mpr (Or.inl rfl)
  have sy' : s.on y := (hf y ⟨_,hy⟩).2.mpr (Or.inr rfl)
  have hv := s.common h l sy s.base sx sy'
  rcases s.alternatives h ex ey hne sx sy' (h.all_angles l sy H) hc with
    he|⟨z,hz,hzv,hxz,hyz,he⟩
  · exact H.triangle ⟨_,hx⟩ ⟨_,hy⟩ (h.adjacent l sy he) hv
      (s.common h l sy sx s.base sy') (s.common h l sy sy' s.base sx)
  · exact H.rectangle ⟨_,hx⟩ ⟨_,hy⟩ (h.adjacent l sy hxz) (h.adjacent l sy hyz)
      hne hzv.symm he hv (s.common h l sy sx s.base hz) (s.common h l sy sy' s.base hz)
      (s.common h l sy hz sx sy')

/-- The finite hull itself is classified given only data on the incident
rays at each vertex. No two-face enumeration, edge connectivity, polygon
angle formula, or global shape is an input. -/
theorem listed_of_stars (hne : P.Nonempty) (H : (h.graph l sy).Stars) : Listed P := by
  obtain ⟨v,hv⟩ := h.compact.extremePoints_nonempty hne
  let : Nonempty (Vertex P) := ⟨⟨v,hv⟩⟩
  have hf := (h.polygonal l sy H).classification
  rw [← h.hull]
  exact hf

end FiniteHull

end Polytope

end CrystalLean.Classification
end

