module
public import CrystalLean.PolyPairs
public import CrystalLean.NonobtuseQuad
public import CrystalLean.PolySubface
public import CrystalLean.Stars
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace
open Set

open CornerCases FamilyGraph
namespace Polytope
variable {P : Set E}


/-- This is the restriction of a proper supporting functional
to the actual vertices. Its zero set contains the chosen corner. -/
structure Support (P : Set E) (v : Vertex P) where
  f : E →ₗ[ℝ] ℝ
  nonneg : ∀ w : Vertex P, 0 ≤ f ((w:E)-v)
  pos : ∃ w : Vertex P, 0 < f ((w:E)-v)

namespace Support
variable {v : Vertex P} (s : Support P v)

def on (x : Vertex P) : Prop := s.f ((x:E)-v) = 0

theorem base : s.on v := by simp [on]

theorem at_zero {x y : Vertex P} (hx : s.on x) (hy : s.on y) :
    s.f ((y:E)-x) = 0 := by
  unfold on at hx hy
  rw [show (y:E)-x = ((y:E)-v)-((x:E)-v) by abel,map_sub,hx,hy,sub_self]

theorem common (h : FiniteHull P) (l : Vertex P → Vertex P → Label)
    (sy : ∀ x y, Edge P x y → l x y = l y x)
    {x y z : Vertex P} (hx : s.on x) (hy : s.on y) (hz : s.on z) :
    (h.graph l sy).OnStarFace x {y,z} := by
  obtain ⟨w,hw⟩ := s.pos
  obtain ⟨u,hu,hp⟩ := h.positive_neighbor v x s.f hx hw
  refine ⟨s.f,?_,⟨u,⟨_,hu,rfl⟩,hp⟩,?_⟩
  · intro t _
    change 0 ≤ s.f ((t:E)-x)
    unfold on at hx
    rw [show (t:E)-x = ((t:E)-v)-((x:E)-v) by abel,map_sub,hx,sub_zero]
    exact s.nonneg _
  · intro t ht
    simp only [mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl|rfl
    · exact s.at_zero hx hy
    · exact s.at_zero hx hz

/-- No choice of a polygon cycle is assumed. A fourth vertex is
forced to be the opposite corner of a rectangle, hence is unique. -/
theorem alternatives (h : FiniteHull P) {x y : Vertex P}
    (ex : Edge P v x) (ey : Edge P v y) (hne : x ≠ y)
    (hx : s.on x) (hy : s.on y)
    (hn : ∀ a b c : Vertex P, 0 ≤ ⟪(b:E)-a,(c:E)-a⟫)
    (hc : ∀ w, s.on w → ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧
      (w:E)-v = α • ((x:E)-v) + β • ((y:E)-v)) :
    Edge P x y ∨ ∃ z, s.on z ∧ z ≠ v ∧ Edge P x z ∧ Edge P y z ∧
      (z:E)-y = (x:E)-v := by
  have extra (z : Vertex P) (hz : s.on z) (hzv : z ≠ v) (hzx : z ≠ x) (hzy : z ≠ y) :
      ⟪(x:E)-v,(y:E)-v⟫ = 0 ∧ (z:E)-y = (x:E)-v := by
    obtain ⟨α,β,ha,hb,e⟩ := hc z hz
    exact h.nonobtuse_quad ex.1.symm ey.1.symm hzv hzx hzy hn ha hb e
  by_cases ht : ∀ w, s.on w → w = v ∨ w = x ∨ w = y
  · left
    apply h.triangle_edge ex.1 ey.1 hne s.f s.nonneg
    intro w
    refine ⟨ht w,?_⟩
    rintro (rfl|rfl|rfl)
    · exact s.base
    · exact hx
    · exact hy
  push Not at ht
  obtain ⟨z,hz,hzv,hzx,hzy⟩ := ht
  obtain ⟨ho,he⟩ := extra z hz hzv hzx hzy
  have hall (w : Vertex P) : s.f ((w:E)-v) = 0 ↔ w = v ∨ w = x ∨ w = y ∨ w = z := by
    constructor
    · intro hw
      by_cases hv : w = v
      · exact .inl hv
      by_cases hu : w = x
      · exact .inr (.inl hu)
      by_cases hr : w = y
      · exact .inr (.inr (.inl hr))
      have e := (extra w hw hv hu hr).2.trans he.symm
      exact .inr (.inr (.inr (Subtype.ext (sub_left_inj.mp e))))
    · rintro (rfl|rfl|rfl|rfl)
      · exact s.base
      · exact hx
      · exact hy
      · exact hz
  refine .inr ⟨_,hz,hzv,h.rectangle_edge ex.1 hzx.symm he ho s.f s.nonneg hall,?_,he⟩
  apply h.rectangle_edge (y := x) ey.1 hzy.symm _ _ s.f s.nonneg
  · intro w
    rw [hall]
    tauto
  · rw [show (z:E)-x = ((z:E)-y) + ((y:E)-x) by abel,he]
    abel
  · rwa [real_inner_comm]

end Support

end Polytope

end CrystalLean.Classification
end

