module
public import CrystalLean.VertexWeights
public import CrystalLean.DirectStars
public import CrystalLean.RegularBoundary
public import CrystalLean.RegularOpen
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace
open Set

open CornerCases FamilyGraph
namespace Polytope
variable {P : Set E}

open ModelUnfolding SimpleVertex VertexSection

/-! # Classification by the holonomy of the unfolding atlas

The valence and Gram restrictions are proved by an angular inequality
and the height count. All incidence, deficit, and link inputs for this
proof are derived here from the finite convex hull with interior and
the compatible frames. -/

namespace Ordered
variable {t : Turns P} {v : Vertex P} {n : ℕ} {g : Fin n → Vertex P}

def rays (s : Ordered t v g) : Fin n ≃ Ray v :=
  Equiv.ofBijective (fun i => ⟨g i,s.edge i⟩)
    ⟨fun _ _ he => s.inj (congrArg (fun w : Ray v => w.val) he),
     fun w => by obtain ⟨i,hi⟩ := s.cover w.val w.property; exact ⟨i,Subtype.ext hi⟩⟩

theorem valence (s : Ordered t v g) (h : FiniteHull P) (hi : (interior P).Nonempty)
    {F : Frames P} (hm : Measured F t) :
    n ≤ 5 ∧ (n = 5 → (∀ i, t v (g i) = 0 ∨ t v (g i) = 4) ∧
      (∑ i, (360 - 30 * (units (t v (g i)) : ℝ))) = 1260 ∧ Products t v) := by
  classical
  let : Fintype (Ray v) := h.neighbors v
  let : Fintype (Panel v) := panels h hi v
  let : ∀ w : Ray v, Fintype (Side w) :=
    fun w => Fintype.ofEquiv _ (throughEquiv w).symm
  let : ∀ q : Panel v, Fintype (Corner q) :=
    fun q => Fintype.ofEquiv _ (neighborEquiv q).symm
  have hl := s.lower h hi
  have hab : (⟨0,by omega⟩ : Fin n) ≠ ⟨1,by omega⟩ := by
    intro e; have := congrArg Fin.val e; simp at this
  have hc := vertex_bound h hi hm (s.rays.injective.ne hab)
  rw [← Fintype.card_congr s.rays,Fintype.card_fin] at hc
  refine ⟨hc.1,fun he => ?_⟩
  obtain ⟨ht,hs,hp⟩ := hc.2 he
  exact ⟨fun i => ht (s.rays i),
    (s.rays.sum_comp (fun w => 360 - 30 * (units (t v w.val) : ℝ))).trans hs,hp⟩

theorem sharp_five {f : Fin 5 → Vertex P} (s : Ordered t v f)
    (h : FiniteHull P) (hi : (interior P).Nonempty) {F : Frames P} (hm : Measured F t) :
    t v ∘ f = ![0,0,4,4,4] ∧ Short (scaled t v ∘ f) := by
  obtain ⟨hc,ht,hp⟩ := (s.valence h hi hm).2 rfl
  have he := transform_five s.sorted hc ht
  exact ⟨he,h.short_of_products hi t v f s he hp⟩

end Ordered

theorem Frames.classify (F : Frames P) (h : FiniteHull P)
    (hi : (interior P).Nonempty) : Listed P :=
  F.direct_listed h hi (fun _ hm _ _ _ s => (s.valence h hi hm).1)
    (fun _ hm _ _ s => s.sharp_five h hi hm)

/-- Theorem 10.1 in the triad formulation of §8. The loop transports
are the transitions of the flat unfolding charts on the regular locus. -/
theorem path_classification (h : FiniteHull P) (hi : (interior P).Nonempty) :
    PathTriads P ↔ Listed P := by
  refine ⟨fun hp => ?_, Listed.paths⟩
  obtain ⟨a,ha,ht⟩ := (path_facet_iff h hi).mp hp
  exact Frames.classify ⟨a,ha,ht⟩ h hi

end Polytope

end CrystalLean.Classification
end

