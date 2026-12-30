module
public import CrystalLean.RegularExclusion
public import CrystalLean.RegularOffEdges
public import CrystalLean.PathCriterion
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace
open Set

open CornerCases FamilyGraph
namespace Polytope
variable {P : Set E}

open ModelUnfolding
open scoped unitInterval

/-- The chart locus is exactly the boundary with its 1-skeleton deleted. -/
theorem FiniteHull.regular_iff (h : FiniteHull P) (hi : (interior P).Nonempty) {x : E} :
    RegularAt P x ↔ x ∈ regularBoundary P := by
  refine ⟨h.regular_subset hi,fun hx => ?_⟩
  exact h.regular_off_edges hi hx.1 (fun hv => hx.2 (Or.inl hv))
    fun v w e hs => hx.2 (Or.inr ⟨v,w,e,hs⟩)

theorem FiniteHull.regular_set (h : FiniteHull P) (hi : (interior P).Nonempty) :
    {x | RegularAt P x} = regularBoundary P :=
  Set.ext fun _ => h.regular_iff hi

theorem FiniteHull.transport (h : FiniteHull P) (hi : (interior P).Nonempty)
    {γ : I → E} (hc : Continuous γ) (hr : ∀ t, γ t ∈ regularBoundary P)
    {f g : FaceKey P} (hf : f.through (γ 0)) (hg : g.through (γ 1)) :
    ∃ T, ChartTransport P γ f g T :=
  path_transport_exists h hi hc (fun t => (h.regular_iff hi).mpr (hr t)) hf hg

end Polytope

end CrystalLean.Classification
end

