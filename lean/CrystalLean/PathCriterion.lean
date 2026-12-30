module
public import CrystalLean.RegularCenters
public import CrystalLean.RegularTransitions
public import CrystalLean.WalkRealization
public import CrystalLean.FiniteFacets
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace
open Set

open scoped unitInterval
open ModelUnfolding Polytope

/-! A precise compatibility test for the explicit unfolding charts.
All continuous paths are allowed. A common triad at each base point
works for every subdivision of every based loop. -/

def PathTriads (P : Set E) : Prop :=
  ∀ x : E, RegularAt P x → ∀ f : FaceKey P, f.through x →
    ∃ a, Triad f.n a ∧ ∀ γ : I → E, γ 0 = x → γ 1 = x →
      ∀ T, ChartTransport P γ f f T → T '' lines a = lines a

variable {P : Set E}

theorem PathTriads.closed (hp : PathTriads P) (h : FiniteHull P)
    (hi : (interior P).Nonempty) : ClosedRidgeTriads P := by
  intro n b hf
  let f : FaceKey P := ⟨(n,b),hf⟩
  obtain ⟨x,hx,hu⟩ := f.center hi
  have hr : RegularAt P x := ⟨hx,Or.inl ⟨f,hu⟩⟩
  have hfx := (hu f).mpr rfl
  obtain ⟨a,ha,hp'⟩ := hp x hr f hfx
  refine ⟨a,ha,?_⟩
  intro T w
  obtain ⟨γ,h₀,h₁,ht⟩ := w.realize (f := f) (g := f) h
    (fun u z e => Adjacent.center (f := u) (g := z) e hi h.convex) hr hr hfx hfx
  exact hp' γ h₀ h₁ T ht

theorem path_transport_exists (h : FiniteHull P) (hi : (interior P).Nonempty)
    {γ : I → E} (hc : Continuous γ) (hr : ∀ t, RegularAt P (γ t))
    {f g : FaceKey P} (hf : f.through (γ 0)) (hg : g.through (γ 1)) :
    ∃ T, ChartTransport P γ f g T :=
  chartTransport_exists (h.facets_finite hi) hc hr hf hg

theorem ClosedRidgeTriads.paths (hc : ClosedRidgeTriads P) : PathTriads P := by
  intro _ _ f _
  obtain ⟨a,ha,hw⟩ := hc f.n f.b f.facet
  exact ⟨a,ha,fun _ _ _ T ht => hw T ht.ridge⟩

theorem path_facet_iff (h : FiniteHull P) (hi : (interior P).Nonempty) :
    PathTriads P ↔ HasRidgeTriads P :=
  ⟨fun hp => (hp.closed h hi).family,fun hf => ClosedRidgeTriads.paths hf.closed⟩

theorem Listed.paths (h : Listed P) : PathTriads P :=
  ClosedRidgeTriads.paths h.closed_ridge_triads

end CrystalLean.Classification
end

