module
public import CrystalLean.PathClassification
public import CrystalLean.SmoothRealization
public import CrystalLean.CubeHolonomy
public import CrystalLean.RidgeConnected
public import CrystalLean.RegularUnique
public import CrystalLean.RegularIntrinsic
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

/-! # Theorem 10.1, three families

The base point belongs to the frontier with the vertices and closed
edges removed. Use one incident facet to identify its tangent space.
A single oriented orthonormal frame is fixed before quantifying over
all piecewise smooth loops. The isometry is uniquely specified by the
unfolding charts, and G3 is the signed permutation group of determinant
one. The proof below also establishes independence of the base point. -/

def CommonFrameAt (x : E) (f : FaceKey P) : Prop :=
  ∃ a, OrientedFrame f.n a ∧
    ∀ γ : I → E, Continuous γ → (∀ u, γ u ∈ regularBoundary P) →
      PiecewiseSmooth P γ → γ 0 = x → γ 1 = x →
      ∃ T, ChartTransport P γ f f T ∧ Faithfulness.G3 (tangentMatrix a T)

def Compatible (P : Set E) : Prop :=
  ∃ x ∈ regularBoundary P, ∃ f : FaceKey P, f.through x ∧ CommonFrameAt x f

theorem FiniteHull.regular_point (h : FiniteHull P) (hi : (interior P).Nonempty) :
    ∃ x ∈ regularBoundary P, ∃ f : FaceKey P, f.through x := by
  obtain ⟨y,hy⟩ := Set.nonempty_compl.mpr h.compact.ne_univ
  have nh : ¬ ∀ f : FaceKey P, ⟪f.n,y⟫ ≤ f.b := fun he => hy ((h.halfspaces hi y).mpr he)
  obtain ⟨f,_⟩ := not_forall.mp nh
  obtain ⟨x,hx,hu⟩ := f.center hi
  exact ⟨x,(h.regular_iff hi).mp ⟨hx,Or.inl ⟨f,hu⟩⟩,f,(hu f).mpr rfl⟩

theorem FiniteHull.unique_transport (h : FiniteHull P) (hi : (interior P).Nonempty)
    {γ : I → E} (hc : Continuous γ) (hr : ∀ u, γ u ∈ regularBoundary P)
    {f g : FaceKey P} (hf : f.through (γ 0)) (hg : g.through (γ 1)) :
    ∃! T, ChartTransport P γ f g T := by
  obtain ⟨T,hT⟩ := h.transport hi hc hr hf hg
  exact ⟨T,hT,fun _ k => k.unique hT⟩

theorem FiniteHull.join_regular (h : FiniteHull P) (hi : (interior P).Nonempty)
    {x y : E} (hx : x ∈ regularBoundary P) (hy : y ∈ regularBoundary P) :
    ∃ γ : I → E, Continuous γ ∧ (∀ u, γ u ∈ regularBoundary P) ∧
      PiecewiseSmooth P γ ∧ γ 0 = x ∧ γ 1 = y := by
  have hr := (h.regular_iff hi).mpr hx
  have hs := (h.regular_iff hi).mpr hy
  obtain ⟨f,hf⟩ := hr.face
  obtain ⟨g,hg⟩ := hs.face
  obtain ⟨T,w⟩ := h.ridge_connected hi f g
  obtain ⟨γ,h₀,h₁,ht,hp⟩ := w.realize_smooth (f := f) (g := g) h
    (fun u z e => Adjacent.center (f := u) (g := z) e hi h.convex) hr hs hf hg
  exact ⟨γ,ht.1,fun t => (h.regular_iff hi).mp (ht.2.1 t),hp,h₀,h₁⟩

theorem common_frame_iff (h : FiniteHull P) (hi : (interior P).Nonempty)
    {x : E} (hx : x ∈ regularBoundary P) {f : FaceKey P} (hf : f.through x) :
    CommonFrameAt x f ↔ PathTriads P := by
  have hr := (h.regular_iff hi).mpr hx
  constructor
  · rintro ⟨a,ha,hw⟩
    have fixed : ∀ T, RidgeWalk P f.n f.b f.n f.b T → T '' lines a = lines a := by
      intro T w
      obtain ⟨γ,h₀,h₁,ht,hp⟩ := w.realize_smooth (f := f) (g := f) h
        (fun u z e => Adjacent.center (f := u) (g := z) e hi h.convex) hr hr hf hf
      obtain ⟨U,hu,hg⟩ := hw γ ht.1 (fun u => (h.regular_iff hi).mp (ht.2.1 u)) hp h₀ h₁
      rw [ht.unique hu]
      exact (hu.g3_iff hi ha.1).mp hg
    apply ClosedRidgeTriads.paths
    intro n b hn
    let g : FaceKey P := ⟨(n,b),hn⟩
    obtain ⟨U,hu⟩ := h.ridge_connected hi f g
    refine ⟨U ∘ a,?_,?_⟩
    · have he := ha.1.map U
      rw [hu.normal] at he
      exact he
    · intro T ht
      rw [lines_map,← image_comp]
      exact (hu.append ht).lines_eq fixed hu
  · intro hp
    obtain ⟨a,ha,hw⟩ := (cube_holonomy_iff hi).mpr hp x hr f hf
    refine ⟨a,ha,?_⟩
    intro γ hc hs _ h₀ h₁
    obtain ⟨T,ht⟩ := h.transport hi hc hs (f := f) (g := f) (by rwa [h₀]) (by rwa [h₁])
    exact ⟨T,ht,hw γ h₀ h₁ T ht⟩

theorem compatible_iff (h : FiniteHull P) (hi : (interior P).Nonempty) :
    Compatible P ↔ PathTriads P := by
  constructor
  · rintro ⟨_,hx,_,hf,hg⟩
    exact (common_frame_iff h hi hx hf).mp hg
  · intro hp
    obtain ⟨x,hx,f,hf⟩ := h.regular_point hi
    exact ⟨x,hx,f,hf,(common_frame_iff h hi hx hf).mpr hp⟩

/-- Theorem 10.1 with any specified regular base point and tangent chart. -/
theorem three_families_at (h : FiniteHull P) (hi : (interior P).Nonempty)
    {x : E} (hx : x ∈ regularBoundary P) {f : FaceKey P} (hf : f.through x) :
    CommonFrameAt x f ↔ Listed P :=
  (common_frame_iff h hi hx hf).trans (path_classification h hi)

/-- Theorem 10.1 (Three families), manuscript v2 of 28 December 2026. -/
theorem theorem_10_1 (h : FiniteHull P) (hi : (interior P).Nonempty) :
    Compatible P ↔ Listed P :=
  (compatible_iff h hi).trans (path_classification h hi)

/-- Compatibility tested by parallel facet triads (§8 in ambient dimension four). -/
theorem compatible_iff_facets (h : FiniteHull P) (hi : (interior P).Nonempty) :
    Compatible P ↔ HasRidgeTriads P :=
  (compatible_iff h hi).trans (path_facet_iff h hi)

/-- All measured edge data, for any coherent choice of the facet triads. -/
theorem Frames.measured_edges (F : Frames P) (h : FiniteHull P) (hi : (interior P).Nonempty) :
    ∃ t : Turns P, Measured F t ∧ SymmetricTurns t ∧ FacetAxes t :=
  F.turns h hi (h.edgeFans hi).meridians

theorem Compatible.measured (hp : Compatible P) (h : FiniteHull P) (hi : (interior P).Nonempty) :
    ∃ (F : Frames P) (t : Turns P), Measured F t ∧ SymmetricTurns t ∧ FacetAxes t := by
  obtain ⟨a,ha,hg⟩ := (compatible_iff_facets h hi).mp hp
  let F : Frames P := ⟨a,ha,hg⟩
  exact ⟨F,F.measured_edges h hi⟩

/-- A version exposing all three model regions directly in the type. -/
theorem theorem_10_1_explicit (h : FiniteHull P) (hi : (interior P).Nonempty) :
    Compatible P ↔ ∃ (o : E) (Q : E ≃ₗᵢ[ℝ] E) (s : ℝ), 0 < s ∧
      let D := fun x : E => o + Q (s • x)
      (∃ l : Fin 4 → ℝ, (∀ i, 0 < l i) ∧
        D '' {x : E | ∀ i, x i ∈ Icc 0 (l i)} = P) ∨
      D '' {x : E | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} = P ∨
      (∃ L : ℝ, 0 < L ∧
        D '' {x : E | |x 1| ≤ x 0 ∧ x 0 ≤ x 2 ∧ x 0 ≤ 1-x 2 ∧ x 3 ∈ Icc 0 L} = P) := by
  rw [theorem_10_1 h hi]
  constructor
  · rintro ⟨M,o,Q,s,hM,hs,he⟩
    refine ⟨o,Q,s,hs,?_⟩
    cases hM with
    | box l hl => exact .inl ⟨l,hl,he⟩
    | simplex => exact .inr (.inl he)
    | prism L hL => exact .inr (.inr ⟨L,hL,he⟩)
  · rintro ⟨o,Q,s,hs,he⟩
    rcases he with ⟨l,hl,he⟩ | he | ⟨L,hL,he⟩
    · exact ⟨_,o,Q,s,.box l hl,hs,he⟩
    · exact ⟨_,o,Q,s,.simplex,hs,he⟩
    · exact ⟨_,o,Q,s,.prism L hL,hs,he⟩

end Polytope

end CrystalLean.Classification
end

