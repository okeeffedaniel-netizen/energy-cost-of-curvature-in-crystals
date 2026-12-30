module
public import CrystalLean.WalkRealization
public import CrystalLean.RegularBoundary
public import Mathlib.Analysis.Calculus.ContDiff.Operations
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.ModelUnfolding
open scoped RealInnerProductSpace unitInterval ContDiff
open Set Polytope

/-! # Piecewise smooth loops of the unfolding atlas

Smoothness is tested in each unfolding, on the inverse image of its
domain in the closed parameter interval. Finite concatenations may
break at an arbitrary interior parameter. Every transport obtainable
by continuous paths has a piecewise smooth representative with exactly
the same endpoints and linear isometry. -/

variable {P : Set E} {x y : E} {f g : FaceKey P}

def SmoothArc (P : Set E) (γ : I → E) : Prop :=
  ∀ C : FoldChart P, ∃ u : ℝ → E,
    ContDiffOn ℝ ∞ u (Subtype.val '' (γ ⁻¹' C.domain)) ∧
    ∀ t : I, γ t ∈ C.domain → u t = C.unfoldPoint (γ t)

inductive PiecewiseSmooth (P : Set E) : (I → E) → Prop where
  | arc {γ : I → E} (h : SmoothArc P γ) : PiecewiseSmooth P γ
  | join {γ δ ζ : I → E} (h : PiecewiseSmooth P γ) (k : PiecewiseSmooth P δ)
      (c : ℝ) (hc : 0 < c) (hc' : c < 1)
      (left : ∀ t u : I, (u:ℝ) = c*(t:ℝ) → ζ u = γ t)
      (right : ∀ t u : I, (u:ℝ) = c+(1-c)*(t:ℝ) → ζ u = δ t) : PiecewiseSmooth P ζ

theorem PiecewiseSmooth.segment (h : Convex ℝ P) (hx : RegularAt P x) (hy : RegularAt P y)
    (hf : f.through x) (hg : f.through y) : PiecewiseSmooth P (facetSegment x y) := by
  apply PiecewiseSmooth.arc
  intro C
  refine ⟨fun t : ℝ => C.frame f ((1-t) • x + t • y - C.center),?_,?_⟩
  · apply ContDiff.contDiffOn
    fun_prop
  · intro t ht
    exact (C.unfold_on (facetSegment_regular h hx hy hf hg t) ht
      (FaceKey.through_segment hf hg t)).symm

theorem PiecewiseSmooth.constant (P : Set E) (x : E) :
    PiecewiseSmooth P (fun _ => x) :=
  .arc (fun C => ⟨fun _ => C.unfoldPoint x,contDiffOn_const,fun _ _ => rfl⟩)

theorem ChartTransport.smooth_concat {γ δ : I → E} {m : FaceKey P} {T U : E ≃ₗᵢ[ℝ] E}
    (h : ChartTransport P γ f g T) (k : ChartTransport P δ g m U) (he : γ 1 = δ 0)
    (hg : PiecewiseSmooth P γ) (hd : PiecewiseSmooth P δ) :
    ∃ ζ : I → E, ζ 0 = γ 0 ∧ ζ 1 = δ 1 ∧ ChartTransport P ζ f m (T.trans U) ∧
      PiecewiseSmooth P ζ := by
  obtain ⟨ζ,h₀,h₁,ht,hl,hr⟩ := h.paste k he
  exact ⟨ζ,h₀,h₁,ht,.join hg hd (1/2) (by norm_num) (by norm_num)
    (fun t u hu => hl t u (by rw [hu]; ring))
    (fun t u hu => hr t u (by rw [hu]; ring))⟩

variable {T : E ≃ₗᵢ[ℝ] E}

private theorem smooth_to {m : E} {b : ℝ}
    (w : RidgeWalk P f.n f.b m b T) (h : FiniteHull P)
    (centers : ∀ f g : FaceKey P, Adjacent P f.n f.b g.n g.b →
      ∃ z ∈ P, ∀ k : FaceKey P, k.through z ↔ k = f ∨ k = g)
    (hx : RegularAt P x) (hf : f.through x) :
    ∀ (hg : Facet P m b) (y : E), RegularAt P y → ⟪m,y⟫ = b →
      ∃ γ : I → E, γ 0 = x ∧ γ 1 = y ∧ ChartTransport P γ f ⟨(m,b),hg⟩ T ∧ PiecewiseSmooth P γ := by
  induction w with
  | start _ =>
    intro _ y hy hy'
    exact ⟨facetSegment x y, facetSegment_zero x y, facetSegment_one x y,
      ChartTransport.segment h.convex hx hy hf hy',.segment h.convex hx hy hf hy'⟩
  | @step m u c d T _ ha ih =>
    intro hg y hy hy'
    let a : FaceKey P := ⟨(m,c),ha.first⟩
    let b' : FaceKey P := ⟨(u,d),hg⟩
    obtain ⟨z, hz, hthrough⟩ := centers a b' ha
    have hr : RegularAt P z := ⟨hz, Or.inr ⟨a,b',ha,hthrough⟩⟩
    have hz₁ : a.through z := (hthrough a).mpr (Or.inl rfl)
    have hz₂ : b'.through z := (hthrough b').mpr (Or.inr rfl)
    have hne : a ≠ b' := fun he => ha.ne (congrArg FaceKey.n he)
    obtain ⟨γ, h₀, h₁, hc, pc⟩ := ih ha.first z hr hz₁
    have ht := ChartTransport.crossing hr hz₁ hz₂ hne
    obtain ⟨δ, k₀, k₁, hd, pd⟩ := hc.smooth_concat ht h₁ pc (.constant _ _)
    have hs := ChartTransport.segment h.convex hr hy hz₂ hy'
    have hδ : δ 1 = facetSegment z y 0 := k₁.trans (facetSegment_zero z y).symm
    obtain ⟨ζ, e₀, e₁, hu, pu⟩ := hd.smooth_concat hs hδ pd
      (.segment h.convex hr hy hz₂ hy')
    exact ⟨ζ, e₀.trans (k₀.trans h₀), e₁.trans (facetSegment_one z y), hu, pu⟩

/-- A finite walk has exactly the transport of a piecewise smooth regular path
between any prescribed regular points on its first and last facets. -/
theorem RidgeWalk.realize_smooth (w : RidgeWalk P f.n f.b g.n g.b T) (h : FiniteHull P)
    (centers : ∀ f g : FaceKey P, Adjacent P f.n f.b g.n g.b →
      ∃ z ∈ P, ∀ k : FaceKey P, k.through z ↔ k = f ∨ k = g)
    (hx : RegularAt P x) (hy : RegularAt P y) (hf : f.through x) (hg : g.through y) :
    ∃ γ : I → E, γ 0 = x ∧ γ 1 = y ∧ ChartTransport P γ f g T ∧ PiecewiseSmooth P γ :=
  smooth_to w h centers hx hf g.facet y hy hg

end CrystalLean.Classification.ModelUnfolding
end

