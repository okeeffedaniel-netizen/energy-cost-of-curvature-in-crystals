module
public import CrystalLean.RegularPath
public import CrystalLean.RegularConcat
public import CrystalLean.PolyGraph
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.ModelUnfolding
open scoped RealInnerProductSpace unitInterval
open Set Polytope

/-! # Realizing finite ridge walks by continuous regular paths
Inside a facet, join regular endpoints by the affine segment. On each
half the set of incident facets can only decrease from the corresponding
endpoint, so the endpoint charts cover the two closed halves. At a shared
ridge centre a change of incident face realizes exactly the required turn.
-/

variable {P : Set E} {x y : E} {f g : FaceKey P}

theorem RegularAt.of_incident_subset (hx : RegularAt P x) (hy : y ∈ P)
    (hf : f.through y) (hs : ∀ k : FaceKey P, k.through y → k.through x) :
    RegularAt P y := by
  refine ⟨hy, ?_⟩
  by_cases h : ∃ g : FaceKey P, g.through y ∧ f ≠ g
  · obtain ⟨g, hg, hne⟩ := h
    have ha := hs _ hf
    have hb := hs _ hg
    refine Or.inr ⟨f, g, hx.adjacent ha hb hne, fun k => ⟨?_, ?_⟩⟩
    · intro hk
      have hc := hs _ hk
      rcases hx.2 with ⟨u, hu⟩ | ⟨u, v, _, hu⟩
      · exact Or.inl (((hu k).mp hc).trans ((hu f).mp ha).symm)
      · have hf' := (hu f).mp ha
        have hg' := (hu g).mp hb
        have hk' := (hu k).mp hc
        grind
    · rintro (rfl | rfl)
      · exact hf
      · exact hg
  refine Or.inl ⟨f, fun k => ⟨?_, ?_⟩⟩
  · intro hk
    by_contra hne
    exact h ⟨k, hk, Ne.symm hne⟩
  · rintro rfl
    exact hf

def facetSegment (x y : E) (u : I) := (1 - (u : ℝ)) • x + (u : ℝ) • y

theorem facetSegment_zero (x y : E) : facetSegment x y 0 = x := by simp [facetSegment]
theorem facetSegment_one (x y : E) : facetSegment x y 1 = y := by simp [facetSegment]

theorem FaceKey.through_segment (hx : f.through x) (hy : f.through y) (u : I) :
    f.through (facetSegment x y u) := by
  unfold through at *
  rw [facetSegment, inner_add_right, real_inner_smul_right, real_inner_smul_right, hx, hy]
  ring

private theorem through_first (hx : x ∈ P) (hy : y ∈ P) {u : I}
    (hu : u ≤ unitInterval.half) (hf : f.through (facetSegment x y u)) : f.through x := by
  have ht : (u : ℝ) ≤ 1 / 2 := hu
  unfold FaceKey.through at *
  rw [facetSegment, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hf
  have ha := f.facet.2.1 _ hx
  have hb := f.facet.2.1 _ hy
  apply ha.eq_or_lt.resolve_right
  intro hlt
  have h₁ := mul_lt_mul_of_pos_left hlt (show 0 < 1 - (u : ℝ) by linarith)
  have h₂ := mul_le_mul_of_nonneg_left hb u.property.1
  linarith

private theorem through_second (hx : x ∈ P) (hy : y ∈ P) {u : I}
    (hu : unitInterval.half ≤ u) (hf : f.through (facetSegment x y u)) : f.through y := by
  have ht : 1 / 2 ≤ (u : ℝ) := hu
  unfold FaceKey.through at *
  rw [facetSegment, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hf
  have ha := f.facet.2.1 _ hx
  have hb := f.facet.2.1 _ hy
  apply hb.eq_or_lt.resolve_right
  intro hlt
  have h₁ := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr u.property.2)
  have h₂ := mul_lt_mul_of_pos_left hlt (show 0 < (u : ℝ) by linarith)
  linarith

theorem facetSegment_regular (h : Convex ℝ P) (hx : RegularAt P x) (hy : RegularAt P y)
    (hf : f.through x) (hg : f.through y) (u : I) :
    RegularAt P (facetSegment x y u) := by
  have hm : facetSegment x y u ∈ P :=
    h hx.1 hy.1 (sub_nonneg.mpr u.property.2) u.property.1 (sub_add_cancel _ _)
  have ht := FaceKey.through_segment hf hg u
  rcases le_total u unitInterval.half with hu | hu
  · exact hx.of_incident_subset hm ht (fun _ => through_first hx.1 hy.1 hu)
  · exact hy.of_incident_subset hm ht (fun _ => through_second hx.1 hy.1 hu)

/-- Transport in one facet has identity linear part. The two endpoint charts
cover the segment even when its endpoints occupy different ridges. -/
theorem ChartTransport.segment (h : Convex ℝ P) (hx : RegularAt P x) (hy : RegularAt P y)
    (hf : f.through x) (hg : f.through y) :
    ChartTransport P (facetSegment x y) f f (LinearIsometryEquiv.refl ℝ E) := by
  let t : ℕ → I := fun i => if i = 0 then 0 else if i = 1 then unitInterval.half else 1
  let C : ℕ → FoldChart P := fun i => if i = 0 then ⟨x,hx,f,hf⟩ else ⟨y,hy,f,hg⟩
  have hm : Monotone t := by
    apply monotone_nat_of_le_succ
    intro i
    cases i with
    | zero => exact unitInterval.nonneg'
    | succ i => exact unitInterval.le_one'
  refine ⟨by unfold facetSegment; fun_prop, facetSegment_regular h hx hy hf hg,
    2, t, C, (fun _ => f), ⟨rfl, hm, rfl, ?_⟩, rfl, rfl, fun i _ => FaceKey.through_segment hf hg (t i), ?_⟩
  · intro i hi u hu
    interval_cases i
    · exact fun _ hq => through_first hx.1 hy.1 (show u ≤ unitInterval.half from hu.2) hq
    · exact fun _ hq => through_second hx.1 hy.1 (show unitInterval.half ≤ u from hu.1) hq
  · simp [unfoldProduct, FoldChart.transport]

/-- A constant path at a regular shared centre permits a switch of
incident facet. Choosing the new facet as chart base gives the turn. -/
theorem ChartTransport.crossing (hx : RegularAt P x) (hf : f.through x) (hg : g.through x)
    (hne : f ≠ g) : ChartTransport P (fun _ => x) f g (turn f.n g.n) := by
  classical
  let C : FoldChart P := ⟨x,hx,g,hg⟩
  let F : ℕ → FaceKey P := fun i => if i = 0 then f else g
  let t : ℕ → I := fun i => if i = 0 then 0 else 1
  have hm : Monotone t := monotone_nat_of_le_succ fun _ => unitInterval.le_one'
  refine ⟨continuous_const, fun _ => hx, 1, t, (fun _ => C), F,
    ⟨rfl, hm, rfl, fun _ _ _ _ => C.center_mem⟩, rfl, rfl, ?_, ?_⟩
  · intro i _
    unfold F
    split
    · exact hf
    · exact hg
  · simp [unfoldProduct, F, FoldChart.transport, FoldChart.frame, C, hne]
    rfl

variable {T : E ≃ₗᵢ[ℝ] E}

private theorem realize_to {m : E} {b : ℝ}
    (w : RidgeWalk P f.n f.b m b T) (h : FiniteHull P)
    (centers : ∀ f g : FaceKey P, Adjacent P f.n f.b g.n g.b →
      ∃ z ∈ P, ∀ k : FaceKey P, k.through z ↔ k = f ∨ k = g)
    (hx : RegularAt P x) (hf : f.through x) :
    ∀ (hg : Facet P m b) (y : E), RegularAt P y → ⟪m,y⟫ = b →
      ∃ γ : I → E, γ 0 = x ∧ γ 1 = y ∧ ChartTransport P γ f ⟨(m,b),hg⟩ T := by
  induction w with
  | start _ =>
    intro _ y hy hy'
    exact ⟨facetSegment x y, facetSegment_zero x y, facetSegment_one x y,
      ChartTransport.segment h.convex hx hy hf hy'⟩
  | @step m u c d T _ ha ih =>
    intro hg y hy hy'
    let a : FaceKey P := ⟨(m,c),ha.first⟩
    let b' : FaceKey P := ⟨(u,d),hg⟩
    obtain ⟨z, hz, hthrough⟩ := centers a b' ha
    have hr : RegularAt P z := ⟨hz, Or.inr ⟨a,b',ha,hthrough⟩⟩
    have hz₁ : a.through z := (hthrough a).mpr (Or.inl rfl)
    have hz₂ : b'.through z := (hthrough b').mpr (Or.inr rfl)
    have hne : a ≠ b' := fun he => ha.ne (congrArg FaceKey.n he)
    obtain ⟨γ, h₀, h₁, hc⟩ := ih ha.first z hr hz₁
    have ht := ChartTransport.crossing hr hz₁ hz₂ hne
    obtain ⟨δ, k₀, k₁, hd⟩ := hc.concat ht h₁
    have hs := ChartTransport.segment h.convex hr hy hz₂ hy'
    have hδ : δ 1 = facetSegment z y 0 := k₁.trans (facetSegment_zero z y).symm
    obtain ⟨ζ, e₀, e₁, hu⟩ := hd.concat hs hδ
    exact ⟨ζ, e₀.trans (k₀.trans h₀), e₁.trans (facetSegment_one z y), hu⟩

/-- A finite walk has exactly the transport of a continuous regular path
between any prescribed regular points on its first and last facets. -/
theorem RidgeWalk.realize (w : RidgeWalk P f.n f.b g.n g.b T) (h : FiniteHull P)
    (centers : ∀ f g : FaceKey P, Adjacent P f.n f.b g.n g.b →
      ∃ z ∈ P, ∀ k : FaceKey P, k.through z ↔ k = f ∨ k = g)
    (hx : RegularAt P x) (hy : RegularAt P y) (hf : f.through x) (hg : g.through y) :
    ∃ γ : I → E, γ 0 = x ∧ γ 1 = y ∧ ChartTransport P γ f g T :=
  realize_to w h centers hx hf g.facet y hy hg

end CrystalLean.Classification.ModelUnfolding
end
