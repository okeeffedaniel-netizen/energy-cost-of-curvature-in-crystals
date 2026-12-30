module
public import CrystalLean.RegularPath

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.ModelUnfolding.FoldChart
open scoped RealInnerProductSpace
open Set

/-! # Changes between local unfolding coordinates

Each unfolding is injective on its regular domain. On overlaps the
transition acts on point differences by a single linear isometry
throughout a neighbourhood of each point. -/
variable {P : Set E} {x y : E} {f g : FaceKey P} (C : FoldChart P)

private theorem base_eq (hf : f.through C.center) (hg : g.through C.center)
    (he : f ≠ g) : C.base = f ∨ C.base = g := by
  have h₃ := C.incident
  rcases C.regular.2 with ⟨u,hu⟩|⟨u,v,_,hu⟩
  · exact (he (((hu _).mp hf).trans ((hu _).mp hg).symm)).elim
  · have h₄ := (hu _).mp hf
    have h₅ := (hu _).mp hg
    have h₆ := (hu _).mp h₃
    grind

theorem transport_turn (hf : f.through C.center) (hg : g.through C.center)
    (he : f ≠ g) : C.transport f g = turn f.n g.n := by
  classical
  unfold transport frame
  rcases C.base_eq hf hg he with e|e
  · rw [e,ite_eq_left rfl,ite_eq_right he.symm,LinearIsometryEquiv.refl_trans,
      (C.regular.adjacent hg hf he.symm).turn_symm]
  · rw [e,ite_eq_left rfl,ite_eq_right he]
    exact LinearIsometryEquiv.trans_refl _

/-- The change of frame from C to D can be computed using any one
of the facets through an overlap point. -/
def transition (D : FoldChart P) (f : FaceKey P) := (C.frame f).symm.trans (D.frame f)

theorem transition_eq (D : FoldChart P) (hc : x ∈ C.domain) (hd : x ∈ D.domain)
    (hf : f.through x) (hg : g.through x) : C.transition D f = C.transition D g := by
  by_cases he : f = g
  · rw [he]
  have ht : C.transport f g = D.transport f g := by
    rw [C.transport_turn (hc f hf) (hc g hg) he,D.transport_turn (hd f hf) (hd g hg) he]
  apply LinearIsometryEquiv.ext
  intro v
  obtain ⟨w,rfl⟩ := (C.frame f).surjective v
  have hw := DFunLike.congr_fun ht w
  change (C.frame g).symm (C.frame f w) = (D.frame g).symm (D.frame f w) at hw
  simp only [transition,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply,
    hw,LinearIsometryEquiv.apply_symm_apply]

/-- The transition acts on point differences on an entire neighbourhood
of each overlap point. -/
theorem transition_local (D : FoldChart P)
    (hfin : Set.Finite {q : E × ℝ | Facet P q.1 q.2})
    (hr : RegularAt P x) (hc : x ∈ C.domain) (hd : x ∈ D.domain) (hf : f.through x) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, RegularAt P y →
      C.transition D f (C.unfoldPoint y - C.unfoldPoint x) =
        D.unfoldPoint y - D.unfoldPoint x := by
  let A : FoldChart P := ⟨x,hr,f,hf⟩
  refine ⟨A.domain ∩ C.domain ∩ D.domain,
    ((A.domain_open hfin).inter (C.domain_open hfin)).inter (D.domain_open hfin),
    ⟨⟨A.center_mem,hc⟩,hd⟩,?_⟩
  rintro y ⟨⟨hy,hc'⟩,hd'⟩ hs
  obtain ⟨g,hg⟩ := hs.face
  have hx : g.through x := hy g hg
  rw [C.transition_eq D hc hd hf hx,C.unfold_on hs hc' hg,C.unfold_on hr hc hx,
      D.unfold_on hs hd' hg,D.unfold_on hr hd hx,← map_sub,← map_sub,
      sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
  exact congrArg (D.frame g) ((C.frame g).symm_apply_apply _)

/-- The two support inequalities force an identified point onto the ridge. -/
private theorem turn_fixed {n m u : E} (he : ‖n‖ = ‖m‖) (hu : ⟪n,u⟫ = 0)
    (hm : ⟪m,u⟫ ≤ 0) (hn : ⟪n,turn n m u⟫ ≤ 0) : turn n m u = u := by
  by_cases hs : n + m = 0
  · simp [turn_tangent hu,hs]
  have hd : ⟪n+m,n+m⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hs)
  have hq : ⟪n+m,turn n m u⟫ = -⟪m,u⟫ := by
    rw [turn_tangent hu,inner_sub_right,real_inner_smul_right,div_mul_cancel₀ _ hd,
      inner_add_left,hu]
    ring
  have hv : ⟪m,turn n m u⟫ = 0 := (turn_tangent_inner he).trans hu
  rw [inner_add_left,hv] at hq
  exact turn_common hu (by linarith)

theorem unfold_injective : Set.InjOn C.unfoldPoint (C.domain ∩ {y | RegularAt P y}) := by
  intro x hx y hy he
  have hr : RegularAt P x := hx.2
  have hs : RegularAt P y := hy.2
  obtain ⟨f,hf⟩ := hr.face
  obtain ⟨g,hg⟩ := hs.face
  rw [C.unfold_on hr hx.1 hf,C.unfold_on hs hy.1 hg] at he
  by_cases e : f = g
  · subst g
    exact sub_left_inj.mp ((C.frame f).injective he)
  have h₁ := hx.1 f hf
  have h₂ := hy.1 g hg
  have ht : turn f.n g.n (x-C.center) = y-C.center := by
    rw [← C.transport_turn h₁ h₂ e]
    exact (C.frame g).symm_apply_eq.mpr he
  have hu : ⟪f.n,x-C.center⟫ = 0 := by rw [inner_sub_right,hf,h₁,sub_self]
  have hm : ⟪g.n,x-C.center⟫ ≤ 0 := by
    rw [inner_sub_right,h₂]
    exact sub_nonpos.mpr (g.facet.2.1 x hr.1)
  have hn : ⟪f.n,turn f.n g.n (x-C.center)⟫ ≤ 0 := by
    rw [ht,inner_sub_right,h₁]
    exact sub_nonpos.mpr (f.facet.2.1 y hs.1)
  exact sub_left_inj.mp ((turn_fixed (f.facet.1.trans g.facet.1.symm) hu hm hn).symm.trans ht)

end CrystalLean.Classification.ModelUnfolding.FoldChart
end
