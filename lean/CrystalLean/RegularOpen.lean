module
public import CrystalLean.BoundaryCover
public import CrystalLean.RegularLength

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.ModelUnfolding
open scoped RealInnerProductSpace
open Set Polytope

/-! # Regular unfolding charts have open image

At the centre, each small tangent displacement lifts directly to one
facet or by the reverse unfolding to its neighbour. The active
inequalities guarantee membership in P. The local transition then
transfers this lifting statement to every point of the chart. -/

variable {P : Set E} {x y : E}

theorem RegularAt.of_subset (hx : RegularAt P x) (hy : y ∈ P)
    (hf : ∃ f : FaceKey P, f.through y)
    (hs : ∀ k : FaceKey P, k.through y → k.through x) : RegularAt P y := by
  refine ⟨hy,?_⟩
  obtain ⟨k,hk⟩ := hf
  by_cases he : ∀ l : FaceKey P, l.through y → l = k
  · exact .inl ⟨k, fun l => ⟨he l,fun e => e.symm ▸ hk⟩⟩
  push Not at he
  obtain ⟨l,hl,hne⟩ := he
  refine .inr ⟨l,k,hx.adjacent (hs l hl) (hs k hk) hne,?_⟩
  intro m
  constructor
  · intro hm
    have h₁ := hs k hk
    have h₂ := hs l hl
    have h₃ := hs m hm
    rcases hx.2 with ⟨u,hu⟩|⟨u,v,_,hu⟩
    · exact (hne (((hu _).mp h₂).trans ((hu _).mp h₁).symm)).elim
    · have p := (hu _).mp h₁
      have q := (hu _).mp h₂
      have r := (hu _).mp h₃
      grind
  · rintro (rfl|rfl) <;> assumption

/-- Rotation interchanges the two half-spaces within the tangent planes. -/
theorem Adjacent.turn_side {n m u : E} {b c : ℝ} (ha : Adjacent P n b m c)
    (hi : (interior P).Nonempty) (hu : ⟪n,u⟫ = 0) :
    ⟪n,turn n m u⟫ = -⟪m,u⟫ := by
  have hs := contact_not_opposite hi ha.first ha.second ha.hit
  have hd : ⟪n+m,n+m⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hs)
  have hq : ⟪n+m,turn n m u⟫ = -⟪m,u⟫ := by
    rw [turn_tangent hu,inner_sub_right,real_inner_smul_right,div_mul_cancel₀ _ hd,
      inner_add_left,hu]
    ring
  have hv : ⟪m,turn n m u⟫ = 0 :=
    (turn_tangent_inner (ha.first.1.trans ha.second.1.symm)).trans hu
  rwa [inner_add_left,hv,add_zero] at hq

namespace FoldChart
variable (C : FoldChart P)

def source : Set E := C.domain ∩ {y | RegularAt P y}
def target : Set E := C.unfoldPoint '' C.source
def tangent : Submodule ℝ E := (innerSL ℝ C.base.n).ker

theorem mem_tangent {u : E} : u ∈ C.tangent ↔ ⟪C.base.n,u⟫ = 0 := Iff.rfl

open Submodule in
theorem tangent_finrank : Module.finrank ℝ C.tangent = 3 := by
  let : Fact (Module.finrank ℝ E = 3 + 1) := ⟨by simp [E]⟩
  have he : C.tangent = (ℝ ∙ C.base.n)ᗮ := by
    ext u
    rw [C.mem_tangent,mem_orthogonal_singleton_iff_inner_right]
  rw [he]
  exact finrank_orthogonal_span_singleton
    (norm_ne_zero_iff.mp (by rw [C.base.facet.1]; norm_num))

theorem target_tangent : C.target ⊆ C.tangent := by
  rintro _ ⟨y,hy,rfl⟩
  exact C.unfold_tangent hy.2 hy.1

theorem frame_base : C.frame C.base = LinearIsometryEquiv.refl ℝ E := by
  classical
  simp [frame]

theorem unfold_center : C.unfoldPoint C.center = 0 := by
  rw [C.unfold_on C.regular C.center_mem C.incident,sub_self,map_zero]

/-- For each tangent displacement select a face, then a displacement
on that face satisfying all active constraints. -/
theorem lift_direction (hi : (interior P).Nonempty) {u : E} (hu : u ∈ C.tangent) :
    ∃ (f : FaceKey P) (v : E), f.through C.center ∧ ⟪f.n,v⟫ = 0 ∧
      C.frame f v = u ∧ ∀ k : FaceKey P, k.through C.center → ⟪k.n,v⟫ ≤ 0 := by
  rw [C.mem_tangent] at hu
  by_cases h : ∀ k : FaceKey P, k.through C.center → ⟪k.n,u⟫ ≤ 0
  · exact ⟨C.base,u,C.incident,hu,by rw [C.frame_base]; rfl,h⟩
  push Not at h
  obtain ⟨g,hg,hpos⟩ := h
  have hne : g ≠ C.base := by
    intro he
    rw [he,hu] at hpos
    exact hpos.false
  have ha := C.regular.adjacent C.incident hg hne.symm
  let v := turn C.base.n g.n u
  have hv : ⟪g.n,v⟫ = 0 :=
    (turn_tangent_inner (ha.first.1.trans ha.second.1.symm)).trans hu
  refine ⟨g,v,hg,hv,?_,?_⟩
  · classical
    unfold frame v
    rw [ite_eq_right hne,turn_reverse (ha.first.1.trans ha.second.1.symm) hu]
  · intro k hk
    have he : k = C.base ∨ k = g := by
      rcases C.regular.2 with ⟨l,hl⟩|⟨l,m,_,hl⟩
      · left
        exact ((hl _).mp hk).trans ((hl _).mp C.incident).symm
      · have h₁ := (hl _).mp hk
        have h₂ := (hl _).mp hg
        have h₃ := (hl _).mp C.incident
        grind
    rcases he with rfl|rfl
    · exact (ha.turn_side hi hu).trans_le (neg_nonpos.mpr hpos.le)
    · exact hv.le

/-- A ball at the centre of the tangent chart is covered, with exact
control of distance from the centre. -/
theorem center_ball (h : FiniteHull P) (hi : (interior P).Nonempty) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ C.tangent, ‖u‖ < ε →
      ∃ y ∈ C.source, C.unfoldPoint y = u ∧ dist y C.center = ‖u‖ := by
  obtain ⟨ε,hε,hs⟩ := h.local_constraints hi C.regular.1
  refine ⟨ε,hε,?_⟩
  intro u hu hsmall
  obtain ⟨f,v,hf,hv,he,hall⟩ := C.lift_direction hi hu
  have hd : dist (C.center+v) C.center = ‖u‖ := by
    rw [dist_eq_norm,add_sub_cancel_left,← he,LinearIsometryEquiv.norm_map]
  obtain ⟨hp,hsub⟩ := hs _ (hd.trans_lt hsmall)
  have hm : C.center + v ∈ P := hp.mpr (by rwa [add_sub_cancel_left])
  have ht : f.through (C.center+v) := by
    unfold FaceKey.through
    rw [inner_add_right,hf,hv,add_zero]
  have hr := C.regular.of_subset hm ⟨f,ht⟩ hsub
  refine ⟨_,⟨hsub,hr⟩,?_,hd⟩
  rw [C.unfold_on hr hsub ht,add_sub_cancel_left,he]

theorem transition_normal (D : FoldChart P) (f : FaceKey P) :
    C.transition D f C.base.n = D.base.n := by
  rw [transition,LinearIsometryEquiv.trans_apply,
    (C.frame f).symm_apply_eq.mpr (C.frame_normal f).symm,D.frame_normal]

theorem transition_tangent (D : FoldChart P) (f : FaceKey P) {u : E} (hu : u ∈ C.tangent) :
    C.transition D f u ∈ D.tangent := by
  rw [D.mem_tangent,← C.transition_normal D f,LinearIsometryEquiv.inner_map_map]
  exact hu

/-- At an arbitrary chart point, use a chart centred there to recover
every sufficiently close point in the tangent subspace. -/
theorem lift_ball (h : FiniteHull P) (hi : (interior P).Nonempty) (hx : x ∈ C.source) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ C.tangent, dist z (C.unfoldPoint x) < ε →
      ∃ y ∈ C.source, C.unfoldPoint y = z ∧ dist y x = dist z (C.unfoldPoint x) := by
  have hr : RegularAt P x := hx.2
  obtain ⟨f,hf⟩ := hr.face
  let D : FoldChart P := ⟨x,hr,f,hf⟩
  have hfin := h.facets_finite hi
  obtain ⟨U,ho,hm,ht⟩ := C.transition_local D hfin hr hx.1 D.center_mem hf
  obtain ⟨δ,hδ,hU⟩ := Metric.isOpen_iff.mp (ho.inter (C.domain_open hfin)) x ⟨hm,hx.1⟩
  obtain ⟨ε,hε,hd⟩ := D.center_ball h hi
  refine ⟨min ε δ,lt_min hε hδ,?_⟩
  intro z hz hz'
  let a := C.unfoldPoint x
  let u := C.transition D f (z-a)
  have ha : a ∈ C.tangent := C.unfold_tangent hr hx.1
  have hu : u ∈ D.tangent := C.transition_tangent D f (C.tangent.sub_mem hz ha)
  have hu' : ‖u‖ = dist z a := by rw [dist_eq_norm]; exact LinearIsometryEquiv.norm_map _ _
  obtain ⟨y,hy,he,hxy⟩ := hd u hu (hu'.trans_lt (lt_min_iff.mp hz').1)
  have hdist : dist y x = dist z a := hxy.trans hu'
  have hy' := hU (Metric.mem_ball.mpr (hdist.trans_lt (lt_min_iff.mp hz').2))
  refine ⟨y,⟨hy'.2,hy.2⟩,?_,hdist⟩
  have hw := ht y hy'.1 hy.2
  rw [he,show D.unfoldPoint x = 0 from D.unfold_center,sub_zero] at hw
  exact sub_left_inj.mp ((C.transition D f).injective hw)

theorem target_ball (h : FiniteHull P) (hi : (interior P).Nonempty) (hx : x ∈ C.target) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ C.tangent, dist z x < ε → z ∈ C.target := by
  obtain ⟨y,hy,rfl⟩ := hx
  obtain ⟨ε,hε,hb⟩ := C.lift_ball h hi hy
  refine ⟨ε,hε,?_⟩
  intro z hz hdist
  obtain ⟨w,hw,he,_⟩ := hb z hz hdist
  exact ⟨w,hw,he⟩

theorem target_open (h : FiniteHull P) (hi : (interior P).Nonempty) :
    IsOpen ((↑) ⁻¹' C.target : Set C.tangent) := by
  apply Metric.isOpen_iff.mpr
  intro u hu
  obtain ⟨ε,hε,hb⟩ := C.target_ball h hi hu
  exact ⟨ε,hε,fun v hv => hb v v.property (Metric.mem_ball.mp hv)⟩

theorem source_open (h : FiniteHull P) (hi : (interior P).Nonempty) :
    IsOpen ((↑) ⁻¹' C.source : Set {x : E // RegularAt P x}) := by
  have he : ((↑) ⁻¹' C.source : Set {x : E // RegularAt P x}) = (↑) ⁻¹' C.domain := by
    ext x
    simp only [mem_preimage,source,mem_inter_iff,mem_ofPred_eq,x.property,and_true]
  rw [he]
  exact (C.domain_open (h.facets_finite hi)).preimage continuous_subtypeVal

def refold := Function.invFunOn C.unfoldPoint C.source

theorem refold_mem (hy : y ∈ C.target) : C.refold y ∈ C.source :=
  Function.invFunOn_mem hy

theorem refold_unfold (hx : x ∈ C.source) : C.refold (C.unfoldPoint x) = x :=
  C.unfold_injective.leftInvOn_invFunOn hx

theorem unfold_refold (hy : y ∈ C.target) : C.unfoldPoint (C.refold y) = y :=
  Function.invFunOn_eq hy

theorem refold_local_dist (h : FiniteHull P) (hi : (interior P).Nonempty)
    (hx : x ∈ C.target) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ C.tangent, dist z x < ε →
      z ∈ C.target ∧ dist (C.refold z) (C.refold x) = dist z x := by
  obtain ⟨ε,hε,hb⟩ := C.lift_ball h hi (C.refold_mem hx)
  rw [C.unfold_refold hx] at hb
  refine ⟨ε,hε,?_⟩
  intro z hz hdist
  obtain ⟨w,hw,he,hd⟩ := hb z hz hdist
  refine ⟨⟨w,hw,he⟩,?_⟩
  rw [← he,C.refold_unfold hw,he]
  exact hd

theorem refold_continuous (h : FiniteHull P) (hi : (interior P).Nonempty) :
    ContinuousOn C.refold C.target := by
  intro x hx
  obtain ⟨δ,hδ,hd⟩ := C.refold_local_dist h hi hx
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  refine ⟨min δ ε,lt_min hδ hε,?_⟩
  intro z hz hz'
  rw [(hd z (C.target_tangent hz) (lt_min_iff.mp hz').1).2]
  exact (lt_min_iff.mp hz').2

/-- The explicit unfolding is a homeomorphism onto its image. -/
def homeomorph (h : FiniteHull P) (hi : (interior P).Nonempty) : C.source ≃ₜ C.target where
  toFun := fun x => ⟨C.unfoldPoint x, x, x.property, rfl⟩
  invFun := fun y => ⟨C.refold y, C.refold_mem y.property⟩
  left_inv := fun x => Subtype.ext (C.refold_unfold x.property)
  right_inv := fun y => Subtype.ext (C.unfold_refold y.property)
  continuous_toFun := (C.unfold_continuous (h.facets_finite hi)).domRestrict.subtype_mk _
  continuous_invFun := (C.refold_continuous h hi).domRestrict.subtype_mk _


/-- Coordinate map into the actual tangent subspace. The extension
outside the chart source is arbitrary. -/
def coord (z : {x : E // RegularAt P x}) : C.tangent := by
  classical
  exact if hz : z.val ∈ C.source then ⟨C.unfoldPoint z,C.unfold_tangent hz.2 hz.1⟩ else 0

def uncoord (u : C.tangent) : {x : E // RegularAt P x} := by
  classical
  exact if hu : u.val ∈ C.target then ⟨C.refold u,(C.refold_mem hu).2⟩
    else ⟨C.center,C.regular⟩

theorem coord_val {z : {x : E // RegularAt P x}} (hz : z.val ∈ C.source) :
    (C.coord z : E) = C.unfoldPoint z := by
  classical
  simp [coord,hz]

theorem uncoord_val {u : C.tangent} (hu : u.val ∈ C.target) :
    (C.uncoord u : E) = C.refold u := by
  classical
  simp [uncoord,hu]

theorem coord_mem {z : {x : E // RegularAt P x}} (hz : z.val ∈ C.source) :
    (C.coord z : E) ∈ C.target := ⟨z,hz,(C.coord_val hz).symm⟩

theorem uncoord_mem {u : C.tangent} (hu : u.val ∈ C.target) :
    (C.uncoord u : E) ∈ C.source := by
  rw [C.uncoord_val hu]
  exact C.refold_mem hu

/-- Each regular unfolding is an open partial homeomorphism with values
in the three-dimensional tangent subspace of its base facet. -/
def chart (h : FiniteHull P) (hi : (interior P).Nonempty) :
    OpenPartialHomeomorph {x : E // RegularAt P x} C.tangent where
  toFun := C.coord
  invFun := C.uncoord
  source := {z : {x : E // RegularAt P x} | z.val ∈ C.source}
  target := {u : C.tangent | u.val ∈ C.target}
  open_source := C.source_open h hi
  open_target := C.target_open h hi
  map_source' := fun z hz => C.coord_mem (z := z) hz
  map_target' := fun u hu => C.uncoord_mem (u := u) hu
  left_inv' := by
    intro z hz
    apply Subtype.ext
    rw [C.uncoord_val (C.coord_mem hz), C.coord_val hz, C.refold_unfold hz]
  right_inv' := by
    intro u hu
    apply Subtype.ext
    rw [C.coord_val (C.uncoord_mem hu), C.uncoord_val hu, C.unfold_refold hu]
  continuousOn_toFun := by
    intro z hz
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp
      (C.unfold_continuous (h.facets_finite hi) z.val hz) ε hε
    refine ⟨δ,hδ,?_⟩
    intro w hw hw'
    change dist (C.coord w : E) (C.coord z : E) < ε
    rw [C.coord_val hw,C.coord_val hz]
    exact hd hw hw'
  continuousOn_invFun := by
    intro u hu
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp
      (C.refold_continuous h hi u.val hu) ε hε
    refine ⟨δ,hδ,?_⟩
    intro v hv hv'
    change dist (C.uncoord v : E) (C.uncoord u : E) < ε
    rw [C.uncoord_val hv,C.uncoord_val hu]
    exact hd hv hv'

end FoldChart
end CrystalLean.Classification.ModelUnfolding
end
