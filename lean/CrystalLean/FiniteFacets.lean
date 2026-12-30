module
public import CrystalLean.PolyGraph
public import CrystalLean.FacetWalk

@[expose] public section
/-! A finite convex hull with interior has only finitely many supporting
facets. A facet is determined by the vertices it contains, including the
sign of its unit outer normal and the value of its supporting level. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open Set Polytope
open scoped RealInnerProductSpace

variable {P : Set E} {n m : E} {b c : ℝ}

namespace ModelUnfolding

/-- At a point admitting a relatively open ball of one facet, no distinct
facet can meet it. The tangent projection of the second normal vanishes. -/
theorem Facet.eq_of_ball (hf : Facet P n b) (hg : Facet P m c)
    (hi : (interior P).Nonempty) {x : E} {ε : ℝ} (hx : x ∈ P)
    (hn : ⟪n,x⟫ = b) (hm : ⟪m,x⟫ = c) (he : 0 < ε)
    (hball : ∀ y : E, dist y x < ε → ⟪n,y⟫ = b → y ∈ P) : n = m ∧ b = c := by
  let a := ⟪n,m⟫
  let v := m - a • n
  have hv : ⟪n,v⟫ = 0 := by
    unfold v a
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hf.1]
    ring
  let t := ε / (‖v‖ + 1)
  have ht : 0 < t := by unfold t; positivity
  have hd : dist (x + t • v) x < ε := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    unfold t
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  have hp := hball _ hd (by rw [inner_add_right,real_inner_smul_right,hv,mul_zero,add_zero,hn])
  have hm' := hg.2.1 _ hp
  rw [inner_add_right,real_inner_smul_right,hm] at hm'
  have hmv : ⟪m,v⟫ ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) ht
  have hz : v = 0 := by
    rw [← @inner_self_eq_zero ℝ]
    refine le_antisymm ?_ real_inner_self_nonneg
    change ⟪m - a • n,v⟫ ≤ 0
    rw [inner_sub_left,real_inner_smul_left,hv,mul_zero,sub_zero]
    exact hmv
  have hm'' : m = a • n := sub_eq_zero.mp hz
  have habs : |a| = 1 := by
    have hu := hg.1
    rw [hm'',norm_smul,Real.norm_eq_abs,hf.1,mul_one] at hu
    exact hu
  have ha : a = 1 := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp habs with h|h
    · exact h
    apply False.elim
    apply contact_not_opposite hi hf hg ⟨x,hx,hn,hm⟩
    rw [hm'',h,neg_one_smul,add_neg_cancel]
  rw [ha,one_smul] at hm''
  rw [hm'',hn] at hm
  exact ⟨hm''.symm,hm⟩

/-- The contact face is exposed by the inner product with the unit normal. -/
theorem Facet.exposed (hf : Facet P n b) :
    IsExposed ℝ P {x ∈ P | ⟪n,x⟫ = b} := by
  obtain ⟨p,hp,hb,_⟩ := hf.2.2
  have eq : {x ∈ P | ⟪n,x⟫ = b} = (innerSL ℝ n).toExposed P := by
    ext x
    constructor
    · rintro ⟨hx,he⟩
      exact ⟨hx, fun y hy => (hf.2.1 y hy).trans_eq he.symm⟩
    · rintro ⟨hx,hmax⟩
      exact ⟨hx,le_antisymm (hf.2.1 x hx) (hb.symm.trans_le (hmax p hp))⟩
  rw [eq]
  exact ContinuousLinearMap.toExposed.isExposed

/-- The contact face is the convex hull of the original vertices on it. -/
theorem Facet.contact_hull (hf : Facet P n b) (h : FiniteHull P) :
    convexHull ℝ {x ∈ P.extremePoints ℝ | ⟪n,x⟫ = b} = {x ∈ P | ⟪n,x⟫ = b} := by
  let F := {x ∈ P | ⟪n,x⟫ = b}
  have hF : IsExposed ℝ P F := hf.exposed
  have hv : (F.extremePoints ℝ).Finite :=
    h.vertices.subset hF.isExtreme.extremePoints_subset_extremePoints
  have he := closure_convexHull_extremePoints (hF.isCompact h.compact) (hF.convex h.convex)
  rw [(hv.isCompact_convexHull ℝ).isClosed.closure_eq] at he
  refine Set.Subset.antisymm (convexHull_min ?_ (hF.convex h.convex)) ?_
  · exact fun _ hx => ⟨hx.1.1,hx.2⟩
  · refine he.ge.trans (convexHull_mono ?_)
    exact fun _ hx => ⟨hF.isExtreme.extremePoints_subset_extremePoints hx,hx.1.2⟩

/-- Contact vertices determine both the normal and the level. -/
theorem Facet.ext (hf : Facet P n b) (hg : Facet P m c)
    (h : FiniteHull P) (hi : (interior P).Nonempty)
    (he : ∀ x : Vertex P, ⟪n,(x:E)⟫ = b ↔ ⟪m,(x:E)⟫ = c) : n = m ∧ b = c := by
  have hv : {x ∈ P.extremePoints ℝ | ⟪n,x⟫ = b} =
      {x ∈ P.extremePoints ℝ | ⟪m,x⟫ = c} := by
    ext x
    exact and_congr_right fun hx => he ⟨x,hx⟩
  have hc := hf.contact_hull h
  rw [hv,hg.contact_hull h] at hc
  obtain ⟨x,hx,hn,ε,hε,hball⟩ := hf.2.2
  have hm : x ∈ {y ∈ P | ⟪m,y⟫ = c} := by rw [hc]; exact ⟨hx,hn⟩
  exact hf.eq_of_ball hg hi hx hn hm.2 hε hball

end ModelUnfolding

/-- The possible sets of contact vertices form a finite set. -/
theorem Polytope.FiniteHull.facets_finite (h : FiniteHull P) (hi : (interior P).Nonempty) :
    Set.Finite {q : E × ℝ | ModelUnfolding.Facet P q.1 q.2} := by
  let : Finite (Vertex P) := h.vertices.to_subtype
  let contacts := fun q : E × ℝ => {v : Vertex P | ⟪q.1,(v:E)⟫ = q.2}
  refine Set.Finite.of_injOn (f := contacts) (t := Set.univ) (Set.mapsTo_univ _ _) ?_
    (Set.toFinite _)
  intro q hq r hr he
  obtain ⟨hn,hb⟩ := ModelUnfolding.Facet.ext hq hr h hi (fun v => Set.ext_iff.mp he v)
  exact Prod.ext hn hb

end CrystalLean.Classification
end
