module
public import CrystalLean.ContainingFacet
public import CrystalLean.FiniteFacets
public import CrystalLean.ShellProjection
public import CrystalLean.RegularPath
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

/-- Supporting facets cover the boundary of every full-dimensional finite hull. -/
theorem FiniteHull.boundary_facet (h : FiniteHull P) (hi : (interior P).Nonempty)
    {x : E} (hx : x ∈ frontier P) : ∃ f : FaceKey P, f.through x := by
  obtain ⟨n,hn,hs⟩ := Shell.supporting_normal h.compact h.convex hx
  let D := (innerSL ℝ n).toExposed P
  have hex : IsExposed ℝ P D := ContinuousLinearMap.toExposed.isExposed
  have hmem : x ∈ D := by
    refine ⟨h.compact.isClosed.frontier_subset hx,fun y hy => ?_⟩
    change ⟪n,y⟫ ≤ ⟪n,x⟫
    exact sub_nonpos.mp (by rw [← inner_sub_right]; exact hs _ hy)
  have hv : (D.extremePoints ℝ).Finite :=
    h.vertices.subset hex.isExtreme.extremePoints_subset_extremePoints
  have hd := closure_convexHull_extremePoints (hex.isCompact h.compact) (hex.convex h.convex)
  rw [(hv.isCompact_convexHull ℝ).isClosed.closure_eq] at hd
  obtain ⟨z,hz⟩ := (hex.isCompact h.compact).extremePoints_nonempty ⟨x,hmem⟩
  let v : Vertex P := ⟨z,hex.isExtreme.extremePoints_subset_extremePoints hz⟩
  let l := -(innerSL ℝ n).toLinearMap
  have hl (y : Vertex P) : 0 ≤ l ((y:E)-v) := by
    change 0 ≤ -⟪n,(y:E)-z⟫
    rw [inner_sub_right,neg_nonneg,sub_nonpos]
    exact hz.1.2 _ y.property.1
  have hne : l n ≠ 0 := by
    change -⟪n,n⟫ ≠ 0
    simp [hn]
  obtain ⟨m,b,hf,hm⟩ := h.containing_facet hi v l hl (h.proper_of_nonzero hi v l hl hne).positive
  refine ⟨⟨(m,b),hf⟩,?_⟩
  change ⟪m,x⟫ = b
  have hsub : D.extremePoints ℝ ⊆ {y ∈ P.extremePoints ℝ | ⟪m,y⟫ = b} := by
    intro y hy
    have hvy := hex.isExtreme.extremePoints_subset_extremePoints hy
    refine ⟨hvy,hm ⟨y,hvy⟩ ?_⟩
    change -⟪n,y-z⟫ = 0
    rw [inner_sub_right,neg_eq_zero,sub_eq_zero]
    exact le_antisymm (hz.1.2 _ hy.1.1) (hy.1.2 _ hz.1.1)
  have hc := convexHull_mono (𝕜 := ℝ) hsub
  rw [hd, hf.contact_hull h] at hc
  exact (hc hmem).2

theorem FiniteHull.halfspaces (h : FiniteHull P) (hi : (interior P).Nonempty) (y : E) :
    y ∈ P ↔ ∀ f : FaceKey P, ⟪f.n,y⟫ ≤ f.b := by
  refine ⟨fun hy f => f.facet.2.1 _ hy,fun hy => ?_⟩
  obtain ⟨p,hp⟩ := hi
  by_cases he : y = p
  · exact he.symm ▸ interior_subset hp
  obtain ⟨t,ht,hx⟩ := Shell.ray_hits_frontier h.compact (interior_subset hp) (sub_ne_zero.mpr he)
  let x := t • (y-p) + p
  obtain ⟨f,hf⟩ := h.boundary_facet ⟨p,hp⟩ hx
  have hs := (f.facet.support hf).strict hp
  have hlt : ⟪f.n,p⟫ < f.b := by
    rw [inner_sub_right,hf] at hs
    exact sub_neg.mp hs
  have heq : t * (⟪f.n,y⟫ - ⟪f.n,p⟫) + ⟪f.n,p⟫ = f.b := by
    unfold FaceKey.through at hf
    rw [inner_add_right,real_inner_smul_right,inner_sub_right] at hf
    exact hf
  have ht' : 1 ≤ t := by
    by_contra! hlt'
    nlinarith [mul_le_mul_of_nonneg_left (sub_le_sub_right (hy f) ⟪f.n,p⟫) ht,
      mul_pos (sub_pos.mpr hlt') (sub_pos.mpr hlt)]
  have ht0 : 0 < t := by linarith
  have hxP : x ∈ P := h.compact.isClosed.frontier_subset hx
  have htx := h.convex hxP (interior_subset hp) (inv_pos.mpr ht0).le
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ ht')) (show t⁻¹ + (1-t⁻¹) = 1 by ring)
  have e : t⁻¹ • x + (1 - t⁻¹) • p = y := by
    unfold x
    rw [smul_add,inv_smul_smul₀ ht0.ne',sub_smul,one_smul]
    abel
  rwa [e] at htx

/-- Near any point only the active supporting inequalities are needed. -/
theorem FiniteHull.local_constraints (h : FiniteHull P) (hi : (interior P).Nonempty)
    {x : E} (hx : x ∈ P) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y : E, dist y x < ε →
      (y ∈ P ↔ ∀ f : FaceKey P, f.through x → ⟪f.n,y-x⟫ ≤ 0) ∧
      (∀ f : FaceKey P, f.through y → f.through x) := by
  let : Finite (FaceKey P) := (h.facets_finite hi).to_subtype
  let U := ⋂ f : FaceKey P, {y : E | ¬f.through x → ⟪f.n,y⟫ < f.b}
  have hu : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro f
    by_cases ht : f.through x
    · simp [ht]
    · simp only [ht,not_false_eq_true,true_implies]
      exact isOpen_lt (by fun_prop) continuous_const
  have hm : x ∈ U := by
    apply mem_iInter.mpr
    intro f
    exact fun ht => lt_of_le_of_ne (f.facet.2.1 x hx) ht
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp hu _ hm
  refine ⟨ε,hε,fun y hy => ?_⟩
  have hu' (f : FaceKey P) (hn : ¬f.through x) : ⟪f.n,y⟫ < f.b :=
    mem_iInter.mp (he (Metric.mem_ball.mpr hy)) f hn
  refine ⟨⟨fun hmem f hf => ?_,fun hall => ?_⟩,?_⟩
  · rw [inner_sub_right,hf,sub_nonpos]
    exact f.facet.2.1 _ hmem
  · apply (h.halfspaces hi _).mpr
    intro f
    by_cases ht : f.through x
    · specialize hall f ht
      rwa [inner_sub_right,ht,sub_nonpos] at hall
    · exact (hu' f ht).le
  · intro f hf
    by_contra ht
    exact (hu' f ht).ne hf

/-- A regular point has at least two dimensions of line directions
along which it can be moved a small distance in either sign. -/
theorem FiniteHull.local_plane (h : FiniteHull P) (hi : (interior P).Nonempty)
    {x : E} (hx : RegularAt P x) :
    ∃ (D : Submodule ℝ E) (ε : ℝ), 2 ≤ Module.finrank ℝ D ∧ 0 < ε ∧
      ∀ u ∈ D, ‖u‖ < ε → x + u ∈ P := by
  obtain ⟨ε,he,hs⟩ := h.local_constraints hi hx.1
  have hall : ∃ a : Fin 2 → E, ∀ f : FaceKey P, f.through x → f.n ∈ Set.range a := by
    rcases hx.2 with ⟨f,hf⟩|⟨f,g,_,hfg⟩
    · refine ⟨fun _ => f.n,fun u hu => ⟨0,?_⟩⟩
      rw [(hf u).mp hu]
    · refine ⟨![f.n,g.n],fun u hu => ?_⟩
      rcases (hfg u).mp hu with rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  obtain ⟨a,ha⟩ := hall
  let K := Submodule.span ℝ (Set.range a)
  refine ⟨Kᗮ,ε,?_,he,?_⟩
  · have hk : Module.finrank ℝ K ≤ 2 := by
      have hle := finrank_range_le_card (R := ℝ) a
      rw [Fintype.card_fin] at hle
      exact hle
    have hr := K.finrank_add_finrank_orthogonal
    rw [show Module.finrank ℝ E = 4 by simp [E]] at hr
    omega
  · intro u hu hsmall
    apply (hs (x+u) (by simpa [dist_eq_norm] using hsmall)).1.mpr
    intro f hf
    rw [add_sub_cancel_left]
    exact (hu f.n (Submodule.subset_span (ha f hf))).le

end Polytope

end CrystalLean.Classification
end

