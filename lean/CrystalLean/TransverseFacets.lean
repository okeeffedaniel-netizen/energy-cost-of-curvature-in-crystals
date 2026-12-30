module
public import CrystalLean.TransverseSection
public import Mathlib.Analysis.Convex.Between

@[expose] public section
/-! A supporting facet through the original edge cuts an exposed edge
of its transverse polygon. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope
open Set CrystalLean.Census ModelUnfolding
open scoped RealInnerProductSpace
open Submodule

variable {P : Set E} {v w : Vertex P} {n : E} {b : ℝ}

namespace EdgeSection
variable (s : EdgeSection v w)

/-- Contact set in the transverse section. The plane goes through zero
in the displacement space. -/
def cut (n : E) := {x ∈ s.body | ⟪n,x⟫ = 0}

theorem eval_normalize (hn : Incident v w n b) (x : E) :
    ⟪n,s.normalize x⟫ = (s.f (x-v))⁻¹ * (⟪n,x⟫ - b) := by
  rw [normalize,real_inner_smul_right,projRay,inner_sub_right,real_inner_smul_right,
    inner_sub_right,inner_sub_right n (w:E) (v:E),hn.2.1,hn.2.2,sub_self,mul_zero,sub_zero]

theorem nonpos (hn : Incident v w n b) {x : E} (hx : x ∈ s.body) : ⟪n,x⟫ ≤ 0 := by
  let L := innerSL ℝ n
  have hsub : s.generators ⊆ {x | L x ≤ 0} := by
    rintro _ ⟨z,⟨hz,hv,hw⟩,rfl⟩
    change ⟪n,s.normalize z⟫ ≤ 0
    rw [s.eval_normalize hn]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (s.normalized_pos hz hv hw).le)
      (sub_nonpos.mpr (hn.1.2.1 _ hz.1))
  exact convexHull_min hsub (convex_halfSpace_le (f := L) ⟨map_add L,map_smul L⟩ 0) hx

theorem cut_axial (h : FiniteHull P) (hn : Incident v w n b)
    {x : E} (hx : x ∈ P) (hx' : ⟪n,x⟫ = b) :
    x - v ∈ span ℝ (s.cut n) ⊔ ℝ ∙ ((w:E)-v) := by
  let U := span ℝ (s.cut n) ⊔ ℝ ∙ ((w:E)-v)
  have hc : Convex ℝ {y | y - (v:E) ∈ U} := by
    intro p hp q hq a c _ _ hac
    change a • p + c • q - (v:E) ∈ U
    rw [show a • p + c • q - (v:E) = a • (p-v) + c • (q-v) by
      rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hac,one_smul]]
    exact U.add_mem (U.smul_mem _ hp) (U.smul_mem _ hq)
  have hsub : {y ∈ P.extremePoints ℝ | ⟪n,y⟫ = b} ⊆ {y | y - (v:E) ∈ U} := by
    rintro z ⟨hz,hz'⟩
    let u : Vertex P := ⟨z,hz⟩
    change (u:E)-v ∈ U
    by_cases hv : u = v
    · rw [hv,sub_self]
      exact U.zero_mem
    by_cases hw : u = w
    · rw [hw]
      exact mem_sup_right (mem_span_singleton_self _)
    have hm : s.normalize u ∈ s.cut n := by
      refine ⟨s.mem_body hv hw,?_⟩
      rw [s.eval_normalize hn,show ⟪n,(u:E)⟫ = b from hz',sub_self,mul_zero]
    rw [s.displacement u hv hw]
    exact add_mem (mem_sup_left (smul_mem _ _ (subset_span hm)))
      (mem_sup_right (smul_mem _ _ (mem_span_singleton_self _)))
  have hconv := convexHull_min hsub hc
  rw [hn.1.contact_hull h] at hconv
  exact hconv ⟨hx,hx'⟩

/-- The open patch of the facet spans its entire tangent hyperplane.
Only the axial line is lost in projecting to the section. -/
theorem tangent_le (h : FiniteHull P) (hn : Incident v w n b) :
    LinearMap.ker (innerₗ E n) ≤ span ℝ (s.cut n) ⊔ ℝ ∙ ((w:E)-v) := by
  intro u hu
  change ⟪n,u⟫ = 0 at hu
  obtain ⟨x,hx,hb,ε,hε,hball⟩ := hn.1.2.2
  let t := ε / (‖u‖ + 1)
  have ht : 0 < t := by unfold t; positivity
  have hd : dist (x + t • u) x < ε := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le]
    unfold t
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith
  have hy : ⟪n,x + t • u⟫ = b := by
    rw [inner_add_right,real_inner_smul_right,hu,mul_zero,add_zero,hb]
  have hs := sub_mem (s.cut_axial h hn (hball _ hd hy) hy) (s.cut_axial h hn hx hb)
  rw [sub_sub_sub_cancel_right,add_sub_cancel_left] at hs
  exact (Submodule.smul_mem_iff _ ht.ne').mp hs

theorem rank_cut (h : FiniteHull P) (hi : (interior P).Nonempty) (hn : Incident v w n b) :
    Module.finrank ℝ (span ℝ (s.cut n)) = 2 := by
  have hlo := finrank_mono (s.tangent_le h hn)
  have hr := LinearMap.finrank_range_add_finrank_ker (innerₗ E n)
  have hr' := (LinearMap.range (innerₗ E n)).finrank_le
  rw [show Module.finrank ℝ E = 4 by simp [E]] at hr
  rw [Module.finrank_self] at hr'
  have he := finrank_sup_add_finrank_inf_eq (span ℝ (s.cut n)) (ℝ ∙ ((w:E)-v))
  rw [finrank_span_singleton (sub_ne_zero.mpr (Subtype.coe_injective.ne s.edge.1.symm))] at he
  have hlt : span ℝ (s.cut n) < span ℝ s.body := by
    refine lt_of_le_not_ge (span_mono (fun _ hx => hx.1)) fun hsub => ?_
    have hker : span ℝ (s.cut n) ≤ LinearMap.ker (innerₗ E n) :=
      span_le.mpr (fun _ hx => hx.2)
    have hn' : ⟪n,(w:E)-v⟫ = 0 := by rw [inner_sub_right,hn.2.1,hn.2.2,sub_self]
    have htop : span ℝ s.body ⊔ ℝ ∙ ((w:E)-v) ≤ LinearMap.ker (innerₗ E n) :=
      sup_le (hsub.trans hker) (span_le.mpr (singleton_subset_iff.mpr hn'))
    rw [s.span_sup h hi] at htop
    have hzero : ⟪n,n⟫ = 0 := htop mem_top
    rw [real_inner_self_eq_norm_sq,hn.1.1] at hzero
    norm_num at hzero
  have hup := finrank_lt_finrank_of_lt hlt
  rw [s.rank_span h hi] at hup
  omega

theorem cut_nonempty (h : FiniteHull P) (hi : (interior P).Nonempty)
    (hn : Incident v w n b) : (s.cut n).Nonempty := by
  by_contra hem
  have hr := s.rank_cut h hi hn
  rw [Set.not_nonempty_iff_eq_empty.mp hem,span_empty,finrank_bot] at hr
  omega

theorem cut_dimension (h : FiniteHull P) (hi : (interior P).Nonempty)
    (hn : Incident v w n b) : Module.finrank ℝ (vectorSpan ℝ (s.cut n)) = 1 := by
  have he := s.rank_of_subset (A := s.cut n) (fun _ hx => hx.1) (s.cut_nonempty h hi hn)
  rw [s.rank_cut h hi hn] at he
  omega

theorem cut_exposed (hn : Incident v w n b) : IsExposed ℝ s.body (s.cut n) := by
  rintro ⟨x,hx,hx'⟩
  refine ⟨innerSL ℝ n, ?_⟩
  ext y
  constructor
  · rintro ⟨hy,he⟩
    exact ⟨hy,fun z hz => (s.nonpos hn hz).trans_eq he.symm⟩
  · rintro ⟨hy,hmax⟩
    exact ⟨hy,le_antisymm (s.nonpos hn hy) (hx'.symm.trans_le (hmax x hx))⟩

/-- An incident facet induces an actual exposed edge of the finite polygon. -/
theorem cut_edge (h : FiniteHull P) (hi : (interior P).Nonempty)
    (hn : Incident v w n b) :
    ∃ x y : Vertex s.body, Edge s.body x y ∧ s.cut n = segment ℝ (x:E) (y:E) := by
  have he := s.cut_exposed hn
  have hf := s.body_finite h
  have herr := s.cut_dimension h hi hn
  have line : Collinear ℝ (s.cut n) := collinear_iff_finrank_le_one.mpr herr.le
  have sub := he.isExtreme.extremePoints_subset_extremePoints
  have fin := hf.vertices.subset sub
  have hull := closure_convexHull_extremePoints (he.isCompact hf.compact) (he.convex hf.convex)
  rw [(fin.isCompact_convexHull ℝ).isClosed.closure_eq] at hull
  obtain ⟨x,hx⟩ := (he.isCompact hf.compact).extremePoints_nonempty (s.cut_nonempty h hi hn)
  have hpair : ∃ y ∈ (s.cut n).extremePoints ℝ, x ≠ y := by
    by_contra! hy
    have hsub : (s.cut n).extremePoints ℝ ⊆ {x} := fun y h => (hy y h).symm
    have hs := convexHull_mono (𝕜 := ℝ) hsub
    rw [hull,convexHull_singleton] at hs
    have hs' : (s.cut n).Subsingleton := by
      intro a ha b hb
      exact (show a = x from hs ha).trans (show b = x from hs hb).symm
    rw [vectorSpan_of_subsingleton ℝ hs',finrank_bot] at herr
    contradiction
  obtain ⟨y,hy,hxy⟩ := hpair
  have htwo : (s.cut n).extremePoints ℝ = {x,y} := by
    refine Set.Subset.antisymm ?_ (insert_subset hx (singleton_subset_iff.mpr hy))
    intro z hz
    by_cases hzx : z = x
    · exact Or.inl hzx
    by_cases hzy : z = y
    · exact Or.inr hzy
    have hcol : Collinear ℝ ({x,y,z} : Set E) := line.subset (insert_subset hx.1
      (insert_subset hy.1 (singleton_subset_iff.mpr hz.1)))
    rcases hcol.wbtw_or_wbtw_or_wbtw with hw | hw | hw
    · exact ((mem_extremePoints_iff_forall_segment.mp hy).2 _ hx.1 _ hz.1
        (mem_segment_iff_wbtw.mpr hw)).elim (fun h => (hxy h).elim) (fun h => (hzy h).elim)
    · exact ((mem_extremePoints_iff_forall_segment.mp hz).2 _ hy.1 _ hx.1
        (mem_segment_iff_wbtw.mpr hw)).elim (fun h => (hzy h.symm).elim) (fun h => (hzx h.symm).elim)
    · exact ((mem_extremePoints_iff_forall_segment.mp hx).2 _ hz.1 _ hy.1
        (mem_segment_iff_wbtw.mpr hw)).elim (fun h => (hzx h).elim) (fun h => (hxy.symm h).elim)
  rw [htwo,convexHull_pair] at hull
  exact ⟨⟨x,sub hx⟩,⟨y,sub hy⟩,⟨fun h' => hxy (congrArg Subtype.val h'),hull.symm ▸ he⟩,
    hull.symm⟩

end EdgeSection
end CrystalLean.Classification.Polytope
end
