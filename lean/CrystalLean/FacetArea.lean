module
public import CrystalLean.CubeArea
public import CrystalLean.FiniteHalfspaces
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
open Submodule

/-! Area of a polytope by summing the closed faces. Intersections of
distinct supporting hyperplanes meeting the body have dimension at most two. -/

def patch (P : Set V) (n : V) (b : ℝ) := {x ∈ P | ⟪n,x⟫ = b}

def area3 (S : Set V) := ENNReal.ofReal (Real.pi/6) * (μH[3] : Measure V) S

theorem area3_image (f : W3 → V) (hf : Isometry f) (S : Set W3) :
    area3 (f '' S) = volume S := by
  rw [area3,hf.hausdorffMeasure_image (Or.inl (by norm_num)),hausdorff3_eq_volume]

private theorem in_tangent {A : Set V} {n x : V} {b : ℝ}
    (h : ∀ y ∈ A, ⟪n,y⟫ = b) (hx : x ∈ A) : vectorSpan ℝ A ≤ (ℝ ∙ n)ᗮ := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ hx,span_le]
  rintro _ ⟨y,hy,rfl⟩
  rw [SetLike.mem_coe,mem_orthogonal_singleton_iff_inner_right]
  change ⟪n,y - x⟫ = 0
  rw [
    inner_sub_right,h y hy,h x hx,sub_self]

private theorem meet_rank {A : Set V} {n m x y : V} {b c : ℝ}
    (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hne : n ≠ m) (hp : ⟪n,y⟫ < b) (hq : ⟪m,y⟫ < c)
    (h : ∀ z ∈ A, ⟪n,z⟫ = b) (k : ∀ z ∈ A, ⟪m,z⟫ = c) (hx : x ∈ A) :
    Module.finrank ℝ (vectorSpan ℝ A) < 3 := by
  have : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp [V]⟩
  have hn0 : n ≠ 0 := by intro e; simp [e] at hn
  rw [← finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 3) hn0]
  apply finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (in_tangent h hx) ?_
  intro hle
  let r := ⟪n,m⟫
  let u := m - r • n
  have hou : ⟪n,u⟫ = 0 := by
    unfold u r
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn]
    ring
  have hum : ⟪m,u⟫ = 0 := mem_orthogonal_singleton_iff_inner_right.mp
    ((in_tangent k hx) (hle (mem_orthogonal_singleton_iff_inner_right.mpr hou)))
  have huz : u = 0 := inner_self_eq_zero.mp (show ⟪u,u⟫ = 0 by
    change ⟪m - r • n,u⟫ = 0
    rw [inner_sub_left,real_inner_smul_left,hum,hou,mul_zero,sub_zero])
  have he : m = r • n := sub_eq_zero.mp huz
  rw [he,norm_smul,Real.norm_eq_abs,hn,mul_one] at hm
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hm with hr|hr
  · rw [hr,one_smul] at he
    exact hne he.symm
  have hcx := k x hx
  rw [he,hr,neg_one_smul,inner_neg_left] at hq hcx
  linarith [h x hx]

private theorem patch_null {P : Set V} {n m y : V} {b c : ℝ}
    (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hne : n ≠ m) (hp : ⟪n,y⟫ < b) (hq : ⟪m,y⟫ < c) :
    AEDisjoint (μH[3] : Measure V) (patch P n b) (patch P m c) := by
  let S := {x : V | ⟪n,x⟫ = b} ∩ {x : V | ⟪m,x⟫ = c}
  refine measure_mono_null (s := patch P n b ∩ patch P m c) (t := S) (fun _ h => ⟨h.1.2,h.2.2⟩) ?_
  rcases S.eq_empty_or_nonempty with e|hs
  · rw [e, measure_empty]
  have hc : Convex ℝ S := (convex_hyperplane (innerₗ V n).isLinear b).inter
    (convex_hyperplane (innerₗ V m).isLinear c)
  have hd : dimH S < ((3 : NNReal) : ℝ≥0∞) := by
    rw [Real.Convex.dimH_eq_finrank_vectorSpan hc hs]
    exact_mod_cast meet_rank (A := S) hn hm hne hp hq (fun _ h => h.1)
      (fun _ h => h.2) hs.choose_spec
  simpa using hausdorffMeasure_of_dimH_lt hd

private theorem frontier_patches {ι : Type*} [Finite ι] {P : Set V} {N : ι → V} {B : ι → ℝ}
    (hP : P = {x | ∀ i, ⟪N i,x⟫ ≤ B i}) (hu : ∀ i, ‖N i‖ = 1) (hc : IsClosed P) :
    frontier P = ⋃ i, patch P (N i) (B i) := by
  rw [frontier,hc.closure_eq]
  subst P
  ext x
  constructor
  · rintro ⟨hx,hx'⟩
    by_contra h
    let U (i : ι) := {z : V | ⟪N i,z⟫ < B i}
    have ho (i : ι) : IsOpen (U i) := isOpen_lt (by fun_prop) continuous_const
    apply hx'
    refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      ((isOpen_iInter_of_finite ho).mem_nhds (x := x) ?_) ?_)
    · exact mem_iInter.mpr fun i =>
        lt_of_le_of_ne (hx i) (fun e => h (mem_iUnion.mpr ⟨i,hx,e⟩))
    · exact fun _ hz i => le_of_lt (mem_iInter.mp hz i)
  · intro hx
    obtain ⟨i,hx',he⟩ := mem_iUnion.mp hx
    refine ⟨hx',fun h => ?_⟩
    obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
    have hd : x + (ε/2) • N i ∈ ball x ε := by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg
        (by positivity),hu]
      linarith
    have hi := hb hd i
    rw [inner_add_right,real_inner_smul_right,he,real_inner_self_eq_norm_sq,hu] at hi
    linarith

theorem surface_halfspaces {ι : Type*} [Fintype ι] {P : Set V} {N : ι → V} {B : ι → ℝ}
    (hP : P = {x | ∀ i, ⟪N i,x⟫ ≤ B i}) (hu : ∀ i, ‖N i‖ = 1)
    (hi : ∃ y, ∀ i, ⟪N i,y⟫ < B i) (hn : Function.Injective N) :
    surface P = ∑ i, area3 (patch P (N i) (B i)) := by
  have hc : IsClosed P := by
    rw [hP, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  obtain ⟨y,hy⟩ := hi
  rw [surface,frontier_patches hP hu hc,measure_iUnion₀,tsum_fintype,Finset.mul_sum]
  · rfl
  · exact fun i j h => patch_null (hu i) (hu j) (hn.ne h) (hy i) (hy j)
  · intro i
    exact (hc.inter (isClosed_eq (f := fun z => ⟪N i,z⟫) (g := fun _ => B i)
      (by fun_prop) continuous_const)).measurableSet.nullMeasurableSet

end CrystalLean.Shell
end

