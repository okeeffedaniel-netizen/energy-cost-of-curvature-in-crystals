module
public import CrystalLean.TransverseSection
public import CrystalLean.PolygonCycle
public import Mathlib.Analysis.Convex.Combination

@[expose] public section
/-! Vertex sections of individual facets. One exposing form at the
vertex gives compatible level-one representatives for all edge rays,
including rays shared between several facet polygons. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope
open Set ModelUnfolding
open scoped RealInnerProductSpace
open Submodule

variable {P : Set E} {v : Vertex P} {n : E} {b : ℝ}

structure VertexSection (v : Vertex P) where
  f : E →ₗ[ℝ] ℝ
  positive : ∀ w : Vertex P, w ≠ v → 0 < f ((w:E)-v)

def FiniteHull.vertexSection (h : FiniteHull P) (v : Vertex P) : VertexSection v := by
  let l := (h.expose v).choose
  refine ⟨-l.toLinearMap,fun w hw => ?_⟩
  change 0 < -l ((w:E)-v)
  rw [map_sub,neg_sub,sub_pos]
  exact (h.expose v).choose_spec w hw

namespace VertexSection

abbrev Neighbor (v : Vertex P) (n : E) (b : ℝ) :=
  {w : Vertex P // Edge P v w ∧ ⟪n,(w:E)⟫ = b}

variable (s : VertexSection v)

def normalize (x : E) : E := (s.f (x-v))⁻¹ • (x-v)

def cut (n : E) (b : ℝ) :=
  convexHull ℝ (Set.range fun w : Neighbor v n b => s.normalize w.val)

theorem cut_finite (h : FiniteHull P) (n : E) (b : ℝ) : FiniteHull (s.cut n b) := by
  let : Finite (Vertex P) := h.vertices.to_subtype
  exact ⟨_,finite_range _,rfl⟩

theorem generator (w : Neighbor v n b) : s.normalize w.val ∈ s.cut n b :=
  subset_convexHull _ _ ⟨w,rfl⟩

theorem level {x : E} (hx : x ∈ s.cut n b) : s.f x = 1 := by
  let d := fun w : Neighbor v n b => s.normalize w.val
  have hsub : range d ⊆ s.f ⁻¹' {1} := by
    rintro _ ⟨w,rfl⟩
    change s.f (s.normalize w.val) = 1
    rw [normalize,map_smul,smul_eq_mul,inv_mul_cancel₀ (s.positive w.val w.property.1.1.symm).ne']
  exact convexHull_min hsub ((convex_singleton (1:ℝ)).linear_preimage s.f) hx

theorem tangent (hv : ⟪n,(v:E)⟫ = b) {x : E} (hx : x ∈ s.cut n b) : ⟪n,x⟫ = 0 := by
  let d := fun w : Neighbor v n b => s.normalize w.val
  have hsub : range d ⊆ (innerₗ E n) ⁻¹' {0} := by
    rintro _ ⟨w,rfl⟩
    change ⟪n,s.normalize w.val⟫ = 0
    rw [normalize,real_inner_smul_right,inner_sub_right,hv,w.property.2,sub_self,mul_zero]
  exact convexHull_min hsub ((convex_singleton (0:ℝ)).linear_preimage (innerₗ E n)) hx

theorem normalized_inj {x y : Neighbor v n b}
    (he : s.normalize x.val = s.normalize y.val) : x = y := by
  obtain ⟨l,hx,hp⟩ := x.property.1.exposing_form
  have e := congrArg l he
  simp only [normalize,map_smul,hx,mul_zero,smul_eq_mul] at e
  by_contra hne
  have hlt := mul_pos (inv_pos.mpr (s.positive _ y.property.1.1.symm))
    (hp y.val y.property.1.1.symm (Subtype.val_injective.ne (Ne.symm hne)))
  exact hlt.ne e

/-- A generator is extreme, since the form exposing its original edge
is strictly positive on all other generators. -/
theorem vertex (h : FiniteHull P) (w : Neighbor v n b) :
    s.normalize w.val ∈ (s.cut n b).extremePoints ℝ := by
  obtain ⟨l,hw,hp⟩ := w.property.1.exposing_form
  by_contra hne
  have hs : (s.cut n b).extremePoints ℝ ⊆ {z | 0 < l z} := by
    intro z hz
    obtain ⟨u,rfl⟩ := extremePoints_convexHull_subset hz
    have huw : u ≠ w := by rintro rfl; exact hne hz
    change 0 < l (s.normalize u.val)
    rw [normalize,map_smul,smul_eq_mul]
    exact mul_pos (inv_pos.mpr (s.positive _ u.property.1.1.symm))
      (hp _ u.property.1.1.symm (Subtype.val_injective.ne huw))
  have hc := convexHull_min hs (convex_halfSpace_gt (f := l) ⟨map_add l,map_smul l⟩ 0)
  rw [(s.cut_finite h n b).hull_extreme] at hc
  have hh : 0 < l (s.normalize w.val) := hc (s.generator w)
  rw [normalize,map_smul,hw,smul_zero] at hh
  exact hh.false

theorem vertex_equiv (h : FiniteHull P) (_hf : Facet P n b) (_hv : ⟪n,(v:E)⟫ = b) :
    ∃ q : Neighbor v n b ≃ Vertex (s.cut n b), ∀ w, (q w : E) = s.normalize w.val := by
  let g : Neighbor v n b → Vertex (s.cut n b) := fun w => ⟨_,s.vertex h w⟩
  have hi : Function.Injective g := fun _ _ e => s.normalized_inj (congrArg Subtype.val e)
  have hs : Function.Surjective g := by
    intro x
    obtain ⟨w,hw⟩ := extremePoints_convexHull_subset x.property
    exact ⟨w,Subtype.ext hw⟩
  exact ⟨Equiv.ofBijective g ⟨hi,hs⟩,fun _ => rfl⟩

/-- Every displacement in the facet is a conic combination of its
incident edge directions, in any numbering covering those directions. -/
theorem generated_cut (h : FiniteHull P) (hf : Facet P n b) (hv : ⟪n,(v:E)⟫ = b)
    {ι : Type*} [Fintype ι] (d : ι → E)
    (cover : ∀ w : Neighbor v n b, ∃ i, d i = s.normalize w.val)
    {x : E} (hx : x ∈ P) (hx' : ⟪n,x⟫ = b) : x - v ∈ generated d := by
  let I := {w : Vertex P // Edge P v w}
  let : Fintype I := h.neighbors v
  obtain ⟨a,ha,he⟩ := h.conic v (fun w : I => w.val) (fun w hw => ⟨⟨w,hw⟩,rfl⟩) hx
  have term (w : I) : a w • ((w.val:E)-v) ∈ generated d := by
    rcases (ha w).eq_or_lt with hz | hp
    · rw [← hz,zero_smul]
      exact generated_zero d
    have hcontact : (w.val:E) ∈ {y ∈ P | ⟪n,y⟫ = b} :=
      positive_mem_face ha he hf.exposed ⟨v.property.1,hv⟩ ⟨hx,hx'⟩ hp
    obtain ⟨i,hi⟩ := cover ⟨w.val,w.property,hcontact.2⟩
    have hs := s.positive w.val w.property.1.symm
    have hm := generated_smul (generated_mem d i) hs.le
    change d i = s.normalize w.val at hi
    rw [hi,normalize,smul_inv_smul₀ hs.ne'] at hm
    exact generated_smul hm hp.le
  rw [he]
  suffices ht : ∀ T : Finset I, (∑ w ∈ T, a w • ((w.val:E)-v)) ∈ generated d from ht _
  classical
  intro T
  induction T using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact generated_zero d
  | @insert u T hu ih => rw [Finset.sum_insert hu]; exact generated_add (term u) ih

theorem mem_span (h : FiniteHull P) (hf : Facet P n b) (hv : ⟪n,(v:E)⟫ = b)
    {x : E} (hx : x ∈ P) (hx' : ⟪n,x⟫ = b) : x - v ∈ span ℝ (s.cut n b) := by
  let : Finite (Vertex P) := h.vertices.to_subtype
  let : Fintype (Neighbor v n b) := Fintype.ofFinite _
  obtain ⟨a,_,he⟩ := s.generated_cut h hf hv (fun w : Neighbor v n b => s.normalize w.val)
    (fun w => ⟨w,rfl⟩) hx hx'
  rw [he]
  exact (span ℝ (s.cut n b)).sum_mem fun w _ => smul_mem _ _ (subset_span (s.generator w))

theorem span_eq (h : FiniteHull P) (hf : Facet P n b) (hv : ⟪n,(v:E)⟫ = b) :
    span ℝ (s.cut n b) = LinearMap.ker (innerₗ E n) := by
  refine le_antisymm (span_le.mpr (fun _ hx => s.tangent hv hx)) ?_
  intro u hu
  change ⟪n,u⟫ = 0 at hu
  obtain ⟨x,hx,hb,ε,hε,hball⟩ := hf.2.2
  let t := ε / (‖u‖ + 1)
  have ht : 0 < t := by unfold t; positivity
  have hd : dist (x + t • u) x < ε := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le]
    unfold t
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith
  have hy : ⟪n,x + t • u⟫ = b := by
    rw [inner_add_right,real_inner_smul_right,hu,mul_zero,add_zero,hb]
  have hs := sub_mem (s.mem_span h hf hv (hball _ hd hy) hy) (s.mem_span h hf hv hx hb)
  rw [sub_sub_sub_cancel_right,add_sub_cancel_left] at hs
  exact (Submodule.smul_mem_iff _ ht.ne').mp hs

theorem rank_span (h : FiniteHull P) (hf : Facet P n b) (hv : ⟪n,(v:E)⟫ = b) :
    Module.finrank ℝ (span ℝ (s.cut n b)) = 3 := by
  rw [s.span_eq h hf hv]
  have hr := LinearMap.finrank_range_add_finrank_ker (innerₗ E n)
  have hr' := (LinearMap.range (innerₗ E n)).finrank_le
  rw [show Module.finrank ℝ E = 4 by simp [E]] at hr
  rw [Module.finrank_self] at hr'
  have hne : LinearMap.ker (innerₗ E n) ≠ ⊤ := by
    intro he
    have hm : n ∈ LinearMap.ker (innerₗ E n) := by rw [he]; exact mem_top
    change ⟪n,n⟫ = 0 at hm
    rw [real_inner_self_eq_norm_sq,hf.1] at hm
    norm_num at hm
  have hh := finrank_lt hne
  rw [show Module.finrank ℝ E = 4 by simp [E]] at hh
  omega

theorem nonempty (h : FiniteHull P) (hf : Facet P n b) (hv : ⟪n,(v:E)⟫ = b) :
    (s.cut n b).Nonempty := by
  by_contra hem
  have hr := s.rank_span h hf hv
  rw [Set.not_nonempty_iff_eq_empty.mp hem,span_empty,finrank_bot] at hr
  omega

private theorem rank_of_subset {A : Set E} (sub : A ⊆ s.cut n b) (hne : A.Nonempty) :
    Module.finrank ℝ (span ℝ A) = Module.finrank ℝ (vectorSpan ℝ A) + 1 := by
  obtain ⟨x,hx⟩ := hne
  have hne : x ≠ 0 := by
    intro e
    have ht := s.level (sub hx)
    rw [e,map_zero] at ht
    exact zero_ne_one ht
  have le : vectorSpan ℝ A ≤ span ℝ A := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hx,span_le]
    rintro _ ⟨y,hy,rfl⟩
    exact sub_mem (subset_span hy) (subset_span hx)
  have hker : vectorSpan ℝ A ≤ LinearMap.ker s.f := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hx,span_le]
    rintro _ ⟨y,hy,rfl⟩
    change s.f (y-x) = 0
    rw [map_sub,s.level (sub hy),s.level (sub hx),sub_self]
  have lt : vectorSpan ℝ A < span ℝ A := by
    refine lt_of_le_not_ge le fun e => ?_
    have he : s.f x = 0 := hker (e (subset_span hx))
    exact one_ne_zero ((s.level (sub hx)).symm.trans he)
  have hsup : span ℝ A ≤ vectorSpan ℝ A ⊔ ℝ ∙ x := by
    apply span_le.mpr
    intro y hy
    have hd : y-x ∈ vectorSpan ℝ A := vsub_mem_vectorSpan ℝ hy hx
    exact sub_add_cancel y x ▸ add_mem (mem_sup_left hd)
      (mem_sup_right (mem_span_singleton_self _))
  have hlt := finrank_lt_finrank_of_lt lt
  have hle := finrank_mono hsup
  have he := finrank_sup_add_finrank_inf_eq (vectorSpan ℝ A) (ℝ ∙ x)
  rw [finrank_span_singleton hne] at he
  omega

theorem dimension (h : FiniteHull P) (_hi : (interior P).Nonempty)
    (hf : Facet P n b) (hv : ⟪n,(v:E)⟫ = b) :
    Module.finrank ℝ (vectorSpan ℝ (s.cut n b)) = 2 := by
  have he := s.rank_of_subset Subset.rfl (s.nonempty h hf hv)
  rw [s.rank_span h hf hv] at he
  omega

/-- Every displacement in this face is a nonnegative multiple of a point
of its polygon. This also covers the zero displacement. -/
theorem conic (h : FiniteHull P) (hf : Facet P n b) (hv : ⟪n,(v:E)⟫ = b)
    {x : E} (hx : x ∈ P) (hx' : ⟪n,x⟫ = b) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ s.cut n b, x-v = t • y := by
  let : Finite (Vertex P) := h.vertices.to_subtype
  let : Fintype (Neighbor v n b) := Fintype.ofFinite _
  let d := fun w : Neighbor v n b => s.normalize w.val
  obtain ⟨a,ha,he⟩ := s.generated_cut h hf hv d (fun w => ⟨w,rfl⟩) hx hx'
  have hp : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => ha i
  rcases hp.eq_or_lt with hzero | hpos
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => ha i)).mp hzero.symm
    obtain ⟨y,hy⟩ := s.nonempty h hf hv
    refine ⟨0,le_rfl,y,hy,?_⟩
    rw [he,zero_smul]
    exact Finset.sum_eq_zero fun i h => by rw [hz i h,zero_smul]
  · have hc := (s.cut_finite h n b).convex.centerMass_mem (z := d)
      (fun i _ => ha i) hpos (fun i _ => s.generator i)
    refine ⟨_,hpos.le,_,hc,?_⟩
    rw [Finset.centerMass,smul_inv_smul₀ hpos.ne',he]

end VertexSection
end CrystalLean.Classification.Polytope
end
