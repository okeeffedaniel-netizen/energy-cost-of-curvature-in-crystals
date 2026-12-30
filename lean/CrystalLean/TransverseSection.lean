module
public import CrystalLean.SimpleDeficit
public import CrystalLean.BoundaryCover
public import CrystalLean.FiniteFacets

@[expose] public section
/-! The transverse polygon of an exposed edge. Project away the edge
direction and cut the remaining cone by a positive level set of an
exposing functional. The resulting finite hull has affine dimension two. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope
open Set CrystalLean.Census ModelUnfolding
open scoped RealInnerProductSpace
open Submodule

variable {P : Set E} {v w : Vertex P}

/-- The choice of a transverse section only requires a form exposing the edge. -/
structure EdgeSection (v w : Vertex P) where
  edge : Edge P v w
  f : E →ₗ[ℝ] ℝ
  axial : f ((w:E)-v) = 0
  positive : ∀ z : Vertex P, z ≠ v → z ≠ w → 0 < f ((z:E)-v)

def Edge.sectionData (e : Edge P v w) : EdgeSection v w :=
  ⟨e, e.exposing_form.choose, e.exposing_form.choose_spec.1, e.exposing_form.choose_spec.2⟩

namespace EdgeSection

variable (s : EdgeSection v w)

def normalize (x : E) : E := (s.f (x-v))⁻¹ • projRay ((w:E)-v) (x-v)

def generators : Set E := s.normalize '' {x ∈ P.extremePoints ℝ | x ≠ v ∧ x ≠ w}

def body : Set E := convexHull ℝ s.generators

theorem body_finite (h : FiniteHull P) : FiniteHull s.body :=
  ⟨s.generators, Set.Finite.image s.normalize (h.vertices.subset (fun _ hx => hx.1)), rfl⟩

theorem mem_body {z : Vertex P} (hz : z ≠ v) (hz' : z ≠ w) : s.normalize z ∈ s.body :=
  subset_convexHull ℝ _ ⟨z, ⟨z.property,Subtype.coe_injective.ne hz,Subtype.coe_injective.ne hz'⟩,rfl⟩

theorem normalized_pos {x : E} (hx : x ∈ P.extremePoints ℝ) (hv : x ≠ v) (hw : x ≠ w) :
    0 < s.f (x-v) :=
  s.positive ⟨x,hx⟩ (fun e => hv (congrArg Subtype.val e)) (fun e => hw (congrArg Subtype.val e))

theorem level {x : E} (hx : x ∈ s.body) : s.f x = 1 := by
  have sub : s.generators ⊆ s.f ⁻¹' {1} := by
    rintro _ ⟨z,⟨hz,hv,hw⟩,rfl⟩
    change s.f (s.normalize z) = 1
    rw [normalize, map_smul, smul_eq_mul, projRay, map_sub s.f (z-v) _, map_smul, s.axial, smul_zero,
      sub_zero, inv_mul_cancel₀ (s.normalized_pos hz hv hw).ne']
  exact convexHull_min sub ((convex_singleton (1:ℝ)).linear_preimage s.f) hx

theorem ne_zero {x : E} (hx : x ∈ s.body) : x ≠ 0 := by
  intro he
  have ht := s.level hx
  rw [he,map_zero] at ht
  exact zero_ne_one ht

theorem orthogonal {x : E} (hx : x ∈ s.body) : ⟪(w:E)-v,x⟫ = 0 := by
  let L := (innerSL ℝ ((w:E)-v)).toLinearMap
  have sub : s.generators ⊆ L ⁻¹' {0} := by
    rintro _ ⟨z,_,rfl⟩
    change ⟪(w:E)-v,s.normalize z⟫ = 0
    have hn : (w:E)-v ≠ 0 := sub_ne_zero.mpr (Subtype.coe_injective.ne s.edge.1.symm)
    rw [normalize, real_inner_smul_right, projRay, inner_sub_right, real_inner_smul_right,
      div_mul_cancel₀ _ (mt inner_self_eq_zero.mp hn), sub_self, mul_zero]
  exact convexHull_min sub ((convex_singleton (0:ℝ)).linear_preimage L) hx

/-- A normalized generator together with the axial direction reconstructs
the full displacement of the vertex. -/
theorem displacement (z : Vertex P) (hz : z ≠ v) (hz' : z ≠ w) :
    (z:E)-v = s.f ((z:E)-v) • s.normalize z +
      (⟪(w:E)-v,(z:E)-v⟫ / ⟪(w:E)-v,(w:E)-v⟫) • ((w:E)-v) := by
  rw [normalize, smul_inv_smul₀ (s.positive z hz hz').ne', projRay, sub_add_cancel]

theorem span_sup (h : FiniteHull P) (hi : (interior P).Nonempty) :
    span ℝ s.body ⊔ ℝ ∙ ((w:E)-v) = ⊤ := by
  apply h.span_eq_top hi v
  intro z e
  by_cases hz : z = w
  · subst z
    exact mem_sup_right (mem_span_singleton_self _)
  rw [s.displacement z e.1.symm hz]
  exact add_mem (mem_sup_left (smul_mem _ _ (subset_span (s.mem_body e.1.symm hz))))
    (mem_sup_right (smul_mem _ _ (mem_span_singleton_self _)))

theorem rank_span (h : FiniteHull P) (hi : (interior P).Nonempty) :
    Module.finrank ℝ (span ℝ s.body) = 3 := by
  have hn := sub_ne_zero.mpr (Subtype.coe_injective.ne s.edge.1.symm)
  have hne : span ℝ s.body ≠ ⊤ := by
    have sub : span ℝ s.body ≤ LinearMap.ker (innerₗ E ((w:E)-v)) :=
      span_le.mpr fun _ hx => s.orthogonal hx
    intro ht
    have he : ⟪(w:E)-v,(w:E)-v⟫ = 0 := sub (by rw [ht]; exact mem_top)
    exact hn (inner_self_eq_zero.mp he)
  have hl := finrank_lt hne
  have he := finrank_sup_add_finrank_inf_eq (span ℝ s.body) (ℝ ∙ ((w:E)-v))
  rw [s.span_sup h hi, finrank_top, finrank_span_singleton hn] at he
  rw [show Module.finrank ℝ E = 4 by simp [E]] at he hl
  omega

theorem nonempty (h : FiniteHull P) (hi : (interior P).Nonempty) : s.body.Nonempty := by
  by_contra hne
  have he := Set.not_nonempty_iff_eq_empty.mp hne
  have hh := s.rank_span h hi
  rw [he,span_empty,finrank_bot] at hh
  omega

/-- On the level one hyperplane, adjoining a single point to the
difference space increases its dimension by exactly one. -/
theorem rank_of_subset {A : Set E} (sub : A ⊆ s.body) (hne : A.Nonempty) :
    Module.finrank ℝ (span ℝ A) = Module.finrank ℝ (vectorSpan ℝ A) + 1 := by
  obtain ⟨x,hx⟩ := hne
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
  rw [finrank_span_singleton (s.ne_zero (sub hx))] at he
  omega

theorem dimension (h : FiniteHull P) (hi : (interior P).Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ s.body) = 2 := by
  have he := s.rank_of_subset (A := s.body) Subset.rfl (s.nonempty h hi)
  rw [s.rank_span h hi] at he
  omega

end EdgeSection
end CrystalLean.Classification.Polytope
end
