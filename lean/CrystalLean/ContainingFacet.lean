module
public import CrystalLean.PolyGraph
public import CrystalLean.PolyIncidence
public import CrystalLean.FacetWalk
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Order.Preorder.Finite
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope
open Set ModelUnfolding
open scoped RealInnerProductSpace

/-! # Containing a proper supporting face in a facet
Choose a maximal set of contact vertices among proper supports containing
the given contacts. If the contact face misses a direction of the support
plane, perturb the functional along a form annihilating the face until a
new vertex becomes tight. At maximality the affine hull is the whole
supporting plane, so relative interior gives the open patch required by
the geometric definition of a facet.
-/

variable {P : Set E}

def contact (v : Vertex P) (f : E →ₗ[ℝ] ℝ) : Set E :=
  {x ∈ P | f (x - v) = 0}

def touched (v : Vertex P) (f : E →ₗ[ℝ] ℝ) : Set (Vertex P) :=
  {w | f ((w : E) - v) = 0}

structure ProperSupport (v : Vertex P) (f : E →ₗ[ℝ] ℝ) : Prop where
  nonneg : ∀ w : Vertex P, 0 ≤ f ((w : E) - v)
  positive : ∃ w : Vertex P, 0 < f ((w : E) - v)

theorem mem_contact (v : Vertex P) (f : E →ₗ[ℝ] ℝ) : (v : E) ∈ contact v f :=
  ⟨v.property.1, by rw [sub_self, map_zero]⟩

theorem FiniteHull.contact_convex (h : FiniteHull P) (v : Vertex P) (f : E →ₗ[ℝ] ℝ) :
    Convex ℝ (contact v f) := by
  have hc := ((convex_singleton (0 : ℝ)).linear_preimage f).translate_preimage_left (-(v : E))
  exact h.convex.inter hc

/-- If a nonnegative supporting form is nonzero, it is positive on
some displacement to a vertex, since the incident displacements span. -/
theorem FiniteHull.proper_of_nonzero (h : FiniteHull P) (hi : (interior P).Nonempty)
    (v : Vertex P) (f : E →ₗ[ℝ] ℝ) (hn : ∀ w : Vertex P, 0 ≤ f ((w : E) - v))
    {x : E} (hx : f x ≠ 0) : ProperSupport v f := by
  refine ⟨hn, ?_⟩
  by_contra! hneg
  have ht := h.span_eq_top hi v (LinearMap.ker f)
    (fun w _ => LinearMap.mem_ker.mpr (le_antisymm (hneg w) (hn w)))
  exact hx (LinearMap.mem_ker.mp (by rw [ht]; exact Submodule.mem_top))

/-- A proper support whose contact set does not span the plane can be
enlarged by a finite maximum-ratio construction. -/
theorem FiniteHull.enlarge (h : FiniteHull P) (hi : (interior P).Nonempty)
    (v : Vertex P) (f : E →ₗ[ℝ] ℝ) (hf : ProperSupport v f)
    {x : E} (hx : f x = 0) (hout : x ∉ (affineSpan ℝ (contact v f)).direction) :
    ∃ g : E →ₗ[ℝ] ℝ, ProperSupport v g ∧ touched v f ⊂ touched v g := by
  classical
  let D := (affineSpan ℝ (contact v f)).direction
  obtain ⟨k, hk, hm⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hout inferInstance
  have hkill (w : Vertex P) (hw : w ∈ touched v f) : k ((w : E) - v) = 0 := by
    have hw' : (w : E) ∈ contact v f := ⟨w.property.1, hw⟩
    have hd : (w : E) - v ∈ D := AffineSubspace.vsub_mem_direction
      (mem_affineSpan ℝ hw') (mem_affineSpan ℝ (mem_contact v f))
    have hm' : k ((w : E) - v) ∈ D.map k := ⟨_, hd, rfl⟩
    rw [show D.map k = ⊥ from hm] at hm'
    exact hm'
  let : Finite (Vertex P) := h.vertices.to_subtype
  let T := Set.toFinite {w : Vertex P | 0 < f ((w : E) - v)}
  have ht : T.toFinset.Nonempty := by
    obtain ⟨w, hw⟩ := hf.positive
    exact ⟨w, T.mem_toFinset.mpr hw⟩
  let ratio := fun w : Vertex P => k ((w : E) - v) / f ((w : E) - v)
  obtain ⟨a, ha, hmax⟩ := T.toFinset.exists_max_image ratio ht
  have hpos : 0 < f ((a : E) - v) := T.mem_toFinset.mp ha
  let g := ratio a • f - k
  have eval (u : E) : g u = ratio a * f u - k u := rfl
  have sub : touched v f ⊆ touched v g := by
    intro w hw
    change g ((w : E) - v) = 0
    rw [eval, hkill w hw, show f ((w : E) - v) = 0 from hw, mul_zero, sub_zero]
  have hg : ProperSupport v g := by
    apply h.proper_of_nonzero hi v g _ (x := x)
    · rw [eval, hx, mul_zero, zero_sub]
      exact neg_ne_zero.mpr hk
    intro w
    rcases (hf.nonneg w).eq_or_lt with hw | hw
    · exact le_of_eq (show g ((w : E) - v) = 0 from sub hw.symm).symm
    rw [eval, sub_nonneg]
    exact (div_le_iff₀ hw).mp (hmax w (T.mem_toFinset.mpr hw))
  refine ⟨g, hg, sub, ?_⟩
  intro hsub
  have ha' : a ∈ touched v g := by
    change g ((a : E) - v) = 0
    rw [eval]
    unfold ratio
    rw [div_mul_cancel₀ _ hpos.ne', sub_self]
  exact hpos.ne' (hsub ha')

theorem FiniteHull.maximal_support (h : FiniteHull P) (hi : (interior P).Nonempty)
    (v : Vertex P) (f : E →ₗ[ℝ] ℝ) (hf : ProperSupport v f) :
    ∃ g : E →ₗ[ℝ] ℝ, ProperSupport v g ∧ touched v f ⊆ touched v g ∧
      LinearMap.ker g ≤ (affineSpan ℝ (contact v g)).direction := by
  let : Finite (Vertex P) := h.vertices.to_subtype
  let S := {g : E →ₗ[ℝ] ℝ | ProperSupport v g ∧ touched v f ⊆ touched v g}
  have hS : S.Nonempty := ⟨f, hf, Subset.rfl⟩
  obtain ⟨g, ⟨hg, hsub⟩, hm⟩ := Set.Finite.exists_maximalFor' (touched v) S
    (Set.toFinite _) hS
  refine ⟨g, hg, hsub, ?_⟩
  intro x hx
  by_contra hout
  obtain ⟨k, hk, hs, hn⟩ := h.enlarge hi v g hg (LinearMap.mem_ker.mp hx) hout
  exact hn (hm (j := k) ⟨hk, hsub.trans hs⟩ hs)

/-- Relative interior supplies a metric ball in the contact plane. -/
theorem FiniteHull.contact_patch (h : FiniteHull P)
    (v : Vertex P) (f : E →ₗ[ℝ] ℝ)
    (hd : LinearMap.ker f ≤ (affineSpan ℝ (contact v f)).direction) :
    ∃ x ∈ P, f (x - v) = 0 ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ y : E, dist y x < ε → f (y - v) = 0 → y ∈ P := by
  have hs := (intrinsicInterior_nonempty (h.contact_convex v f)).mpr
    ⟨v, mem_contact v f⟩
  obtain ⟨_, hx⟩ := hs
  obtain ⟨p, hp, rfl⟩ := mem_intrinsicInterior.mp hx
  have hpm := interior_subset hp
  change (p : E) ∈ contact v f at hpm
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  refine ⟨p, hpm.1, hpm.2, ε, hε, ?_⟩
  intro y hy hy'
  have hdir := hd (LinearMap.mem_ker.mpr hy')
  have hs' := AffineSubspace.vadd_mem_of_mem_direction hdir (mem_affineSpan ℝ (mem_contact v f))
  change y - v + v ∈ affineSpan ℝ (contact v f) at hs'
  rw [sub_add_cancel] at hs'
  let q : affineSpan ℝ (contact v f) := ⟨y, hs'⟩
  have hq : q ∈ Metric.ball p ε := hy
  have hm : y ∈ contact v f := hb hq
  exact hm.1

theorem FiniteHull.facet_of_spanning (h : FiniteHull P)
    (v : Vertex P) (f : E →ₗ[ℝ] ℝ) (hf : ProperSupport v f)
    (hd : LinearMap.ker f ≤ (affineSpan ℝ (contact v f)).direction) :
    ∃ (n : E) (b : ℝ), Facet P n b ∧ ∀ z : E, f (z - v) = 0 ↔ ⟪n,z⟫ = b := by
  let u := (InnerProductSpace.toDual ℝ E).symm (-f.toContinuousLinearMap)
  have hu (z : E) : ⟪u,z⟫ = -f z := InnerProductSpace.toDual_symm_apply
  have hne : u ≠ 0 := by
    intro he
    obtain ⟨w, hw⟩ := hf.positive
    have hh := hu ((w : E) - v)
    rw [he, inner_zero_left] at hh
    linarith
  let n : E := ‖u‖⁻¹ • u
  let b : ℝ := ⟪n,v⟫
  have hnorm : 0 < ‖u‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hne)
  have eval (z : E) : ⟪n,z⟫ - b = ‖u‖⁻¹ * -f (z - v) := by
    rw [show b = ⟪n,v⟫ from rfl, ← inner_sub_right]
    exact (real_inner_smul_left _ _ _).trans (congrArg (‖u‖⁻¹ * ·) (hu _))
  have eq (z : E) : f (z - v) = 0 ↔ ⟪n,z⟫ = b := by
    rw [← sub_eq_zero (a := ⟪n,z⟫) (b := b), eval, mul_eq_zero,
      or_iff_right hnorm.ne', neg_eq_zero]
  refine ⟨n, b, ?_, eq⟩
  obtain ⟨x, hx, ht, ε, hε, hb⟩ := h.contact_patch v f hd
  refine ⟨?_, ?_, x, hx, (eq x).mp ht, ε, hε, fun y hy he => hb y hy ((eq y).mpr he)⟩
  · rw [show n = ‖u‖⁻¹ • u from rfl, norm_smul, Real.norm_of_nonneg hnorm.le,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  · refine h.le_of_vertices (innerSL ℝ n) b ?_
    intro w
    change ⟪n,(w : E)⟫ ≤ b
    rw [← sub_nonpos, eval]
    exact mul_nonpos_of_nonneg_of_nonpos hnorm.le (neg_nonpos.mpr (hf.nonneg w))

/-- Every proper support of a full-dimensional polytope through a vertex
extends to a geometric facet containing all its contact vertices. -/
theorem FiniteHull.containing_facet (h : FiniteHull P) (hi : (interior P).Nonempty)
    (v : Vertex P) (f : E →ₗ[ℝ] ℝ)
    (hn : ∀ w : Vertex P, 0 ≤ f ((w : E) - v))
    (hp : ∃ w : Vertex P, 0 < f ((w : E) - v)) :
    ∃ (n : E) (b : ℝ), ModelUnfolding.Facet P n b ∧
      ∀ w : Vertex P, f ((w : E) - v) = 0 → ⟪n,(w : E)⟫ = b := by
  obtain ⟨g, hg, hs, hd⟩ := h.maximal_support hi v f ⟨hn, hp⟩
  obtain ⟨n, b, hf, eq⟩ := h.facet_of_spanning v g hg hd
  exact ⟨n, b, hf, fun w hw => (eq w).mp (hs hw)⟩

end CrystalLean.Classification.Polytope
end
