module
public import CrystalLean.PolyIncidence
public import CrystalLean.FiveStar
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope
open Set

/-! # Scaled edge rays of an actual polytope
Exhaustion alone implies spanning in full dimension. Distinct exposed
edges give distinct exposed rays, independently of the chosen positive
rescalings and without using a holonomy or link hypothesis. -/

variable {P : Set E}

theorem FiniteHull.span_rays (h : FiniteHull P) (hi : (interior P).Nonempty)
    (v : Vertex P) {n : ℕ} (g : Fin n → Vertex P) (r : Fin n → E)
    (cover : ∀ w, Edge P v w → ∃ i, g i = w)
    (hr : ∀ i, ∃ t : ℝ, 0 < t ∧ r i = t • ((g i : E) - v)) :
    Submodule.span ℝ (Set.range r) = ⊤ := by
  apply h.span_eq_top hi v
  intro w hw
  obtain ⟨i, rfl⟩ := cover w hw
  obtain ⟨t, ht, he⟩ := hr i
  have hm : r i ∈ Submodule.span ℝ (Set.range r) := Submodule.subset_span ⟨i, rfl⟩
  have hsm := (Submodule.span ℝ (Set.range r)).smul_mem t⁻¹ hm
  rwa [he, inv_smul_smul₀ ht.ne'] at hsm

theorem FiniteHull.four_independent (h : FiniteHull P) (hi : (interior P).Nonempty)
    (v : Vertex P) (g : Fin 4 → Vertex P) (r : Fin 4 → E)
    (cover : ∀ w, Edge P v w → ∃ i, g i = w)
    (hr : ∀ i, ∃ t : ℝ, 0 < t ∧ r i = t • ((g i : E) - v)) :
    LinearIndependent ℝ r := by
  exact linearIndependent_of_top_le_span_of_card_eq_finrank
    (h.span_rays hi v g r cover hr).ge (by simp [E])

/-- The supporting form of an exposed segment is strict at every other
vertex, because an extreme point on a segment has to be an endpoint. -/
theorem Edge.exposing_form {v w : Vertex P} (e : Edge P v w) :
    ∃ f : E →ₗ[ℝ] ℝ, f ((w : E) - v) = 0 ∧
      ∀ z : Vertex P, z ≠ v → z ≠ w → 0 < f ((z : E) - v) := by
  have hv := left_mem_segment ℝ (v : E) (w : E)
  have hw := right_mem_segment ℝ (v : E) (w : E)
  obtain ⟨l, hl⟩ := e.2 ⟨v, hv⟩
  have hv' := hv
  rw [hl] at hv' hw
  have hEq : l w = l v := le_antisymm (hv'.2 _ hw.1) (hw.2 _ hv'.1)
  refine ⟨-l.toLinearMap, ?_, ?_⟩
  · change -l ((w : E) - v) = 0
    rw [map_sub, hEq, sub_self, neg_zero]
  intro z hzv hzw
  have hlt : l z < l v := by
    apply lt_of_le_of_ne (hv'.2 _ z.property.1)
    intro h
    have hm : (z : E) ∈ segment ℝ (v : E) (w : E) := by
      rw [hl]
      exact ⟨z.property.1, fun y hy => (hv'.2 _ hy).trans_eq h.symm⟩
    rcases (mem_extremePoints_iff_forall_segment.mp z.property).2
      _ v.property.1 _ w.property.1 hm with he | he
    · exact hzv (Subtype.ext he.symm)
    · exact hzw (Subtype.ext he.symm)
  change 0 < -l ((z : E) - v)
  rw [map_sub, neg_sub, sub_pos]
  exact hlt

theorem five_exposed (v : Vertex P) (g : Fin 5 → Vertex P) (r : Fin 5 → E)
    (inj : Function.Injective g) (edge : ∀ i, Edge P v (g i))
    (hr : ∀ i, ∃ t : ℝ, 0 < t ∧ r i = t • ((g i : E) - v)) :
    FiveRays.Exposed r := by
  intro i
  obtain ⟨f, hf, hg⟩ := (edge i).exposing_form
  refine ⟨f, ?_, ?_⟩
  · obtain ⟨t, _, ht⟩ := hr i
    rw [ht, map_smul, hf, smul_zero]
  intro j hji
  obtain ⟨t, ht, he⟩ := hr j
  rw [he, map_smul, smul_eq_mul]
  exact mul_pos ht (hg _ (edge j).1.symm (inj.ne hji))

end CrystalLean.Classification.Polytope
end
