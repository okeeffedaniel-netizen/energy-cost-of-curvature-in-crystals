module
public import CrystalLean.PolyIncidence
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope
open Set

/-! # Two-ray supporting faces
An objective nonnegative on the incident displacements is nonnegative
on the whole translated polytope. Only its zero directions contribute to
a displacement that stays on its supporting plane. -/

variable {P : Set E}

theorem FiniteHull.linear_nonneg (h : FiniteHull P) (v : Vertex P) (f : E →ₗ[ℝ] ℝ)
    (hn : ∀ w, Edge P v w → 0 ≤ f ((w : E) - v)) {z : E} (hz : z ∈ P) :
    0 ≤ f (z - v) := by
  let : Fintype {w : Vertex P // Edge P v w} := h.neighbors v
  obtain ⟨c, hc, hs⟩ := h.conic v (fun w : {w : Vertex P // Edge P v w} => w.val)
    (fun w hw => ⟨⟨w, hw⟩, rfl⟩) hz
  rw [hs, map_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [map_smul, smul_eq_mul]
  exact mul_nonneg (hc i) (hn _ i.property)

theorem FiniteHull.pair_mem (h : FiniteHull P) (v x y : Vertex P) (f : E →ₗ[ℝ] ℝ)
    (hn : ∀ w, Edge P v w → 0 ≤ f ((w : E) - v))
    (he : ∀ w, Edge P v w → f ((w : E) - v) = 0 → w = x ∨ w = y)
    {z : E} (hz : z ∈ P) (hzero : f (z - v) = 0) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ z - v = α • ((x : E) - v) + β • ((y : E) - v) := by
  let I := {w : Vertex P // Edge P v w}
  let : Fintype I := h.neighbors v
  obtain ⟨c, hc, hs⟩ := h.conic v (fun w : I => w.val) (fun w hw => ⟨⟨w, hw⟩, rfl⟩) hz
  let d := fun i : I => (i.val : E) - v
  have hv : ∑ i, c i * f (d i) = 0 := by
    rw [hs, map_sum] at hzero
    simp only [map_smul, smul_eq_mul] at hzero
    exact hzero
  have ht (i : I) : c i * f (d i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (hc j) (hn _ j.property))).mp hv i (Finset.mem_univ _)
  rw [hs]
  let Q := fun u : E =>
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ u = α • ((x : E) - v) + β • ((y : E) - v)
  have h0 : Q 0 := ⟨0, 0, le_rfl, le_rfl, by simp⟩
  refine Finset.sum_induction (fun i => c i • d i) Q ?_ h0 ?_
  · rintro _ _ ⟨a, b, ha, hb, rfl⟩ ⟨r, s, hr, hs', rfl⟩
    exact ⟨a + r, b + s, add_nonneg ha hr, add_nonneg hb hs', by rw [add_smul, add_smul]; abel⟩
  intro i _
  rcases mul_eq_zero.mp (ht i) with hi | hi
  · rwa [hi, zero_smul]
  rcases he _ i.property hi with e | e
  · exact ⟨c i, 0, hc i, le_rfl, by simp [d, e]⟩
  · exact ⟨0, c i, le_rfl, hc i, by simp [d, e]⟩

theorem FiniteHull.pair (h : FiniteHull P) (v x y : Vertex P) (f : E →ₗ[ℝ] ℝ)
    (hn : ∀ w, Edge P v w → 0 ≤ f ((w : E) - v))
    (he : ∀ w, Edge P v w → f ((w : E) - v) = 0 → w = x ∨ w = y) :
    (∀ w : Vertex P, 0 ≤ f ((w : E) - v)) ∧
    ∀ w : Vertex P, f ((w : E) - v) = 0 →
      ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ (w : E) - v = α • ((x : E) - v) + β • ((y : E) - v) :=
  ⟨fun w => h.linear_nonneg v f hn w.property.1,
   fun w => h.pair_mem v x y f hn he w.property.1⟩

/-- An edge leaving a supporting plane exists at each vertex of the
plane whenever the polytope has a point strictly above the plane. -/
theorem FiniteHull.positive_neighbor_of_mem (h : FiniteHull P) (v x : Vertex P)
    (f : E →ₗ[ℝ] ℝ) (hx : f ((x : E) - v) = 0)
    {z : E} (hz : z ∈ P) (hw : 0 < f (z - v)) :
    ∃ u, Edge P x u ∧ 0 < f ((u : E) - x) := by
  by_contra! hall
  have hneg : 0 ≤ (-f) (z - x) :=
    h.linear_nonneg x (-f) (fun w he => neg_nonneg.mpr (hall w he)) hz
  change 0 ≤ -f (z - x) at hneg
  rw [map_sub] at hx hw hneg
  linarith

theorem FiniteHull.positive_neighbor (h : FiniteHull P) (v x : Vertex P) (f : E →ₗ[ℝ] ℝ)
    (hx : f ((x : E) - v) = 0) {w : Vertex P} (hw : 0 < f ((w : E) - v)) :
    ∃ u, Edge P x u ∧ 0 < f ((u : E) - x) :=
  h.positive_neighbor_of_mem v x f hx w.property.1 hw

end CrystalLean.Classification.Polytope
end
