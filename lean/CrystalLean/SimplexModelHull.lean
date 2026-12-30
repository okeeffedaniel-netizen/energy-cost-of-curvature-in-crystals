module
public import CrystalLean.SimplexGraph
public import Mathlib.Analysis.Convex.Combination

@[expose] public section
/-! # Coordinate inequalities for the right simplex in Theorem 10.1

The remaining mass at the origin makes the barycentric weights sum to one.
The classification result therefore applies to the same set used for
coordinate integration. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.SimplexModelHull
open Set SimplexGraph

def region : Set E := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

theorem region_convex : Convex ℝ region := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro i
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · change ∑ i, (a * x i + b * y i) ≤ 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact (add_le_add (mul_le_of_le_one_right ha hx.2)
      (mul_le_of_le_one_right hb hy.2)).trans_eq hab

theorem model_mem (i : Option (Fin 4)) : model i ∈ region := by
  cases i with
  | none => simp [model,region]
  | some j =>
    constructor
    · intro k
      simp [model,PiLp.single_apply]
      split <;> norm_num
    · simp [model,PiLp.single_apply]

theorem model_hull : convexHull ℝ (range model) = region := by
  apply Set.Subset.antisymm
  · exact convexHull_min (range_subset_iff.mpr model_mem) region_convex
  intro x hx
  let w : Option (Fin 4) → ℝ := fun j => j.elim (1 - ∑ i, x i) (fun i => x i)
  have hw : ∀ i ∈ Finset.univ, 0 ≤ w i := by
    rintro (_|i) _
    · exact sub_nonneg.mpr hx.2
    · exact hx.1 i
  have hw₁ : ∑ i, w i = 1 := by simp [Fintype.sum_option,w]
  have he : ∑ i, w i • model i = x := by
    rw [Fintype.sum_option, Fin.sum_univ_four]
    ext j
    fin_cases j <;> simp [w, model]
  exact he ▸ (convex_convexHull ℝ (range model)).sum_mem (z := model) hw hw₁
    (fun i _ => subset_convexHull ℝ _ (mem_range_self i))

theorem simplex_classification {X : Type*} (N : Net X) {v : X} (hv : N.b v) :
    ∃ (a : X) (s : ℝ) (Q : E ≃ₗᵢ[ℝ] E), 0 < s ∧
      (fun t : E => N.p a + Q (s • t)) '' region = convexHull ℝ (range N.p) := by
  rw [← model_hull]
  exact SimplexGraph.simplex_classification N hv

end CrystalLean.Classification.SimplexModelHull
end
