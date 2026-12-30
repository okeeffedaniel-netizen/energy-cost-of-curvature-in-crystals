module
public import CrystalLean.PrismGraph
public import Mathlib.Analysis.Convex.Combination

@[expose] public section
/-! # The prism of Theorem 10.1 in coordinates

At fixed height, the four barycentric weights are the slacks of the four
facet inequalities of the disphenoid. Each vertex of the horizontal
section is on the segment connecting two of the eight model vertices. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.PrismModelHull
open Set PrismGraph

def region (L : ℝ) : Set E :=
  {x | |x 1| ≤ x 0 ∧ x 0 ≤ x 2 ∧ x 0 ≤ 1 - x 2 ∧ x 3 ∈ Icc 0 L}

theorem region_convex (L : ℝ) : Convex ℝ (region L) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx₁,hx₂,hx₃,hx₄,hx₅⟩ := hx
  obtain ⟨hy₁,hy₂,hy₃,hy₄,hy₅⟩ := hy
  have mono {p q r s : ℝ} (h : p ≤ q) (k : r ≤ s) :
      a * p + b * r ≤ a * q + b * s :=
    add_le_add (mul_le_mul_of_nonneg_left h ha) (mul_le_mul_of_nonneg_left k hb)
  simp only [region,mem_ofPred_eq,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,mem_Icc,abs_le]
  refine ⟨⟨?_,mono (abs_le.mp hx₁).2 (abs_le.mp hy₁).2⟩,mono hx₂ hy₂,?_,?_,?_⟩
  · linarith only [mono (abs_le.mp hx₁).1 (abs_le.mp hy₁).1]
  · linarith only [mono hx₃ hy₃,hab]
  · exact add_nonneg (mul_nonneg ha hx₄) (mul_nonneg hb hy₄)
  · exact (mono hx₅ hy₅).trans_eq (by rw [← add_mul,hab,one_mul])

theorem model_mem {L : ℝ} (hL : 0 ≤ L) (k : Fin 4 × Bool) : model L k ∈ region L := by
  rcases k with ⟨i,b⟩
  fin_cases i <;> cases b <;> norm_num [model,prismCorner,region,hL]

theorem corner_mem {L t : ℝ} (hL : 0 ≤ L) (ht : t ∈ Icc 0 L) (i : Fin 4) :
    prismCorner i t ∈ convexHull ℝ (range (model L)) := by
  rw [← segment_eq_Icc hL] at ht
  obtain ⟨a,b,ha,hb,hab,he⟩ := ht
  have h₀ : prismCorner i 0 ∈ convexHull ℝ (range (model L)) :=
    subset_convexHull ℝ _ ⟨(i,false),rfl⟩
  have h₁ : prismCorner i L ∈ convexHull ℝ (range (model L)) :=
    subset_convexHull ℝ _ ⟨(i,true),rfl⟩
  have h : a • prismCorner i 0 + b • prismCorner i L = prismCorner i t := by
    simp only [smul_eq_mul,mul_zero,zero_add] at he
    ext j
    fin_cases i <;> fin_cases j <;> simp [prismCorner] <;> linarith
  exact h ▸ convex_convexHull ℝ (range (model L)) h₀ h₁ ha hb hab

theorem model_hull {L : ℝ} (hL : 0 ≤ L) :
    convexHull ℝ (range (model L)) = region L := by
  apply Set.Subset.antisymm
  · exact convexHull_min (range_subset_iff.mpr (model_mem hL)) (region_convex L)
  intro x hx
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hx
  let w : Fin 4 → ℝ := ![1 - x 0 - x 2,x 2 - x 0,x 0 + x 1,x 0 - x 1]
  have hw : ∀ i ∈ Finset.univ, 0 ≤ w i := by
    intro i _
    fin_cases i <;> simp [w] <;> linarith only [h₂,h₃,(abs_le.mp h₁).1,(abs_le.mp h₁).2]
  have hw₁ : ∑ i, w i = 1 := by simp [Fin.sum_univ_four,w]; ring
  have he : ∑ i, w i • prismCorner i (x 3) = x := by
    rw [Fin.sum_univ_four]
    ext j
    fin_cases j <;> simp [w,prismCorner] <;> ring
  exact he ▸ (convex_convexHull ℝ (range (model L))).sum_mem
    (z := fun i => prismCorner i (x 3)) hw hw₁ (fun i _ => corner_mem hL h₄ i)

theorem prism_classification {X : Type*} (N : Net X) (v u w x t : X)
    (vu : N.A v u) (vw : N.C v w) (vx : N.C v x) (vt : N.B v t) (ne : w ≠ x) :
    ∃ (L s : ℝ) (Q : E ≃ₗᵢ[ℝ] E), 0 < L ∧ 0 < s ∧
      (fun y : E => N.p v + Q (s • y)) '' region L = convexHull ℝ (range N.p) := by
  obtain ⟨L,s,Q,hL,hs,he⟩ := PrismGraph.prism_classification N v u w x t vu vw vx vt ne
  exact ⟨L,s,Q,hL,hs,by rw [← model_hull hL.le]; exact he⟩

end CrystalLean.Classification.PrismModelHull
end

