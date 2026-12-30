module
public import CrystalLean.PrismModelHull
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Normed.Lp.Matrix
@[expose] public section

/-! # Volume reductions for the disphenoid and its orthogonal prism

The tetrahedron and one triangular side are preimages of standard
simplices under the maps taking a point to its barycentric coordinates
apart from the first coordinate. Isometric parametrizations of the four
side facets use the same triangular cross section. -/

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.PrismModelHull
open Set MeasureTheory
open scoped ENNReal

private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def base : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | |x 1| ≤ x 0 ∧ x 0 ≤ x 2 ∧ x 0 ≤ 1 - x 2}

def triangle : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ x 0 / Real.sqrt 2 ≤ x 1 ∧ x 0 / Real.sqrt 2 ≤ 1 - x 1}

def side (L : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | 0 ≤ x 0 ∧ x 0 / Real.sqrt 2 ≤ x 1 ∧ x 0 / Real.sqrt 2 ≤ 1 - x 1 ∧ x 2 ∈ Icc 0 L}

private theorem cylinder (n : ℕ) (S : Set (Space n)) (L : ℝ) :
    volume {x : Space (n+1) | WithLp.toLp 2 (fun i => x ((Fin.last n).succAbove i)) ∈ S ∧
      x (Fin.last n) ∈ Icc 0 L} = ENNReal.ofReal L * volume S := by
  let T := (MeasurableEquiv.toLp 2 (Fin n → ℝ)) ⁻¹' S
  let A := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last n)) ⁻¹' (Icc (0:ℝ) L ×ˢ T)
  rw [show {x : Space (n+1) | WithLp.toLp 2 (fun i => x ((Fin.last n).succAbove i)) ∈ S ∧
      x (Fin.last n) ∈ Icc 0 L} = (MeasurableEquiv.toLp 2 (Fin (n+1) → ℝ)).symm ⁻¹' A by
        ext x
        exact and_comm, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _).measure_preimage_equiv,
    show A = _ from rfl, (volume_preserving_piFinSuccAbove _ _).measure_preimage_equiv,
    Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,sub_zero]
  have h : volume T = volume S :=
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm).measure_preimage_equiv S
  rw [h]

theorem prism_product (L : ℝ) : volume (region L) = ENNReal.ofReal L * volume base := by
  rw [← cylinder 3 base L]
  simp only [region, base, mem_ofPred_eq, and_assoc]
  rfl

theorem side_product (L : ℝ) : volume (side L) = ENNReal.ofReal L * volume triangle := by
  rw [← cylinder 2 triangle L]
  simp only [side, triangle, mem_ofPred_eq, and_assoc]
  rfl

theorem base_formula :
    volume base = ENNReal.ofReal (1/2) *
      volume {x : EuclideanSpace ℝ (Fin 3) | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![-1,0,1; 1,1,0; 1,-1,0]
  let f := M.toLpLin 2 2
  have hd : LinearMap.det f = -2 := by norm_num [f, M, Matrix.det_fin_three]
  have he : base = f ⁻¹' {x : EuclideanSpace ℝ (Fin 3) | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} := by
    ext x
    simp [base, abs_le, f, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three,
      M, Fin.forall_fin_succ]
    constructor <;> intro h <;> simp only [and_assoc] at h ⊢ <;>
      obtain ⟨a,b,c,d⟩ := h <;> repeat' first | constructor | linarith
  rw [he, Measure.addHaar_preimage_linearMap volume (show LinearMap.det f ≠ 0 by rw [hd]; norm_num),hd]
  norm_num

theorem triangle_formula :
    volume triangle = ENNReal.ofReal (Real.sqrt 2 / 2) *
      volume {x : EuclideanSpace ℝ (Fin 2) | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![2 / Real.sqrt 2, 0; -(1 / Real.sqrt 2),1]
  let f := M.toLpLin 2 2
  have hs : 0 < Real.sqrt 2 := by positivity
  have hd : LinearMap.det f = 2 / Real.sqrt 2 := by simp [f,M,Matrix.det_fin_two]
  have he : triangle = f ⁻¹' {x : EuclideanSpace ℝ (Fin 2) | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} := by
    ext x
    simp [triangle, f, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two,
      M, Fin.forall_fin_succ,div_eq_mul_inv]
    constructor <;> intro h
    · obtain ⟨a,b,c⟩ := h
      exact ⟨⟨by positivity,by linarith⟩,by linarith⟩
    · obtain ⟨⟨a,b⟩,c⟩ := h
      exact ⟨a,by linarith,by linarith⟩
  rw [he,Measure.addHaar_preimage_linearMap volume (show LinearMap.det f ≠ 0 by rw [hd]; positivity),
    hd,inv_div,abs_of_pos (by positivity)]

end CrystalLean.Classification.PrismModelHull
end
