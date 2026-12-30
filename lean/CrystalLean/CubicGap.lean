module
public import CrystalLean.CubicDistance
public import CrystalLean.AngularTriangle
@[expose] public section
/-! §2, Lemma 2.3. The exact rotation carrying one frame class to
another and the gap for every conjugate of the cubic group. -/

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Comparison
open Real Matrix CrystalLean.Faithfulness CrystalLean.Angular
open scoped Matrix

theorem angle_swap (A B : Mat) : angle3 (A*B) = angle3 (B*A) := by
  rw [angle3,Matrix.trace_mul_comm,angle3]

theorem angle_transpose (A : Mat) : angle3 Aᵀ = angle3 A := by
  rw [angle3,Matrix.trace_transpose,angle3]

theorem angle_conjugate {Q : Mat} (h : SO Q) (A : Mat) :
    angle3 (Q*A*Qᵀ) = angle3 A := by
  rw [angle_swap,← Matrix.mul_assoc,ortho h,one_mul]

theorem angle_zero {A : Mat} (h : SO A) : angle3 A = 0 ↔ A = 1 := by
  refine ⟨fun hz => ?_, fun he => he ▸ angle_one⟩
  have ht := cos_angle h
  rw [hz,Real.cos_zero] at ht
  have diag (i : Axis) : A i i = 1 := by
    have hs : ∑ j, (1 - A j j) = 0 := by
      rw [Finset.sum_sub_distrib,show ∑ _i : Axis, (1:ℝ) = 3 by simp [Axis]]
      change 3 - A.trace = 0
      linarith
    exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sub_nonneg.mpr (entry_upper h j j))).mp hs i (Finset.mem_univ i))).symm
  ext i j
  by_cases e : i = j
  · subst j; rw [diag,Matrix.one_apply,ite_eq_left rfl]
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun a => A a j ^ 2) (Finset.subset_univ ({i,j} : Finset Axis))
    (fun a _ _ => sq_nonneg _)
  rw [Finset.sum_pair e,col_norm h,diag] at hsum
  rw [Matrix.one_apply,ite_eq_right e]
  nlinarith

theorem connecting_three {Q P : Mat} (hq : SO Q) (hp : SO P) :
    ∃ W : Mat, SO W ∧ (∃ g, G3 g ∧ W*Q = P*g) ∧ angle3 W = d3 Q P := by
  obtain ⟨g,hg,he,_⟩ := d3_min Q P
  refine ⟨P*g*Qᵀ, SO_mul (SO_mul hp (cubic_is_rotation hg)) (SO_transpose hq),
    ⟨g,hg,?_⟩,?_⟩
  · rw [Matrix.mul_assoc,ortho hq,mul_one]
  · rw [he,angle_swap]

def conjugateDistance (R Q : Mat) :=
  sInf ((fun g : Mat => angle3 (Rᵀ * (Q*g*Qᵀ))) '' {g | G3 g})

theorem conjugate_distance_eq (R Q : Mat) : conjugateDistance R Q = d3 (R*Q) Q := by
  unfold conjugateDistance d3
  have h (g : Mat) : angle3 (Rᵀ * (Q*g*Qᵀ)) = angle3 ((R*Q)ᵀ * (Q*g)) := by
    rw [← Matrix.mul_assoc,angle_swap,transpose_mul,Matrix.mul_assoc Qᵀ]
  simp_rw [h]

theorem gap_three {R Q : Mat} (hr : SO R) (hq : SO Q) :
    min (angle3 R) (π/2 - angle3 R) ≤ conjugateDistance R Q ∧
    (angle3 R ≤ π/4 → conjugateDistance R Q = angle3 R) := by
  have dist (g : Mat) : angle3 ((R*Q)ᵀ * (Q*g)) = angle3 (Rᵀ * (Q*g*Qᵀ)) := by
    rw [← Matrix.mul_assoc Rᵀ,angle_swap (Rᵀ * (Q*g)),transpose_mul,Matrix.mul_assoc Qᵀ]
  rw [conjugate_distance_eq]
  obtain ⟨g,hg,he,lo⟩ := d3_min (R*Q) Q
  have upper := lo 1 cubic_one
  rw [dist,mul_one,ortho' hq,mul_one,angle_transpose] at upper
  have lower : min (angle3 R) (π/2 - angle3 R) ≤ d3 (R*Q) Q := by
    rw [he,dist]
    by_cases e : g = 1
    · rw [e,mul_one,ortho' hq,mul_one,angle_transpose]
      exact min_le_left _ _
    have hs := SO_mul (SO_mul hq (cubic_is_rotation hg)) (SO_transpose hq)
    have tri := cubic_triangle hr (SO_rel hr hs)
    rw [← Matrix.mul_assoc R,ortho' hr,one_mul,angle_conjugate hq] at tri
    exact (min_le_right _ _).trans (by linarith only [tri,cubic_gap hg e])
  refine ⟨lower,fun ht => le_antisymm upper ?_⟩
  exact (le_min le_rfl (by linarith only [ht])).trans lower

end CrystalLean.Comparison
end
