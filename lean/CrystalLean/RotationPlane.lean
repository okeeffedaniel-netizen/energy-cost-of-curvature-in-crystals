module
public import CrystalLean.RotationTrace
@[expose] public section

/-! §2. Algebraic proof that the trace formula recovers the
largest angle through which a rotation moves a direction.
The symmetric matrix B = R + Rᵀ - (tr R - 1) I has square
(3 - tr R) B. It vanishes on the image of R - I. -/

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Comparison
open Real Matrix CrystalLean.Faithfulness CrystalLean.Angular
open scoped Matrix

def axial (R : Mat) : Mat := R + Rᵀ - (R.trace - 1) • (1 : Mat)

theorem axial_transpose (R : Mat) : (axial R)ᵀ = axial R := by
  simp only [axial,transpose_sub,transpose_add,transpose_transpose,
    transpose_smul,transpose_one]
  rw [add_comm Rᵀ R]

set_option maxHeartbeats 900000 in
theorem adj_trace_three (R : Mat) :
    R * R - R.trace • R + R.adjugate.trace • (1 : Mat) = R.adjugate := by
  rw [Matrix.adjugate_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace, Axis, Fin.sum_univ_succ] <;> ring

theorem axial_fix {R : Mat} (h : SO R) : axial R * R = axial R := by
  have e := adj_trace_three R
  rw [cofactor h,trace_transpose] at e
  unfold axial
  rw [sub_mul,add_mul,ortho h,smul_mul_assoc,one_mul,sub_smul,sub_smul,one_smul,one_smul]
  conv => rhs; rw [← e]
  abel

theorem axial_zero_image {R : Mat} (h : SO R) : axial R * (R-1) = 0 := by
  rw [mul_sub,axial_fix h,mul_one,sub_self]

theorem axial_square {R : Mat} (h : SO R) : axial R * axial R = (3 - R.trace) • axial R := by
  have e : axial R * Rᵀ = axial R := by
    calc
      _ = (axial R * R) * Rᵀ := by rw [axial_fix h]
      _ = _ := by rw [Matrix.mul_assoc,ortho' h,mul_one]
  conv => lhs; rhs; unfold axial
  rw [mul_sub,mul_add,axial_fix h,e,mul_smul_comm,mul_one,sub_smul,one_smul,
    sub_smul,show (3:ℝ) = 1+1+1 by norm_num,add_smul,add_smul,one_smul]
  abel

end CrystalLean.Comparison
end
