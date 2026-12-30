module
public import CrystalLean.RotationPlane
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Mathlib.Analysis.InnerProductSpace.PiL2
@[expose] public section

/-! §2. The angle given by the SO(3) trace formula is a maximum
of unoriented angles of nonzero vectors. Applied to three images of
one vector, the spherical triangle inequality gives subadditivity. -/

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Comparison
open Real Matrix CrystalLean.Faithfulness CrystalLean.Angular
open scoped Matrix

open InnerProductGeometry

theorem dot_pos {x : Vec} (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    (Ne.symm (mt dotProduct_self_eq_zero.mp hx))

theorem dot_same (R : Mat) (x y : Vec) :
    (R *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Rᵀ *ᵥ y) := by
  rw [dotProduct_mulVec x,vecMul_transpose]

theorem dot_rot {R : Mat} (h : SO R) (x y : Vec) :
    (R *ᵥ x) ⬝ᵥ (R *ᵥ y) = x ⬝ᵥ y := by
  rw [dot_same,mulVec_mulVec,ortho h,one_mulVec]

theorem rotates_nonzero {R : Mat} (h : SO R) {x : Vec} (hx : x ≠ 0) : R *ᵥ x ≠ 0 := by
  intro e
  have t := dot_rot h x x
  rw [e,zero_dotProduct] at t
  exact (dot_pos hx).ne t

theorem axial_positive {R : Mat} (h : SO R) (x : Vec) :
    0 ≤ x ⬝ᵥ (axial R *ᵥ x) := by
  have e : (axial R *ᵥ x) ⬝ᵥ (axial R *ᵥ x) =
      (3 - R.trace) * (x ⬝ᵥ (axial R *ᵥ x)) := by
    rw [dot_same,axial_transpose,mulVec_mulVec,axial_square h,
        smul_mulVec,dotProduct_smul,smul_eq_mul]
  by_cases z : axial R *ᵥ x = 0
  · rw [z,dotProduct_zero]
  exact nonneg_of_mul_nonneg_right (le_of_lt ((dot_pos z).trans_eq e))
      (lt_of_le_of_ne (sub_nonneg.mpr (trace_upper h)) (by
        intro hz
        rw [← hz,zero_mul] at e
        exact (dot_pos z).ne' e))

theorem axial_eval (R : Mat) (x : Vec) :
    x ⬝ᵥ (axial R *ᵥ x) =
      2 * (x ⬝ᵥ (R *ᵥ x)) - (R.trace - 1) * (x ⬝ᵥ x) := by
  rw [axial, sub_mulVec,add_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,
    dotProduct_add,dotProduct_smul,smul_eq_mul,← dot_same,dotProduct_comm (R *ᵥ x)]
  ring

theorem perpendicular {R : Mat} (h : SO R) (hn : R ≠ 1) :
    ∃ x : Vec, x ≠ 0 ∧ axial R *ᵥ x = 0 := by
  have ne : ∃ j : Axis, (R-1) *ᵥ Pi.single j 1 ≠ 0 := by
    by_contra! he
    apply hn
    apply Matrix.ext_of_mulVec_single
    intro j
    exact sub_eq_zero.mp (by rw [← sub_mulVec,he])
  obtain ⟨j,hj⟩ := ne
  exact ⟨_,hj,by rw [mulVec_mulVec,axial_zero_image h,zero_mulVec]⟩

def E (x : Vec) : EuclideanSpace ℝ Axis := WithLp.toLp 2 x

theorem norm_dot (x : Vec) : ‖E x‖^2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [E,WithLp.ofLp_toLp,dotProduct,sq]

theorem angle_eq {R : Mat} (h : SO R) (x : Vec) :
    angle (E x) (E (R *ᵥ x)) = arccos ((x ⬝ᵥ (R *ᵥ x)) / (x ⬝ᵥ x)) := by
  have e : ‖E (R *ᵥ x)‖ = ‖E x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_dot,norm_dot,dot_rot h]
  rw [angle,e,← sq,norm_dot,EuclideanSpace.inner_eq_star_dotProduct]
  simp [E, dotProduct_comm]

theorem swept_le {R : Mat} (h : SO R) {x : Vec} (hx : x ≠ 0) :
    angle (E x) (E (R *ᵥ x)) ≤ angle3 R := by
  rw [angle_eq h]
  apply Real.arccos_le_arccos
  rw [le_div_iff₀ (dot_pos hx)]
  have t := axial_positive h x
  rw [axial_eval] at t
  linarith only [t]

theorem angle_one : angle3 1 = 0 := by
  apply arccos_of_one_le
  norm_num [Matrix.trace,Axis,Fin.sum_univ_succ]

theorem angular_witness {R : Mat} (h : SO R) :
    ∃ x : Vec, x ≠ 0 ∧ angle3 R = angle (E x) (E (R *ᵥ x)) := by
  by_cases hn : R = 1
  · subst R
    let x : Vec := fun _ => 1
    have hx : x ≠ 0 := by intro he; simpa [x] using congrFun he 0
    refine ⟨x,hx,?_⟩
    rw [angle_eq h,one_mulVec,div_self (dot_pos hx).ne',angle_one,arccos_one]
  obtain ⟨x,hx,he⟩ := perpendicular h hn
  refine ⟨x,hx,?_⟩
  rw [angle_eq h,angle3]
  apply congrArg Real.arccos
  rw [eq_div_iff (dot_pos hx).ne']
  have t := axial_eval R x
  rw [he,dotProduct_zero] at t
  linarith only [t]

theorem cubic_triangle {R S : Mat} (hr : SO R) (hs : SO S) :
    angle3 (R*S) ≤ angle3 R + angle3 S := by
  obtain ⟨x,hx,he⟩ := angular_witness (SO_mul hr hs)
  rw [he,← mulVec_mulVec,add_comm (angle3 R)]
  exact (angle_le_angle_add_angle _ (E (S *ᵥ x)) _).trans
    (add_le_add (swept_le hs hx) (swept_le hr (rotates_nonzero hs hx)))

end CrystalLean.Comparison
end
