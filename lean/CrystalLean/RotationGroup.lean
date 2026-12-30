module
public import CrystalLean.CubicGap
public import CrystalLean.Atomic
public import Mathlib.Analysis.CStarAlgebra.Matrix
@[expose] public section
/-! The rotations as a compact group with the bi-invariant angle metric,
for the products and actions in §§3–5. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Spatial
open Matrix Real CrystalLean.Faithfulness CrystalLean.Angular
open CrystalLean.Comparison CrystalLean.Jumps
open scoped Matrix
open Topology Filter

abbrev Standard := Matrix.specialOrthogonalGroup Axis ℝ
def Rot := ↥Standard
instance : Group Rot := inferInstanceAs (Group Standard)

def mat (g : Rot) : Mat := (show Standard from g).val
theorem special (g : Rot) : SO (mat g) := (show Standard from g).property
theorem mat_injective : Function.Injective mat := fun _ _ he => Subtype.ext he
@[simp] theorem mat_one : mat 1 = 1 := rfl
@[simp] theorem mat_mul (g h : Rot) : mat (g*h) = mat g * mat h := rfl

theorem mat_inv (g : Rot) : mat (g⁻¹) = (mat g)ᵀ := by
  have e : mat g * mat (g⁻¹) = 1 := by rw [← mat_mul,mul_inv_cancel,mat_one]
  calc
    _ = ((mat g)ᵀ * mat g) * mat (g⁻¹) := by rw [ortho (special g),one_mul]
    _ = _ := by rw [Matrix.mul_assoc,e,mul_one]

instance : MetricSpace Rot where
  dist x y := angle3 ((mat x)ᵀ * mat y)
  dist_self x := by rw [ortho (special x),angle_one]
  dist_comm x y := by rw [← angle_transpose ((mat x)ᵀ * mat y),transpose_mul,transpose_transpose]
  dist_triangle x y z := by
    have h := cubic_triangle (SO_rel (special x) (special y)) (SO_rel (special y) (special z))
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (mat y),ortho' (special y),one_mul] at h
    exact h
  eq_of_dist_eq_zero := by
    intro x y e
    have h := (angle_zero (SO_rel (special x) (special y))).mp e
    apply mat_injective
    calc
      _ = mat x * ((mat x)ᵀ * mat y) := by rw [h,mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,ortho' (special x),one_mul]

theorem dist_eq (g h : Rot) : dist g h = angle3 ((mat g)ᵀ * mat h) := rfl
theorem dist_one (g : Rot) : dist 1 g = angle3 (mat g) := by
  rw [dist_eq,mat_one,transpose_one,one_mul]

theorem invariant : Bi Rot where
  left g x y := by
    rw [dist_eq,dist_eq,mat_mul,mat_mul,transpose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc (mat g)ᵀ,ortho (special g),one_mul]
  right g x y := by
    rw [dist_eq,dist_eq,mat_mul,mat_mul,transpose_mul,Matrix.mul_assoc,
      angle_swap (mat g)ᵀ,Matrix.mul_assoc (mat x)ᵀ,Matrix.mul_assoc,
      ortho' (special g),mul_one]

def fromStandard (x : Standard) : Rot := x

theorem standard_continuous : Continuous fromStandard := by
  apply continuous_iff_continuousAt.mpr
  intro y
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hc : Continuous (fun x : Standard => angle3 (x.valᵀ * y.val)) :=
    Real.continuous_arccos.comp
      ((((continuous_subtypeVal.matrix_transpose.matrix_mul
        (continuous_const (y := y.val))).matrix_trace).sub continuous_const).div_const 2)
  have h := hc.tendsto y
  simp only [ortho (P := y.val) y.property,angle_one] at h
  exact h

instance : CompactSpace Rot := by
  have hs : Function.Surjective fromStandard := fun x => ⟨x,rfl⟩
  exact hs.compactSpace standard_continuous

theorem dist_inv (g : Rot) : dist 1 g⁻¹ = dist 1 g := by
  rw [dist_one,dist_one,mat_inv,angle_transpose]

theorem dist_conj (x g : Rot) : dist 1 (x*g*x⁻¹) = dist 1 g := by
  rw [dist_one,dist_one,mat_mul,mat_mul,mat_inv,angle_conjugate (special x)]

theorem dist_prod (x y : Rot) : dist 1 (x*y) ≤ dist 1 x + dist 1 y := by
  rw [dist_one,dist_one,dist_one,mat_mul]
  exact cubic_triangle (special x) (special y)

end CrystalLean.Spatial
end
