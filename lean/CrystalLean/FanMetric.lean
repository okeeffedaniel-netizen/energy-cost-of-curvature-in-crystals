module
public import CrystalLean.Projected
public import CrystalLean.FiveExclusion
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Tactic.FieldSimp
@[expose] public section

/-! §10.3. Recover the deficit computed from the Euclidean rays themselves. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Census
open Real CrystalLean.Classification
open scoped RealInnerProductSpace InnerProductSpace

/-- Project the other ray onto the hyperplane perpendicular to the first. -/
def projRay (a b : E) := b - (⟪a,b⟫ / ⟪a,a⟫) • a

theorem projRay_orthogonal (a b : E) :
    projRay a b = (ℝ ∙ a)ᗮ.starProjection b := by
  rw [Submodule.starProjection_orthogonal]
  change projRay a b = b - (ℝ ∙ a).starProjection b
  rw [Submodule.starProjection_singleton]
  simp [projRay]

def rayAngle (a b c : E) := InnerProductGeometry.angle (projRay a b) (projRay a c)

def rayDeficit (a b c e : E) :=
  2*π - (rayAngle a b c + rayAngle a b e + rayAngle a c e)

theorem projRay_inner {a b c : E} {D x y u : ℤ} (hd : 0 < D)
    (haa : ⟪a,a⟫ = (D:ℝ)) (hab : ⟪a,b⟫ = (x:ℝ)) (hac : ⟪a,c⟫ = (y:ℝ))
    (hbc : ⟪b,c⟫ = (u:ℝ)) :
    ((D*u-x*y:ℤ):ℝ) = (D:ℝ) * ⟪projRay a b, projRay a c⟫ := by
  have hp : (0:ℝ) < D := by exact_mod_cast hd
  simp only [projRay, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm a b, haa, hab, hac, hbc,
    Int.cast_sub, Int.cast_mul]
  field_simp
  ring

theorem projected_metric {a b c : E} {D B C x y u : ℤ} (hd : 0 < D)
    (haa : ⟪a,a⟫ = (D:ℝ)) (hbb : ⟪b,b⟫ = (B:ℝ)) (hcc : ⟪c,c⟫ = (C:ℝ))
    (hab : ⟪a,b⟫ = (x:ℝ)) (hac : ⟪a,c⟫ = (y:ℝ)) (hbc : ⟪b,c⟫ = (u:ℝ)) :
    Projected D B C x y u (rayAngle a b c) := by
  refine ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _, ?_⟩
  have hb := projRay_inner hd haa hab hab hbb
  have hc := projRay_inner hd haa hac hac hcc
  rw [real_inner_self_eq_norm_sq] at hb hc
  have hp : (0:ℝ) < D := by exact_mod_cast hd
  have sqrtNorm : √(((D*B-x*x)*(D*C-y*y):ℤ):ℝ) =
      D * (‖projRay a b‖ * ‖projRay a c‖) := by
    rw [Int.cast_mul, hb, hc, show (D:ℝ) * ‖projRay a b‖^2 * (D * ‖projRay a c‖^2) =
      (D * (‖projRay a b‖ * ‖projRay a c‖))^2 by ring, Real.sqrt_sq (by positivity)]
  rw [projRay_inner hd haa hab hac hbc, sqrtNorm,
    ← InnerProductGeometry.cos_angle_mul_norm_mul_norm, rayAngle]
  ring

/-- The measured deficit supplies a fan. When the three minor roots pass
the census test, decoding recovers that same deficit in radians. -/
theorem fan_metric {a b c e : E} {D B C F x y z u v w : ℤ}
    (haa : ⟪a,a⟫ = (D:ℝ)) (hbb : ⟪b,b⟫ = (B:ℝ))
    (hcc : ⟪c,c⟫ = (C:ℝ)) (hee : ⟪e,e⟫ = (F:ℝ))
    (hab : ⟪a,b⟫ = (x:ℝ)) (hac : ⟪a,c⟫ = (y:ℝ)) (hae : ⟪a,e⟫ = (z:ℝ))
    (hbc : ⟪b,c⟫ = (u:ℝ)) (hbe : ⟪b,e⟫ = (v:ℝ)) (hce : ⟪c,e⟫ = (w:ℝ))
    (h : Allowed D (rayDeficit a b c e)) :
    Fan D B C F x y z u v w ∧
      (root (minor3 D B C x y u) ≠ 0 → root (minor3 D B F x z v) ≠ 0 →
       root (minor3 D C F y z w) ≠ 0 →
       (atRay D B C F x y z u v w : ℝ) * (π/6) = rayDeficit a b c e) := by
  have hd : 0 < D := by unfold Allowed at h; rcases h with h|h|h|h|h <;> omega
  have h₁ := projected_metric hd haa hbb hcc hab hac hbc
  have h₂ := projected_metric hd haa hbb hee hab hae hbe
  have h₃ := projected_metric hd haa hcc hee hac hae hce
  refine ⟨⟨_, _, _, h₁, h₂, h₃, h⟩, ?_⟩
  intro r s t
  exact (defect_of_angles (projected_polar hd r h₁) (projected_polar hd s h₂)
    (projected_polar hd t h₃) h).2

end CrystalLean.Census
end
