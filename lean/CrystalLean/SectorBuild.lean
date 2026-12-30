module
public import CrystalLean.SectorMotion

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope.SectorFrame
open scoped RealInnerProductSpace
open ModelUnfolding InnerProductGeometry Real

/-! # Constructing the moving frame on a transverse sector

An ordered pair of unit rays determines the inward tangent by removing
the first component from the second ray. At the shared ray of consecutive
sectors, the support inequalities determine the direction of rotation. -/

variable {P : Set E} {v w : Vertex P} {n r t : E} {b : ℝ}

def side (r t : E) : E :=
  (sin (angle r t))⁻¹ • (t - cos (angle r t) • r)

private theorem side_unit (hr : ‖r‖ = 1) (ht : ‖t‖ = 1)
    (hs : 0 < sin (angle r t)) : ‖side r t‖ = 1 := by
  have hc : ⟪r,t⟫ = cos (angle r t) := by rw [cos_angle,hr,ht,one_mul,div_one]
  have he : ‖t - cos (angle r t) • r‖ = sin (angle r t) := by
    apply (sq_eq_sq₀ (norm_nonneg _) hs.le).mp
    rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
      real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm r t,hc,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,ht,hr]
    linear_combination -(Real.sin_sq_add_cos_sq (angle r t))
  rw [side,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le),he,inv_mul_cancel₀ hs.ne']

private theorem side_perp (hr : ‖r‖ = 1) (ht : ‖t‖ = 1) : ⟪r,side r t⟫ = 0 := by
  rw [side,real_inner_smul_right,inner_sub_right,real_inner_smul_right,cos_angle,
    real_inner_self_eq_norm_sq,hr,ht]
  ring

private theorem side_normal {x : E} (hr : ⟪x,r⟫ = 0) (ht : ⟪x,t⟫ = 0) :
    ⟪x,side r t⟫ = 0 := by
  rw [side,real_inner_smul_right,inner_sub_right,real_inner_smul_right,hr,ht]
  ring

/-- A frame in the supporting facet with given ordered entry and exit rays. -/
def of_rays (e : Edge P v w) (hn : Incident v w n b)
    (hr : ‖r‖ = 1) (ht : ‖t‖ = 1)
    (h₁ : ⟪n,r⟫ = 0) (h₂ : ⟪n,t⟫ = 0)
    (h₃ : ⟪direction v w,r⟫ = 0) (h₄ : ⟪direction v w,t⟫ = 0)
    (hs : 0 < sin (angle r t)) : SectorFrame v w where
  n := n
  b := b
  inc := hn
  r := r
  s := side r t
  tri := by
    have ha := direction_unit e
    have hb := side_unit hr ht hs
    have hc := side_perp hr ht
    have hd := side_normal h₃ h₄
    have he := direction_tangent hn.2.1 hn.2.2
    have hf := side_normal h₁ h₂
    have h₃' : ⟪r,direction v w⟫ = 0 := (real_inner_comm _ _).trans h₃
    have hd' : ⟪side r t,direction v w⟫ = 0 := (real_inner_comm _ _).trans hd
    have hc' : ⟪side r t,r⟫ = 0 := (real_inner_comm _ _).trans hc
    constructor
    · rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j <;> simp [ha,hb,hc,hd,h₃,hr,hc',hd',h₃']
    · intro i
      fin_cases i <;> simp [h₁,he,hf]

theorem of_rays_exit (e : Edge P v w) (hn : Incident v w n b)
    (hr : ‖r‖ = 1) (ht : ‖t‖ = 1)
    (h₁ : ⟪n,r⟫ = 0) (h₂ : ⟪n,t⟫ = 0)
    (h₃ : ⟪direction v w,r⟫ = 0) (h₄ : ⟪direction v w,t⟫ = 0)
    (hs : 0 < sin (angle r t)) (ho : opening v w n b = angle r t) :
    (of_rays e hn hr ht h₁ h₂ h₃ h₄ hs).exitRay = t := by
  change cos (opening v w n b) • r + sin (opening v w n b) • side r t = t
  rw [ho,side,smul_inv_smul₀ hs.ne',add_sub_cancel]

/-- Strict inequalities at the two nonshared rays imply the correct
outward and inward signs at the common ray. -/
theorem next_of_support {F G : SectorFrame v w} (ha : Adjacent P F.n F.b G.n G.b)
    (hr : F.exitRay = G.r) (hf : 0 < sin F.theta) (hg : 0 < sin G.theta)
    (hp : ⟪G.n,F.r⟫ < 0) (hq : ⟪F.n,G.exitRay⟫ < 0) : F.Next G := by
  refine ⟨ha,hr,?_,?_⟩
  · have he : F.r = cos F.theta • F.exitRay - sin F.theta • F.exitTangent := by
      unfold exitRay exitTangent
      conv => lhs; rw [← one_smul ℝ F.r, ← Real.sin_sq_add_cos_sq F.theta]
      module
    rw [he,hr,inner_sub_right,real_inner_smul_right,real_inner_smul_right,G.tangent.1,
      mul_zero,zero_sub,neg_lt_zero] at hp
    exact pos_of_mul_pos_right hp hf.le
  · have hz : ⟪F.n,G.r⟫ = 0 := hr ▸ F.outgoing.1
    rw [exitRay,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      hz,mul_zero,zero_add] at hq
    exact neg_of_mul_neg_right hq hg.le

end CrystalLean.Classification.Polytope.SectorFrame
end
