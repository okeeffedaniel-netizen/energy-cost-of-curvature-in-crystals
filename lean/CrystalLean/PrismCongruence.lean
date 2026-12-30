module
public import CrystalLean.SimilarityTools
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Choose
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace
open Set

def prismCorner (i : Fin 4) (h : ℝ) : E :=
  WithLp.toLp 2 (![![0,0,0,h], ![0,0,1,h], ![1/2,1/2,1/2,h], ![1/2,-1/2,1/2,h]] i)

set_option maxHeartbeats 800000 in
private theorem disphenoid_frame (r p q d : E) (s : ℝ) (hs : 0 < s) (hd : d ≠ 0)
    (hr : ‖r‖^2 = s^2) (hpq0 : ‖p-q‖^2 = s^2)
    (hp : ‖p‖^2 = 3*s^2/4) (hq : ‖q‖^2 = 3*s^2/4)
    (hpr0 : ‖p-r‖^2 = 3*s^2/4) (hqr0 : ‖q-r‖^2 = 3*s^2/4)
    (hdr : ⟪d,r⟫ = 0) (hdp : ⟪d,p⟫ = 0) (hdq : ⟪d,q⟫ = 0) :
    Orthonormal ℝ ![s⁻¹ • (p+q-r), s⁻¹ • (p-q), s⁻¹ • r, ‖d‖⁻¹ • d] := by
  have hdn := norm_pos_iff.mpr hd
  rw [norm_sub_sq_real] at hpq0 hpr0 hqr0
  have hpq : ⟪p,q⟫ = s^2/4 := by linarith
  have hpr : ⟪p,r⟫ = s^2/2 := by linarith
  have hqr : ⟪q,r⟫ = s^2/2 := by linarith
  have hqp : ⟪q,p⟫ = s^2/4 := (real_inner_comm p q).trans hpq
  have hrp : ⟪r,p⟫ = s^2/2 := (real_inner_comm p r).trans hpr
  have hrq : ⟪r,q⟫ = s^2/2 := (real_inner_comm q r).trans hqr
  have hrd : ⟪r,d⟫ = 0 := (real_inner_comm d r).trans hdr
  have hpd : ⟪p,d⟫ = 0 := (real_inner_comm d p).trans hdp
  have hqd : ⟪q,d⟫ = 0 := (real_inner_comm d q).trans hdq
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [-inner_self_eq_norm_sq_to_K, real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq p,
      real_inner_self_eq_norm_sq q, real_inner_self_eq_norm_sq r, real_inner_self_eq_norm_sq d,
      hr, hp, hq,
      hpq, hpr, hqr, hqp, hrp, hrq, hdr, hdp, hdq, hrd, hpd, hqd,hs.ne',hdn.ne'] <;>
    field_simp <;> ring

theorem prism_similarity (v u w x d : E) (s : ℝ) (hs : 0 < s) (hd : d ≠ 0)
    (hu : ‖u-v‖^2 = s^2) (hwx : ‖w-x‖^2 = s^2)
    (hwv : ‖w-v‖^2 = 3*s^2/4) (hxv : ‖x-v‖^2 = 3*s^2/4)
    (hwu : ‖w-u‖^2 = 3*s^2/4) (hxu : ‖x-u‖^2 = 3*s^2/4)
    (hdu : ⟪d,u-v⟫ = 0) (hdw : ⟪d,w-v⟫ = 0) (hdx : ⟪d,x-v⟫ = 0) :
    0 < ‖d‖ / s ∧ ∃ Q : E ≃ₗᵢ[ℝ] E,
      ∀ (i : Fin 4) (t : ℝ), v + Q (s • prismCorner i (t * (‖d‖ / s))) =
        ![v,u,w,x] i + t • d := by
  have hdn := norm_pos_iff.mpr hd
  have hf := disphenoid_frame (u-v) (w-v) (x-v) d s hs hd hu
    (by simpa only [sub_sub_sub_cancel_right] using hwx) hwv hxv
    (by simpa only [sub_sub_sub_cancel_right] using hwu)
    (by simpa only [sub_sub_sub_cancel_right] using hxu) hdu hdw hdx
  obtain ⟨Q,hQ⟩ := frame_coordinates hf
  refine ⟨div_pos hdn hs, Q, fun i t => ?_⟩
  have cancel (a : ℝ) : s * a * s⁻¹ = a := by field_simp
  have height : s * (t * (‖d‖ / s)) * ‖d‖⁻¹ = t := by field_simp
  have coord (y : E) : Q (s • y) =
      y 0 • (w-v + (x-v) - (u-v)) + y 1 • (w-v - (x-v)) + y 2 • (u-v) +
      (s * y 3 * ‖d‖⁻¹) • d := by
    rw [hQ, Fin.sum_univ_four]
    simp [PiLp.smul_apply, smul_smul, cancel]
  rw [coord]
  fin_cases i <;> simp [prismCorner, height] <;> module

end CrystalLean.Classification
end
