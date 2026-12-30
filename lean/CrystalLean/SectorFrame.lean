module
public import CrystalLean.SimpleDeficit
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace
open Set

open CornerCases FamilyGraph
namespace Polytope
variable {P : Set E}

open ModelUnfolding Real

/-! §8.3. Angular transport across a cyclic sequence of facet wedges.
At entry r is the ray of the incoming ridge in the normal section and
s the inward unit tangent. The outgoing tangent has positive component
along the next outward normal. -/

structure SectorFrame (v w : Vertex P) where
  n : E
  b : ℝ
  inc : Incident v w n b
  r : E
  s : E
  tri : Triad n ![direction v w,r,s]

namespace SectorFrame
variable {v w : Vertex P} (F : SectorFrame v w)

def theta := opening v w F.n F.b

def exitRay := cos F.theta • F.r + sin F.theta • F.s
def exitTangent := (-sin F.theta) • F.r + cos F.theta • F.s

structure Next (G : SectorFrame v w) : Prop where
  adj : Adjacent P F.n F.b G.n G.b
  ray : F.exitRay = G.r
  out : 0 < ⟪G.n,F.exitTangent⟫
  inward : ⟪F.n,G.s⟫ < 0

theorem normal : ‖F.n‖ = 1 := F.inc.1.1

theorem ortho :
    ⟪direction v w,F.r⟫ = 0 ∧ ⟪direction v w,F.s⟫ = 0 ∧ ⟪F.r,F.s⟫ = 0 ∧
      ⟪F.r,F.r⟫ = 1 ∧ ⟪F.s,F.s⟫ = 1 :=
  ⟨F.tri.1.2 (show (0:Fin 3) ≠ 1 by decide),
    F.tri.1.2 (show (0:Fin 3) ≠ 2 by decide),
    F.tri.1.2 (show (1:Fin 3) ≠ 2 by decide),
    (orthonormal_iff_ite.mp F.tri.1 1 1).trans (ite_eq_left rfl),
    (orthonormal_iff_ite.mp F.tri.1 2 2).trans (ite_eq_left rfl)⟩

theorem tangent : ⟪F.n,F.r⟫ = 0 ∧ ⟪F.n,F.s⟫ = 0 ∧ ⟪F.n,direction v w⟫ = 0 :=
  ⟨F.tri.2 1,F.tri.2 2,F.tri.2 0⟩

theorem outgoing :
    ⟪F.n,F.exitRay⟫ = 0 ∧ ⟪F.n,F.exitTangent⟫ = 0 ∧
    ⟪direction v w,F.exitTangent⟫ = 0 ∧ ⟪F.exitRay,F.exitTangent⟫ = 0 ∧
    ‖F.exitTangent‖ = 1 := by
  obtain ⟨a,b,c,d,e⟩ := F.ortho
  obtain ⟨p,q,_⟩ := F.tangent
  have c' : ⟪F.s,F.r⟫ = 0 := (real_inner_comm _ _).trans c
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [exitRay,inner_add_right,real_inner_smul_right,p,q]
  · simp [exitTangent,inner_add_right,real_inner_smul_right,p,q]
  · simp [exitTangent,inner_add_right,real_inner_smul_right,a,b]
  · simp only [exitRay,exitTangent,inner_add_right,inner_add_left,
      real_inner_smul_left,real_inner_smul_right,c,c',d,e]
    ring
  · suffices he : ‖F.exitTangent‖^2 = 1 by nlinarith [norm_nonneg F.exitTangent]
    rw [← real_inner_self_eq_norm_sq]
    simp only [exitTangent,inner_add_right,inner_add_left,real_inner_smul_left,
      real_inner_smul_right,c,c',d,e]
    linear_combination Real.sin_sq_add_cos_sq F.theta

variable {F} {G : SectorFrame v w}

theorem Next.fix_axis (_h : F.Next G) : turn F.n G.n (direction v w) = direction v w :=
  turn_common F.tangent.2.2 G.tangent.2.2

theorem Next.fix_ray (h : F.Next G) : turn F.n G.n F.exitRay = G.r := by
  have e : ⟪G.n,F.exitRay⟫ = 0 := by rw [h.ray]; exact G.tangent.1
  rw [turn_common F.outgoing.1 e,h.ray]

theorem Next.negative (h : F.Next G) :
    ⟪F.n,turn F.n G.n F.exitTangent⟫ < 0 := by
  have e := F.outgoing.2.1
  have hp : F.n + G.n ≠ 0 := by
    intro h0
    have ha : ⟪F.n+G.n,F.exitTangent⟫ = 0 := by rw [h0,inner_zero_left]
    rw [inner_add_left,e,zero_add] at ha
    exact h.out.ne' ha
  have hn := real_inner_self_pos.mpr hp
  have hd : 0 < ⟪F.n,F.n+G.n⟫ := by
    have he : ⟪G.n,G.n⟫ = ⟪F.n,F.n⟫ := by simp [F.normal,G.normal]
    rw [inner_add_left,inner_add_right,inner_add_right,real_inner_comm F.n G.n,he] at hn
    rw [inner_add_right]
    linarith
  rw [turn_tangent e,inner_sub_right,e,real_inner_smul_right]
  exact sub_neg.mpr (mul_pos (div_pos (mul_pos (by norm_num) h.out) hn) hd)

theorem Next.tangent_image (h : F.Next G) :
    turn F.n G.n F.exitTangent = G.s := by
  let T := turn F.n G.n
  let z := T F.exitTangent
  have hn : ⟪G.n,z⟫ = 0 := by
    rw [show z = turn F.n G.n F.exitTangent from rfl,
      turn_tangent_inner (F.normal.trans G.normal.symm)]
    exact F.outgoing.2.1
  have hu : ⟪direction v w,z⟫ = 0 := by
    have e := T.inner_map_map (direction v w) F.exitTangent
    rw [show T (direction v w) = direction v w from h.fix_axis] at e
    exact e.trans F.outgoing.2.2.1
  have hr : ⟪G.r,z⟫ = 0 := by
    have e := T.inner_map_map F.exitRay F.exitTangent
    rw [show T F.exitRay = G.r from h.fix_ray] at e
    exact e.trans F.outgoing.2.2.2.1
  have hz := G.tri.expand G.normal hn
  have eq : ⟪G.s,z⟫ • G.s = z := by simpa [Fin.sum_univ_three,hu,hr] using hz
  have hnorm := congrArg norm eq
  have he : ‖G.s‖ = 1 := G.tri.1.1 2
  have hz' : ‖z‖ = 1 := (T.norm_map _).trans F.outgoing.2.2.2.2
  rw [norm_smul,he,mul_one,hz',Real.norm_eq_abs] at hnorm
  have hneg : ⟪F.n,z⟫ < 0 := h.negative
  rw [← eq,real_inner_smul_right] at hneg
  have hp : 0 < ⟪G.s,z⟫ := by
    by_contra! hle
    exact hneg.not_ge (mul_nonneg_of_nonpos_of_nonpos hle h.inward.le)
  rw [abs_of_pos hp] at hnorm
  rw [hnorm,one_smul] at eq
  exact eq.symm

theorem Next.step (h : F.Next G) :
    turn F.n G.n F.r = cos F.theta • G.r - sin F.theta • G.s ∧
    turn F.n G.n F.s = sin F.theta • G.r + cos F.theta • G.s := by
  have hr : F.r = cos F.theta • F.exitRay - sin F.theta • F.exitTangent := by
    unfold exitRay exitTangent
    conv => lhs; rw [← one_smul ℝ F.r, ← Real.sin_sq_add_cos_sq F.theta]
    module
  have hs : F.s = sin F.theta • F.exitRay + cos F.theta • F.exitTangent := by
    unfold exitRay exitTangent
    conv => lhs; rw [← one_smul ℝ F.s, ← Real.sin_sq_add_cos_sq F.theta]
    module
  constructor
  · rw [hr,map_sub,map_smul,map_smul,h.fix_ray,h.tangent_image]
  · rw [hs,map_add,map_smul,map_smul,h.fix_ray,h.tangent_image]

end SectorFrame

end Polytope

end CrystalLean.Classification
end

