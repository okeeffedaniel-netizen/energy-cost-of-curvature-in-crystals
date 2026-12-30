module
public import CrystalLean.RotationGroup
@[expose] public section
/-! §2 and Lemma 3.4. The orientation space is the actual range of
the fourth-order tensor. Its metric is the minimum angle of a rotation
taking one tensor to the other, proved equal to the quotient distance. -/

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Spatial
open Matrix Real CrystalLean.Faithfulness CrystalLean.Angular
open CrystalLean.Comparison CrystalLean.Jumps
open scoped Matrix
open Topology Filter

abbrev V := EuclideanSpace ℝ Index
def Orientation := ↥(Set.range (fun Q : Rot => tensor (mat Q)))
def T (u : Orientation) : V := (show ↥(Set.range (fun Q : Rot => tensor (mat Q))) from u).val
def cls (Q : Rot) : Orientation := ⟨tensor (mat Q), Q,rfl⟩
theorem T_cls (Q : Rot) : T (cls Q) = tensor (mat Q) := rfl
theorem T_injective : Function.Injective T := fun _ _ h => Subtype.ext h

theorem represent (u : Orientation) : ∃ Q : Rot, cls Q = u := by
  obtain ⟨y,Q,rfl⟩ := u
  exact ⟨Q,rfl⟩

theorem same (Q P : Rot) : cls Q = cls P ↔ ∃ g, G3 g ∧ mat Q = mat P * g := by
  constructor
  · intro he
    obtain ⟨g,hg,e,_⟩ := d3_min (mat Q) (mat P)
    have hd := d3_le (special Q) (special P)
    have eq : tensor (mat Q) = tensor (mat P) := congrArg T he
    rw [eq,dist_self,mul_zero,e] at hd
    have hx := (angle_zero (SO_rel (special Q)
      (SO_mul (special P) (cubic_is_rotation hg)))).mp (le_antisymm hd (arccos_nonneg _))
    refine ⟨g,hg,?_⟩
    calc
      _ = mat Q * ((mat Q)ᵀ * (mat P * g)) := by rw [hx,mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,ortho' (special Q),one_mul]
  · rintro ⟨g,hg,h⟩
    apply T_injective
    rw [T_cls,T_cls,h,tensor_invariant _ hg]

theorem equivariant (W : Rot) {Q P : Rot} (h : cls Q = cls P) :
    cls (W*Q) = cls (W*P) := by
  obtain ⟨g,hg,e⟩ := (same _ _).mp h
  exact (same _ _).mpr ⟨g,hg,by rw [mat_mul,mat_mul,e,Matrix.mul_assoc]⟩

def action (W : Rot) (u : Orientation) := cls (W*(represent u).choose)
theorem action_cls (W Q : Rot) : action W (cls Q) = cls (W*Q) :=
  equivariant W (represent (cls Q)).choose_spec

instance : MulAction Rot Orientation where
  smul := action
  one_smul u := by
    obtain ⟨Q,rfl⟩ := represent u
    exact (action_cls 1 Q).trans (congrArg cls (one_mul _))
  mul_smul W Z u := by
    obtain ⟨Q,rfl⟩ := represent u
    change action (W*Z) (cls Q) = action W (action Z (cls Q))
    rw [action_cls,action_cls,action_cls,mul_assoc]

theorem smul_cls (W Q : Rot) : W • cls Q = cls (W*Q) := action_cls W Q
def costs (u v : Orientation) := {t : ℝ | ∃ W : Rot, W • u = v ∧ dist 1 W = t}

theorem least_reps (Q P : Rot) :
    IsLeast (costs (cls Q) (cls P)) (d3 (mat Q) (mat P)) := by
  obtain ⟨W,hW,⟨g,hg,e⟩,ha⟩ := connecting_three (special Q) (special P)
  constructor
  · let w : Rot := (⟨W,hW⟩ : Standard)
    refine ⟨w,?_,(dist_one w).trans ha⟩
    rw [smul_cls]
    exact (same _ _).mpr ⟨g,hg,e⟩
  · rintro _ ⟨w,hw,rfl⟩
    rw [smul_cls] at hw
    obtain ⟨a,hga,he⟩ := (same _ _).mp hw
    obtain ⟨_,_,_,hl⟩ := d3_min (mat Q) (mat P)
    have hi := hl a hga
    rw [← he,mat_mul,← Matrix.mul_assoc,angle_swap ((mat Q)ᵀ * mat w),
      ← Matrix.mul_assoc,ortho' (special Q),one_mul] at hi
    rw [dist_one]
    exact hi

def δ (u v : Orientation) := sInf (costs u v)
theorem dist_reps' (Q P : Rot) : δ (cls Q) (cls P) = d3 (mat Q) (mat P) :=
  (least_reps _ _).csInf_eq

theorem least (u v : Orientation) : IsLeast (costs u v) (δ u v) := by
  obtain ⟨Q,rfl⟩ := represent u
  obtain ⟨P,rfl⟩ := represent v
  rw [dist_reps']
  exact least_reps _ _

theorem choose_rotation (u v : Orientation) :
    ∃ W : Rot, W • u = v ∧ dist 1 W = δ u v := (least u v).1

theorem candidate {u v : Orientation} (g : Rot) (hg : g • u = v) :
    δ u v ≤ dist 1 g := (least _ _).2 ⟨g,hg,rfl⟩

theorem symm_le (u v : Orientation) : δ v u ≤ δ u v := by
  obtain ⟨g,hg,he⟩ := choose_rotation u v
  have hi : g⁻¹ • v = u := by rw [← hg,inv_smul_smul]
  exact (candidate _ hi).trans_eq ((dist_inv g).trans he)

instance : MetricSpace Orientation where
  dist := δ
  dist_self u := by
    obtain ⟨g,_,he⟩ := choose_rotation u u
    exact le_antisymm ((candidate (1:Rot) (one_smul _ u)).trans_eq (dist_self _))
      (dist_nonneg.trans_eq he)
  dist_comm u v := le_antisymm (symm_le v u) (symm_le u v)
  dist_triangle u v w := by
    obtain ⟨g,hg,ge⟩ := choose_rotation u v
    obtain ⟨h,hh,he⟩ := choose_rotation v w
    refine (candidate (h*g) (by rw [mul_smul,hg,hh])).trans ?_
    rw [← ge,← he,add_comm]
    exact dist_prod h g
  eq_of_dist_eq_zero := by
    intro u v he
    obtain ⟨g,hg,ge⟩ := choose_rotation u v
    have hg1 : (1:Rot) = g := dist_eq_zero.mp (ge.trans he)
    rwa [← hg1,one_smul] at hg

end CrystalLean.Spatial
end
