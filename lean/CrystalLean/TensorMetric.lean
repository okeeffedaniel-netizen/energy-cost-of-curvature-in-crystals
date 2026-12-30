module
public import CrystalLean.RotationTrace
public import Mathlib.Analysis.InnerProductSpace.PiL2
@[expose] public section

/-! §2. Euclidean norm of all 81 tensor components. An exact formula
in terms of fourth powers of the entries of the relative rotation. -/

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Comparison
open Real Matrix CrystalLean.Faithfulness CrystalLean.Angular
open scoped Matrix

abbrev Index := Axis × Axis × Axis × Axis

def rankOne (v : Vec) (i : Index) := v i.1 * v i.2.1 * v i.2.2.1 * v i.2.2.2
def component (Q : Mat) (i : Index) := ∑ j, rankOne (Q.col j) i

theorem from_tensor (Q : Mat) (i k l m : Axis) :
    component Q (i,k,l,m) =
    T3 Q (Pi.single i 1) (Pi.single k 1) (Pi.single l 1) (Pi.single m 1) := by
  rw [T3_components]; rfl

def tensor (Q : Mat) : EuclideanSpace ℝ Index := WithLp.toLp 2 (component Q)

theorem tensor_invariant (Q : Mat) {g : Mat} (hg : G3 g) : tensor (Q*g) = tensor Q := by
  have e : component (Q*g) = component Q := by
    funext ⟨i,k,l,m⟩
    rw [from_tensor,from_tensor,T3_invariant Q hg]
  rw [tensor,tensor,e]

theorem rankOne_inner (u v : Vec) :
    (∑ i, rankOne u i * rankOne v i) = (∑ k, u k * v k) ^ 4 := by
  simp only [rankOne,Fintype.sum_prod_type]
  rw [show (∑ k, u k * v k)^4 =
    (∑ k, u k*v k)*(∑ k, u k*v k)*(∑ k, u k*v k)*(∑ k, u k*v k) by ring]
  simp only [Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
    Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))))
  ring

def quartic (R : Mat) := ∑ j, ∑ i, (R i j)^4

theorem component_inner (Q P : Mat) :
    (∑ i, component Q i * component P i) = quartic (Qᵀ * P) := by
  unfold component quartic
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [rankOne_inner]
  rfl

theorem component_norm {P : Mat} (h : SO P) :
    ∑ i, component P i * component P i = 3 := by
  rw [component_inner,ortho h]
  simp [quartic,Matrix.one_apply,Axis]

def loss (R : Mat) := 3 - quartic R

theorem tensor_dist_sq {Q P : Mat} (hq : SO Q) (hp : SO P) :
    dist (tensor Q) (tensor P) ^ 2 = 2 * loss (Qᵀ * P) := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp only [tensor,WithLp.ofLp_toLp,Real.dist_eq,sq_abs]
  have e (i : Index) : (component Q i - component P i)^2 =
      component Q i * component Q i + component P i * component P i -
      2 * (component Q i * component P i) := by ring
  simp only [e,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    component_norm hq,component_norm hp,component_inner]
  unfold loss
  ring

theorem loss_le_trace (R : Mat) : loss R ≤ 4*(3-R.trace) := by
  have ha (i : Axis) : 4 * R i i - 3 ≤ ∑ j, (R j i)^4 := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => (R j i)^4)
      (fun _ _ => by positivity) (Finset.mem_univ i))
    nlinarith [sq_nonneg (R i i - 1),sq_nonneg (R i i ^ 2 - 1)]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => ha i
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at hs
  have e : ∑ _i : Axis, (3:ℝ) = 9 := by norm_num [Axis]
  rw [e] at hs
  unfold loss quartic
  change 3 - _ ≤ 4*(3-∑ i, R i i)
  linarith only [hs]

theorem tensor_upper {Q P : Mat} (hq : SO Q) (hp : SO P) :
    dist (tensor Q) (tensor P) ≤ 3 * angle3 (Qᵀ * P) := by
  have h := SO_rel hq hp
  have hb := Real.one_sub_sq_div_two_le_cos (x := angle3 (Qᵀ * P))
  rw [cos_angle h] at hb
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (show 0 ≤ angle3 (Qᵀ * P) from Real.arccos_nonneg _))
  rw [tensor_dist_sq hq hp]
  nlinarith only [hb,loss_le_trace (Qᵀ * P),sq_nonneg (angle3 (Qᵀ * P))]

end CrystalLean.Comparison
end
