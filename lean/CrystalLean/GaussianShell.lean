module
public import CrystalLean.GaussianProfile
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section
/-! §48. For t ≥ 1/4 retain an integrable Gaussian factor and divide the
rest into layers indexed by the integer part of v t²/2. The resulting
series is exponentially summable for every fixed profile exponent. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Gaussian
open MeasureTheory Set Real Filter Topology
open scoped ENNReal


def weight (p : ℝ) (n : ℕ) : ℝ := ((n:ℝ) + 1) ^ (p/2) * exp (-(n:ℝ))
def bound (t : ℝ) (n : ℕ) : ℝ := 2 * ((n:ℝ) + 1) / (t^2)
def step (t : ℝ) (n : ℕ) (v : ℝ) : ℝ≥0∞ :=
  (Ioc 0 (bound t n)).indicator
    (fun u => ENNReal.ofReal (exp (-(n:ℝ))) * ENNReal.ofReal (kernel (1/8) u)) v

theorem pos_weight (p : ℝ) (n : ℕ) : 0 < weight p n := by unfold weight; positivity

theorem summable_weight (p : ℝ) : Summable (weight p) := by
  let k := ⌈p/2⌉₊
  have hs := (Real.summable_pow_mul_exp_neg_nat_mul k (by norm_num : (0:ℝ) < 1)).comp_injective
    (i := fun n : ℕ => n + 1) (fun _ _ h => Nat.add_right_cancel h)
  refine Summable.of_nonneg_of_le (fun n => (pos_weight p n).le) ?_ (hs.mul_right (exp 1))
  intro n
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,weight]
  rw [mul_assoc,← exp_add,show -1 * ((n:ℝ)+1)+1 = -n by ring]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by simp) (Nat.le_ceil _)

theorem bound_factor {t : ℝ} (ht : 0 < t) (n : ℕ) (p : ℝ) :
    (bound t n) ^ (p/2) = 2 ^ (p/2) * ((n:ℝ)+1) ^ (p/2) * t ^ (-p) := by
  rw [bound,Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (by norm_num) (by positivity),Real.rpow_neg ht.le,div_eq_mul_inv]
  have he : (t^2)^(p/2) = t^p := by
    rw [← Real.rpow_natCast_mul ht.le]
    norm_num
    rw [show 2 * (p/2) = p by ring]
  rw [he]

theorem measurable_step (t : ℝ) (n : ℕ) : Measurable (step t n) := by
  unfold step kernel
  apply Measurable.indicator _ measurableSet_Ioc
  fun_prop

theorem dominates {t v : ℝ} (ht : 1/4 ≤ t) (hv : 0 < v) :
    ENNReal.ofReal (kernel t v) ≤ ∑' n : ℕ, step t n v := by
  let n := ⌊v*t^2/2⌋₊
  have h₁ : (n:ℝ) ≤ v*t^2/2 := Nat.floor_le (by positivity)
  have h₂ : v*t^2/2 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have ht' : 0 < t := by linarith
  have hvb : v ∈ Ioc 0 (bound t n) := by
    refine ⟨hv, (le_div_iff₀ (by positivity : 0 < t^2)).mpr ?_⟩
    linarith
  refine le_trans ?_ (le_tsum (fun m => step t m v) n)
  rw [step,indicator_of_mem hvb,← ENNReal.ofReal_mul (exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  rw [kernel,kernel,← exp_add,Real.exp_le_exp]
  have e : (1/8:ℝ)^2 ≤ t^2/2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left e hv.le]

end CrystalLean.Gaussian
end
