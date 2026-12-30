module
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Fourier.PoissonSummation
@[expose] public section
/-! §48.4(a). Bounds on the restrictions of Schwartz functions to a product grid.
All summability statements include the coordinate axes and the origin. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Poisson
open MeasureTheory Asymptotics Filter Real
open scoped SchwartzMap FourierTransform

def w (x : ℝ) : ℝ := ((1+‖x‖)^2)⁻¹

theorem w_pos (x : ℝ) : 0 < w x := by unfold w; positivity
theorem w_small (x : ℝ) : w x ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by simp))

theorem w_eq (x : ℝ) : w x = (1 + ‖x‖) ^ (-(2:ℝ)) := by
  rw [rpow_neg (by positivity),rpow_two,w]

theorem w_integrable : Integrable w := by
  simp_rw [show w = _ from funext w_eq]
  exact integrable_one_add_norm (by simp)

theorem w_sq_integrable : Integrable (fun x => w x ^ 2) :=
  w_integrable.mono' (w_integrable.aestronglyMeasurable.pow 2)
    (Eventually.of_forall fun x => by
      rw [norm_of_nonneg (sq_nonneg _)]
      exact pow_le_of_le_one (w_pos x).le (w_small x) (by decide))

theorem w_O : w =O[cocompact ℝ] fun x : ℝ => |x| ^ (-(2:ℝ)) := by
  refine isBigO_iff.mpr ⟨1,?_⟩
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop (0:ℝ))] with x hx
  rw [one_mul,norm_of_nonneg (w_pos x).le,w_eq,norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.norm_eq_abs]
  exact Real.rpow_le_rpow_of_nonpos hx (by linarith) (by norm_num)

theorem w_summable : Summable fun i : ℤ => w i :=
  summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    (w_O.comp_tendsto Int.tendsto_coe_cofinite)

theorem w_product : Summable fun i : ℤ × ℤ => w i.1 * w i.2 :=
  w_summable.mul_of_nonneg w_summable (fun _ => (w_pos _).le) (fun _ => (w_pos _).le)

abbrev Grid := ℝ × ℝ
abbrev Index := ℤ × ℤ
def grid (i : Index) : Grid := (i.1,i.2)

structure Bound (f : Grid → ℂ) : Prop where
  cont : Continuous f
  rapid : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖f (x,y)‖ ≤ C * w x ^ 2 * w y ^ 2

theorem schwartz_bound (f : 𝓢(Grid, ℂ)) : Bound f := by
  let C : ℝ := 2 ^ (8:ℕ) *
    (Finset.Iic ((8,0) : ℕ × ℕ)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f
  have estimate (z : Grid) : (1 + ‖z‖) ^ 8 * ‖f z‖ ≤ C := by
    simpa only [norm_iteratedFDeriv_zero] using
      SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (8,0))
        (k := 8) (n := 0) (by decide) (by decide) f z
  refine ⟨f.continuous,C,le_trans (by positivity) (estimate 0),?_⟩
  intro x y
  have hx : ‖x‖ ≤ ‖(x,y)‖ := norm_fst_le (x,y)
  have hy : ‖y‖ ≤ ‖(x,y)‖ := norm_snd_le (x,y)
  unfold w
  rw [inv_pow,inv_pow,← div_eq_mul_inv,← div_eq_mul_inv,
    le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  refine le_trans ?_ (estimate (x,y))
  rw [show (1+‖(x,y)‖)^8 = ((1+‖(x,y)‖)^2)^2 * ((1+‖(x,y)‖)^2)^2 by ring,
    mul_comm _ ‖f (x,y)‖,← mul_assoc]
  gcongr

variable {f : Grid → ℂ}

theorem Bound.summable (h : Bound f) : Summable fun i : Index => f (grid i) := by
  obtain ⟨C,hC,hb⟩ := h.rapid
  apply Summable.of_norm_bounded (w_product.mul_left C)
  intro i
  refine (hb i.1 i.2).trans ?_
  rw [← mul_assoc C]
  have small (x) : w x ^ 2 ≤ w x := pow_le_of_le_one (w_pos x).le (w_small x) (by decide)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (small _) hC) (small _)
    (sq_nonneg _) (mul_nonneg hC (w_pos _).le)

theorem Bound.scale (h : Bound f) (c : ℂ) : Bound (fun z => c * f z) := by
  obtain ⟨C,hC,hb⟩ := h.rapid
  refine ⟨continuous_const.mul h.cont,‖c‖ * C,by positivity,fun x y => ?_⟩
  rw [norm_mul,mul_assoc ‖c‖,mul_assoc ‖c‖]
  exact mul_le_mul_of_nonneg_left (hb x y) (norm_nonneg _)

end CrystalLean.Poisson
end
