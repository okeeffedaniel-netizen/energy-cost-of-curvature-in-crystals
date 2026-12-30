module
public import CrystalLean.GaussianProfile
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
@[expose] public section

/-! # Differentiating Gaussian mixtures in §48

The measure on positive frequencies may have infinite mass. For every positive
radius, an integrable Gaussian at a smaller radius dominates the first two
derivatives on a neighbourhood. The estimates below are independent of the
growth exponent and of the total mass.
-/

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Gaussian
open MeasureTheory Set Real Filter Topology
open scoped ENNReal

def kernelD (t v : ℝ) := -2 * v * t * kernel t v
def kernelDD (t v : ℝ) := (4 * v^2 * t^2 - 2*v) * kernel t v

theorem kernel_diff (t v : ℝ) : HasDerivAt (fun x => kernel x v) (kernelD t v) t := by
  have h := (((hasDerivAt_id' t).pow 2).const_mul (-v)).exp
  convert h using 1
  · rfl
  unfold kernelD kernel
  simp only [Pi.pow_apply]
  ring

theorem kernelD_diff (t v : ℝ) : HasDerivAt (fun x => kernelD x v) (kernelDD t v) t := by
  have h := ((hasDerivAt_id' t).const_mul (-2*v)).mul (kernel_diff t v)
  convert h using 1
  · rfl
  unfold kernelDD kernelD
  ring

theorem kernel_decreasing {t s v : ℝ} (ht : 0 < t) (hs : t ≤ s) (hv : 0 < v) :
    kernel s v ≤ kernel t v := by
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ ht.le hs _) (neg_nonpos.mpr hv.le)

theorem kernelD_neg {t v : ℝ} (ht : 0 < t) (hv : 0 < v) : kernelD t v < 0 := by
  unfold kernelD
  have hk := kernel_pos t v
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hv) ht) hk

private lemma exp_bounds (x : ℝ) (hx : 0 ≤ x) :
    2*x ≤ 4 * exp (3*x/4) ∧ |4*x^2 - 2*x| ≤ 68 * exp (3*x/4) := by
  have h₁ : 2*x ≤ 4 * exp (3*x/4) := by linarith [add_one_le_exp (3*x/4)]
  have h₂ : x ≤ 4 * exp (3*x/8) := by linarith [add_one_le_exp (3*x/8)]
  have h₃ : x^2 ≤ 16 * exp (3*x/4) := by
    have he : exp (3*x/4) = exp (3*x/8) * exp (3*x/8) := by
      rw [← exp_add, show 3*x/8+3*x/8 = 3*x/4 by ring]
    rw [he]
    linarith only [pow_le_pow_left₀ hx h₂ 2]
  exact ⟨h₁, abs_le.mpr ⟨by linarith [sq_nonneg x], by linarith⟩⟩

theorem kernelD_bound {t v : ℝ} (ht : 0 < t) (hv : 0 < v) :
    t * |kernelD t v| ≤ 4 * kernel (t/2) v := by
  calc
    _ = (2*(v*t^2)) * kernel t v := by
      rw [abs_of_neg (kernelD_neg ht hv), kernelD]
      ring
    _ ≤ 4 * exp (3*(v*t^2)/4) * kernel t v :=
      mul_le_mul_of_nonneg_right (exp_bounds _ (by positivity)).1 (kernel_pos _ _).le
    _ = _ := by
      rw [mul_assoc, kernel, kernel, ← exp_add]
      congr 2
      ring

theorem kernelDD_bound {t v : ℝ} (ht : 0 < t) (hv : 0 < v) :
    t^2 * |kernelDD t v| ≤ 68 * kernel (t/2) v := by
  calc
    _ = |4*(v*t^2)^2 - 2*(v*t^2)| * kernel t v := by
      rw [kernelDD, abs_mul, abs_of_pos (kernel_pos t v), ← mul_assoc]
      have h : t^2 * |4*v^2*t^2 - 2*v| = |t^2 * (4*v^2*t^2 - 2*v)| := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
      rw [h, show t^2 * (4*v^2*t^2 - 2*v) = 4*(v*t^2)^2 - 2*(v*t^2) by ring]
    _ ≤ 68 * exp (3*(v*t^2)/4) * kernel t v :=
      mul_le_mul_of_nonneg_right (exp_bounds _ (by positivity)).2 (kernel_pos _ _).le
    _ = _ := by
      rw [mul_assoc, kernel, kernel, ← exp_add]
      congr 2
      ring


variable {μ : Measure ℝ} {p t : ℝ}

private lemma derivative_envelope {G : ℝ → ℝ → ℝ} (k : ℕ) (C : ℝ) (hC : 0 < C)
    (hb : ∀ y v : ℝ, 0 < y → 0 < v → y^k * |G y v| ≤ C * kernel (y/2) v)
    {v y : ℝ} (ht : 0 < t) (hv : 0 < v) (hy : t/2 < y) :
    ‖G y v‖ ≤ C / (t/2)^k * kernel (t/2/2) v := by
  have h₀ : 0 < t/2 := by positivity
  have hy' := h₀.trans hy
  rw [Real.norm_eq_abs]
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos h₀ _), mul_comm |G y v|]
  calc
    _ ≤ y^k * |G y v| :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀.le hy.le k) (abs_nonneg _)
    _ ≤ C * kernel (y/2) v := hb y v hy' hv
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (kernel_decreasing (by positivity) (by linarith) hv) hC.le

private theorem Profile.differentiate (h : Profile μ p) (ht : 0 < t)
    {F G : ℝ → ℝ → ℝ} (hF : ∀ y, Continuous (F y)) (hG : ∀ y, Continuous (G y))
    (hi : IntegrableOn (F t) (Ioi 0) μ)
    (hd : ∀ y v, HasDerivAt (fun x => F x v) (G y v) y)
    (k : ℕ) (C : ℝ) (hC : 0 < C)
    (hb : ∀ y v : ℝ, 0 < y → 0 < v → y^k * |G y v| ≤ C * kernel (y/2) v) :
    IntegrableOn (G t) (Ioi 0) μ ∧
    HasDerivAt (fun y => ∫ v in Ioi (0:ℝ), F y v ∂μ) (∫ v in Ioi (0:ℝ), G t v ∂μ) t := by
  let B := fun v => C / (t/2)^k * kernel (t/2/2) v
  have hB : Integrable B (μ.restrict (Ioi 0)) :=
    (h.integrable (t/2/2) (by positivity)).const_mul (C / (t/2)^k)
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (bound := B) (Ioi_mem_nhds (show t/2 < t by linarith))
    (Eventually.of_forall fun y => (hF y).aestronglyMeasurable) hi
    ((hG t).aestronglyMeasurable) ?_ hB (Eventually.of_forall fun v y _ => hd y v)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  intro y hy
  change 0 < v at hv
  change t / 2 < y at hy
  exact derivative_envelope k C hC hb ht hv hy

private lemma cont_kernel (y : ℝ) : Continuous (kernel y) := by
  unfold kernel
  fun_prop

private lemma cont_kernelD (y : ℝ) : Continuous (kernelD y) := by
  unfold kernelD kernel
  fun_prop

private lemma cont_kernelDD (y : ℝ) : Continuous (kernelDD y) := by
  unfold kernelDD kernel
  fun_prop

theorem Profile.first_integral (h : Profile μ p) (ht : 0 < t) :
    IntegrableOn (kernelD t) (Ioi 0) μ ∧
    HasDerivAt (profile μ) (∫ v in Ioi (0:ℝ), kernelD t v ∂μ) t := by
  apply h.differentiate ht cont_kernel cont_kernelD (h.integrable t ht)
    kernel_diff 1 4 (by norm_num)
  intro y v hy hv
  simpa using kernelD_bound hy hv

theorem Profile.hasDerivAt (h : Profile μ p) (ht : 0 < t) :
    HasDerivAt (profile μ) (∫ v in Ioi (0:ℝ), kernelD t v ∂μ) t :=
  (h.first_integral ht).2

theorem Profile.second_integral (h : Profile μ p) (ht : 0 < t) :
    IntegrableOn (kernelDD t) (Ioi 0) μ ∧
    HasDerivAt (deriv (profile μ)) (∫ v in Ioi (0:ℝ), kernelDD t v ∂μ) t := by
  obtain ⟨hi,hd⟩ := h.differentiate ht cont_kernelD cont_kernelDD (h.first_integral ht).1
    kernelD_diff 2 68 (by norm_num) (fun _ _ hy hv => kernelDD_bound hy hv)
  refine ⟨hi, hd.congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioi_mem_nhds ht] with y hy
  exact (h.hasDerivAt hy).deriv


private theorem Profile.positive_integral (h : Profile μ p) {f : ℝ → ℝ}
    (hf : ∀ v : ℝ, 0 < v → 0 < f v) (hi : IntegrableOn f (Ioi 0) μ) :
    0 < ∫ v in Ioi (0:ℝ), f v ∂μ := by
  have hn : 0 ≤ᵐ[μ.restrict (Ioi 0)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact (hf v hv).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hn hi,
    Set.inter_eq_self_of_subset_right (fun v hv => (hf v hv).ne'), h.infinite]
  exact ENNReal.zero_lt_top

theorem Profile.pos (h : Profile μ p) (ht : 0 < t) : 0 < profile μ t :=
  h.positive_integral (fun v _ => kernel_pos t v) (h.integrable t ht)

theorem Profile.deriv_neg (h : Profile μ p) (ht : 0 < t) :
    deriv (profile μ) t < 0 := by
  have hi : IntegrableOn (fun v => -kernelD t v) (Ioi 0) μ := (h.first_integral ht).1.neg
  have hp := h.positive_integral (fun _ hv => neg_pos.mpr (kernelD_neg ht hv)) hi
  rw [integral_neg, neg_pos] at hp
  rw [(h.hasDerivAt ht).deriv]
  exact hp

theorem Profile.abs_bound (h : Profile μ p) (ht : 0 < t) :
    |profile μ t| ≤ profile μ (t/2) := by
  rw [abs_of_pos (h.pos ht)]
  apply integral_mono_ae (h.integrable t ht) (h.integrable (t/2) (by positivity))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  exact kernel_decreasing (by positivity) (by linarith) hv

private theorem Profile.weighted_bound (h : Profile μ p) (ht : 0 < t) {f : ℝ → ℝ}
    {w C : ℝ} (hw : 0 ≤ w) (hb : ∀ v, 0 < v → w * |f v| ≤ C * kernel (t/2) v) :
    w * |∫ v in Ioi (0:ℝ), f v ∂μ| ≤ C * profile μ (t/2) := by
  have hi : Integrable (fun v => C * kernel (t/2) v) (μ.restrict (Ioi 0)) :=
    (h.integrable (t/2) (by positivity)).const_mul C
  have he : |w * ∫ v in Ioi (0:ℝ), f v ∂μ| = w * |∫ v in Ioi (0:ℝ), f v ∂μ| := by
    rw [abs_mul, abs_of_nonneg hw]
  rw [← he, ← Real.norm_eq_abs, ← integral_const_mul, profile, ← integral_const_mul]
  apply norm_integral_le_of_norm_le hi
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
  exact hb v hv

theorem Profile.deriv_bound (h : Profile μ p) (ht : 0 < t) :
    t * |deriv (profile μ) t| ≤ 4 * profile μ (t/2) := by
  rw [(h.hasDerivAt ht).deriv]
  exact h.weighted_bound ht ht.le fun _ hv => kernelD_bound ht hv

theorem Profile.second_bound (h : Profile μ p) (ht : 0 < t) :
    t^2 * |deriv (deriv (profile μ)) t| ≤ 68 * profile μ (t/2) := by
  rw [(h.second_integral ht).2.deriv]
  exact h.weighted_bound ht (sq_nonneg t) fun _ hv => kernelDD_bound ht hv

theorem Profile.strictAntiOn (h : Profile μ p) : StrictAntiOn (profile μ) (Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi _)
    (fun _ ht => (h.hasDerivAt ht).continuousAt.continuousWithinAt)
    (fun _ ht => h.deriv_neg (interior_subset ht))

theorem Profile.continuous_second (h : Profile μ p) (ht : 0 < t) :
    ContinuousAt (deriv (deriv (profile μ))) t := by
  let B := fun v => 68 / (t/2)^2 * kernel (t/2/2) v
  have hB : Integrable B (μ.restrict (Ioi 0)) :=
    (h.integrable (t/2/2) (by positivity)).const_mul (68 / (t/2)^2)
  have hc : ContinuousAt (fun y => ∫ v in Ioi (0:ℝ), kernelDD y v ∂μ) t := by
    refine continuousAt_of_dominated (F := kernelDD)
      (Eventually.of_forall fun y => (cont_kernelDD y).aestronglyMeasurable) ?_ hB ?_
    · filter_upwards [Ioi_mem_nhds (show t/2 < t by linarith)] with y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      exact derivative_envelope (G := kernelDD) 2 68 (by norm_num)
        (fun _ _ h₁ h₂ => kernelDD_bound h₁ h₂) ht hv hy
    · refine Eventually.of_forall fun v => ?_
      unfold kernelDD kernel
      fun_prop
  apply hc.congr
  filter_upwards [Ioi_mem_nhds ht] with y hy
  exact (h.second_integral hy).2.deriv.symm

theorem Profile.c2 (h : Profile μ p) : ContDiffOn ℝ 2 (profile μ) (Ioi 0) := by
  refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).mpr ⟨?_, by simp, ?_⟩
  · exact fun _ ht => (h.hasDerivAt ht).differentiableAt.differentiableWithinAt
  refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioi).mpr ⟨?_, by simp, ?_⟩
  · exact fun _ ht => (h.second_integral ht).2.differentiableAt.differentiableWithinAt
  rw [contDiffOn_zero]
  exact fun _ ht => (h.continuous_second ht).continuousWithinAt

end CrystalLean.Gaussian
end

