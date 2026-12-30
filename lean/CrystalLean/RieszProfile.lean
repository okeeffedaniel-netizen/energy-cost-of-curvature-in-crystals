module

public import CrystalLean.GaussianProfile
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section
/-!
# §48, inverse powers as Gaussian profiles

The measure lives on ℝ and vanishes outside the positive half-line.
The exact Laplace transform, exact mass of each interval (0,v] and
infinite total mass hold for every positive exponent. The restriction
s > 3 is needed only when assembling the profile of Part VII.
-/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Gaussian
open MeasureTheory Filter Real Set
open scoped ENNReal

def rieszDensity (s v : ℝ) := v ^ (s / 2 - 1) / Real.Gamma (s / 2)
def rieszMeasure (s : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0:ℝ))).withDensity (fun v => ENNReal.ofReal (rieszDensity s v))

variable {s v t : ℝ}

theorem rieszDensity_pos (hs : 0 < s) (hv : 0 < v) : 0 < rieszDensity s v := by
  unfold rieszDensity
  positivity

theorem measurable_rieszDensity (s : ℝ) : Measurable (rieszDensity s) := by
  unfold rieszDensity
  fun_prop

theorem riesz_support (s : ℝ) : ∀ᵐ v ∂rieszMeasure s, 0 < v :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

theorem riesz_integral (hs : 0 < s) (g : ℝ → ℝ) :
    (∫ v in Ioi (0:ℝ), g v ∂rieszMeasure s) =
      (∫ v in Ioi (0:ℝ), v ^ (s / 2 - 1) * g v) / Real.Gamma (s / 2) := by
  have he : (rieszMeasure s).restrict (Ioi 0) = rieszMeasure s :=
    Measure.restrict_eq_self_of_ae_mem (riesz_support s)
  rw [he,rieszMeasure,integral_withDensity_eq_integral_toReal_smul
    (measurable_rieszDensity s).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_div]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with v hv
  rw [ENNReal.toReal_ofReal (rieszDensity_pos hs hv).le, smul_eq_mul, rieszDensity,div_mul_eq_mul_div]

/-- The Gaussian integral is computed using the real Gamma integral at rate t². -/
theorem riesz_profile_eq (hs : 0 < s) (ht : 0 < t) :
    profile (rieszMeasure s) t = t ^ (-s) := by
  have hs' : 0 < s / 2 := by positivity
  have ht' : 0 < t^2 := by positivity
  have hker : kernel t = fun v => Real.exp (-(t^2 * v)) := by
    funext v
    simp [kernel, mul_comm]
  rw [profile,riesz_integral hs,hker,Real.integral_rpow_mul_exp_neg_mul_Ioi hs' ht',
    mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hs').ne',one_div,Real.inv_rpow ht'.le,
    ← Real.rpow_natCast_mul ht.le,Real.rpow_neg ht.le]
  norm_num
  rw [show (2:ℝ) * (s/2) = s by ring]

theorem riesz_integrable (hs : 0 < s) (ht : 0 < t) :
    IntegrableOn (kernel t) (Ioi 0) (rieszMeasure s) := by
  apply Integrable.of_integral_ne_zero
  exact (riesz_profile_eq hs ht).trans_ne (Real.rpow_pos_of_pos ht (-s)).ne'

theorem rieszDensity_integral (hs : 0 < s) (hv : 0 < v) :
    (∫ u in Ioc 0 v, rieszDensity s u) = v ^ (s/2) / (s/2 * Real.Gamma (s/2)) := by
  unfold rieszDensity
  rw [integral_div, ← intervalIntegral.integral_of_le hv.le, integral_rpow (Or.inl (by linarith)),
      sub_add_cancel,Real.zero_rpow (by linarith : s/2 ≠ 0),sub_zero,div_div_eq_mul_div]
  ring

theorem riesz_mass (hs : 0 < s) (hv : 0 < v) :
    rieszMeasure s (Ioc 0 v) =
      ENNReal.ofReal (v ^ (s/2) / (s/2 * Real.Gamma (s/2))) := by
  have hi : IntegrableOn (rieszDensity s) (Ioc 0 v) := by
    apply Integrable.of_integral_ne_zero
    rw [rieszDensity_integral hs hv]
    positivity
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 v)] rieszDensity s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact (rieszDensity_pos hs hu.1).le
  rw [rieszMeasure,withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr Ioc_subset_Ioi_self,← ofReal_integral_eq_lintegral_ofReal hi hn,
    rieszDensity_integral hs hv]

theorem riesz_infinite (hs : 0 < s) : rieszMeasure s (Ioi 0) = ∞ := by
  by_contra h
  let m := (rieszMeasure s (Ioi 0)).toReal
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hden : 0 < s/2 * Real.Gamma (s/2) := by positivity
  let v := ((m+1) * (s/2 * Real.Gamma (s/2))) ^ (s/2)⁻¹
  have hv : 0 < v := by unfold v; positivity
  have hle : (rieszMeasure s (Ioc 0 v)).toReal ≤ m :=
    ENNReal.toReal_mono h (measure_mono Ioc_subset_Ioi_self)
  rw [riesz_mass hs hv, ENNReal.toReal_ofReal (by positivity)] at hle
  unfold v at hle
  rw [Real.rpow_inv_rpow (by positivity) (by positivity : s/2 ≠ 0),
    mul_div_cancel_right₀ _ hden.ne'] at hle
  linarith

theorem riesz_profile (hs : 3 < s) : Profile (rieszMeasure s) s := by
  have h : 0 < s := by linarith
  refine ⟨hs,riesz_infinite h,fun _ ht => riesz_integrable h ht,
    (s/2 * Real.Gamma (s/2))⁻¹,by positivity,?_⟩
  intro v hv _
  rw [riesz_mass h hv,div_eq_inv_mul]

end CrystalLean.Gaussian
