module
public import CrystalLean.GaussianDerivative
public import CrystalLean.ProfileDecay
public import CrystalLean.ProfileTensor
@[expose] public section
/-! §48.1. Closure of the first variation argument from the measure hypotheses. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Gaussian
open MeasureTheory Set Real Filter Topology
open scoped ENNReal

open ProfileVariation Lattices Series.Planar

variable {μ : Measure ℝ} {p : ℝ}

theorem Profile.half_decay (h : Profile μ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1/2 ≤ t → profile μ (t/2) ≤ C * t ^ (-p) := by
  obtain ⟨M,hM,hb⟩ := h.decay
  refine ⟨M * 2 ^ p,by positivity,?_⟩
  intro t ht
  have hp : 0 < t := by linarith
  refine (hb (t/2) (by linarith)).trans_eq ?_
  rw [Real.div_rpow hp.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul]
  ring

theorem Profile.series_bounds (h : Profile μ p) :
    Decay p (profile μ) (deriv (profile μ)) := by
  obtain ⟨C,hC,hb⟩ := h.half_decay
  refine ⟨4*C,by positivity,?_⟩
  intro t ht
  have hp : 0 < t := by linarith
  have h₀ := nonnegative μ (t/2)
  constructor
  · linarith only [h.abs_bound hp,hb t ht,h₀]
  · linarith only [h.deriv_bound hp,hb t ht]

/-- The precise joint decay estimate used in the manuscript. -/
theorem Profile.derivative_decay (h : Profile μ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1/2 ≤ t →
      |deriv (profile μ) t| + |deriv (deriv (profile μ)) t| ≤ C * (1+t) ^ (-p-1) := by
  obtain ⟨M,hM,hb⟩ := h.half_decay
  refine ⟨140 * M * (3 ^ (-p-1 : ℝ))⁻¹, by positivity,?_⟩
  intro t ht
  have hp : 0 < t := by linarith
  have hq := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + t)
    (by linarith : 1 + t ≤ 3*t) (by linarith [h.exponent] : -p-1 ≤ 0)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hp.le, Real.rpow_sub_one hp.ne'] at hq
  have hdd := mul_le_mul_of_nonneg_right (by nlinarith : t ≤ 2*t^2)
    (abs_nonneg (deriv (deriv (profile μ)) t))
  refine le_trans (b := 140 * M * (3 ^ (-p-1 : ℝ))⁻¹ *
    (3 ^ (-p-1 : ℝ) * (t ^ (-p) / t))) ?_ (mul_le_mul_of_nonneg_left hq (by positivity))
  have h3 := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 3) (-p-1)
  rw [mul_assoc (140*M), inv_mul_cancel_left₀ h3.ne', ← mul_div_assoc, le_div_iff₀ hp]
  linarith only [hdd,h.second_bound hp,h.deriv_bound hp,hb t ht]

theorem Profile.summable (h : Profile μ p) :
    Summable (fun w => profile μ (length w)) ∧
    Summable (fun w => length w * deriv (profile μ) (length w)) :=
  ⟨summable_profile h.exponent h.series_bounds, summable_moment h.exponent h.series_bounds⟩

theorem Profile.pressure_positive (h : Profile μ p) :
    0 < pressure (deriv (profile μ)) :=
  pressure_pos h.exponent h.series_bounds fun _ ht => h.deriv_neg ht

theorem Profile.first_variation (h : Profile μ p) (B : Mat2) :
    HasDerivAt (energy (profile μ) B) (-height * pressure (deriv (profile μ)) * (B.a+B.d)) 0 ∧
      HasDerivAt (area B) (height * (B.a+B.d)) 0 :=
  ProfileVariation.first_variation h.exponent
    (fun _ ht => (h.hasDerivAt ht).differentiableAt.hasDerivAt) h.series_bounds B

theorem Profile.stationary (h : Profile μ p) (B : Mat2) :
    HasDerivAt (fun t => energy (profile μ) B t + pressure (deriv (profile μ)) * area B t) 0 0 := by
  obtain ⟨e,a⟩ := h.first_variation B
  convert e.add (a.const_mul (pressure (deriv (profile μ)))) using 1
  ring

/-- First variation using the deformed integer span as a subset of Euclidean
space and the actual covolume of that span. No auxiliary decay hypotheses. -/
theorem Profile.geometric_variation (h : Profile μ p) (B : Mat2) :
    HasDerivAt (latticeEnergy (profile μ) B)
      (-height * pressure (deriv (profile μ)) * (B.a+B.d)) 0 ∧
    HasDerivAt (fun t => ZLattice.covolume (deformedLattice B t))
      (height * (B.a+B.d)) 0 :=
  geometric_first_variation h.exponent
    (fun _ ht => (h.hasDerivAt ht).differentiableAt.hasDerivAt) h.series_bounds B

end CrystalLean.Gaussian
end
