module

public import CrystalLean.DualTriangular
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-! # Gaussian theta and the density derivative (Lemma 49.1)

A supporting line for the rescaled triangular-lattice Gaussian energy has
a unique slope. The exponential majorant on u > v/2 permits differentiation
across the full lattice sum.
-/
noncomputable section
namespace CrystalLean.Planar
open Filter Topology Set

def theta (v : ℝ) := ∑' i : ℤ × ℤ, Real.exp (-v * ‖primalSite i‖^2)
def slope (v : ℝ) := ∑' i : ℤ × ℤ, v * ‖primalSite i‖^2 * Real.exp (-v * ‖primalSite i‖^2)

def thetaRate (i : ℤ × ℤ) (v : ℝ) :=
  -(‖primalSite i‖^2) * Real.exp (-v * ‖primalSite i‖^2)

theorem gaussian_frequency_derivative (i : ℤ × ℤ) (u : ℝ) :
    HasDerivAt (fun v => Real.exp (-v * ‖primalSite i‖^2)) (thetaRate i u) u := by
  have h := ((hasDerivAt_id' u).neg.mul_const (‖primalSite i‖^2)).exp
  convert h using 1
  unfold thetaRate
  simp only [Pi.neg_apply]
  ring

theorem thetaRate_bound {v u : ℝ} (hv : 0 < v) (hu : v/2 < u) (i : ℤ × ℤ) :
    ‖thetaRate i u‖ ≤ (4/v) * Real.exp (-(v/4) * ‖primalSite i‖^2) := by
  let q := ‖primalSite i‖^2
  have hq : 0 ≤ q := sq_nonneg _
  have he : q ≤ 4/v * Real.exp (v/4 * q) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hv]
    linarith only [Real.add_one_le_exp (v/4 * q)]
  rw [thetaRate,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _),
    abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ (4/v * Real.exp (v/4*q)) * Real.exp (-u*q) :=
      mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_assoc,← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.exp_le_exp]
      change v/4*q + -u*q ≤ -(v/4)*q
      linarith only [mul_le_mul_of_nonneg_right hu.le hq]

theorem summable_thetaRate {v : ℝ} (hv : 0 < v) :
    Summable (fun i => thetaRate i v) :=
  Summable.of_norm_bounded
    ((summable_primal_gaussian (by positivity : 0 < v/4)).mul_left (4/v))
    (thetaRate_bound hv (by linarith))

theorem slope_term (i : ℤ × ℤ) (v : ℝ) :
    v * ‖primalSite i‖^2 * Real.exp (-v * ‖primalSite i‖^2) = -v * thetaRate i v := by
  unfold thetaRate
  ring

theorem summable_slope {v : ℝ} (hv : 0 < v) :
    Summable (fun i : ℤ × ℤ => v * ‖primalSite i‖^2 * Real.exp (-v * ‖primalSite i‖^2)) := by
  simp_rw [slope_term]
  exact (summable_thetaRate hv).mul_left (-v)

theorem theta_hasDerivAt {v : ℝ} (hv : 0 < v) :
    HasDerivAt theta (∑' i, thetaRate i v) v := by
  have h : v ∈ Ioi (v/2) := by change v/2 < v; linarith
  exact hasDerivAt_tsum_of_isPreconnected
    (g := fun i u => Real.exp (-u * ‖primalSite i‖^2)) (g' := thetaRate)
    ((summable_primal_gaussian (by positivity : 0 < v/4)).mul_left (4/v))
    isOpen_Ioi isPreconnected_Ioi (fun i t _ => gaussian_frequency_derivative i t)
    (fun i _ hu => thetaRate_bound hv hu i) h (summable_primal_gaussian hv) h

theorem slope_deriv {v : ℝ} (hv : 0 < v) : slope v = -v * deriv theta v := by
  rw [(theta_hasDerivAt hv).deriv,slope]
  simp_rw [slope_term]
  rw [tsum_mul_left]

theorem theta_density_derivative {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun x => theta (v/x)) (slope v) 1 := by
  have hi : HasDerivAt (fun x : ℝ => v/x) (-v) 1 := by
    convert (hasDerivAt_const (1:ℝ) v).div (hasDerivAt_id' 1) one_ne_zero using 1
    norm_num
  have h : HasDerivAt theta (deriv theta v) (v/1) := by
    rw [div_one]
    exact (theta_hasDerivAt hv).differentiableAt.hasDerivAt
  rw [slope_deriv hv,mul_comm]
  exact h.comp 1 hi

/-- The supporting-line inequality is the only input from the minorant
argument. The intercept and density derivative determine the coefficient. -/
theorem slope_eq {v B : ℝ} (hv : 0 < v)
    (hb : ∀ x : ℝ, 0 < x → theta v - 1 + (x-1)*B ≤ theta (v/x) - 1) :
    B = slope v := by
  let F (x : ℝ) := theta (v/x) - (x-1)*B
  have hm : IsLocalMin F 1 := by
    filter_upwards [lt_mem_nhds (by norm_num : (0:ℝ) < 1)] with x hx
    change F 1 ≤ F x
    simp only [F,div_one,sub_self,zero_mul,sub_zero]
    linarith only [hb x hx]
  have hd : HasDerivAt F (slope v - B) 1 := by
    have h := (theta_density_derivative hv).sub (((hasDerivAt_id' (1:ℝ)).sub_const 1).mul_const B)
    rw [one_mul] at h
    exact h
  exact (sub_eq_zero.mp (hm.hasDerivAt_eq_zero hd)).symm

end CrystalLean.Planar
