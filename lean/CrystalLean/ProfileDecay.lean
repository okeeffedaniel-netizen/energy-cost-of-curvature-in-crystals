module
public import CrystalLean.GaussianShell
@[expose] public section
/-! §48. Sharp decay at infinity of every Gaussian mixture satisfying
the paper's measure growth assumption. All integrals are taken against
the original measure, with no density or finite total mass required. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Gaussian
open MeasureTheory Set Real Filter Topology
open scoped ENNReal

variable {μ : Measure ℝ} {p : ℝ}

def accumulated (μ : Measure ℝ) (z : ℝ) :=
  ∫⁻ v in Ioc 0 z, ENNReal.ofReal (kernel (1/8) v) ∂μ

theorem accumulated_le (μ : Measure ℝ) (z : ℝ) : accumulated μ z ≤ μ (Ioc 0 z) := by
  have h : accumulated μ z ≤ ∫⁻ _ in Ioc 0 z, (1:ℝ≥0∞) ∂μ := by
    apply setLIntegral_mono measurable_const
    intro v hv
    have h₀ : kernel (1/8) v ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv.1.le) (sq_nonneg _))
    exact (ENNReal.ofReal_le_ofReal h₀).trans_eq ENNReal.ofReal_one
  simpa only [setLIntegral_const,one_mul] using h

theorem Profile.mass_bound (h : Profile μ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 0 < z →
      accumulated μ z ≤ ENNReal.ofReal (C * z ^ (p/2)) := by
  obtain ⟨M,hM,hb⟩ := h.growth
  let C := max M (profile μ (1/8))
  have hC : 0 < C := hM.trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro z hz
  by_cases small : z ≤ 1
  · exact (accumulated_le μ z).trans ((hb z hz small).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg hz.le _))))
  · have up : accumulated μ z ≤ extended μ (1/8) := lintegral_mono_set Ioc_subset_Ioi_self
    rw [h.positive_distance (by norm_num)] at up
    exact up.trans (ENNReal.ofReal_le_ofReal
      ((le_max_right M _).trans (le_mul_of_one_le_right hC.le
        (Real.one_le_rpow (le_of_not_ge small) (by linarith [h.exponent])))))

theorem step_integral (μ : Measure ℝ) (t : ℝ) (n : ℕ) :
    (∫⁻ v in Ioi 0, step t n v ∂μ) =
      ENNReal.ofReal (exp (-(n:ℝ))) * accumulated μ (bound t n) := by
  rw [show step t n = (Ioc 0 (bound t n)).indicator
    (fun u => ENNReal.ofReal (exp (-(n:ℝ))) * ENNReal.ofReal (kernel (1/8) u)) from rfl,
    setLIntegral_indicator measurableSet_Ioc,inter_eq_self_of_subset_left Ioc_subset_Ioi_self,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

theorem step_bound {C t : ℝ} (ht : 0 < t)
    (hb : ∀ z : ℝ, 0 < z → accumulated μ z ≤ ENNReal.ofReal (C * z ^ (p/2)))
    (n : ℕ) : (∫⁻ v in Ioi 0, step t n v ∂μ) ≤
      ENNReal.ofReal ((C * 2 ^ (p/2) * t ^ (-p)) * weight p n) := by
  rw [step_integral]
  refine (mul_le_mul_right (hb (bound t n) (by unfold bound; positivity))
    (ENNReal.ofReal (exp (-(n:ℝ))))).trans ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le,bound_factor ht,weight]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

theorem Profile.decay (h : Profile μ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1/4 ≤ t → profile μ t ≤ C * t ^ (-p) := by
  obtain ⟨K,hK,hb⟩ := h.mass_bound
  have hw := summable_weight p
  have hW := hw.tsum_pos (fun n => (pos_weight p n).le) 0 (pos_weight p 0)
  refine ⟨K * 2 ^ (p/2) * (∑' n, weight p n),by positivity,?_⟩
  intro t ht
  have hp : 0 < t := by linarith
  have major : extended μ t ≤ ∫⁻ v in Ioi 0, ∑' n, step t n v ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := μ) measurableSet_Ioi] with v hv
    exact dominates ht hv
  rw [h.positive_distance hp,lintegral_tsum (fun n => (measurable_step t n).aemeasurable)] at major
  have hsum := major.trans (tsum_le_tsum (step_bound hp hb))
  let L := K * 2 ^ (p/2) * t ^ (-p)
  have hL : 0 ≤ L := by unfold L; positivity
  rw [← ENNReal.ofReal_tsum_of_nonneg
       (fun n => mul_nonneg hL (pos_weight p n).le) (hw.mul_left L),tsum_mul_left] at hsum
  have b := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL hW.le)).mp hsum
  exact b.trans_eq (by unfold L; ring)


end CrystalLean.Gaussian
end
