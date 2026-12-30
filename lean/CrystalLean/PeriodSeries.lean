module

public import CrystalLean.PeriodTransform
public import CrystalLean.DualTriangular
public import CrystalLean.ProfileDecay
public import CrystalLean.ProfileVariation

@[expose] public section
noncomputable section
namespace CrystalLean.Planar
open MeasureTheory Lattices Real Filter Topology
open CrystalLean.Series.Planar CrystalLean.ProfileVariation

/-!
# §49.1, absolute convergence for shifted period lattices

An invertible period map gives a lower bound for the radius outside a
finite set. We prove absolute convergence for fixed positive Gaussians
and for the full profile. In the real-valued series, the value at zero is
only a placeholder. Distinct-point sums must exclude every collision.
-/

theorem escape_primal :
    Tendsto (fun i => ‖primalSite i‖) cofinite atTop := by
  have h := (summable_primal_gaussian (v := 1) (by norm_num)).tendsto_cofinite_zero
  refine tendsto_atTop.mpr fun r => ?_
  filter_upwards [h.eventually (gt_mem_nhds (Real.exp_pos (-r^2)))] with i hi
  change Real.exp (-1 * ‖primalSite i‖^2) < Real.exp (-r^2) at hi
  rw [Real.exp_lt_exp] at hi
  by_contra! hle
  nlinarith [sq_le_sq' (by linarith [norm_nonneg (primalSite i)] : -r ≤ ‖primalSite i‖) hle.le]

theorem shift_lower (A : Plane ≃L[ℝ] Plane) (a : Plane) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in cofinite,
      1 ≤ c * ‖primalSite i‖ ∧ c * ‖primalSite i‖ ≤ ‖a + A (primalSite i)‖ := by
  let L := ‖A.symm.toContinuousLinearMap‖ + 1
  have hL : 0 < L := by unfold L; positivity
  refine ⟨(2*L)⁻¹, by positivity,?_⟩
  filter_upwards [escape_primal.eventually (eventually_ge_atTop (2*L)),
    escape_primal.eventually (eventually_ge_atTop (2*L*‖a‖))] with i hi hj
  constructor
  · rw [inv_mul_eq_div, le_div_iff₀ (by positivity),one_mul]
    exact hi
  · rw [inv_mul_eq_div,div_le_iff₀ (by positivity)]
    have hb : ‖primalSite i‖ ≤ L * ‖A (primalSite i)‖ := by
      have hb' := A.symm.toContinuousLinearMap.le_opNorm (A (primalSite i))
      simp only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] at hb'
      exact hb'.trans (mul_le_mul_of_nonneg_right (by unfold L; linarith) (norm_nonneg _))
    have ht := norm_sub_le (a + A (primalSite i)) a
    rw [add_sub_cancel_left] at ht
    linarith only [hb,hj,mul_le_mul_of_nonneg_left ht hL.le]

theorem summable_gaussian_shift {v : ℝ} (hv : 0 < v)
    (A : Plane ≃L[ℝ] Plane) (a : Plane) :
    Summable (fun i => Real.exp (-v * ‖a + A (primalSite i)‖^2)) := by
  obtain ⟨c,hc,hb⟩ := shift_lower A a
  apply Summable.of_norm_bounded_eventually
    (summable_primal_gaussian (show 0 < v*c^2 by positivity))
  filter_upwards [hb] with i hi
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  have hs := pow_le_pow_left₀ (zero_le_one.trans hi.1) hi.2 2
  rw [mul_pow] at hs
  linarith only [mul_le_mul_of_nonneg_left hs hv.le]

theorem summable_primal_power {p : ℝ} (hp : 3 < p) :
    Summable (fun i => ‖primalSite i‖ ^ (-p)) := by
  let s := {i : ℤ × ℤ | 0 < triQ i}
  apply (summable_subtype_and_compl (s := s)).mp
  constructor
  · apply (summable_length hp).congr
    intro i
    have hn : length i = ‖primalSite i.val‖ := by
      rw [length,contact_sq,← primal_norm_sq,Real.sqrt_sq (norm_nonneg _)]
    rw [hn]
  · have he : sᶜ = {(0,0)} := by
      ext i
      simp [s,CrystalLean.Series.triangle_site]
    have hfinite : (sᶜ : Set (ℤ × ℤ)).Finite := by rw [he]; simp
    let : Fintype ↥sᶜ := hfinite.fintype
    exact (hasSum_fintype _).summable

theorem summable_profile_shift {μ : Measure ℝ} {p : ℝ} (h : Gaussian.Profile μ p)
    (A : Plane ≃L[ℝ] Plane) (a : Plane) :
    Summable (fun i => Gaussian.profile μ ‖a + A (primalSite i)‖) := by
  obtain ⟨c,hc,hb⟩ := shift_lower A a
  obtain ⟨C,hC,hdecay⟩ := h.decay
  apply Summable.of_norm_bounded_eventually
    ((summable_primal_power h.exponent).mul_left (C * c ^ (-p)))
  filter_upwards [hb] with i hi
  rw [Real.norm_of_nonneg (Gaussian.nonnegative _ _)]
  refine (hdecay _ (le_trans (by norm_num : (1:ℝ)/4 ≤ 1) (hi.1.trans hi.2))).trans ?_
  rw [mul_assoc, ← Real.mul_rpow hc.le (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hi.1)
    hi.2 (by linarith [h.exponent])) hC.le

end CrystalLean.Planar
