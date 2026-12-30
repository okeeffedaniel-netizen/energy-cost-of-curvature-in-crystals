module

public import CrystalLean.ThetaVariation
public import CrystalLean.MixtureVariation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

/-! # Integrating Gaussian lattice sums (Lemma 49.1)

Dropping the origin precedes integration, since a profile's frequency
measure can have infinite mass. Absolute integral bounds are supplied by
the profile and its first derivative on the nonzero contact lattice.
-/
noncomputable section
namespace CrystalLean.Planar
open MeasureTheory Filter Set CrystalLean.Lattices CrystalLean.Series.Planar
open CrystalLean.ProfileVariation CrystalLean.Gaussian

theorem contact_primal_norm (w : Site2) : ‖primalSite w.val‖ = length w := by
  rw [length,contact_sq,← primal_norm_sq,Real.sqrt_sq (norm_nonneg _)]

theorem drop_origin {f : ℤ × ℤ → ℝ} (h : Summable f) :
    (∑' i, f i) - f 0 = ∑' w : Site2, f w.val := by
  rw [h.tsum_eq_add_tsum_ite 0,add_sub_cancel_left]
  change _ = ∑' w : {i : ℤ × ℤ | 0 < triQ i}, f w.val
  rw [tsum_subtype]
  refine tsum_congr fun i => ?_
  by_cases hi : i = 0
  · subst i
    simp [Set.indicator,triQ]
  · have hn : 0 < triQ i := (Series.triangle_site i).mpr hi
    simp [Set.indicator,hi,hn]

theorem theta_sub_one {v : ℝ} (hv : 0 < v) :
    theta v - 1 = ∑' w : Site2, kernel (length w) v := by
  have h := drop_origin (summable_primal_gaussian hv)
  simp only [primalSite_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
    Real.exp_zero,contact_primal_norm] at h
  exact h

def slopeKernel (t v : ℝ) := v * t^2 * kernel t v

theorem slopeKernel_eq (t v : ℝ) : slopeKernel t v = (-1/2 * t) * kernelD t v := by
  unfold slopeKernel kernelD
  ring

theorem slopeKernel_nonneg (t : ℝ) {v : ℝ} (hv : 0 < v) : 0 ≤ slopeKernel t v :=
  mul_nonneg (mul_nonneg hv.le (sq_nonneg _)) (kernel_pos _ _).le

theorem slope_sum {v : ℝ} (hv : 0 < v) : slope v = ∑' w : Site2, slopeKernel (length w) v := by
  have h := drop_origin (summable_slope hv)
  simp only [primalSite_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,
    zero_mul,sub_zero,contact_primal_norm] at h
  exact h

variable {μ : Measure ℝ} {p : ℝ}

theorem slopeKernel_integrable (h : Profile μ p) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (slopeKernel t) (Ioi 0) μ := by
  rw [show slopeKernel t = (fun v => (-1/2 * t) * kernelD t v) from funext (slopeKernel_eq t)]
  exact (h.first_integral ht).1.const_mul _

theorem slopeKernel_integral (h : Profile μ p) {t : ℝ} (ht : 0 < t) :
    (∫ v in Ioi (0:ℝ), slopeKernel t v ∂μ) = -1/2 * (t * deriv (profile μ) t) := by
  simp_rw [slopeKernel_eq]
  rw [integral_const_mul,(h.hasDerivAt ht).deriv,mul_assoc]

/-- A nonnegative series may be integrated pointwise on the positive
frequencies if its term integrals are summable. -/
theorem integrate_series {ι : Type} [Countable ι] {f : ι → ℝ → ℝ} {g : ℝ → ℝ} {q : ι → ℝ}
    (hi : ∀ i, IntegrableOn (f i) (Ioi 0) μ)
    (hn : ∀ i v, 0 < v → 0 ≤ f i v)
    (he : ∀ i, (∫ v in Ioi (0:ℝ), f i v ∂μ) = q i)
    (hs : Summable q) (hg : ∀ v : ℝ, 0 < v → g v = ∑' i, f i v) :
    (∫ v in Ioi (0:ℝ), g v ∂μ) = ∑' i, q i := by
  have hnorm (i : ι) : (∫ v in Ioi (0:ℝ), ‖f i v‖ ∂μ) = q i := by
    rw [← he i]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact Real.norm_of_nonneg (hn i v hv)
  have habs : Summable (fun i => ∫ v in Ioi (0:ℝ), ‖f i v‖ ∂μ) := by
    simp_rw [hnorm]
    exact hs
  have ht := integral_tsum_of_summable_integral_norm (μ := μ.restrict (Ioi 0)) (F := f) hi habs
  simp_rw [he] at ht
  rw [ht]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  exact hg v hv

theorem integral_theta_sub_one (h : Profile μ p) :
    (∫ v in Ioi (0:ℝ), theta v - 1 ∂μ) = Z (profile μ) :=
  integrate_series (f := fun w : Site2 => kernel (length w)) (q := fun w => profile μ (length w))
    (fun w => h.integrable _ (length_pos w)) (fun _ _ _ => (kernel_pos _ _).le)
    (fun _ => rfl) h.summable.1 (fun _ hv => theta_sub_one hv)

theorem integral_slope_moment (h : Profile μ p) :
    (∫ v in Ioi (0:ℝ), slope v ∂μ) = (-1/2) * moment (deriv (profile μ)) := by
  rw [moment,← tsum_mul_left]
  exact integrate_series (f := fun w : Site2 => slopeKernel (length w))
    (fun w => slopeKernel_integrable h (length_pos w)) (fun _ _ hv => slopeKernel_nonneg _ hv)
    (fun w => slopeKernel_integral h (length_pos w)) (h.summable.2.mul_left (-1/2))
    (fun _ hv => slope_sum hv)

theorem integral_slope (h : Profile μ p) :
    (∫ v in Ioi (0:ℝ), slope v ∂μ) = height * pressure (deriv (profile μ)) := by
  rw [integral_slope_moment h,pressure]
  have hn := height_pos.ne'
  field_simp

theorem Z_pos (h : Profile μ p) : 0 < Z (profile μ) := by
  let w : Site2 := ⟨(1,0),by decide⟩
  exact h.summable.1.tsum_pos (fun _ => nonnegative _ _) w (h.pos (length_pos w))

/-- Here and below, integrability follows from the proved strictly positive
integral since Lean defines the Bochner integral of a nonintegrable function
to be zero. -/
theorem integrable_theta_sub_one (h : Profile μ p) :
    IntegrableOn (fun v => theta v - 1) (Ioi 0) μ := by
  by_contra hne
  exact (Z_pos h).ne' ((integral_theta_sub_one h).symm.trans (integral_undef hne))

theorem integrable_slope (h : Profile μ p) :
    IntegrableOn slope (Ioi 0) μ := by
  by_contra hne
  exact (mul_pos height_pos h.pressure_positive).ne'
    ((integral_slope h).symm.trans (integral_undef hne))

theorem measurable_theta : Measurable theta :=
  Measurable.tsum (f := fun i v => Real.exp (-v * ‖primalSite i‖^2))
    (fun _ => by fun_prop)

theorem measurable_slope : Measurable slope :=
  Measurable.tsum (f := fun i v => v * ‖primalSite i‖^2 * Real.exp (-v * ‖primalSite i‖^2))
    (fun _ => by fun_prop)

theorem integrable_affine (h : Profile μ p) (m x : ℝ) :
    IntegrableOn (fun v => m * (theta v - 1 + (x-1) * slope v)) (Ioi 0) μ := by
  exact ((integrable_theta_sub_one h).add ((integrable_slope h).const_mul (x-1))).const_mul m

theorem integral_affine (h : Profile μ p) (m x : ℝ) :
    (∫ v in Ioi (0:ℝ), m * (theta v - 1 + (x-1) * slope v) ∂μ) =
      m * (Z (profile μ) + (x-1) * (height * pressure (deriv (profile μ)))) := by
  rw [integral_const_mul,integral_add (integrable_theta_sub_one h)
    ((integrable_slope h).const_mul (x-1)),integral_const_mul,integral_theta_sub_one h,
    integral_slope h]

end CrystalLean.Planar
