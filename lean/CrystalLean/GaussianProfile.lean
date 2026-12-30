module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
@[expose] public section
/-! §48. Interaction profiles, in contact units. The measure is restricted
to positive frequencies. The real-valued integral is used only at positive
distances. For collisions the underlying nonnegative integral is infinite. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Gaussian
open MeasureTheory Set Real Filter Topology
open scoped ENNReal

def kernel (t v : ℝ) := Real.exp (-v * t^2)
def profile (μ : Measure ℝ) (t : ℝ) := ∫ v in Ioi (0:ℝ), kernel t v ∂μ
def extended (μ : Measure ℝ) (t : ℝ) := ∫⁻ v in Ioi (0:ℝ), ENNReal.ofReal (kernel t v) ∂μ

structure Profile (μ : Measure ℝ) (p : ℝ) : Prop where
  exponent : 3 < p
  infinite : μ (Ioi 0) = ∞
  integrable : ∀ t : ℝ, 0 < t → IntegrableOn (kernel t) (Ioi 0) μ
  growth : ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 0 < v → v ≤ 1 →
    μ (Ioc 0 v) ≤ ENNReal.ofReal (C * v ^ (p/2))

variable {μ : Measure ℝ} {p : ℝ}
theorem kernel_pos (t v : ℝ) : 0 < kernel t v := exp_pos _
theorem nonnegative (μ : Measure ℝ) (t : ℝ) : 0 ≤ profile μ t :=
  integral_nonneg fun _ => (kernel_pos _ _).le

theorem Profile.collision (h : Profile μ p) : extended μ 0 = ∞ := by
  simp [extended,kernel,h.infinite]

theorem Profile.positive_distance (h : Profile μ p) {t : ℝ} (ht : 0 < t) :
    extended μ t = ENNReal.ofReal (profile μ t) := by
  exact (ofReal_integral_eq_lintegral_ofReal (h.integrable t ht)
    (Eventually.of_forall fun _ => (kernel_pos _ _).le)).symm

end CrystalLean.Gaussian
end
