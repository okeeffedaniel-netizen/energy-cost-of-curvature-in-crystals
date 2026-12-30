module
public import CrystalLean.MinorantContact
public import CrystalLean.PeriodTransform
@[expose] public section
/-! The phase and determinant in Poisson summation on a translated
arbitrary full-rank planar lattice (§49.1). -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Planar
open MeasureTheory Real CrystalLean.Lattices CrystalLean.Poisson
open scoped SchwartzMap FourierTransform RealInnerProductSpace


abbrev Change := Plane ≃L[ℝ] Plane
def frequency (A : Change) (k : Index) := periodDual A (reciprocalSite k)
theorem frequency_zero (A : Change) : frequency A 0 = 0 := by
  simp [frequency]

def periodicSum (f : Plane → ℝ) (A : Change) (a : Plane) :=
  ∑' k, f (a + A (primalSite k))

theorem shift_summable (F : 𝓢(Plane, ℝ)) (A : Change) (a : Plane) :
    Summable (fun k => F (a + A (primalSite k))) := by
  simpa only [shifted_apply] using summable_primal (shifted F A a)

theorem shift_poisson (F : 𝓢(Plane, ℝ)) (A : Change) (a : Plane) :
    (periodArea A : ℂ) * ↑(periodicSum F A a) =
      ∑' k, Complex.exp (↑(2 * π * ⟪a, frequency A k⟫) * Complex.I) *
        ft F (frequency A k) := by
  have he := triangular_poisson (shifted F A a)
  simp_rw [shifted_apply,ft_shifted,tsum_mul_left] at he
  rw [periodicSum,he,periodArea,Complex.ofReal_mul]
  unfold frequency
  have h₁ : (height:ℂ) ≠ 0 := by exact_mod_cast height_pos.ne'
  have h₂ : (↑|periodDet A|:ℂ) ≠ 0 := by exact_mod_cast (abs_ne_zero.mpr (periodDet_ne_zero A))
  field_simp
  simp_rw [mul_comm Complex.I]

theorem shift_origin_bound (F : 𝓢(Plane, ℝ)) (A : Change)
    (hn : ∀ w, ∃ r : ℝ, 0 ≤ r ∧ ft F w = (r : ℂ)) :
    (ft F 0).re ≤ periodArea A * periodicSum F A 0 := by
  have he := congrArg Complex.re (shift_poisson F A 0)
  have hs : Summable (fun k => ft F (frequency A k)) := summable_dual F (periodDual A)
  simp only [inner_zero_left,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,
    ← Complex.ofReal_mul,Complex.ofReal_re,Complex.re_tsum hs] at he
  rw [he,← frequency_zero A]
  apply (Complex.reCLM.summable hs).le_tsum
  intro k _
  obtain ⟨r,hr,heq⟩ := hn (frequency A k)
  change 0 ≤ (ft F (frequency A k)).re
  rwa [heq,Complex.ofReal_re]

end CrystalLean.Planar
end
