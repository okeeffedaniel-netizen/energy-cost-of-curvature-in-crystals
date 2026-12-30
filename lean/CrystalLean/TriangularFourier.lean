module
public import CrystalLean.TriangularCoordinates
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
@[expose] public section
noncomputable section
namespace CrystalLean.Planar
open MeasureTheory Real Lattices
open scoped SchwartzMap FourierTransform RealInnerProductSpace
/-!
# §48, Fourier transform in the triangular basis

This is the change of variables used to apply one-dimensional Fourier
summation twice. The horizontal shear preserves measure, and the vertical
dilation gives the reciprocal factor of the height. The Fourier transform
uses the negative sign and the 2π convention.
-/

def rectangular : (ℝ × ℝ) ≃ᵐ Plane :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 _)

theorem rectangular_preserving : MeasurePreserving rectangular :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp ((volume_preserving_finTwoArrow ℝ).symm _)

theorem primal_rectangular (x y : ℝ) :
    primal (x,y) = rectangular (x+y/2, height*y) := rfl

theorem integral_rectangular (g : Plane → ℂ) (hg : Integrable g) :
    (∫ y : ℝ, ∫ x : ℝ, g (rectangular (x,y))) = ∫ z, g z := by
  have hi : Integrable (g ∘ rectangular) := (rectangular_preserving.integrable_comp hg.1).mpr hg
  rw [Measure.volume_eq_prod ℝ ℝ] at hi
  have he := rectangular_preserving.integral_comp' g
  rw [Measure.volume_eq_prod ℝ ℝ, integral_prod_symm (fun z => g (rectangular z)) hi] at he
  exact he

theorem integral_primal (g : Plane → ℂ) (hg : Integrable g) :
    (∫ y : ℝ, ∫ x : ℝ, g (primal (x,y))) = (height : ℂ)⁻¹ * ∫ z, g z := by
  have hx (y : ℝ) : (∫ x : ℝ, g (primal (x,y))) =
      ∫ x : ℝ, g (rectangular (x,height*y)) := by
    simp_rw [primal_rectangular]
    exact integral_add_right_eq_self (fun t => g (rectangular (t,height*y))) (y/2)
  simp_rw [hx]
  have he := Measure.integral_comp_mul_left (fun t => ∫ x : ℝ, g (rectangular (x,t))) height
  rw [abs_of_pos (inv_pos.mpr height_pos),integral_rectangular g hg,
    Complex.real_smul,Complex.ofReal_inv] at he
  exact he

def wave (F : 𝓢(Plane, ℝ)) (w z : Plane) : ℂ :=
  Complex.exp ((↑(-2 * π * ⟪z,w⟫)) * Complex.I) • (F z : ℂ)

theorem wave_integrable (F : 𝓢(Plane, ℝ)) (w : Plane) : Integrable (wave F w) := by
  have hc : Continuous (wave F w) := by
    unfold wave
    fun_prop
  refine F.integrable.norm.mono' hc.aestronglyMeasurable ?_
  filter_upwards with z
  rw [wave,norm_smul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real]

theorem factor_wave (F : 𝓢(Plane, ℝ)) (u v x y : ℝ) :
    Complex.exp (↑(-2 * π * ⟪y,v⟫) * Complex.I) •
      (Complex.exp (↑(-2 * π * ⟪x,u⟫) * Complex.I) • (F (primal (x,y)) : ℂ)) =
        wave F (reciprocal (u,v)) (primal (x,y)) := by
  rw [wave,pairing_primal,Real.inner_apply,Real.inner_apply,smul_smul,← Complex.exp_add]
  have he : (↑(-2 * π * (y * v)) : ℂ) * Complex.I + ↑(-2 * π * (x * u)) * Complex.I =
      ↑(-2 * π * (x*u+y*v)) * Complex.I := by push_cast; ring
  rw [he]

theorem ft_primal (F : 𝓢(Plane, ℝ)) (u v : ℝ) :
    𝓕 (fun y : ℝ => 𝓕 (fun x : ℝ => (F (primal (x,y)) : ℂ)) u) v =
      (↑Lattices.height : ℂ)⁻¹ * ft F (reciprocal (u,v)) := by
  have he : ft F (reciprocal (u,v)) = ∫ z, wave F (reciprocal (u,v)) z :=
    Real.fourier_eq' _ _
  rw [he, ← integral_primal _ (wave_integrable F _),Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with y
  rw [Real.fourier_eq',← integral_smul]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun x => factor_wave F u v x y))

end CrystalLean.Planar
