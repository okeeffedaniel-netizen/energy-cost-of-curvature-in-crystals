module
public import CrystalLean.PoissonPlane
public import CrystalLean.TriangularFourier
public import CrystalLean.DualTriangular
@[expose] public section
/-! §48.4. Poisson summation with the contact lattice normalisation. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Planar
open MeasureTheory Real CrystalLean.Lattices CrystalLean.Poisson
open scoped SchwartzMap FourierTransform RealInnerProductSpace

def complexify (F : 𝓢(Plane, ℝ)) : 𝓢(Plane, ℂ) :=
  SchwartzMap.postcompCLM Complex.ofRealCLM F

theorem ft_complexify (F : 𝓢(Plane, ℝ)) : ft F = ⇑(𝓕 (complexify F) : 𝓢(Plane, ℂ)) := by
  rw [SchwartzMap.fourier_coe]
  rfl

theorem linear_bound (F : 𝓢(Plane, ℂ)) (L : Grid ≃L[ℝ] Plane) :
    Bound (fun z => F (L z)) :=
  schwartz_bound (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L F)

theorem summable_primal (F : 𝓢(Plane, ℝ)) : Summable (fun i => F (primalSite i)) :=
  Complex.summable_ofReal.mp (linear_bound (complexify F) primal).summable

theorem dual_bound (F : 𝓢(Plane, ℝ)) (A : Plane ≃L[ℝ] Plane) :
    Bound (fun z => ft F (A (reciprocal z))) := by
  rw [ft_complexify]
  exact linear_bound _ (reciprocal.trans A)

theorem summable_dual (F : 𝓢(Plane, ℝ)) (A : Plane ≃L[ℝ] Plane) :
    Summable (fun i => ft F (A (reciprocalSite i))) :=
  (dual_bound F A).summable

theorem reciprocal_bound (F : 𝓢(Plane, ℝ)) : Bound (fun z => ft F (reciprocal z)) :=
  dual_bound F (ContinuousLinearEquiv.refl ℝ Plane)

theorem summable_reciprocal (F : 𝓢(Plane, ℝ)) :
    Summable (fun i => ft F (reciprocalSite i)) := (reciprocal_bound F).summable

theorem triangular_poisson (F : 𝓢(Plane, ℝ)) :
    (↑(∑' i, F (primalSite i)) : ℂ) =
    (height : ℂ)⁻¹ * ∑' i, ft F (reciprocalSite i) := by
  rw [Complex.ofReal_tsum,← tsum_mul_left]
  exact poisson (linear_bound (complexify F) primal)
    ((reciprocal_bound F).scale (height : ℂ)⁻¹) (ft_primal F)

theorem poisson_real (F : 𝓢(Plane, ℝ)) :
    (∑' i, (ft F (reciprocalSite i)).re) / height = ∑' i, F (primalSite i) := by
  have h := congrArg Complex.re (triangular_poisson F)
  rw [Complex.ofReal_re,← Complex.ofReal_inv,Complex.re_ofReal_mul,
    Complex.re_tsum (summable_reciprocal F)] at h
  rw [h,div_eq_inv_mul]

end CrystalLean.Planar
end
