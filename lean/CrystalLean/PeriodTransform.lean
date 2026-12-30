module
public import CrystalLean.TriangularFourier
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
@[expose] public section
noncomputable section
namespace CrystalLean.Planar
open MeasureTheory Lattices Real
open scoped SchwartzMap FourierTransform RealInnerProductSpace
/-!
# §49.1, affine changes of variables for periodic comparison

A is the change from the triangular lattice to an arbitrary period lattice.
The reciprocal lattice changes by the inverse adjoint. The translation has
positive Fourier phase since the argument of the test function is a + A x.
-/

def periodDet (A : Plane ≃L[ℝ] Plane) := LinearMap.det A.toLinearEquiv.toLinearMap

def periodArea (A : Plane ≃L[ℝ] Plane) := |periodDet A| * height

theorem periodDet_ne_zero (A : Plane ≃L[ℝ] Plane) : periodDet A ≠ 0 := by
  rw [periodDet,← LinearEquiv.coe_det]
  exact Units.ne_zero _

theorem periodArea_pos (A : Plane ≃L[ℝ] Plane) : 0 < periodArea A :=
  mul_pos (abs_pos.mpr (periodDet_ne_zero A)) height_pos

/-- The inverse adjoint, as a continuous linear equivalence. -/
def periodDual (A : Plane ≃L[ℝ] Plane) : Plane ≃L[ℝ] Plane where
  toFun := ContinuousLinearMap.adjoint A.symm.toContinuousLinearMap
  invFun := ContinuousLinearMap.adjoint A.toContinuousLinearMap
  left_inv := by
    intro x
    apply ext_inner_left ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right]
    simp
  right_inv := by
    intro x
    apply ext_inner_left ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right]
    simp
  map_add' := map_add _
  map_smul' := map_smul _
  continuous_toFun := (ContinuousLinearMap.adjoint A.symm.toContinuousLinearMap).continuous
  continuous_invFun := (ContinuousLinearMap.adjoint A.toContinuousLinearMap).continuous

theorem pairing_period (A : Plane ≃L[ℝ] Plane) (x w : Plane) :
    ⟪A x, periodDual A w⟫ = ⟪x,w⟫ := by
  change ⟪A x, ContinuousLinearMap.adjoint A.symm.toContinuousLinearMap w⟫ = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp

def shifted (F : 𝓢(Plane, ℝ)) (A : Plane ≃L[ℝ] Plane) (a : Plane) : 𝓢(Plane, ℝ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ A (F.compSubConstCLM ℝ (-a))

theorem shifted_apply (F : 𝓢(Plane, ℝ)) (A : Plane ≃L[ℝ] Plane) (a x : Plane) :
    shifted F A a x = F (a + A x) := by
  change F (A x - -a) = _
  rw [sub_neg_eq_add,add_comm]

theorem integral_period (A : Plane ≃L[ℝ] Plane) (a : Plane) (g : Plane → ℂ) :
    (∫ x : Plane, g (a + A x)) = (↑|periodDet A| : ℂ)⁻¹ * ∫ y : Plane, g y := by
  have he : MeasurableEmbedding (fun x => A x) := A.toHomeomorph.measurableEmbedding
  have hmap : Measure.map A volume = ENNReal.ofReal |(periodDet A)⁻¹| • (volume : Measure Plane) :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume (f := A.toLinearEquiv.toLinearMap)
      (periodDet_ne_zero A)
  have hi := he.integral_map (μ := volume) (fun y => g (a+y))
  rw [hmap, integral_smul_measure,integral_add_left_eq_self,
    ENNReal.toReal_ofReal (abs_nonneg _),abs_inv,Complex.real_smul,Complex.ofReal_inv] at hi
  exact hi.symm

theorem wave_shifted (F : 𝓢(Plane, ℝ)) (A : Plane ≃L[ℝ] Plane) (a w x : Plane) :
    wave (shifted F A a) w x =
      Complex.exp (↑(2 * π * ⟪a, periodDual A w⟫) * Complex.I) *
        wave F (periodDual A w) (a + A x) := by
  unfold wave
  rw [shifted_apply, inner_add_left,pairing_period,smul_eq_mul,smul_eq_mul,← mul_assoc,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem ft_shifted (F : 𝓢(Plane, ℝ)) (A : Plane ≃L[ℝ] Plane) (a w : Plane) :
    ft (shifted F A a) w = (↑|periodDet A| : ℂ)⁻¹ *
      (Complex.exp (↑(2 * π * ⟪a, periodDual A w⟫) * Complex.I) * ft F (periodDual A w)) := by
  have he (G : 𝓢(Plane, ℝ)) (v : Plane) : ft G v = ∫ x, wave G v x := Real.fourier_eq' _ _
  rw [he,he]
  simp_rw [wave_shifted]
  rw [integral_const_mul,integral_period A a (wave F (periodDual A w))]
  ring

theorem periodDet_scale (a : ℝ) (ha : 0 < a) : periodDet (scale a ha) = (a^2)⁻¹ := by
  have eq : (scale a ha).toLinearEquiv.toLinearMap = a⁻¹ • (1 : Plane →ₗ[ℝ] Plane) := by
    ext x
    rfl
  rw [periodDet,eq,LinearMap.det_smul,map_one,mul_one,inv_pow]
  simp [Plane]

theorem periodArea_scale {x : ℝ} (hx : 0 < x) :
    periodArea (scale (Real.sqrt x) (Real.sqrt_pos.2 hx)) = height / x := by
  rw [periodArea, periodDet_scale,Real.sq_sqrt hx.le,abs_of_pos (inv_pos.mpr hx),div_eq_inv_mul]

theorem periodDual_scale (a : ℝ) (ha : 0 < a) (w : Plane) :
    periodDual (scale a ha) w = a • w := by
  apply ext_inner_left ℝ
  intro v
  obtain ⟨x,rfl⟩ := (scale a ha).surjective v
  rw [pairing_period]
  change ⟪x,w⟫ = ⟪a⁻¹ • x, a • w⟫
  rw [real_inner_smul_left,real_inner_smul_right,inv_mul_cancel_left₀ ha.ne']

end CrystalLean.Planar
