module
public import CrystalLean.PoissonDecay
public import Mathlib.Analysis.Fourier.Inversion
@[expose] public section
/-! Partial transforms. Bounds in the second variable follow by integration.
Bounds in the frequency variable use one-dimensional inversion. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Poisson
open MeasureTheory Asymptotics Filter Real
open scoped SchwartzMap FourierTransform

def slice (f : Grid → ℂ) (u y : ℝ) := 𝓕 (fun x : ℝ => f (x,y)) u

variable {f g : Grid → ℂ}

theorem Bound.swap (h : Bound f) : Bound (fun z => f (z.2,z.1)) := by
  obtain ⟨C,hC,hb⟩ := h.rapid
  refine ⟨h.cont.comp (continuous_snd.prodMk continuous_fst),C,hC,fun x y => ?_⟩
  exact (hb y x).trans_eq (by ring)

theorem Bound.integrable_line (h : Bound f) (y : ℝ) :
    Integrable (fun x : ℝ => f (x,y)) := by
  obtain ⟨C,hC,hb⟩ := h.rapid
  refine ((w_sq_integrable.const_mul C).mul_const (w y ^ 2)).mono'
    (h.cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => hb x y

theorem Bound.slice_estimate (h : Bound f) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ u y, ‖slice f u y‖ ≤ D * w y ^ 2 := by
  obtain ⟨C,hC,hb⟩ := h.rapid
  have hpos : 0 ≤ ∫ x, w x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  refine ⟨C * ∫ x, w x ^ 2,by positivity,fun u y => ?_⟩
  have hg := (w_sq_integrable.const_mul C).mul_const (w y ^ 2)
  refine (Real.norm_fourier_le_integral_norm (fun x : ℝ => f (x,y)) u).trans ?_
  refine (integral_mono (h.integrable_line y).norm hg (fun x => hb x y)).trans_eq ?_
  rw [integral_mul_const,integral_const_mul]

theorem Bound.slice_continuous (h : Bound f) (u : ℝ) : Continuous (slice f u) := by
  obtain ⟨C,hC,hb⟩ := h.rapid
  unfold slice
  simp only [Real.fourier_eq', Real.inner_apply]
  refine continuous_of_dominated ?_ ?_ (w_sq_integrable.const_mul C) ?_
  · intro y
    apply Continuous.aestronglyMeasurable
    have := h.cont
    fun_prop
  · intro y
    refine Eventually.of_forall fun x => ?_
    rw [norm_smul,Complex.norm_exp_ofReal_mul_I,one_mul]
    exact (hb x y).trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (w_pos y).le (w_small y)))
  · refine Eventually.of_forall fun x => ?_
    have := h.cont
    fun_prop

theorem Bound.slice_integrable (h : Bound f) (u : ℝ) : Integrable (slice f u) := by
  obtain ⟨D,_,hd⟩ := h.slice_estimate
  exact (w_sq_integrable.const_mul D).mono' (h.slice_continuous u).aestronglyMeasurable
    (Eventually.of_forall (hd u))

theorem Bound.invert (h : Bound f) (hg : Bound g)
    (ht : ∀ u v, 𝓕 (slice f u) v = g (u,v)) (u y : ℝ) :
    slice f u y = slice (fun z => g (z.2,z.1)) (-y) u := by
  have he : 𝓕 (slice f u) = fun v => g (u,v) := funext (ht u)
  have hgi : Integrable (𝓕 (slice f u)) := by rw [he]; exact hg.swap.integrable_line u
  have hi := congrFun ((h.slice_continuous u).fourierInv_fourier_eq
    (h.slice_integrable u) hgi) y
  rw [Real.fourierInv_eq_fourier_neg,he] at hi
  exact hi.symm

theorem Bound.mixed (h : Bound f) (hg : Bound g)
    (ht : ∀ u v, 𝓕 (slice f u) v = g (u,v)) :
    Summable (fun i : Index => slice f i.1 i.2) := by
  obtain ⟨C,hC,hc⟩ := h.slice_estimate
  obtain ⟨D,hD,hd⟩ := hg.swap.slice_estimate
  apply Summable.of_norm_bounded (w_product.mul_left (C+D))
  rintro ⟨u,y⟩
  change ‖slice f u y‖ ≤ (C+D) * (w u * w y)
  rcases le_total (w u) (w y) with hle|hle
  · rw [h.invert hg ht]
    refine (hd (-y) u).trans ?_
    rw [sq]
    have := w_pos u
    gcongr
    linarith
  · refine (hc u y).trans ?_
    rw [sq]
    have := w_pos y
    gcongr
    linarith

end CrystalLean.Poisson
end
