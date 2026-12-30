module
public import CrystalLean.Planar
@[expose] public section
/-!
# The structure factor in the periodic comparison of §49

Given summability of the Fourier coefficients on the dual lattice, the
ordered pair sum interchanges with the frequency sum. At each frequency
the double sum is a squared norm, and all frequencies except zero may
be discarded in the lower bound for nonnegative Fourier coefficients.
-/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Planar
open Real
open scoped SchwartzMap RealInnerProductSpace ComplexConjugate

variable {m : ℕ}

def phase (x w : Plane) : ℂ := Complex.exp (↑(2 * π * ⟪x, w⟫) * Complex.I)

theorem phase_norm (x w : Plane) : ‖phase x w‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_sub (x y w : Plane) :
    phase (x-y) w = phase x w * conj (phase y w) := by
  unfold phase
  rw [inner_sub_left, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    ← Complex.exp_add, mul_sub, Complex.ofReal_sub]
  congr 1
  ring

def amplitude (X : Fin m → Plane) (w : Plane) := ∑ i, phase (X i) w

theorem amplitude_zero (X : Fin m → Plane) : amplitude X 0 = (m : ℂ) := by
  simp [amplitude, phase]

theorem pair_square (X : Fin m → Plane) (w : Plane) :
    (∑ i, ∑ j, phase (X i - X j) w) = ((‖amplitude X w‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  unfold amplitude
  rw [map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, phase_sub]

def factorTerm (F : 𝓢(Plane, ℝ)) (X : Fin m → Plane) (w : Plane) : ℂ :=
  ((‖amplitude X w‖ ^ 2 : ℝ) : ℂ) * ft F w

theorem pair_factor (F : 𝓢(Plane, ℝ)) (X : Fin m → Plane) (w : Plane) :
    (∑ i, ∑ j, phase (X i - X j) w * ft F w) = factorTerm F X w := by
  rw [factorTerm, ← pair_square]
  simp_rw [Finset.sum_mul]

theorem factor_zero (F : 𝓢(Plane, ℝ)) (X : Fin m → Plane) :
    (factorTerm F X 0).re = (m:ℝ)^2 * (ft F 0).re := by
  rw [factorTerm, amplitude_zero, Complex.norm_natCast, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem factor_nonnegative (F : 𝓢(Plane, ℝ)) (X : Fin m → Plane)
    (hn : ∀ w, ∃ r : ℝ, 0 ≤ r ∧ ft F w = (r : ℂ)) (w : Plane) :
    0 ≤ (factorTerm F X w).re := by
  obtain ⟨r,hr,he⟩ := hn w
  simp only [factorTerm, he, ← Complex.ofReal_mul, Complex.ofReal_re]
  positivity

theorem pair_summable (F : 𝓢(Plane, ℝ)) (x : Plane) (ξ : ℤ × ℤ → Plane)
    (hs : Summable fun k => ft F (ξ k)) :
    Summable fun k => phase x (ξ k) * ft F (ξ k) := by
  exact Summable.of_norm_bounded hs.norm fun k => by rw [norm_mul, phase_norm, one_mul]

/-- The exact complex identity before keeping the zero frequency. -/
theorem structure_identity (F : 𝓢(Plane, ℝ)) (X : Fin m → Plane) (ξ : ℤ × ℤ → Plane)
    (hs : Summable fun k => ft F (ξ k)) :
    Summable (fun k => factorTerm F X (ξ k)) ∧
    (∑ i, ∑ j, ∑' k, phase (X i - X j) (ξ k) * ft F (ξ k)) =
      ∑' k, factorTerm F X (ξ k) := by
  let f (i j : Fin m) (k : ℤ × ℤ) := phase (X i - X j) (ξ k) * ft F (ξ k)
  have hj (i j : Fin m) : Summable (f i j) := pair_summable _ _ _ hs
  have hi (i : Fin m) : Summable (fun k => ∑ j, f i j k) :=
    summable_sum (fun j _ => hj i j)
  have he : (fun k => factorTerm F X (ξ k)) = (fun k => ∑ i, ∑ j, f i j k) :=
    funext fun k => (pair_factor F X (ξ k)).symm
  rw [he]
  refine ⟨summable_sum (fun i _ => hi i), ?_⟩
  rw [Summable.tsum_finsetSum (fun i _ => hi i)]
  exact Finset.sum_congr rfl (fun i _ => (Summable.tsum_finsetSum (fun j _ => hj i j)).symm)

/-- Nonnegative Fourier coefficients give the m² zero-frequency bound. -/
theorem structure_factor (F : 𝓢(Plane, ℝ)) (X : Fin m → Plane) (ξ : ℤ × ℤ → Plane)
    (h0 : ξ 0 = 0) (hn : ∀ w, ∃ r : ℝ, 0 ≤ r ∧ ft F w = (r : ℂ))
    (hs : Summable fun k => ft F (ξ k)) :
    (m:ℝ)^2 * (ft F 0).re ≤
    (∑ i, ∑ j, ∑' k, Complex.exp (↑(2 * π * ⟪X i - X j, ξ k⟫) * Complex.I) * ft F (ξ k)).re := by
  obtain ⟨ht,he⟩ := structure_identity F X ξ hs
  change _ ≤ (∑ i, ∑ j, ∑' k, phase (X i - X j) (ξ k) * ft F (ξ k)).re
  rw [he, Complex.re_tsum ht]
  have h := (Complex.hasSum_re ht.hasSum).summable.le_tsum 0
    (fun k _ => factor_nonnegative F X hn (ξ k))
  rw [h0, factor_zero] at h
  exact h

end CrystalLean.Planar
end
