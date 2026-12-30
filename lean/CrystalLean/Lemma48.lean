module

public import CrystalLean.MixtureVariation

@[expose] public section

/-! # Lemma 48.1 for the Gaussian mixtures of the manuscript

Here Punctured is Λ minus its origin in Euclidean space. Each Mat2 consists
of four arbitrary real entries. The weighted tensor is g(|z|) z ⊗ z.
The lattice area is computed as the covolume of the integer span of the
two transformed generators. All convergence estimates for the profile
follow from the measure hypotheses, independently of (GM).
-/
noncomputable section
namespace CrystalLean.Gaussian
open MeasureTheory CrystalLean.Lattices CrystalLean.Series.Planar CrystalLean.ProfileVariation

variable {μ : Measure ℝ} {p : ℝ}

/-- The particular radial weight used in the first variation has summable
matrix entries, including when the frequency measure has infinite mass. -/
theorem Profile.summable_first_tensor (h : Profile μ p) :
    Summable (weightedTensor (fun r => deriv (profile μ) r / r)) := by
  rw [← index.summable_iff]
  change Summable (fun w : Site2 => weightedTensor (fun r => deriv (profile μ) r / r) (index w))
  simp_rw [tensor_eq]
  apply summable_tensor
  refine h.summable.2.congr (fun w => ?_)
  have hn := (length_pos w).ne'
  field_simp

/-- The complete first variation statement. The universal tensor identity
requires only convergence of the weighted tensor series. All four matrix
entries in the remaining assertions are unrestricted. -/
theorem Profile.lemma48_1 (h : Profile μ p) :
    (∀ g : ℝ → ℝ, Summable (weightedTensor g) →
      (∑' x, weightedTensor g x) =
        ((1/2:ℝ) * ∑' x : Punctured, g ‖x.val‖ * ‖x.val‖^2) •
          (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    (∀ B : Mat2,
      HasDerivAt (fun t => ∑' x : Punctured, profile μ ‖deform B t x.val‖)
        (((B.a+B.d)/2) * ∑' x : Punctured, ‖x.val‖ * deriv (profile μ) ‖x.val‖) 0 ∧
      HasDerivAt (fun t => ∑' x : Punctured, profile μ ‖deform B t x.val‖)
        (-height * pressure (deriv (profile μ)) * (B.a+B.d)) 0 ∧
      HasDerivAt (fun t => ZLattice.covolume (deformedLattice B t))
        (height * (B.a+B.d)) 0) :=
  ⟨geometric_isotropy, contact_first_variation h.exponent
    (fun _ ht => (h.hasDerivAt ht).differentiableAt.hasDerivAt) h.series_bounds⟩

end CrystalLean.Gaussian
