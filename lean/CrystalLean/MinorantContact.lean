module
public import CrystalLean.TriangularPoisson
@[expose] public section
/-! Lemma 48.4. The Fourier inequalities force the sharp bound with the
stated equality cases. GM below denotes only the external existence input. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Planar
open MeasureTheory Real CrystalLean.Lattices CrystalLean.Poisson
open scoped SchwartzMap FourierTransform RealInnerProductSpace


def GM : Prop :=
  ∀ v : ℝ, 0 < v → ∃ F : 𝓢(Plane, ℝ), Minorant primalLattice v F

theorem primal_contact {P : Plane → Prop} :
    (∀ i, i ≠ 0 → P (primalSite i)) ↔ (∀ z ∈ primalLattice, z ≠ 0 → P z) := by
  constructor
  · rintro h _ ⟨i,rfl⟩ hi
    exact h i (by rintro rfl; exact hi primalSite_zero)
  · intro h i hi
    exact h _ ⟨i,rfl⟩ (fun he => hi (primalSite_injective (he.trans primalSite_zero.symm)))

theorem dual_contact {P : Plane → Prop} :
    (∀ i, i ≠ 0 → P (reciprocalSite i)) ↔ (∀ z ∈ dual primalLattice, z ≠ 0 → P z) := by
  rw [dual_primal]
  constructor
  · rintro h _ ⟨i,rfl⟩ hi
    exact h i (by rintro rfl; exact hi reciprocalSite_zero)
  · intro h i hi
    exact h _ ⟨i,rfl⟩ (fun he =>
      hi (reciprocalSite_injective (he.trans reciprocalSite_zero.symm)))

theorem sharp_bound {v : ℝ} (hv : 0 < v) (F : 𝓢(Plane, ℝ))
    (hmin : ∀ x, F x ≤ Real.exp (-v * ‖x‖^2))
    (hpos : ∀ w, ∃ r : ℝ, 0 ≤ r ∧ ft F w = (r : ℂ)) :
    (ft F 0).re / height - F 0 ≤ (∑' i, Real.exp (-v * ‖primalSite i‖^2)) - 1 ∧
    ((ft F 0).re / height - F 0 = (∑' i, Real.exp (-v * ‖primalSite i‖^2)) - 1 ↔
      (∀ z ∈ primalLattice, z ≠ 0 → F z = Real.exp (-v * ‖z‖^2)) ∧
      (∀ z ∈ dual primalLattice, z ≠ 0 → ft F z = 0)) := by
  have hn (w : Plane) : 0 ≤ (ft F w).re := by
    obtain ⟨r,hr,he⟩ := hpos w
    rwa [he,Complex.ofReal_re]
  have hz (w : Plane) : (ft F w).re = 0 ↔ ft F w = 0 := by
    obtain ⟨r,_,he⟩ := hpos w
    simp [he]
  have h := sharp_iff_contacts (fun i => F (primalSite i))
    (fun i => Real.exp (-v * ‖primalSite i‖^2)) (fun i => (ft F (reciprocalSite i)).re)
    height_pos (summable_primal F) (summable_primal_gaussian hv)
    (Complex.reCLM.summable (summable_reciprocal F))
    (by simp) (fun i => hmin _) (fun i => hn _) (poisson_real F)
  simp only [primalSite_zero,reciprocalSite_zero,hz] at h
  rw [← primal_contact, ← dual_contact]
  exact h

theorem Minorant.sharp {v : ℝ} (hv : 0 < v) {F : 𝓢(Plane, ℝ)}
    (h : Minorant primalLattice v F) :
    (ft F 0).re / height - F 0 = (∑' i, Real.exp (-v * ‖primalSite i‖^2)) - 1 :=
  (sharp_bound hv F h.2.1 h.2.2.1).2.mpr h.2.2.2

theorem unit_to_contact (v : ℝ) (F : 𝓢(Plane, ℝ))
    (h : Minorant (Covolume.lattice Covolume.triBasis : Set Plane) (π * (height*v/π)) F) :
    Minorant primalLattice v (rescale F (Real.sqrt height) (Real.sqrt_pos.mpr height_pos)) := by
  apply change_of_scale primalLattice v height_pos F
  rwa [scaled_primal]

end CrystalLean.Planar
end
