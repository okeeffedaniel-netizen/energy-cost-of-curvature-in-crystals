module
public import CrystalLean.PeriodIntegral
public import CrystalLean.PeriodCells
public import CrystalLean.PlanarUnits
@[expose] public section
/-! Lemma 49.1. The sharp Gaussian minorant hypothesis is the only
external comparison assumption. Voronoi areas are Lebesgue measures.
The full rank period lattice is parametrised by the image of the
triangular basis under an arbitrary real linear equivalence. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Planar
open MeasureTheory Real CrystalLean.Lattices CrystalLean.Poisson
open scoped SchwartzMap FourierTransform RealInnerProductSpace

open CrystalLean.Gaussian CrystalLean.ProfileVariation Set
variable {μ : Measure ℝ} {p : ℝ} {m : ℕ} (A : Change) (X : Fin m → Plane)

def localRow (Φ : ℝ → ℝ) (i : Fin m) :=
  PlanarUnits.localEnergy Φ (periodRow A X Φ i) (volume.real (periodCell A X i))

theorem sum_localRow (hm : 0 < m) (hs : separated A X) (Φ : ℝ → ℝ) :
    (∑ i, localRow A X Φ i) = periodEnergy A X Φ - m * Z Φ +
      pressure (deriv Φ) * (periodArea A - m * height) := by
  simp only [localRow,PlanarUnits.localEnergy,periodEnergy,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.mul_sum,period_cells_area A hm X hs,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem density_identity (m : ℕ) (P : ℝ) :
    (m:ℝ) * ((density (m := m) A - 1) * (height * P)) +
      P * (periodArea A - m * height) =
      P * periodArea A * (density (m := m) A - 1)^2 := by
  have := periodArea_pos A
  unfold density
  field_simp
  ring

/-- The two simultaneous inequalities in the periodic comparison lemma. -/
theorem periodic_comparison (gm : GM) (h : Profile μ p) (hm : 0 < m) (hs : separated A X) :
    let P := pressure (deriv (profile μ))
    let x := density (m := m) A
    P * periodArea A * (x-1)^2 ≤ ∑ i, localRow A X (profile μ) i ∧
    0 ≤ P * periodArea A * (x-1)^2 := by
  dsimp only
  constructor
  · rw [sum_localRow A X hm hs,← density_identity A]
    linarith only [mixture_periodic A X gm h hs]
  · exact mul_nonneg (mul_pos h.pressure_positive (periodArea_pos A)).le (sq_nonneg _)

theorem periodic_riesz (gm : GM) {s : ℝ} (hs : 3 < s) (hm : 0 < m) (hx : separated A X) :
    ContactUnits.contactP s * periodArea A * (density (m := m) A - 1)^2 ≤
      ∑ i, localRow A X (ContactUnits.phi s) i :=
  (periodic_comparison A X gm (riesz_profile hs) hm hx).1

theorem zero_excess_density (gm : GM) (h : Profile μ p) (hm : 0 < m)
    (hs : separated A X) (hz : ∑ i, localRow A X (profile μ) i = 0) :
    density (m := m) A = 1 := by
  by_contra hn
  have hp := mul_pos (mul_pos h.pressure_positive (periodArea_pos A))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
  exact hp.not_ge ((periodic_comparison A X gm h hm hs).1.trans_eq hz)

end CrystalLean.Planar
end
