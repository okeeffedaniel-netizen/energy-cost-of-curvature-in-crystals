module
public import CrystalLean.PeriodPairs
public import CrystalLean.ThetaIntegral
@[expose] public section
/-! §49.1. Comparison for a full Gaussian mixture. Tonelli is applied
only to the off-diagonal pairs. No measurable selection of the family
of minorants is used. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Planar
open MeasureTheory Real CrystalLean.Lattices CrystalLean.Poisson
open scoped SchwartzMap FourierTransform RealInnerProductSpace

open CrystalLean.Gaussian CrystalLean.ProfileVariation Set
variable {μ : Measure ℝ} {p : ℝ} {m : ℕ} (A : Change) (X : Fin m → Plane)

theorem mixture_pair_summable (h : Profile μ p) (i j : Fin m) :
    Summable (pairTerm A X (profile μ) i j) := by
  refine Summable.of_norm_bounded (summable_profile_shift h A (X i - X j)) (fun k => ?_)
  unfold pairTerm
  split
  · rw [norm_zero]; exact nonnegative μ _
  · rw [norm_of_nonneg (nonnegative μ _)]
    exact le_rfl

theorem pair_positive (h : Profile μ p) (hs : separated A X) (i j : Fin m) :
    0 < pairSum A X (profile μ) i j := by
  refine (mixture_pair_summable A X h i j).tsum_pos (fun k => ?_) (1,0) ?_
  · unfold pairTerm
    split
    · exact le_rfl
    · exact nonnegative μ _
  · have hk : ¬(i = j ∧ ((1,0) : Index) = 0) := fun he => (by decide : ((1,0) : Index) ≠ 0) he.2
    rw [pairTerm,ite_eq_right hk]
    exact h.pos (distinct_distance A X hs hk)

theorem integral_pair (h : Profile μ p) (hs : separated A X) (i j : Fin m) :
    (∫ v in Ioi (0:ℝ), pairSum A X (gauss v) i j ∂μ) = pairSum A X (profile μ) i j := by
  apply integrate_series (f := fun k v => pairTerm A X (gauss v) i j k)
    (q := pairTerm A X (profile μ) i j) _ _ _ (mixture_pair_summable A X h i j) (fun _ _ => rfl)
  · intro k
    by_cases hk : i = j ∧ k = 0
    · simp [pairTerm,hk]
    · simp only [pairTerm,ite_eq_right hk]
      exact h.integrable _ (distinct_distance A X hs hk)
  · intro k v _
    unfold pairTerm
    split
    · exact le_rfl
    · exact (kernel_pos _ _).le
  · intro k
    by_cases hk : i = j ∧ k = 0
    · simp [pairTerm,hk]
    · simp only [pairTerm,ite_eq_right hk]
      rfl

theorem integrable_pair (h : Profile μ p) (hs : separated A X) (i j : Fin m) :
    IntegrableOn (fun v => pairSum A X (gauss v) i j) (Ioi 0) μ := by
  by_contra hn
  exact (pair_positive A X h hs i j).ne'
    ((integral_pair A X h hs i j).symm.trans (integral_undef hn))

theorem integrable_row (h : Profile μ p) (hs : separated A X) (i : Fin m) :
    IntegrableOn (fun v => periodRow A X (gauss v) i) (Ioi 0) μ :=
  integrable_finsetSum _ (fun j _ => integrable_pair A X h hs i j)

theorem integrable_period (h : Profile μ p) (hs : separated A X) :
    IntegrableOn (fun v => periodEnergy A X (gauss v)) (Ioi 0) μ :=
  integrable_finsetSum _ (fun i _ => integrable_row A X h hs i)

theorem integral_period_energy (h : Profile μ p) (hs : separated A X) :
    (∫ v in Ioi (0:ℝ), periodEnergy A X (gauss v) ∂μ) = periodEnergy A X (profile μ) := by
  unfold periodEnergy
  rw [integral_finsetSum _ (fun i _ => integrable_row A X h hs i)]
  apply Finset.sum_congr rfl
  intro i _
  unfold periodRow
  rw [integral_finsetSum _ (fun j _ => integrable_pair A X h hs i j)]
  exact Finset.sum_congr rfl (fun j _ => integral_pair A X h hs i j)

theorem mixture_periodic (gm : GM) (h : Profile μ p) (hs : separated A X) :
    (m:ℝ) * (Z (profile μ) + (density (m := m) A - 1) *
      (height * pressure (deriv (profile μ)))) ≤ periodEnergy A X (profile μ) := by
  rw [← integral_affine h,← integral_period_energy A X h hs]
  apply integral_mono_ae (integrable_affine h _ _) (integrable_period A X h hs)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  exact gaussian_periodic A X gm hv

end CrystalLean.Planar
end
