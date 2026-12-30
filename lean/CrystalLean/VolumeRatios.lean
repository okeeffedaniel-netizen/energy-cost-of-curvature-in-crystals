module
public import CrystalLean.CubeRatio
public import CrystalLean.SimplexArea
public import CrystalLean.PrismSurface
public import CrystalLean.Theorem10
public import CrystalLean.ListedHull
public import CrystalLean.RatioOrder
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope
open MeasureTheory Set Shell
open scoped ENNReal RealInnerProductSpace

/-! # §11, comparison of actual Euclidean polytopes
The numerator is Lebesgue measure and the denominator uses the normalized
Hausdorff measure of the frontier. Neither is provided as an input. -/

variable {P : Set E} {L : ℝ}

def IsPrism (P : Set E) : Prop :=
  ∃ L : ℝ, 0 < L ∧ SimilarTo (PrismModelHull.region L) P

theorem simplex_ratio (h : SimilarTo SimplexModelHull.region P) :
    volumeRatio P = 1/24 := by
  rw [h.ratio,volumeRatio,SimplexModelHull.volume_region,SimplexModelHull.surface_region]
  norm_num [Ratios.eta,ENNReal.toReal_div]

theorem prism_ratio (hL : 0 < L) (h : SimilarTo (PrismModelHull.region L) P) :
    volumeRatio P = Ratios.prismRatio L := by
  rw [h.ratio,volumeRatio,PrismModelHull.volume_region hL.le,PrismModelHull.surface_region hL,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)]
  rfl

theorem prism_extremum (hL : 0 < L) (h : SimilarTo (PrismModelHull.region L) P) :
    volumeRatio P ≤ Ratios.prismMax ∧ (volumeRatio P = Ratios.prismMax ↔ L = Ratios.bestLength) := by
  rw [prism_ratio hL h]
  exact Ratios.prism_optimum hL

theorem greatest_prism :
    IsGreatest (volumeRatio '' {P | IsPrism P}) Ratios.prismMax := by
  have h : 0 < Ratios.bestLength := by unfold Ratios.bestLength; positivity
  have h' := SimilarTo.refl (PrismModelHull.region Ratios.bestLength)
  refine ⟨⟨_,⟨_,h,h'⟩,(prism_extremum h h').2.mpr rfl⟩,?_⟩
  rintro _ ⟨P,⟨L,hL,hp⟩,rfl⟩
  exact (prism_extremum hL hp).1

theorem cases_listed :
    Listed P ↔ IsBox P ∨ SimilarTo SimplexModelHull.region P ∨ IsPrism P := by
  constructor
  · rintro ⟨M,o,Q,s,hm,hs,he⟩
    have h : SimilarTo M P := ⟨o,Q,s,hs,he⟩
    cases hm with
    | box l hl => exact .inl ⟨l,hl,h⟩
    | simplex => exact .inr (.inl h)
    | prism L hL => exact .inr (.inr ⟨L,hL,h⟩)
  · rintro (⟨l,hl,h⟩|h|⟨L,hL,h⟩)
    · exact h.listed (.box l hl)
    · exact h.listed .simplex
    · exact h.listed (.prism L hL)

/-- Includes the finite hull and nonempty interior requirements on arbitrary sets. -/
def CompatiblePolytope (P : Set E) : Prop :=
  FiniteHull P ∧ (interior P).Nonempty ∧ Compatible P

theorem compatiblePolytope_iff : CompatiblePolytope P ↔ Listed P := by
  refine ⟨fun ⟨h,hi,hc⟩ => (theorem_10_1 h hi).mp hc,fun hp => ?_⟩
  obtain ⟨h,hi⟩ := listed_hull hp
  exact ⟨h,hi,(theorem_10_1 h hi).mpr hp⟩

theorem above_prism_box (hp : Listed P) (h : Ratios.prismMax < volumeRatio P) :
    IsBox P := by
  rcases cases_listed.mp hp with hb|hs|⟨L,hL,hh⟩
  · exact hb
  · rw [simplex_ratio hs] at h
    exact (Ratios.simplex_below_prism.not_ge h.le).elim
  · exact (h.not_ge (prism_extremum hL hh).1).elim

theorem listed_ratio (hp : Listed P) :
    volumeRatio P ≤ 1/16 ∧ (volumeRatio P = 1/16 ↔ IsRegularCube P) := by
  rcases lt_or_ge Ratios.prismMax (volumeRatio P) with h|h
  · obtain ⟨l,hl,hb⟩ := above_prism_box hp h
    exact box_extremum hl hb
  · have hlt := lt_of_le_of_lt h Ratios.prism_below_cube
    exact ⟨hlt.le,fun e => (hlt.ne e).elim,IsRegularCube.ratio⟩

/-- Theorem A(v). The hypotheses are exactly the domain of the classification. -/
theorem theorem_A_v (h : FiniteHull P) (hi : (interior P).Nonempty) :
    (Compatible P ↔ Listed P) ∧
    (Compatible P → volumeRatio P ≤ 1/16 ∧ (volumeRatio P = 1/16 ↔ IsRegularCube P)) :=
  ⟨theorem_10_1 h hi,fun hc => listed_ratio ((theorem_10_1 h hi).mp hc)⟩

/-- Proposition 11.1. Both suprema are attained and both extremizers
are characterized. The simplex value holds on the entire similarity class. -/
theorem proposition_11_1 :
    IsGreatest (volumeRatio '' {P | IsBox P}) (1/16) ∧
    IsGreatest (volumeRatio '' {P | IsPrism P}) Ratios.prismMax ∧
    (∀ P, SimilarTo SimplexModelHull.region P → volumeRatio P = 1/24) ∧
    (∀ L : ℝ, 0 < L → ∀ P, SimilarTo (PrismModelHull.region L) P →
      (volumeRatio P = Ratios.prismMax ↔ L = Ratios.bestLength)) ∧
    (∀ P, IsBox P → (volumeRatio P = 1/16 ↔ IsRegularCube P)) ∧
    (∀ P, CompatiblePolytope P →
      volumeRatio P ≤ 1/16 ∧ (volumeRatio P = 1/16 ↔ IsRegularCube P)) :=
  ⟨greatest_box,greatest_prism,fun _ => simplex_ratio,fun _ hL _ h => (prism_extremum hL h).2,
    fun _ ⟨_,hl,h⟩ => (box_extremum hl h).2,fun _ h => listed_ratio (compatiblePolytope_iff.mp h)⟩

/-- The coordinate sets, exact power, measures and equality case displayed directly. -/
theorem theorem_A_v_explicit (h : FiniteHull P) (hi : (interior P).Nonempty) :
    (Compatible P ↔ ∃ (o : E) (Q : E ≃ₗᵢ[ℝ] E) (s : ℝ), 0 < s ∧
      let D := fun x : E => o + Q (s • x)
      (∃ l : Fin 4 → ℝ, (∀ i, 0 < l i) ∧
        D '' {x : E | ∀ i, x i ∈ Icc 0 (l i)} = P) ∨
      D '' {x : E | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} = P ∨
      (∃ L : ℝ, 0 < L ∧
        D '' {x : E | |x 1| ≤ x 0 ∧ x 0 ≤ x 2 ∧ x 0 ≤ 1-x 2 ∧ x 3 ∈ Icc 0 L} = P)) ∧
    (Compatible P →
      let η := (volume P).toReal /
        (ENNReal.ofReal (Real.pi/6) * (μH[3] : Measure E) (frontier P)).toReal ^ (4/3 : ℝ)
      η ≤ 1/16 ∧ (η = 1/16 ↔ ∃ (o : E) (Q : E ≃ₗᵢ[ℝ] E) (s : ℝ), 0 < s ∧
        (fun x : E => o + Q (s • x)) '' {x : E | ∀ i, x i ∈ Icc (0 : ℝ) 1} = P)) :=
  ⟨theorem_10_1_explicit h hi,(theorem_A_v h hi).2⟩

end CrystalLean.Classification.Polytope
end
