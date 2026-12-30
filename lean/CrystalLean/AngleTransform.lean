module
public import CrystalLean.WeightedTriangle
public import CrystalLean.OrderedRays
public import Mathlib.LinearAlgebra.Basis.VectorSpace
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope
open Real CrystalLean.Census

/-! # A rational linear functional for summing the angular identities
The irrationality of the angle ratio permits the prescribed values.
Linearity transfers finite sums exactly. The inequalities on transformed
values follow from the angular tables and require no monotonicity of the
functional. -/

theorem exists_angle_transform :
    ∃ L : ℝ →ₗ[ℚ] ℝ, L Real.pi = 180 ∧ L Bridges.angleA = 52 := by
  let V := Submodule.span ℚ ({π} : Set ℝ)
  have hn : Bridges.angleA ∉ V := by
    intro h
    obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp h
    exact Bridges.angle_not_rat q (by simpa only [Rat.smul_def] using hq.symm)
  let f : V →ₗ[ℚ] ℝ := (180 / π : ℝ) • V.subtype
  obtain ⟨L,hL,ha⟩ := f.exists_extend_of_notMem hn 52
  refine ⟨L, ?_, ha⟩
  let p : V := ⟨π, Submodule.mem_span_singleton_self _⟩
  have he := LinearMap.congr_fun hL p
  change L π = 180 / π * π at he
  rwa [div_mul_cancel₀ _ Real.pi_pos.ne'] at he

theorem transform_beta (L : ℝ →ₗ[ℚ] ℝ) (hp : L π = 180) (t : Turn) :
    L (2*π - beta t) = 360 - 30 * (units t : ℝ) := by
  have hv : L (π/6) = 30 := by
    have h := map_nsmul L 6 (π/6)
    rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, show 6 * (π/6) = π by ring, hp] at h
    linarith
  rw [beta, two_mul, map_sub, map_add, hp, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, hv]
  ring

theorem transform_bound (L : ℝ →ₗ[ℚ] ℝ) (hp : L π = 180) (t : Turn) :
    L (2*π - beta t) / weight (sq t) ≤ 30 ∧
    (L (2*π - beta t) / weight (sq t) = 30 ↔ t = 0 ∨ t = 3 ∨ t = 4) := by
  rw [transform_beta L hp]
  fin_cases t <;> norm_num [units, weight, sq]

/-- In the equality case the transformed total determines the multiplicities
of the two remaining turns. The derived count data invoke the existing
sorted five-ray lemma. -/
theorem transform_five {t : Fin 5 → Turn} (hs : Monotone t) (hc : ∀ i, t i = 0 ∨ t i = 4)
    (ht : (∑ i, (360 - 30 * (units (t i) : ℝ))) = 1260) : t = ![0,0,4,4,4] := by
  have hsum : (∑ i, units (t i)) = 18 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at ht
    norm_num at ht
    have he : (∑ i, (units (t i) : ℝ)) = 18 := by linarith
    exact_mod_cast he
  have h₄ : ∑ i, (fourfold (t i) + 3 * units (t i)) = ∑ _i : Fin 5, (12 : ℕ) := by
    apply Finset.sum_congr rfl
    intro i _
    rcases hc i with h | h <;> rw [h] <;> decide
  have h₂ : ∑ i, twofold (t i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rcases hc i with h | h <;> rw [h] <;> decide
  have h₃ : ∑ i, (threefold (t i) + 6) = ∑ i, 2 * units (t i) := by
    apply Finset.sum_congr rfl
    intro i _
    rcases hc i with h | h <;> rw [h] <;> decide
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum] at h₄ h₃
  norm_num at h₄ h₃
  exact LinkCount.five ⟨⟨6, by decide, by omega, by omega, by omega, by omega⟩⟩ hs

end CrystalLean.Classification.Polytope
end
