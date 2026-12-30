module
public import CrystalLean.CubeArea
public import CrystalLean.SimilarAdmissible

@[expose] public section
/-! # Area bounds and the similarity criterion for convex bodies (§11)

Surface monotonicity compares a convex body with two translated cubes.
Compactness gives the outer bound, and one interior ball gives the inner bound.
-/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell
open MeasureTheory Metric Set
open scoped ENNReal

private theorem area_scaled_cube (o : V) {s : ℝ} (hs : 0 < s) :
    surface ((fun x : V => o + s • x) '' solidCube 4) = ENNReal.ofReal s ^ 3 * 8 := by
  have h := surface_similarity (solidCube 4) o (LinearIsometryEquiv.refl ℝ V) hs
  rw [surface_solidCube] at h
  exact h

theorem surface_pos_of_interior {P : Set V} (hP : IsCompact P)
    (hi : (interior P).Nonempty) : 0 < surface P := by
  obtain ⟨o,ho⟩ := hi
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ho)
  obtain ⟨R,hR⟩ := (compact_solidCube 4).isBounded.subset_ball (0 : V)
  have hr : 0 < R := by simpa using hR (zero_mem_solidCube 4)
  have hs := div_pos hε hr
  have hsub : (fun x : V => o + (ε/R) • x) '' solidCube 4 ⊆ P := by
    rintro _ ⟨x,hx,rfl⟩
    apply he
    have hx' : ‖x‖ < R := by simpa using hR hx
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    exact (mul_lt_mul_of_pos_left hx' hs).trans_eq (div_mul_cancel₀ ε hr.ne')
  have hm := surface_mono ((compact_solidCube 4).image (by fun_prop))
    ((convex_solidCube 4).affinity o (ε/R)) hP hsub
  rw [area_scaled_cube o hs] at hm
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr
    (mul_ne_zero (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hs).ne') (by norm_num))) hm

theorem surface_lt_top_of_convex {P : Set V} (hP : IsCompact P)
    (hc : Convex ℝ P) : surface P < ⊤ := by
  obtain ⟨R,hR⟩ := hP.isBounded.subset_ball (0 : V)
  let r := |R| + 1
  have hr : 0 < r := by unfold r; positivity
  have hr' : R ≤ r := (le_abs_self R).trans (le_add_of_nonneg_right zero_le_one)
  let o : V := WithLp.toLp 2 (fun _ => -r)
  have hs : 0 < 2 * r := by positivity
  have hsub : P ⊆ (fun x : V => o + (2*r) • x) '' solidCube 4 := by
    intro y hy
    have hy' : ‖y‖ < R := by simpa using hR hy
    refine ⟨(2*r)⁻¹ • (y-o),fun i => ?_,?_⟩
    case refine_2 =>
      change o + (2*r) • (2*r)⁻¹ • (y-o) = y
      rw [smul_inv_smul₀ hs.ne',add_comm,sub_add_cancel]
    have ha : |y i| ≤ r := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le y i).trans (hy'.le.trans hr')
    obtain ⟨hl,hu⟩ := abs_le.mp ha
    change (2*r)⁻¹ * (y i - -r) ∈ Icc (0 : ℝ) 1
    exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr hl),
      (inv_mul_le_iff₀ hs).mpr (by linarith)⟩
  have hm := surface_mono hP hc ((compact_solidCube 4).image (by fun_prop)) hsub
  rw [area_scaled_cube o hs] at hm
  exact hm.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) (by norm_num))

/-- A similarity class contains a member of the prescribed area and volume
class precisely when its invariant ratio is at least the normalized floor. -/
theorem convex_similar_admissible_iff (P : Body) (hc : Convex ℝ (P : Set V))
    (hi : (interior (P : Set V)).Nonempty) {A v : ℝ} (hA : 0 < A) :
    (∃ (o : V) (Q : V ≃ₗᵢ[ℝ] V) (s : ℝ) (K : Body), 0 < s ∧
      (fun x : V => o + Q (s • x)) '' (P : Set V) = (K : Set V) ∧ admissible A v K) ↔
      v / A ^ (4 / 3 : ℝ) ≤ volumeRatio (P : Set V) :=
  similar_admissible_iff P hc (surface_pos_of_interior P.isCompact hi)
    (surface_lt_top_of_convex P.isCompact hc) hA

end CrystalLean.Shell
end
