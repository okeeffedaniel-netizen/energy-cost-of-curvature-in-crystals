module

public import CrystalLean.ShellImage
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

/-!
An outer box for §22.4 obtained by maximising the absolute determinant
of four points. No smooth boundary or strict convexity is required.
-/

/-- A positive-volume set in four dimensions contains four independent vectors. -/
theorem exists_nonsingular_columns {K : Set V} (hK : 0 < volume K) :
    ∃ x : Fin 4 → V, (∀ j, x j ∈ K) ∧ (columns x).det ≠ 0 := by
  classical
  have hspan : Submodule.span ℝ K = ⊤ := by
    by_contra h
    have hsub : K ⊆ (Submodule.span ℝ K : Set V) := Submodule.subset_span
    exact hK.not_ge ((measure_mono hsub).trans (Measure.addHaar_submodule volume _ h).le)
  obtain ⟨T, hTK, hT, hli⟩ := exists_linearIndependent ℝ K
  let := hli.finite
  let := Fintype.ofFinite T
  let b := Module.Basis.mk hli (by rw [Subtype.range_coe, hT, hspan])
  have hc : Fintype.card T = 4 := by
    rw [← Module.finrank_eq_card_basis b]
    simp
  let e := (Fintype.equivFinOfCardEq hc).symm
  let E := WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)
  let x : Fin 4 → V := Subtype.val ∘ e
  refine ⟨x, fun j => hTK (e j).property, ?_⟩
  have hind : LinearIndependent ℝ (columns x).col :=
    (hli.comp e e.injective).map' E.toLinearMap (LinearMap.ker_eq_bot.mpr E.injective)
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_col_iff_isUnit.mp hind)).ne_zero

/-- A maximum-volume parallelepiped spanned by four vectors from the set. -/
theorem exists_maximal_columns {K : Set V} (hK : IsCompact K) (hv : 0 < volume K) :
    ∃ x : Fin 4 → V, (∀ j, x j ∈ K) ∧ (columns x).det ≠ 0 ∧
      ∀ z : Fin 4 → V, (∀ j, z j ∈ K) → |(columns z).det| ≤ |(columns x).det| := by
  obtain ⟨u,hu,hun⟩ := exists_nonsingular_columns hv
  have hc : IsCompact (univ.pi (fun _ : Fin 4 => K)) := isCompact_univ_pi fun _ => hK
  have hM : Continuous columns := continuous_matrix fun i j =>
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).comp (continuous_apply j)
  have hu' : u ∈ univ.pi (fun _ : Fin 4 => K) := fun j _ => hu j
  obtain ⟨x,hx,hmax⟩ := hc.exists_isMaxOn ⟨u, hu'⟩ hM.matrix_det.abs.continuousOn
  exact ⟨x, fun j => hx j (mem_univ j), abs_pos.mp ((abs_pos.mpr hun).trans_le (hmax hu')),
    fun _ hz => hmax (fun j _ => hz j)⟩

/-- Cramer's rule. Replacing any one column by any point of the set
cannot increase the absolute determinant, so all coordinates are in [-1,1]. -/
theorem maximal_columns_cover {K : Set V} {x : Fin 4 → V} (hx : ∀ j, x j ∈ K)
    (hd : (columns x).det ≠ 0)
    (hmax : ∀ z : Fin 4 → V, (∀ j, z j ∈ K) → |(columns z).det| ≤ |(columns x).det|) :
    K ⊆ WithLp.ofLp ⁻¹' ((columns x).mulVec '' Icc (fun _ => -1) (fun _ => 1)) := by
  intro y hy
  let M := columns x
  let c := M.cramer y.ofLp
  have hcr (j : Fin 4) : |c j| ≤ |M.det| := by
    have he : M.updateCol j y.ofLp = columns (Function.update x j y) := by
      ext i k
      rw [Matrix.updateCol_apply]
      by_cases h : k = j
      · simp [h, columns]
      · simp [h, M, columns]
    dsimp [c]
    rw [Matrix.cramer_apply, he]
    refine hmax _ (fun k => ?_)
    by_cases h : k = j
    · simpa [h] using hy
    · simpa [h] using hx k
  let z := M.det⁻¹ • c
  have hz (j : Fin 4) : |z j| ≤ 1 := by
    change |M.det⁻¹ * c j| ≤ 1
    rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr hd), mul_one]
    exact hcr j
  refine ⟨z, ⟨fun j => (abs_le.mp (hz j)).1, fun j => (abs_le.mp (hz j)).2⟩, ?_⟩
  change M.mulVec (M.det⁻¹ • M.cramer y.ofLp) = y.ofLp
  rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀ hd]

/-- The inscribed vectors give a containing box with volume 16 times
their absolute determinant. This conclusion does not require convexity. -/
theorem exists_outer_box {K : Set V} (hK : IsCompact K) {v : ℝ} (hv : 0 < v)
    (hvol : ENNReal.ofReal v ≤ volume K) :
    ∃ x : Fin 4 → V, (∀ j, x j ∈ K) ∧ v/16 ≤ |(columns x).det| ∧
      K ⊆ WithLp.ofLp ⁻¹' ((columns x).mulVec '' Icc (fun _ => -1) (fun _ => 1)) := by
  obtain ⟨x,hx,hd,hm⟩ := exists_maximal_columns hK ((ENNReal.ofReal_pos.mpr hv).trans_le hvol)
  have hsub := maximal_columns_cover hx hd hm
  refine ⟨x, hx, ?_, hsub⟩
  have hv' := (hvol.trans (measure_mono hsub)).trans
    ((PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage_le _)
  rw [volume_mulVec_cube _ (by norm_num : (-1 : ℝ) ≤ 1),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hv'
  linarith

end CrystalLean.Shell
end
