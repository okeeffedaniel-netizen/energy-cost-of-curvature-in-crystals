module

public import CrystalLean.ShellModel
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

/-!
A coarse projection argument for the compactness estimate in §22.4.
The target has the sup norm, so diameter-cubed Hausdorff measure there
coincides with Lebesgue volume, with no normalising constant.
-/

/-- A linear map with a nontrivial kernel takes exactly the same values
on a compact set as on its boundary, by maximising along each fibre. -/
theorem project_frontier {K : Set V} (hK : IsCompact K)
    (P : V →ₗ[ℝ] (Fin 3 → ℝ)) : P '' K = P '' frontier K := by
  refine Subset.antisymm ?_ (image_mono (hK.isClosed.frontier_subset))
  rintro _ ⟨x, hx, rfl⟩
  have hker : P.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨w, hw, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hc : IsCompact (K ∩ {y | P y = P x}) :=
    hK.inter_right (isClosed_eq P.continuous_of_finiteDimensional continuous_const)
  obtain ⟨m, hm, hmax⟩ := hc.exists_isMaxOn ⟨x,hx,rfl⟩
    (f := fun y => ⟪w, y⟫) (by fun_prop)
  refine ⟨m, ⟨subset_closure hm.1, ?_⟩, hm.2⟩
  intro hmi
  have ht : Tendsto (fun t : ℝ => m + t • w) (𝓝[>] 0) (𝓝 m) := by
    have hf : Continuous (fun t : ℝ => m + t • w) := by fun_prop
    simpa using (hf.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨t, hmt, htp⟩ := ((ht.eventually (mem_interior_iff_mem_nhds.mp hmi)).and
      (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)).exists
  have eq : P (m + t • w) = P x := by
    rw [map_add, map_smul, LinearMap.mem_ker.mp hw, smul_zero, add_zero]
    exact hm.2
  have le := hmax (show m + t • w ∈ K ∩ {y | P y = P x} from ⟨hmt,eq⟩)
  change ⟪w, m + t • w⟫ ≤ ⟪w, m⟫ at le
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at le
  exact (lt_add_of_pos_right _ (mul_pos htp (sq_pos_of_pos (norm_pos_iff.mpr hne)))).not_ge le

theorem volume_projection_le {K : Set V} (hK : IsCompact K)
    (P : V →ₗ[ℝ] (Fin 3 → ℝ)) (hP : LipschitzWith 1 P) :
    volume (P '' K) ≤ (μH[3] : Measure V) (frontier K) := by
  have ht : (μH[3] : Measure (Fin 3 → ℝ)) = volume := by
    simpa using hausdorffMeasure_pi_real (ι := Fin 3)
  rw [project_frontier hK P, ← ht]
  simpa using hP.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 3) (frontier K)

/-- Deleting one coordinate. -/
def dropCoord (i : Fin 4) : V →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x j := x (i.succAbove j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lipschitz_dropCoord (i : Fin 4) : LipschitzWith 1 (dropCoord i) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    (fun j => PiLp.norm_apply_le (x - y) (i.succAbove j))

/-- The four candidate radius vectors, stored as columns. -/
def columns (x : Fin 4 → V) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => x j i

/-- Volume of a linear image of a cube, including the singular case. -/
theorem volume_mulVec_cube {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {l u : ℝ} (hlu : l ≤ u) :
    volume (M.mulVec '' Icc (fun _ => l) (fun _ => u)) =
    ENNReal.ofReal (|M.det| * (u-l)^n) := by
  change volume (M.mulVecLin '' _) = _
  rw [Measure.addHaar_image_linearMap, Matrix.det_mulVecLin, Real.volume_Icc_pi,
    ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_pow (sub_nonneg.mpr hlu)]
  simp

/-- An explicit inner box in a projection of a convex set. -/
theorem minor_image_subset {K : Set V} (hconv : Convex ℝ K) (h₀ : 0 ∈ K)
    {x : Fin 4 → V} (hx : ∀ j, x j ∈ K) (i j : Fin 4) :
    ((columns x).submatrix i.succAbove j.succAbove).mulVec ''
      Icc (fun _ => 0) (fun _ => 1/3) ⊆ dropCoord i '' K := by
  rintro _ ⟨z, hz, rfl⟩
  let w (k : Fin 3) := (3 * z k) • x (j.succAbove k)
  have hw (k : Fin 3) : w k ∈ K := by
    apply hconv.smul_mem_of_zero_mem h₀ (hx _)
    have hu : z k ≤ 1/3 := hz.2 k
    have hl : 0 ≤ z k := hz.1 k
    exact ⟨by linarith, by linarith⟩
  refine ⟨_, hconv.sum_mem (w := fun _ => (1/3 : ℝ)) (z := w) (t := Finset.univ)
    (by intros; norm_num) (by norm_num) (fun k _ => hw k), ?_⟩
  funext k
  have hd (y : V) : dropCoord i y k = y (i.succAbove k) := rfl
  simp [columns, Matrix.mulVec, dotProduct, Fin.sum_univ_three, w, hd]
  ring

/-- Every three-row, three-column determinant is controlled by surface area. -/
theorem minor_bound {A : ℝ} (hA : 0 ≤ A) {K : Set V} (hK : IsCompact K)
    (hconv : Convex ℝ K) (h₀ : 0 ∈ K) (hs : surface K = ENNReal.ofReal A)
    {x : Fin 4 → V} (hx : ∀ j, x j ∈ K) (i j : Fin 4) :
    |((columns x).submatrix i.succAbove j.succAbove).det| ≤ 27 * (6 * A / Real.pi) := by
  have hv := (measure_mono (minor_image_subset hconv h₀ hx i j)).trans
    (volume_projection_le hK _ (lipschitz_dropCoord i))
  rw [volume_mulVec_cube _ (by norm_num : (0:ℝ) ≤ 1/3)] at hv
  have hm := (mul_le_mul_of_nonneg_left hv (show 0 ≤ ENNReal.ofReal (Real.pi/6) from bot_le)).trans hs.le
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff hA] at hm
  rw [← mul_div_assoc, le_div_iff₀ Real.pi_pos]
  linarith

end CrystalLean.Shell
end
