module

public import CrystalLean.ShellBox
public import CrystalLean.ShellAdjugate
public import CrystalLean.ShellTranslate

@[expose] public section
/-!
A coarse bound with the same scaling as the diameter lemma of §22.3.
The numerical constant is larger. This suffices for the compactness
argument of §22.4 and avoids invoking coarea or isoperimetry.
-/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

def coarseRadius (A v : ℝ) : ℝ := 8 * (6 * (27 * (6 * A / Real.pi)) ^ 3 / (v/16)^2)

theorem coarseRadius_pos {A v : ℝ} (hA : 0 < A) (hv : 0 < v) : 0 < coarseRadius A v := by
  unfold coarseRadius
  positivity

/-- A bound on the Euclidean norm from the entrywise bound on the box matrix. -/
theorem norm_mem_box_le {M : Matrix (Fin 4) (Fin 4) ℝ}
    {L : ℝ} (hL : 0 ≤ L) (hM : ∀ i j, |M i j| ≤ L) {y : V}
    (hy : y.ofLp ∈ M.mulVec '' Icc (fun _ => -1) (fun _ => 1)) : ‖y‖ ≤ 8 * L := by
  obtain ⟨z, hz, he⟩ := hy
  have hcoord (i : Fin 4) : ‖y i‖ ≤ 4 * L := by
    rw [Real.norm_eq_abs, ← he]
    change |∑ j, M i j * z j| ≤ _
    calc
      _ ≤ ∑ j, |M i j * z j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin 4, L := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        have h : |z j| ≤ 1 := abs_le.mpr ⟨hz.1 j, hz.2 j⟩
        exact (mul_le_mul (hM i j) h (abs_nonneg _) hL).trans_eq (mul_one L)
      _ = _ := by simp
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _i : Fin 4, (4 * L)^2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hcoord i) _
    _ = _ := by simp; ring

/-- Uniform radius for compact convex shells translated to contain the origin. -/
theorem coarse_radius {A v : ℝ} (hA : 0 < A) (hv : 0 < v)
    {K : Body} (hK : K ∈ normalized A v) {x : V} (hx : x ∈ (K : Set V)) :
    ‖x‖ ≤ coarseRadius A v := by
  obtain ⟨⟨hconv,hvol,hs⟩,h₀⟩ := hK
  obtain ⟨z,hz,hd,hsub⟩ := exists_outer_box K.isCompact hv hvol
  have hm := minor_bound hA.le K.isCompact hconv h₀ hs hz
  let B := 27 * (6 * A / Real.pi)
  have hB : 0 ≤ B := by unfold B; positivity
  unfold coarseRadius
  refine norm_mem_box_le (M := columns z) (by positivity) (fun i j => ?_) (hsub hx)
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hd 2)
    (abs_nonneg _)).trans (matrix_entry_bound _ hB hm i j)

theorem coarseRadius_scaling (A v : ℝ) :
    coarseRadius A v = coarseRadius 1 1 * A^3 / v^2 := by
  simp only [coarseRadius, div_eq_mul_inv]
  ring

/-- The non-sharp analogue of the diameter lemma, now without fixing the origin. -/
theorem coarse_diameter {A v : ℝ} (hA : 0 < A) (hv : 0 < v)
    {K : Body} (hK : admissible A v K) :
    Metric.diam (K : Set V) ≤ coarseRadius 1 1 * A^3 / v^2 := by
  rw [← coarseRadius_scaling]
  refine Metric.diam_le_of_forall_dist_le (coarseRadius_pos hA hv).le (fun x hx y hy => ?_)
  rw [dist_eq_norm, sub_eq_add_neg, add_comm]
  exact coarse_radius hA hv (translated_normalized hK hy) ⟨x, hx, rfl⟩

end CrystalLean.Shell
end
