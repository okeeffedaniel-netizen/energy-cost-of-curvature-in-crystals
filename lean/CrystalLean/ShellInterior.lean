module
public import CrystalLean.ShellModel
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.MetricSpace.Thickening
@[expose] public section
/-! §22.4. Points sufficiently far inside a compact set persist under
Hausdorff approximation by convex sets. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K L : TopologicalSpace.NonemptyCompacts E} {x : E} {r : ℝ}

/-- Move from a closest y through x to the edge of the ball about x.
Approximating the last point yields a convex combination closer to x. -/
theorem center_mem (hc : Convex ℝ (L : Set E))
    (hb : closedBall x r ⊆ (K : Set E)) (hkl : dist K L < r) : x ∈ (L : Set E) := by
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg hkl
  obtain ⟨y,hy,he⟩ := L.isCompact.exists_infDist_eq_dist L.nonempty x
  by_contra h
  let d := dist x y
  have hd : 0 < d := dist_pos.mpr (by rintro rfl; exact h hy)
  let z := (r/d) • (x-y) + x
  have hz : z ∈ (K : Set E) := by
    apply hb
    rw [mem_closedBall,dist_eq_norm,show z-x = (r/d) • (x-y) by simp [z],
      norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),← dist_eq_norm]
    exact (div_mul_cancel₀ r hd.ne').le
  obtain ⟨w,hw,hzw⟩ := exists_dist_lt_of_hausdorffDist_lt (t := (L : Set E))
    hz hkl (edist_ne_top K L)
  let a := r/(r+d)
  let b := d/(r+d)
  have ha : 0 < a := by unfold a; positivity
  have hbp : 0 < b := by unfold b; positivity
  have hab : a+b=1 := by unfold a b; field_simp
  have hab' : b*(r/d) = a := by unfold b a; field_simp
  have rel : x - (a • y + b • w) = b • (z - w) := by
    unfold z
    rw [smul_sub,smul_add,smul_smul,hab',smul_sub]
    have e : a • x + b • x = x := by rw [← add_smul,hab,one_smul]
    calc
      _ = (a • x + b • x) - (a • y + b • w) := by rw [e]
      _ = _ := by abel
  have hi := infDist_le_dist_of_mem (x := x) (hc hy hw ha.le hbp.le hab)
  rw [he,dist_eq_norm x (a • y + b • w),rel,norm_smul,Real.norm_eq_abs,abs_of_pos hbp,
    ← dist_eq_norm] at hi
  have hb' : b * r ≤ d := by
    unfold b
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith
  exact (hi.trans_lt (mul_lt_mul_of_pos_left hzw hbp)).not_ge hb'

theorem interior_persists (hc : Convex ℝ (L : Set E))
    (hb : closedBall x r ⊆ (K : Set E)) (hkl : dist K L < r/2) :
    ball x (r/2) ⊆ interior (L : Set E) := by
  apply interior_maximal _ isOpen_ball
  intro y hy
  apply center_mem hc _ hkl
  intro z hz
  apply hb
  rw [mem_closedBall] at hz ⊢
  rw [mem_ball] at hy
  linarith only [dist_triangle z y x,hz,hy]

theorem compact_persists {C : Set E} (hC : IsCompact C) (hCK : C ⊆ interior (K : Set E)) :
    ∀ᶠ L : TopologicalSpace.NonemptyCompacts E in 𝓝 K, Convex ℝ (L : Set E) → C ⊆ (L : Set E) := by
  obtain ⟨δ,hδ,hu⟩ := hC.exists_thickening_subset_open isOpen_interior hCK
  filter_upwards [ball_mem_nhds K (half_pos hδ)] with L hl
  intro hc y hy
  rw [mem_ball,dist_comm] at hl
  refine center_mem hc ?_ hl
  exact fun z hz => interior_subset (hu (mem_thickening_iff.mpr
    ⟨y,hy,(mem_closedBall.mp hz).trans_lt (half_lt_self hδ)⟩))

end CrystalLean.Shell
end
