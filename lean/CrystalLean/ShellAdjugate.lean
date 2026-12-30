module
public import CrystalLean.ShellModel
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
@[expose] public section
/-! A coarse diameter estimate suffices in the compactness argument.
The double adjugate controls coordinates using three-dimensional minors. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

open Matrix

theorem det_three_bound (N : Matrix (Fin 3) (Fin 3) ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hn : ∀ i j, |N i j| ≤ B) : |N.det| ≤ 6 * B ^ 3 := by
  have ht (a b c d e f : Fin 3) : |N a b * N c d * N e f| ≤ B^3 := by
    rw [abs_mul,abs_mul,pow_succ,sq]
    gcongr <;> exact hn _ _
  rw [det_fin_three]
  have a := (abs_sub _ _).trans (add_le_add (ht 0 0 1 1 2 2) (ht 0 0 1 2 2 1))
  have b := (abs_sub _ _).trans (add_le_add a (ht 0 1 1 0 2 2))
  have c := (abs_add_le _ _).trans (add_le_add b (ht 0 1 1 2 2 0))
  have d := (abs_add_le _ _).trans (add_le_add c (ht 0 2 1 0 2 1))
  exact ((abs_sub _ _).trans (add_le_add d (ht 0 2 1 1 2 0))).trans_eq (by ring)

theorem adj_entry (M : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    |M.adjugate i j| = |(M.submatrix j.succAbove i.succAbove).det| := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix,abs_mul,abs_pow,abs_neg,
    abs_one,one_pow,one_mul]

theorem matrix_entry_bound (M : Matrix (Fin 4) (Fin 4) ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hm : ∀ i j : Fin 4, |(M.submatrix i.succAbove j.succAbove).det| ≤ B)
    (i j : Fin 4) : |M.det| ^ 2 * |M i j| ≤ 6 * B ^ 3 := by
  have h := adj_entry M.adjugate i j
  rw [Matrix.adjugate_adjugate',Fintype.card_fin,Matrix.smul_apply,
    smul_eq_mul,abs_mul,abs_pow] at h
  rw [show |M.det| ^ 2 * |M i j| = _ from h]
  apply det_three_bound _ hB
  intro k l
  rw [Matrix.submatrix_apply,adj_entry]
  exact hm _ _

end CrystalLean.Shell
end
