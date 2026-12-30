module
public import CrystalLean.Projected
public import CrystalLean.Polygonal
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace
open Set

open CrystalLean.Census
namespace SimpleVertex

def entries (M : Gram) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![M.a,M.x,M.y,M.z; M.x,M.b,M.u,M.v; M.y,M.u,M.c,M.w; M.z,M.v,M.w,M.d]

def Realizes (M : Gram) (r : Fin 4 → E) : Prop :=
  ∀ i j, ⟪r i,r j⟫ = (entries M i j : ℝ)

structure AxisData (M : Gram) : Prop where
  sorted : M.a ≤ M.b ∧ M.b ≤ M.c ∧ M.c ≤ M.d
  abc : triple M.a M.b M.c M.x M.y M.u
  abd : triple M.a M.b M.d M.x M.z M.v
  acd : triple M.a M.c M.d M.y M.z M.w
  bcd : triple M.b M.c M.d M.u M.v M.w

theorem det_entries (M : Gram) :
    (entries M).det = det4 M.a M.b M.c M.d M.x M.y M.z M.u M.v M.w := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.succAbove, entries, det4, minor3]
  ring

theorem det_pos {M : Gram} {r : Fin 4 → E} (h : Realizes M r)
    (hi : LinearIndependent ℝ r) :
    0 < det4 M.a M.b M.c M.d M.x M.y M.z M.u M.v M.w := by
  have e : Matrix.gram ℝ r = (Int.castRingHom ℝ).mapMatrix (entries M) := Matrix.ext h
  have hp := (Matrix.posDef_gram_of_linearIndependent hi).det_pos
  rw [e, ← RingHom.map_det, det_entries, Int.coe_castRingHom] at hp
  exact_mod_cast hp

end SimpleVertex

end CrystalLean.Classification
end

