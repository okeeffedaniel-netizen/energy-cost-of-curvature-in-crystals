module
public import CrystalLean.Planar
public import CrystalLean.Lattices

@[expose] public section
/-! Coordinate maps of the planar lattice and its reciprocal in Part VII. -/
noncomputable section
namespace CrystalLean.Planar
open CrystalLean.Lattices

def primal : (ℝ × ℝ) ≃L[ℝ] Plane :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun z => WithLp.toLp 2 ![z.1 + z.2 / 2, height * z.2]
    invFun := fun w => (w 0 - w 1 / height / 2, w 1 / height)
    left_inv := by
      intro z
      ext <;> simp [height_pos.ne']
    right_inv := by
      intro w
      ext i
      fin_cases i <;> simp [mul_div_cancel₀ _ height_pos.ne']
    map_add' := by
      intro z w
      ext i
      fin_cases i <;> simp <;> ring
    map_smul' := by
      intro a z
      ext i
      fin_cases i <;> simp <;> ring
  }

def reciprocal : (ℝ × ℝ) ≃L[ℝ] Plane :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun z => WithLp.toLp 2 ![z.1, (z.2 - z.1 / 2) / height]
    invFun := fun w => (w 0, height * w 1 + w 0 / 2)
    left_inv := by
      intro z
      ext <;> simp [mul_div_cancel₀ _ height_pos.ne']
    right_inv := by
      intro w
      ext i
      fin_cases i <;> simp [height_pos.ne']
    map_add' := by
      intro z w
      ext i
      fin_cases i <;> simp; ring
    map_smul' := by
      intro a z
      ext i
      fin_cases i <;> simp; ring
  }

theorem primal_apply (x y : ℝ) :
    primal (x,y) = WithLp.toLp 2 ![x + y / 2, height * y] := rfl

theorem reciprocal_apply (u v : ℝ) :
    reciprocal (u,v) = WithLp.toLp 2 ![u,(v-u/2) / height] := rfl

@[simp] theorem primal_fst (x y : ℝ) : primal (x,y) 0 = x + y / 2 := rfl
@[simp] theorem primal_snd (x y : ℝ) : primal (x,y) 1 = height * y := rfl
@[simp] theorem reciprocal_fst (u v : ℝ) : reciprocal (u,v) 0 = u := rfl
@[simp] theorem reciprocal_snd (u v : ℝ) : reciprocal (u,v) 1 = (v-u/2) / height := rfl

open scoped RealInnerProductSpace
theorem pairing_primal (x y u v : ℝ) :
    ⟪primal (x,y), reciprocal (u,v)⟫ = x*u+y*v := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Real.inner_apply,primal_fst,primal_snd,reciprocal_fst,reciprocal_snd]
  have := height_pos
  field_simp
  ring

end CrystalLean.Planar
