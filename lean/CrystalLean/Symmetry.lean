module

public import CrystalLean.Faithfulness
public import CrystalLean.Lattices
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! # Rotations of the scaled FCC lattice

This module connects the actual SO(3) matrices in Lemma 2.1 to the integer
shell calculation in Lemma 22.1(b). -/
noncomputable section
namespace CrystalLean.Symmetry
open Matrix CrystalLean.Faithfulness CrystalLean.Lattices
open scoped Matrix

abbrev Point := ℝ × ℝ × ℝ
def pack (u : Point) : Vec := ![u.1,u.2.1,u.2.2]
def unpack (v : Vec) : Point := (v 0,v 1,v 2)
def act (g : Mat) (v : Point) : Point := unpack (g *ᵥ pack v)

theorem pack_unpack (v : Vec) : pack (unpack v) = v := by
  ext i
  fin_cases i <;> rfl

theorem pack_injective : Function.Injective pack := by
  intro u v h
  exact congrArg unpack h

theorem square (v : Point) : sq3 v = pack v ⬝ᵥ pack v := by
  simp [dotProduct, Fin.sum_univ_succ, pack, sq3, pow_two, add_assoc]

theorem iso {g : Mat} (hg : gᵀ * g = 1) (v : Point) : sq3 (act g v) = sq3 v := by
  rw [square, square, act, pack_unpack, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, hg, Matrix.one_mulVec]

private def axis (j : Axis) : Triple := ![(2,0,0),(0,2,0),(0,0,2)] j

private theorem axis_mem (j : Axis) : L3 (axis j) ∈ signedAxes := by
  exact ⟨axis j, by change axis j ∈ fccSecond; fin_cases j <;> decide, rfl⟩

private theorem axis_value (j : Axis) : pack (L3 (axis j)) = (2*a3) • Pi.single j 1 := by
  ext i
  fin_cases j <;> fin_cases i <;> simp [axis,pack,L3] <;> ring

private theorem on_axes (u : Point) (h : u ∈ signedAxes) :
    ∃ k : Axis, ∃ a : ℝ, a^2 = 1 ∧
      ∀ i, pack u i = 2 * a3 * (if i = k then a else 0) := by
  obtain ⟨v,hv,rfl⟩ := h
  change v ∈ fccSecond at hv
  simp only [fccSecond,Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨0,1,by norm_num,?_⟩
    intro i
    fin_cases i <;> norm_num [pack,L3]
    ring
  · refine ⟨0,-1,by norm_num,?_⟩
    intro i
    fin_cases i <;> norm_num [pack,L3]
    ring
  · refine ⟨1,1,by norm_num,?_⟩
    intro i
    fin_cases i <;> norm_num [pack,L3]
    ring
  · refine ⟨1,-1,by norm_num,?_⟩
    intro i
    fin_cases i <;> norm_num [pack,L3]
    ring
  · refine ⟨2,1,by norm_num,?_⟩
    intro i
    fin_cases i <;> norm_num [pack,L3]
    ring
  · refine ⟨2,-1,by norm_num,?_⟩
    intro i
    fin_cases i <;> norm_num [pack,L3]
    ring

theorem signed_of_preserves {g : Mat} (ho : gᵀ * g = 1) (hd : g.det = 1)
    (pres : act g '' cubicLattice = cubicLattice) : G3 g := by
  have axes := preserves_signed_axes (act g) (iso ho) pres
  have cols : ∀ j : Axis, ∃ k : Axis, ∃ a : ℝ, a^2 = 1 ∧
      ∀ i, g i j = if i = k then a else 0 := by
    intro j
    have hv : act g (L3 (axis j)) ∈ signedAxes := by
      rw [← axes]
      exact ⟨_,axis_mem j, rfl⟩
    obtain ⟨k,a,ha,h⟩ := on_axes _ hv
    refine ⟨k,a,ha,fun i => ?_⟩
    specialize h i
    rw [act, pack_unpack, axis_value, Matrix.mulVec_smul, Matrix.mulVec_single_one,
      Pi.smul_apply, Matrix.col_apply, smul_eq_mul] at h
    exact mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ) < 2) a3_pos).ne' h
  choose f s h using cols
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have e : (gᵀ * g) i j = 0 := by rw [ho, Matrix.one_apply, ite_eq_right hne]
    have hg : ∀ a b, g a b = if a = f b then s b else 0 := fun a b => (h b).2 a
    have e' : s i * s j = 0 := by
      simpa [Matrix.mul_apply, hg, hij, ite_mul] using e
    rcases mul_eq_zero.mp e' with hi | hj
    · have hi' := (h i).1
      simp [hi] at hi'
    · have hj' := (h j).1
      simp [hj] at hj'
  exact ⟨hd, Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), s,
    fun j => (h j).1, fun i j => (h j).2 i⟩

private def coords (t : Triple) : Axis → ℤ := ![t.1,t.2.1,t.2.2]
private def xyz (x : Axis → ℤ) : Triple := (x 0,x 1,x 2)

private theorem coords_xyz (x : Axis → ℤ) : coords (xyz x) = x := by
  ext i
  fin_cases i <;> rfl

private theorem expansion (t : Triple) (i : Axis) :
    pack (L3 t) i = a3 * (coords t i : ℝ) := by
  fin_cases i <;> rfl

theorem preserves_of_signed {g : Mat} (ho : gᵀ * g = 1) (hg : G3 g) :
    act g '' cubicLattice = cubicLattice := by
  obtain ⟨_, σ, s, hs, h⟩ := hg
  have existsZ : ∀ j, ∃ a : ℤ, a ^ 2 = 1 ∧ (a : ℝ) = s j := by
    intro j
    have hp : (s j - 1) * (s j + 1) = 0 := by linarith only [hs j]
    rcases mul_eq_zero.mp hp with he|he
    · exact ⟨1, by norm_num, by push_cast; linarith⟩
    · exact ⟨-1, by norm_num, by push_cast; linarith⟩
  choose z hz hz' using existsZ
  let G (t : Triple) := xyz (fun i => z (σ.symm i) * coords t (σ.symm i))
  have onto : Function.Surjective G := by
    intro t
    let w := xyz (fun j => z j * coords t (σ j))
    have hgw : coords (G w) = coords t := by
      ext i
      simp only [G, coords_xyz, w, Equiv.apply_symm_apply, ← mul_assoc, ← pow_two, hz, one_mul]
    exact ⟨w, congrArg xyz hgw⟩
  refine grid_symmetry (act g) G (iso ho) onto ?_
  intro t
  apply pack_injective
  rw [act, pack_unpack]
  ext i
  obtain ⟨j,rfl⟩ := σ.surjective i
  have mult : (g *ᵥ pack (L3 t)) (σ j) = s j * pack (L3 t) j := by
    simp [Matrix.mulVec,dotProduct,h,ite_mul]
  rw [mult, expansion, expansion]
  simp only [G, coords_xyz, Equiv.symm_apply_apply, Int.cast_mul, hz']
  ring

/-- The rotational stabilizer of the actual scaled D₃ lattice in SO(3)
coincides exactly with G₃, the determinant-one signed permutations. -/
theorem fcc_rotations {g : Mat} (hg : g ∈ Matrix.specialOrthogonalGroup Axis ℝ) :
    act g '' cubicLattice = cubicLattice ↔ G3 g := by
  obtain ⟨hgo,hd⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp hg
  have ho := (Matrix.mem_orthogonalGroup_iff' Axis ℝ).mp hgo
  exact ⟨signed_of_preserves ho hd, preserves_of_signed ho⟩

end CrystalLean.Symmetry
