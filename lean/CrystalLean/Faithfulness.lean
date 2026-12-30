module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Lemma 2.1 (Faithfulness)

Source: sections/part1.tex, lines 6–16. In dimension two a rotation is represented
by its unit complex multiplier. In dimension three we use real matrices in SO(3)
and evaluate the symmetric tensor on four arbitrary vectors. The coordinate identity
`T3_components` exhibits the coefficients in the standard basis.
-/

noncomputable section
namespace CrystalLean.Faithfulness

open Matrix
open scoped Matrix

/-- The planar orientation tensor in the complex representation. -/
def T2 (q : Circle) : ℂ := (q : ℂ)^6

/-- The triangular lattice rotations. -/
def G2 (g : Circle) : Prop := ∃ k : ℤ, g = Circle.exp (k * (Real.pi / 3))

theorem triangular_stabilizer (g : Circle) : g^6 = 1 ↔ G2 g := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := Circle.exp_surjective g
    rw [← hx, ← Circle.exp_natCast_mul, Circle.exp_eq_one] at h
    obtain ⟨k, hk⟩ := h
    norm_num at hk
    exact ⟨k, hx.symm.trans (congrArg Circle.exp (by linarith only [hk]))⟩
  · rintro ⟨k, rfl⟩
    rw [← Circle.exp_natCast_mul, Circle.exp_eq_one]
    exact ⟨k, by norm_num; ring⟩

/-- Lemma 2.1 in dimension two. -/
theorem faithfulness_two (q q' : Circle) :
    T2 q = T2 q' ↔ ∃ g : Circle, G2 g ∧ q' = q * g := by
  have heq : T2 q = T2 q' ↔ q ^ 6 = q' ^ 6 := by
    rw [← Circle.coe_inj (x := q ^ 6) (y := q' ^ 6)]
    simp only [T2, Circle.coe_pow]
  rw [heq]
  constructor
  · intro h
    refine ⟨q⁻¹ * q', (triangular_stabilizer _).mp ?_, (mul_inv_cancel_left q q').symm⟩
    rw [mul_pow, inv_pow, h, inv_mul_cancel]
  · rintro ⟨g, hg, rfl⟩
    rw [mul_pow, (triangular_stabilizer _).mpr hg, mul_one]

abbrev Axis := Fin 3
abbrev Vec := Axis → ℝ
abbrev Mat := Matrix Axis Axis ℝ

/-- The sum of the fourth tensor powers of the columns, in multilinear form. -/
def T3 (Q : Mat) (x y z w : Vec) : ℝ :=
  ∑ j, (Qᵀ *ᵥ x) j * (Qᵀ *ᵥ y) j * (Qᵀ *ᵥ z) j * (Qᵀ *ᵥ w) j

theorem T3_components (Q : Mat) (i k l m : Axis) :
    T3 Q (Pi.single i 1) (Pi.single k 1) (Pi.single l 1) (Pi.single m 1) =
      ∑ j, Q i j * Q k j * Q l j * Q m j := by
  simp only [T3, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.transpose_apply]

/-- A signed permutation matrix of determinant one. The scalar condition
`s j ^ 2 = 1` expresses that the sign belongs to {1, −1}. -/
def G3 (g : Mat) : Prop :=
  g.det = 1 ∧ ∃ (σ : Equiv.Perm Axis) (s : Axis → ℝ),
    (∀ j, s j ^ 2 = 1) ∧ ∀ i j, g i j = if i = σ j then s j else 0

/-- On the unit sphere a vector of quartic energy one is a signed basis vector. -/
theorem quartic_axis (x : Vec) (h₂ : ∑ i, x i ^ 2 = 1) (h₄ : ∑ i, x i ^ 4 = 1) :
    ∃ k : Axis, ∃ a : ℝ, a ^ 2 = 1 ∧ ∀ i, x i = if i = k then a else 0 := by
  obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by
    by_contra! hz
    simp [hz] at h₂
  have hd : ∀ i ∈ Finset.univ, 0 ≤ x i ^ 2 - x i ^ 4 := by
    intro i hi
    have ht : x i ^ 2 ≤ 1 :=
      (Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) hi).trans_eq h₂
    have hp := mul_nonneg (sq_nonneg (x i)) (sub_nonneg.mpr ht)
    linarith only [hp]
  have hs : ∑ i, (x i ^ 2 - x i ^ 4) = 0 := by rw [Finset.sum_sub_distrib, h₂, h₄, sub_self]
  have hk' : x k ^ 2 * (1 - x k ^ 2) = 0 := by
    linarith only [(Finset.sum_eq_zero_iff_of_nonneg hd).mp hs k (Finset.mem_univ k)]
  have he : x k ^ 2 = 1 :=
    (sub_eq_zero.mp ((mul_eq_zero.mp hk').resolve_left (pow_ne_zero 2 hk))).symm
  have hrest : ∑ i ∈ Finset.univ.erase k, x i ^ 2 = 0 := by
    have e := Finset.add_sum_erase Finset.univ (fun i => x i ^ 2) (Finset.mem_univ k)
    rw [he, h₂] at e
    linarith only [e]
  refine ⟨k, x k, he, fun i => ?_⟩
  by_cases hik : i = k
  · simp [hik]
  rw [ite_eq_right hik]
  exact eq_zero_of_pow_eq_zero ((Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => sq_nonneg (x i))).mp hrest i (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩))

/-- The tensor evaluated four times on a column of another frame. -/
theorem T3_on_col (Q P : Mat) (j : Axis) :
    T3 Q (P.col j) (P.col j) (P.col j) (P.col j) =
      ∑ i, ((Qᵀ * P) i j)^4 := by
  unfold T3
  apply Finset.sum_congr rfl
  intro i _
  change (Qᵀ * P) i j * (Qᵀ * P) i j * (Qᵀ * P) i j * (Qᵀ * P) i j = _
  ring

private lemma signed_of_quartic {g : Mat} (ho : gᵀ * g = 1) (hd : g.det = 1)
    (hq : ∀ j, ∑ i, g i j ^ 4 = 1) : G3 g := by
  have axes : ∀ j, ∃ k : Axis, ∃ a : ℝ, a ^ 2 = 1 ∧
      ∀ i, g i j = if i = k then a else 0 := by
    intro j
    apply quartic_axis (g.col j) _ (hq j)
    have e := congrArg (fun M : Mat => M j j) ho
    simpa [Matrix.mul_apply, pow_two] using e
  choose f s h using axes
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

/-- Right multiplication by a proper signed permutation preserves all tensor entries. -/
theorem T3_invariant (Q : Mat) {g : Mat} (hg : G3 g) : T3 (Q * g) = T3 Q := by
  obtain ⟨_, σ, s, hs, h⟩ := hg
  have act (x : Vec) (j : Axis) : (gᵀ *ᵥ x) j = s j * x (σ j) := by
    simp [Matrix.mulVec, dotProduct, h, ite_mul]
  funext x y z w
  unfold T3
  rw [Matrix.transpose_mul]
  simp only [← Matrix.mulVec_mulVec, act]
  refine Eq.trans ?_ (Equiv.sum_comp σ (fun i =>
    (Qᵀ *ᵥ x) i * (Qᵀ *ᵥ y) i * (Qᵀ *ᵥ z) i * (Qᵀ *ᵥ w) i))
  apply Finset.sum_congr rfl
  intro j _
  have h₄ : s j ^ 4 = 1 := by rw [show 4 = 2*2 by decide, pow_mul, hs j, one_pow]
  calc
    _ = s j ^ 4 * ((Qᵀ *ᵥ x) (σ j) * (Qᵀ *ᵥ y) (σ j) *
          (Qᵀ *ᵥ z) (σ j) * (Qᵀ *ᵥ w) (σ j)) := by ring
    _ = _ := by rw [h₄, one_mul]

/-- Lemma 2.1 in dimension three, with SO(3) from mathlib. -/
theorem faithfulness_three {Q P : Mat}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup Axis ℝ)
    (hP : P ∈ Matrix.specialOrthogonalGroup Axis ℝ) :
    T3 Q = T3 P ↔ ∃ g : Mat, G3 g ∧ P = Q * g := by
  obtain ⟨hQo, hQd⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp hQ
  obtain ⟨hPo, hPd⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp hP
  have hq := (Matrix.mem_orthogonalGroup_iff Axis ℝ).mp hQo
  have hp := (Matrix.mem_orthogonalGroup_iff' Axis ℝ).mp hPo
  constructor
  · intro h
    have hprod : Q * (Qᵀ * P) = P := by rw [← Matrix.mul_assoc, hq, Matrix.one_mul]
    refine ⟨Qᵀ * P, signed_of_quartic ?_ ?_ ?_, hprod.symm⟩
    · rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hprod, hp]
    · rw [Matrix.det_mul, Matrix.det_transpose, hQd, hPd, mul_one]
    · intro j
      rw [← T3_on_col, h, T3_on_col, hp]
      simp [Matrix.one_apply]
  · rintro ⟨g, hg, rfl⟩
    exact (T3_invariant Q hg).symm

end CrystalLean.Faithfulness
