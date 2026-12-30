module
public import CrystalLean.TensorMetric
@[expose] public section
/-! §2. Explicit quantitative rigidity of the cubic tensor.
If the quartic loss is below one half, choose a dominant entry in
each column. These entries occupy distinct rows, and rounding them
to their signs gives a proper cubic rotation. -/

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Comparison
open Real Matrix CrystalLean.Faithfulness CrystalLean.Angular
open scoped Matrix

theorem col_quartic_le {R : Mat} (hr : SO R) (j : Axis) :
    ∑ i, R i j ^ 4 ≤ 1 := by
  calc
    _ ≤ ∑ i, R i j ^ 2 := Finset.sum_le_sum fun i _ => by
      nlinarith only [mul_nonneg (sq_nonneg (R i j)) (sub_nonneg.mpr (entry_sq hr i j))]
    _ = 1 := col_norm hr j

theorem dominant {R : Mat} (hr : SO R) (j : Axis) :
    ∃ i, 1 - loss R ≤ R i j ^ 2 := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ
    (fun i => R i j ^ 2) Finset.univ_nonempty
  refine ⟨k,?_⟩
  have h1 : 1 - ∑ i, R i j ^ 4 ≤ loss R := by
    have hs := Finset.single_le_sum (f := fun t => 1 - ∑ i, R i t ^ 4)
      (fun t _ => sub_nonneg.mpr (col_quartic_le hr t)) (Finset.mem_univ j)
    rw [Finset.sum_sub_distrib] at hs
    have e : ∑ _i : Axis, (1:ℝ) = 3 := by simp [Axis]
    rw [e] at hs
    exact hs
  have h2 : ∑ i, R i j ^ 4 ≤ R k j ^ 2 := by
    calc
      _ ≤ ∑ i, R k j ^ 2 * R i j ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        rw [show R i j ^ 4 = R i j ^ 2 * R i j ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (hk i hi) (sq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum,col_norm hr j,mul_one]
  linarith

theorem distinct_rows {R : Mat} (hr : SO R) (small : loss R < 1/2)
    {k : Axis → Axis} (hk : ∀ j, 1 - loss R ≤ R (k j) j ^ 2) :
    Function.Injective k := by
  intro i j e
  by_contra hne
  have hi := hk i
  rw [e] at hi
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun a => R (k j) a ^ 2) (Finset.subset_univ ({i,j} : Finset Axis))
    (fun a _ _ => sq_nonneg _)
  rw [Finset.sum_pair hne, row_norm hr] at h
  linarith [hk j]

theorem match_columns {R : Mat} (hr : SO R) (small : loss R < 1/2) :
    ∃ g : Mat, G3 g ∧ 3 - (Rᵀ*g).trace ≤ 3 * loss R := by
  choose k hk using dominant hr
  let σ := Equiv.ofBijective k (Finite.injective_iff_bijective.mp (distinct_rows hr small hk))
  let s := fun j => if 0 ≤ R (σ j) j then (1:ℝ) else -1
  let g : Mat := Matrix.of fun i j => if i = σ j then s j else 0
  have gs (i j : Axis) : g i j = if i = σ j then s j else 0 := rfl
  have ss (j : Axis) : s j ^ 2 = 1 := by unfold s; split <;> norm_num
  have go : gᵀ * g = 1 := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.mul_apply,gs,← pow_two,ss]
    · simp [Matrix.mul_apply,gs,ite_mul,hij,Ne.symm hij]
  have ht (j : Axis) : 1 - loss R ≤ (Rᵀ*g) j j := by
    have ex : (Rᵀ*g) j j = R (σ j) j * s j := by simp [Matrix.mul_apply,gs,mul_ite]
    rw [ex]
    have hx : 1 - loss R ≤ R (σ j) j ^ 2 := hk j
    refine hx.trans ?_
    have hy := entry_sq hr (σ j) j
    unfold s
    split
    · rw [sq]; exact mul_le_mul_of_nonneg_left (entry_upper hr _ _) (by assumption)
    · have h : -1 ≤ R (σ j) j := by nlinarith
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h)
        (le_of_not_ge (by assumption : ¬ 0 ≤ R (σ j) j))]
  have ht' := Finset.sum_le_sum (s := Finset.univ) fun i _ => ht i
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card Axis = 3 by decide,nsmul_eq_mul] at ht'
  norm_num only [Nat.cast_ofNat] at ht'
  change 3 * (1 - loss R) ≤ (Rᵀ*g).trace at ht'
  have ro : (Rᵀ*g)ᵀ * (Rᵀ*g) = 1 := by
    rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc R,ortho' hr,one_mul,go]
  have gd := near_proper ro (by linarith)
  rw [Matrix.det_mul,Matrix.det_transpose,det_one hr,one_mul] at gd
  exact ⟨g,⟨gd,σ,s,ss,gs⟩,by linarith⟩


end CrystalLean.Comparison
end
