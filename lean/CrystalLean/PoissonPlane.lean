module
public import CrystalLean.PoissonSlice
@[expose] public section
/-! Poisson summation on the integer plane. The assumptions are verified
for the triangular change of variables in the application to §48.4. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Poisson
open MeasureTheory Asymptotics Filter Real
open scoped SchwartzMap FourierTransform

theorem poisson_line {a : ℝ → ℂ} (hc : Continuous a)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, ‖a x‖ ≤ C * w x ^ 2)
    (hs : Summable fun n : ℤ => 𝓕 a n) :
    (∑' n : ℤ, a n) = ∑' n : ℤ, 𝓕 a n := by
  have ho : a =O[cocompact ℝ] w := by
    refine isBigO_iff.mpr ⟨C,Eventually.of_forall fun x => (hb x).trans ?_⟩
    rw [norm_of_nonneg (w_pos x).le]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (w_pos _).le (w_small _) (by decide)) hC
  simpa using Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hc one_lt_two
    (ho.trans w_O) hs 0

theorem swap_tsum {a : ℝ → ℝ → ℂ}
    (h : Summable (fun i : Index => a i.1 i.2)) :
    (∑' i : ℤ, ∑' j : ℤ, a i j) = ∑' j : ℤ, ∑' i : ℤ, a i j :=
  (Summable.tsum_comm (f := fun i j : ℤ => a i j) h).symm

theorem poisson {f g : Grid → ℂ} (hf : Bound f) (hg : Bound g)
    (ht : ∀ u v, 𝓕 (slice f u) v = g (u,v)) :
    (∑' i : Index, f (grid i)) = ∑' i : Index, g (grid i) := by
  have hm := hf.mixed hg ht
  have row (j : ℤ) : (∑' i : ℤ, f (i,j)) = ∑' u : ℤ, slice f u j := by
    obtain ⟨C,hC,hb⟩ := hf.rapid
    have hs : Summable (fun i : ℤ => slice f i j) :=
      hm.comp_injective (i := fun i => (i,j)) (by intro i i' he; exact congrArg Prod.fst he)
    refine poisson_line (a := fun x : ℝ => f (x,j))
      (hf.cont.comp (continuous_id.prodMk continuous_const))
      (mul_nonneg hC (sq_nonneg (w j))) (fun x => ?_) hs
    exact (hb x j).trans_eq (by ring)
  have col (u : ℤ) : (∑' j : ℤ, slice f u j) = ∑' v : ℤ, g (u,v) := by
    obtain ⟨D,hD,hd⟩ := hf.slice_estimate
    have hs : Summable (fun v : ℤ => 𝓕 (slice f u) v) := by
      simp_rw [ht]
      exact hg.summable.prod_factor u
    simpa only [ht] using poisson_line (hf.slice_continuous u) hD (hd u) hs
  rw [hf.summable.tsum_prod,hg.summable.tsum_prod]
  change (∑' i : ℤ, ∑' j : ℤ, f (i,j)) = ∑' u : ℤ, ∑' v : ℤ, g (u,v)
  rw [swap_tsum (a := fun x y => f (x,y)) hf.summable]
  simp_rw [row]
  rw [← swap_tsum (a := slice f) hm]
  simp_rw [col]

end CrystalLean.Poisson
end
