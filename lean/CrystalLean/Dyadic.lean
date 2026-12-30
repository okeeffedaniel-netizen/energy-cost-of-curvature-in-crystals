module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Part I §6, the Read–Shockley cost in Theorem 6.4(a)
We compute the infinite sum from Lemma 6.3 and transfer both scalar estimates.
The geometric constructions giving the initial inequalities for J are hypotheses.
-/

noncomputable section
namespace CrystalLean.Dyadic
open Real

def cost (x : ℝ) : ℝ := x * log (exp 1 * π / x)

@[simp] theorem cost_zero : cost 0 = 0 := by simp [cost]

theorem log_lower {x : ℝ} (hx : 0 < x) (hb : x ≤ π) : 1 ≤ log (exp 1 * π / x) := by
  have h : exp 1 ≤ exp 1 * π / x := by
    rw [le_div_iff₀ hx]
    exact mul_le_mul_of_nonneg_left hb (exp_pos _).le
  simpa using Real.log_le_log (exp_pos _) h

theorem scale_up {a t : ℝ} (ht : 0 ≤ t) (ha : 1 ≤ a) : cost (a*t) ≤ a * cost t := by
  rcases ht.eq_or_lt with ht | ht
  · subst t
    simp
  have h : t ≤ a*t := le_mul_of_one_le_left ht.le ha
  have hp := ht.trans_le h
  unfold cost
  rw [← mul_assoc a t]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    (div_le_div_of_nonneg_left (by positivity) ht h)) hp.le

theorem scale_down {a t : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : a ≤ 1) :
    a * cost t ≤ cost (a*t) := by
  rcases ht.eq_or_lt with ht | ht
  · subst t
    simp
  rcases ha.eq_or_lt with h | h
  · subst a
    simp
  have he : a*t ≤ t := mul_le_of_le_one_left ht.le hb
  unfold cost
  rw [← mul_assoc a t]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    (div_le_div_of_nonneg_left (by positivity) (by positivity) he)) (by positivity)

private lemma geom : HasSum (fun n : ℕ => (1/2 : ℝ)^n) 2 := by
  have h := hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

private lemma weighted : HasSum (fun n : ℕ => (n:ℝ)*(1/2 : ℝ)^n) 2 := by
  have h := hasSum_coe_mul_geometric_of_norm_lt_one (show ‖(1/2:ℝ)‖ < 1 by norm_num)
  norm_num at h ⊢
  exact h

theorem cost_term {q : ℝ} (hq : 0 < q) (k : ℕ) :
    2^k * cost (q / 4^k) = cost q * (1/2)^k + (q * log 4) * ((k:ℝ) * (1/2)^k) := by
  have hlog : log (exp 1 * π / (q / 4^k)) = log (exp 1 * π / q) + (k:ℝ) * log 4 := by
    rw [show exp 1 * π / (q / 4^k) = (exp 1 * π / q) * 4^k by rw [div_div_eq_mul_div]; ring,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hp : (2:ℝ)^k * (q / 4^k) = q * (1/2)^k := by
    rw [show (2:ℝ)^k * (q / 4^k) = q * (2^k/4^k) by ring, ← div_pow,
      show (2:ℝ)/4 = 1/2 by norm_num]
  unfold cost
  rw [hlog, ← mul_assoc, hp]
  ring

theorem series {q : ℝ} (hq : 0 ≤ q) :
    HasSum (fun k : ℕ => 2^k * cost (q / 4^k)) (2*cost q + 2*q*log 4) := by
  rcases hq.eq_or_lt with h | h
  · subst q
    simp
  have hs := (geom.mul_left (cost q)).add (weighted.mul_left (q*log 4))
  simp only [cost_term h]
  rw [show 2*cost q + 2*q*log 4 = cost q*2 + q*log 4*2 by ring]
  exact hs

theorem clipped_series {q : ℝ} (hq : 0 ≤ q) (hb : q ≤ π) :
    HasSum (fun k : ℕ => 2^k * cost (min π (q/4^k))) (2*cost q + 2*q*log 4) := by
  have h (k : ℕ) : min π (q/4^k) = q/4^k :=
    min_eq_right ((div_le_self hq (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4))).trans hb)
  simp only [h]
  exact series hq

theorem series_bound {q : ℝ} (hq : 0 < q) (hp : q ≤ π) :
    (∑' k : ℕ, 2^k * cost (min π (q/4^k))) ≤ (2+2*log 4)*cost q := by
  have hg : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hb : q ≤ cost q := le_mul_of_one_le_right hq.le (log_lower hq hp)
  rw [(clipped_series hq.le hp).tsum_eq]
  linarith only [mul_le_mul_of_nonneg_right hb hg]

/-- Upper bound with the prefactor A and angle constant C separated. -/
theorem upper {J A C κ r : ℝ} {d : ℕ} (hd : 1 ≤ d) (hr : 0 < r) (hk : 0 < κ)
    (hA : 0 ≤ A) (hC : 1 ≤ C) (hp : C * (κ*r^2) ≤ π)
    (hJ : J ≤ A*r^(d-1) * ∑' k : ℕ, 2^k * cost (min π (C*(κ*r^2)/4^k))) :
    J ≤ A*(2+2*log 4)*C*κ*r^(d+1)*log (exp 1*π/(κ*r^2)) := by
  have hpow : r^(d-1) * r^2 = r^(d+1) := by rw [← pow_add, show d-1+2=d+1 by omega]
  have hg : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hc : 0 < C := by linarith
  calc
    J ≤ _ := hJ
    _ ≤ A*r^(d-1)*((2+2*log 4)*(C*cost (κ*r^2))) :=
      mul_le_mul_of_nonneg_left ((series_bound (by positivity) hp).trans
        (mul_le_mul_of_nonneg_left (scale_up (by positivity) hC) (by positivity))) (by positivity)
    _ = _ := by rw [← hpow]; unfold cost; ring

/-- Lower bound following the one-scale estimate. -/
theorem lower {J c κ r : ℝ} {d : ℕ} (hd : 1 ≤ d) (hr : 0 < r) (hk : 0 < κ)
    (hc : 0 ≤ c) (hb : c ≤ 1) (hJ : c*r^(d-1)*cost (c*(κ*r^2)) ≤ J) :
    c^2*κ*r^(d+1)*log (exp 1*π/(κ*r^2)) ≤ J := by
  have hpow : r^(d-1) * r^2 = r^(d+1) := by rw [← pow_add, show d-1+2=d+1 by omega]
  calc
    _ = c*r^(d-1)*(c*cost (κ*r^2)) := by rw [← hpow]; unfold cost; ring
    _ ≤ c*r^(d-1)*cost (c*(κ*r^2)) :=
      mul_le_mul_of_nonneg_left (scale_down (by positivity) hc hb) (by positivity)
    _ ≤ J := hJ

/-- Removing the apparent singularity also gives a convenient formula at zero. -/
theorem cost_eq (x : ℝ) : cost x = x * log (exp 1 * π) - x * log x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [cost, Real.log_div (by positivity) hx, mul_sub]

theorem continuous_cost : Continuous cost := by
  rw [show cost = fun x => x * log (exp 1 * π) - x * log x by funext x; exact cost_eq x]
  exact (continuous_id.mul continuous_const).sub Real.continuous_mul_log

theorem concave_cost : ConcaveOn ℝ (Set.Icc 0 π) cost := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := Real.convexOn_mul_log.2 (show x ∈ Set.Ici (0:ℝ) from hx.1)
    (show y ∈ Set.Ici (0:ℝ) from hy.1) ha hb hab
  simp only [cost_eq, smul_eq_mul] at h ⊢
  linarith only [h]

theorem monotone_cost : MonotoneOn cost (Set.Icc 0 π) := by
  intro x hx y hy hxy
  rcases hx.1.eq_or_lt with h | h
  · subst x
    rw [cost_zero]
    rcases hy.1.eq_or_lt with hy' | hy'
    · simp [← hy']
    exact mul_nonneg hy'.le (zero_le_one.trans (log_lower hy' hy.2))
  have h' := h.trans_le hxy
  have ht := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos h' h)) h.le
  rw [Real.log_div h'.ne' h.ne', mul_sub x (y / x), mul_div_cancel₀ _ h.ne'] at ht
  have hl := mul_le_mul_of_nonneg_left (log_lower h' hy.2) (sub_nonneg.mpr hxy)
  rw [Real.log_div (by positivity) h'.ne'] at hl
  rw [cost_eq, cost_eq]
  linarith only [ht, hl]

/-- The divergence argument of 6.4(b), once the packing lower bound B/ρ
holds for all sufficiently small ρ. Here M is any proposed finite area. -/
theorem no_finite_area {B R M : ℝ} (hB : 0 < B) (hR : 0 < R)
    (hM : 0 ≤ M) (hpack : ∀ ρ : ℝ, 0 < ρ → ρ < R → B / ρ ≤ M) : False := by
  let ρ := min (R/2) (B/(M+1))
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hl : ρ < R := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hu : ρ ≤ B/(M+1) := min_le_right _ _
  have h := (le_div_iff₀ (by positivity : 0 < M+1)).mp hu
  have h' := (div_le_iff₀ hρ).mp (hpack ρ hρ hl)
  linarith

end CrystalLean.Dyadic
