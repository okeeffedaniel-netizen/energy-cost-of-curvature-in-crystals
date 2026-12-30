module
public import CrystalLean.PureJump
public import CrystalLean.Dyadic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
@[expose] public section

/-! §6.2. The loop estimate for continuous concave costs.
A chord lower bound on [0,q] and a split at q avoid assuming that
the sum of the interface costs is finite. The conclusion is in ℝ≥0∞. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.LoopCost
open Real Set MeasureTheory CrystalLean.Angular CrystalLean.Comparison
open scoped ENNReal

structure Gauge (f : ℝ → ℝ) : Prop where
  concave : ConcaveOn ℝ (Icc 0 π) f
  mono : MonotoneOn f (Icc 0 π)
  zero : f 0 = 0

theorem shockley : Gauge Dyadic.cost :=
  ⟨Dyadic.concave_cost,Dyadic.monotone_cost,Dyadic.cost_zero⟩

variable {f : ℝ → ℝ} {q : ℝ}

theorem Gauge.nonneg (h : Gauge f) (hq : q ∈ Icc 0 π) : 0 ≤ f q :=
  h.zero.ge.trans (h.mono ⟨le_rfl,pi_pos.le⟩ hq hq.1)

theorem Gauge.chord (h : Gauge f) (hq : 0 < q) (hb : q ≤ π) {x : ℝ}
    (lo : 0 ≤ x) (hi : x ≤ q) : (f q / q) * x ≤ f x := by
  have hv : 0 ≤ x / q := div_nonneg lo hq.le
  have hw : 0 ≤ 1 - x/q := sub_nonneg.mpr ((div_le_one hq).mpr hi)
  have h' := h.concave.2 (show q ∈ Icc 0 π from ⟨hq.le,hb⟩)
    (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl,pi_pos.le⟩) hv hw (by ring)
  simp only [smul_eq_mul,h.zero,mul_zero,add_zero,div_mul_cancel₀ _ hq.ne'] at h'
  exact (show (f q / q) * x = x/q * f q by ring).le.trans h'

def bill {ι : Type*} (f : ℝ → ℝ) (θ : ι → ℝ) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (f (θ i))

theorem total {ι : Type*} (h : Gauge f) (hq : 0 < q) (hb : q ≤ π)
    {θ : ι → ℝ} (bound : ∀ i, θ i ∈ Icc 0 π) (hs : Summable θ)
    (angle : q ≤ ∑' i, θ i) : ENNReal.ofReal (f q) ≤ bill f θ := by
  by_cases big : ∃ i, q ≤ θ i
  · obtain ⟨i,hi⟩ := big
    exact (ENNReal.ofReal_le_ofReal (h.mono ⟨hq.le,hb⟩ (bound i) hi)).trans
      (le_tsum (fun j => ENNReal.ofReal (f (θ j))) i)
  push Not at big
  let c := f q / q
  have hc : 0 ≤ c := div_nonneg (h.nonneg ⟨hq.le,hb⟩) hq.le
  calc
    _ = ENNReal.ofReal (c*q) := by rw [div_mul_cancel₀ _ hq.ne']
    _ ≤ ENNReal.ofReal (c * ∑' i, θ i) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left angle hc)
    _ = ∑' i, ENNReal.ofReal (c * θ i) := by
      rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
        (fun i => mul_nonneg hc (bound i).1) (hs.mul_left c)]
    _ ≤ _ := tsum_le_tsum fun i =>
      ENNReal.ofReal_le_ofReal (h.chord hq hb (bound i).1 (big i).le)

theorem integrated {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (cost : P → ℝ≥0∞) (J : ℝ≥0∞) (d : ℕ)
    (almost : ∀ᵐ p ∂μ, ENNReal.ofReal (f q) ≤ cost p)
    (coarea : (∫⁻ p, cost p ∂μ) ≤ 2^(d-1)*J) :
    μ univ * ENNReal.ofReal (f q) ≤ 2^(d-1)*J := by
  rw [mul_comm,← lintegral_const]
  exact (lintegral_mono_ae almost).trans coarea

open CrystalLean.Spatial in
theorem spatial {ι : Type*} [LinearOrder ι] (h : Gauge f)
    (H Q : Rot) (hq : 0 < q) (lo : q ≤ angle3 (mat H)) (hi : angle3 (mat H) ≤ π/4)
    {pre post : ι → Orientation} (t : Traces (cls Q) (H⁻¹ • cls Q) pre post) :
    ENNReal.ofReal (f q) ≤ bill f (fun i => dist (pre i) (post i)) := by
  obtain ⟨W,P,hw,_,_,e,b⟩ := loop H Q t
  rw [(gap_three (special H) (special Q)).2 hi] at e
  refine total h hq (by linarith [pi_pos]) ?_ (jump_path t W hw).1 (lo.trans (e.trans b))
  intro i
  refine ⟨dist_nonneg,?_⟩
  rw [← (hw i).2,dist_one]
  exact arccos_le_pi _

open CrystalLean.PlanarAction CrystalLean.PlanarRotations in
theorem planar {ι : Type*} [LinearOrder ι] (h : Gauge f)
    (H Q : SO2) (hq : 0 < q) (lo : q ≤ angle H) (hi : angle H ≤ (π/3)/2)
    {pre post : ι → Orbit} (t : Traces (project Q) ((spin H)⁻¹ • project Q) pre post) :
    ENNReal.ofReal (f q) ≤ bill f (fun i => dist (pre i) (post i)) := by
  obtain ⟨W,P,hw,_,_,e,b⟩ := loop H Q t
  rw [(conjugate_gap H Q).2 hi] at e
  refine total h hq (by linarith [pi_pos]) ?_ (jump_path t W hw).1 (lo.trans (e.trans b))
  intro i
  refine ⟨dist_nonneg,?_⟩
  rw [← (hw i).2,phase_dist]
  simp only [Nat.cast_one,div_one]
  exact arccos_le_pi _

end CrystalLean.LoopCost
end
