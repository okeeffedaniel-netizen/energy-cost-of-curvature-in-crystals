module
public import CrystalLean.ShellMinimum
public import CrystalLean.CubeShell
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section
/-! A volume-one competitor of area at most eight suffices for feasibility
at the four-cube threshold, including equality. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace


theorem surface_pos {K : Body} (hc : Convex ℝ (K : Set V))
    (h₀ : (0:V) ∈ (K : Set V)) (hv : 0 < volume (K : Set V)) :
    0 < surface (K : Set V) := by
  obtain ⟨x,hx,hd⟩ := exists_nonsingular_columns hv
  by_contra! h
  have he : surface (K : Set V) = ENNReal.ofReal 0 := le_bot_iff.mp h |>.trans ENNReal.ofReal_zero.symm
  have hminor := minor_bound (by norm_num : (0:ℝ) ≤ 0) K.isCompact hc h₀ he hx
  simp only [mul_zero,zero_div] at hminor
  have hm : columns x = 0 := by
    ext i j
    have h := matrix_entry_bound (columns x) (B := 0) le_rfl hminor i j
    have hpos := sq_pos_of_ne_zero hd
    by_contra hn
    have hp := mul_pos hpos (abs_pos.mpr (show (columns x) i j ≠ 0 from hn))
    norm_num at h
    exact hp.not_ge h
  exact hd (by rw [hm,Matrix.det_zero])

theorem dilation_numerical {A b : ℝ} (hA : 0 < A) (hb : 0 < b) (hu : b ≤ 8) :
    ∃ t : ℝ, 0 < t ∧ t ^ 3 * b = A ∧ A ^ (4/3 : ℝ) / 16 ≤ t ^ 4 := by
  let t := (A/b) ^ (1/3 : ℝ)
  have ht : 0 < t := by unfold t; positivity
  have he : t ^ 3 = A/b := by
    unfold t
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  refine ⟨t,ht,(eq_div_iff hb.ne').mp he,?_⟩
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3:ℕ) ≠ 0),
      div_pow,← Real.rpow_mul_natCast hA.le,show (t ^ 4)^3 = (t ^ 3)^4 by ring,he]
  norm_num [Real.rpow_ofNat]
  have h := pow_le_pow_left₀ hb.le hu 4
  rw [div_pow]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by norm_num at h; exact h)

theorem threshold_feasible {A v : ℝ} (hA : 0 < A) (hv : v ≤ A ^ (4/3:ℝ) / 16) :
    ∃ K : Body, admissible A v K := by
  obtain ⟨K,hc,h₀,hvol,hu⟩ := unit_cube
  have hp := surface_pos hc h₀ (by rw [hvol]; norm_num)
  let b := (surface (K : Set V)).toReal
  have hf : surface (K : Set V) ≠ ⊤ := (hu.trans_lt (by norm_num)).ne
  have hb : 0 < b := ENNReal.toReal_pos hp.ne' hf
  have hu' : b ≤ 8 := by simpa using ENNReal.toReal_mono (by norm_num) hu
  obtain ⟨t,ht,he,hlt⟩ := dilation_numerical hA hb hu'
  refine ⟨dilate 0 t K, hc.affine_image (AffineMap.homothety 0 t),?_,?_⟩
  · rw [volume_scale _ _ _ ht,hvol,mul_one,← ENNReal.ofReal_pow ht.le]
    exact ENNReal.ofReal_le_ofReal (hv.trans hlt)
  · rw [dilate_coe,surface_scale _ _ ht,← he,ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow ht.le,ENNReal.ofReal_toReal hf]

theorem threshold_minimum {A v s : ℝ} {N : ℕ} (hA : 0 < A) (hv : 0 < v)
    (hl : v ≤ A ^ (4/3:ℝ) / 16) (hs : 0 < s) (hN : 2 ≤ N) :
    ∃ K ∈ normalized A v, ∃ X : Finset V, X.card = N ∧
      (X : Set V) ⊆ frontier (K : Set V) ∧ setEnergy s X = sInf (costs A v s N) :=
  lemma22_4 hA hv hs hN (threshold_feasible hA hl)

end CrystalLean.Shell
end
