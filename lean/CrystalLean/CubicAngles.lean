module
public import CrystalLean.CubicCosts
public import CrystalLean.FanMetric
public import CrystalLean.Bridges
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Census.Cubic
open Real CrystalLean.Bridges

/-! # Decoding cubic corner angles
For each of the eight acute or right possibilities the squared cosine
determines the angle. The sign of the projected Gram entry selects that
angle or its supplement. All evaluations are exact in ℝ. -/

variable (L : ℝ →ₗ[ℚ] ℝ) (hp : L π = 180) (ha : L angleA = 52)
include hp ha

set_option maxHeartbeats 900000 in
theorem valid_acute {p d k : ℤ} (h : Valid p d k) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ π/2 ∧ L z = (k : ℝ) ∧
      (p : ℝ)^2 = (d : ℝ) * (cos z)^2 := by
  have pa : 0 ≤ angleA := arccos_nonneg _
  have ua : angleA ≤ π/2 := arccos_le_pi_div_two.mpr (by positivity)
  have la : π/2 ≤ 2*angleA := by
    by_contra! hlt
    have hnn := cos_nonneg_of_neg_pi_div_two_le_of_le
      (show -(π/2) ≤ 2*angleA by linarith [pi_pos]) hlt.le
    rw [double_angle] at hnn
    norm_num at hnn
  have h₂ : L (π/2) = 90 := by
    have e := congrArg L (show π/2 + π/2 = π by ring)
    rw [map_add, hp] at e
    linarith
  have h₃ : L (π/3) = 60 := by
    have e := congrArg L (show π/3 + π/3 + π/3 = π by ring)
    rw [map_add, map_add, hp] at e
    linarith
  have h₄ : L (π/4) = 45 := by
    have e := congrArg L (show π/4 + π/4 = π/2 by ring)
    rw [map_add, h₂] at e
    linarith
  have h₆ : L (π/6) = 30 := by
    have e := congrArg L (show π/6 + π/6 = π/3 by ring)
    rw [map_add, h₃] at e
    linarith
  have ca : (cos angleA)^2 = 1/3 := by
    have hcos := double_angle
    rw [cos_two_mul] at hcos
    linarith
  rcases h.2 with ⟨rfl,rfl⟩ | ⟨rfl,e⟩ | ⟨rfl,e⟩ | ⟨rfl,e⟩ | ⟨rfl,e⟩ |
    ⟨rfl,e⟩ | ⟨rfl,e⟩ | ⟨rfl,e⟩
  · exact ⟨π/2, by positivity, le_rfl, by norm_num [h₂], by simp⟩
  · refine ⟨π/4, by positivity, by linarith [pi_pos], by norm_num [h₄], ?_⟩
    have hc : (cos (π/4))^2 = 1/2 := by
      rw [cos_pi_div_four, div_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    rw [hc]
    have er : 2*(p:ℝ)*p = d := by exact_mod_cast e
    linarith
  · refine ⟨π/6, by positivity, by linarith [pi_pos], by norm_num [h₆], ?_⟩
    have hc : (cos (π/6))^2 = 3/4 := by
      rw [cos_pi_div_six, div_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      norm_num
    rw [hc]
    have er : 4*(p:ℝ)*p = 3*d := by exact_mod_cast e
    linarith
  · refine ⟨π/3, by positivity, by linarith [pi_pos], by norm_num [h₃], ?_⟩
    rw [cos_pi_div_three]
    have er : 4*(p:ℝ)*p = d := by exact_mod_cast e
    linarith
  · refine ⟨angleA, pa, ua, by norm_num [ha], ?_⟩
    rw [ca]
    have er : 3*(p:ℝ)*p = d := by exact_mod_cast e
    linarith
  · refine ⟨π/2 - angleA, by linarith, by linarith, ?_, ?_⟩
    · norm_num [map_sub, h₂, ha]
    have hs : (sin angleA)^2 = 2/3 := by linarith [sin_sq_add_cos_sq angleA]
    rw [cos_pi_div_two_sub, hs]
    have er : 3*(p:ℝ)*p = 2*d := by exact_mod_cast e
    linarith
  · refine ⟨π - 2*angleA, by linarith, by linarith, ?_, ?_⟩
    · rw [map_sub, two_mul, map_add, hp, ha]
      norm_num
    rw [cos_pi_sub, double_angle]
    have er : 9*(p:ℝ)*p = d := by exact_mod_cast e
    linarith
  · refine ⟨2*angleA - π/2, by linarith, by linarith, ?_, ?_⟩
    · rw [map_sub, two_mul, map_add, h₂, ha]
      norm_num
    have hs : (sin (2*angleA))^2 = 8/9 := by
      have hh := sin_sq_add_cos_sq (2*angleA)
      rw [double_angle] at hh
      linarith
    rw [cos_sub_pi_div_two, hs]
    have er : 9*(p:ℝ)*p = 8*d := by exact_mod_cast e
    linarith

theorem decode {p d : ℤ} (h : Valid p d (acute p d)) {A : ℝ}
    (h₁ : 0 ≤ A) (h₂ : A ≤ π) (he : (p:ℝ) = √(d:ℝ) * cos A) :
    L A = (degrees p d : ℝ) := by
  obtain ⟨z,hz₀,hz₁,hz,hsq⟩ := valid_acute L hp ha h
  have hd : 0 < (d:ℝ) := by exact_mod_cast h.1
  have hs : (p:ℝ)^2 = (d:ℝ) * (cos A)^2 := by rw [he, mul_pow, sq_sqrt hd.le]
  have hsq' : (cos A)^2 = (cos z)^2 := mul_left_cancel₀ hd.ne' (hs.symm.trans hsq)
  have hz' := cos_nonneg_of_neg_pi_div_two_le_of_le
    (show -(π/2) ≤ z by linarith [pi_pos]) hz₁
  have hzmem : z ∈ Set.Icc 0 π := ⟨hz₀,by linarith [pi_pos]⟩
  unfold degrees
  split
  · rename_i hn
    have hlt : (p:ℝ) < 0 := by exact_mod_cast hn
    rw [he] at hlt
    have hc : cos A < 0 := by
      by_contra! hu
      exact hlt.not_ge (mul_nonneg (sqrt_nonneg _) hu)
    have heq : A = π - z := by
      apply strictAntiOn_cos.injOn (show A ∈ Set.Icc 0 π from ⟨h₁,h₂⟩)
        (show π-z ∈ Set.Icc 0 π from ⟨by linarith [pi_pos],by linarith⟩)
      rw [cos_pi_sub]
      have heq := (sq_eq_sq₀ (neg_nonneg.mpr hc.le) hz').mp (by rw [neg_sq, hsq'])
      linarith
    rw [heq, map_sub, hp, hz]
    push_cast
    rfl
  · rename_i hn
    have hle : (0:ℝ) ≤ p := by exact_mod_cast le_of_not_gt hn
    rw [he] at hle
    have hc := nonneg_of_mul_nonneg_right hle (sqrt_pos.mpr hd)
    have heq : A = z :=
      strictAntiOn_cos.injOn (show A ∈ Set.Icc 0 π from ⟨h₁,h₂⟩) hzmem
        ((sq_eq_sq₀ hc hz').mp hsq')
    rwa [heq]

theorem eval_corner {a b c x y z : ℤ} {A : ℝ} (hv : Certified a b c x y z)
    (hm : Projected a b c x y z A) : L A = (corner a b c x y z : ℝ) :=
  decode L hp ha hv hm.1 hm.2.1 hm.2.2

end CrystalLean.Census.Cubic
end
