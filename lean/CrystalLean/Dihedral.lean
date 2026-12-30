module
public import CrystalLean.GramCases
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
@[expose] public section

/-!
§10.3. Why the integer angular test accepts every allowed deficit.
A pair of integers represents X + i √d Y. A dihedral angle is specified
by its two polar coordinates with a positive common scale.
-/
set_option autoImplicit false
namespace CrystalLean.Census
open Real
noncomputable section

def Polar (d : ℤ) (z : ℤ × ℤ) (t : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ (z.1 : ℝ) = r * cos t ∧ √(d : ℝ) * z.2 = r * sin t

theorem Polar.mul {d : ℤ} {p q : ℤ × ℤ} {u v : ℝ} (hd : 0 ≤ d)
    (hp : Polar d p u) (hq : Polar d q v) : Polar d (cmul d p q) (u+v) := by
  obtain ⟨a,ha,px,py⟩ := hp
  obtain ⟨b,hb,qx,qy⟩ := hq
  refine ⟨a*b,mul_pos ha hb,?_,?_⟩
  · simp only [cmul,Int.cast_sub,Int.cast_mul,cos_add]
    have e : (d : ℝ) * p.2 * q.2 = (a * sin u) * (b * sin v) := by
      rw [← py,← qy]
      have s := sq_sqrt (show (0:ℝ) ≤ d by exact_mod_cast hd)
      linear_combination -(p.2 : ℝ) * q.2 * s
    rw [px,qx,e]
    ring
  · simp only [cmul,Int.cast_add,Int.cast_mul,sin_add]
    rw [px,qx]
    linear_combination (a * cos u) * qy + (b * cos v) * py

/-- N3 expressed as real angles in radians. -/
def Allowed (d : ℤ) (β : ℝ) : Prop :=
    (d = 1 ∧ β = π/2) ∨ (d = 1 ∧ β = 3*π/2) ∨
    ((d = 1 ∨ d = 2) ∧ β = π) ∨
    (d = 3 ∧ β = 2*π/3) ∨ (d = 3 ∧ β = 4*π/3)

def decode (d : ℤ) (p : ℤ × ℤ) : ℕ :=
  let a := p.1
  let b := p.2
  if d = 1 ∧ a = 0 ∧ b < 0 then 3 else
  if d = 1 ∧ a = 0 ∧ 0 < b then 9 else
  if d ≤ 2 ∧ b = 0 ∧ a < 0 then 6 else
  if d = 3 ∧ a < 0 ∧ b = a then 4 else
  if d = 3 ∧ a < 0 ∧ b = -a then 8 else 0

theorem decode_angle {d : ℤ} {p : ℤ × ℤ} {β : ℝ}
    (h : Allowed d β) (hp : Polar d p (2*π-β)) :
    decode d p ≠ 0 ∧ (decode d p : ℝ) * (π/6) = β := by
  obtain ⟨r,hr,hx,hy⟩ := hp
  rw [cos_two_pi_sub] at hx
  rw [sin_two_pi_sub] at hy
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨hd,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp only [cos_pi_div_two, mul_zero] at hx
    simp only [Int.cast_one,sqrt_one,one_mul,sin_pi_div_two,mul_neg_one] at hy
    have hx' : p.1 = 0 := by exact_mod_cast hx
    have hy' : p.2 < 0 := by exact_mod_cast (show (p.2 : ℝ) < 0 by linarith)
    simp [decode,hx',hy']
    ring
  · rw [show 3*π/2 = 2*π-π/2 by ring,cos_two_pi_sub,cos_pi_div_two,mul_zero] at hx
    rw [show 3*π/2 = 2*π-π/2 by ring,sin_two_pi_sub,sin_pi_div_two] at hy
    simp only [Int.cast_one,sqrt_one,one_mul,neg_neg,mul_one] at hy
    have hx' : p.1 = 0 := by exact_mod_cast hx
    have hy' : 0 < p.2 := by exact_mod_cast (show (0:ℝ) < p.2 by linarith)
    simp [decode,hx',hy',hy'.not_gt]
    ring
  · have hpos : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    simp only [cos_pi,mul_neg_one] at hx
    simp only [sin_pi,neg_zero,mul_zero] at hy
    have hx' : p.1 < 0 := by exact_mod_cast (show (p.1 : ℝ) < 0 by linarith)
    have hy' : p.2 = 0 := by exact_mod_cast (mul_eq_zero.mp hy).resolve_left (sqrt_pos.2 hpos).ne'
    simp [decode,hy',hx',show d ≤ 2 by omega]
    ring
  · rw [show 2*π/3 = π-π/3 by ring,cos_pi_sub,cos_pi_div_three] at hx
    rw [show 2*π/3 = π-π/3 by ring,sin_pi_sub,sin_pi_div_three] at hy
    norm_num at hy
    have hx' : p.1 < 0 := by exact_mod_cast (show (p.1 : ℝ) < 0 by linarith)
    have hy' : p.2 = p.1 := by
      have e : √3 * (p.2:ℝ) = √3 * p.1 := by linear_combination hy - √3 * hx
      exact_mod_cast mul_left_cancel₀ (show √(3:ℝ) ≠ 0 by positivity) e
    norm_num [decode,hy',hx']
    ring
  · rw [show 4*π/3 = 2*π-(π-π/3) by ring,cos_two_pi_sub,cos_pi_sub,cos_pi_div_three] at hx
    rw [show 4*π/3 = 2*π-(π-π/3) by ring,sin_two_pi_sub,sin_pi_sub,sin_pi_div_three] at hy
    norm_num at hy
    have hx' : p.1 < 0 := by exact_mod_cast (show (p.1 : ℝ) < 0 by linarith)
    have hy' : p.2 = -p.1 := by
      have e : √3 * (p.2:ℝ) = √3 * -(p.1:ℝ) := by linear_combination hy + √3 * hx
      exact_mod_cast mul_left_cancel₀ (show √(3:ℝ) ≠ 0 by positivity) e
    norm_num [decode,show p.2 ≠ p.1 by omega,hy',hx',show -p.1 ≠ p.1 by omega]
    ring

theorem defect_of_angles {d x y z u v w r s t : ℤ} {A B C : ℝ}
    (h₁ : Polar d (d*u-x*y,r) A) (h₂ : Polar d (d*v-x*z,s) B)
    (h₃ : Polar d (d*w-y*z,t) C) (h : Allowed d (2*π-(A+B+C))) :
    defect d x y z u v w r s t ≠ 0 ∧
      (defect d x y z u v w r s t : ℝ) * (π/6) = 2*π-(A+B+C) := by
  have hd : 0 ≤ d := by unfold Allowed at h; rcases h with h|h|h|h|h <;> omega
  have p := Polar.mul hd (Polar.mul hd h₁ h₂) h₃
  apply decode_angle h
  rw [sub_sub_cancel]
  exact p

end
end CrystalLean.Census
