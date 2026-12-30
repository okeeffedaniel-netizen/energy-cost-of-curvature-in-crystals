module
public import CrystalLean.GramRecognition
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace
open Set

open CrystalLean.Census CornerCases Real

def CornerCases.Label.deficit : Label → ℝ
  | .A => π/2
  | .B => π
  | .C => 2*π/3

namespace SimpleVertex

def label (M : Gram) (i : Fin 4) : Label :=
  if entries M i i = 1 then .A else if entries M i i = 2 then .B else .C

def count : Label → ℕ
  | .A => 3
  | .B => 6
  | .C => 4

theorem count_mul (k : Label) : (count k : ℝ) * (π/6) = k.deficit := by
  cases k <;> norm_num [count, Label.deficit] <;> ring

theorem ticks_eq {M : Gram} (h : Form M) :
    ∀ i, ticks M i = count (label M i) := by
  rcases h with rfl|rfl|rfl <;> decide +kernel

def kind (M : Gram) (i j : Fin 4) : Kind :=
  if entries M i j = 0 then .right else
  match entries M i i * entries M j j with
  | 2 => .quarter
  | 3 => .alpha
  | 4 => .third
  | _ => .gamma

instance fitsDec (i j : Label) (k : Kind) : Decidable (Fits i j k) := by
  cases i <;> cases j <;> cases k <;>
    first | exact isTrue (by constructor) | exact isFalse (by intro h; cases h)

def weight : Kind → ℤ
  | .right => 0
  | .quarter => 2
  | .alpha => 3
  | .third => 4
  | .gamma => 9

def compatibleEntry (k : Kind) (d e f : ℤ) : Prop :=
  (k = .right ∧ d = 0) ∨ (k ≠ .right ∧ d = 1 ∧ e * f = weight k)

instance entryDec (k : Kind) (d e f : ℤ) : Decidable (compatibleEntry k d e f) := by
  unfold compatibleEntry
  infer_instance

def rowTest (M : Gram) (i j : Fin 4) : Prop := i ≠ j →
    Fits (label M i) (label M j) (kind M i j) ∧
    (kind M i j = .quarter → M = simplex) ∧
    (kind M i j = .right → M ≠ simplex) ∧
    compatibleEntry (kind M i j) (entries M i j) (entries M i i) (entries M j j)

instance rowDec (M : Gram) (i j : Fin 4) : Decidable (rowTest M i j) := by
  unfold rowTest
  infer_instance

set_option maxHeartbeats 1500000 in
theorem table {M : Gram} (h : Form M) : ∀ i j, rowTest M i j := by
  rcases h with rfl|rfl|rfl <;> decide +kernel

theorem cosine_weight {k : Kind} (h : k ≠ .right) :
    k.cosine * √(weight k : ℝ) = 1 := by
  cases k
  · norm_num [Kind.cosine, weight]
  · rw [show (weight .third : ℝ) = 2 ^ 2 by norm_num [weight],
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    norm_num [Kind.cosine]
  · contradiction
  · norm_num [Kind.cosine, weight]
  · rw [show (weight .gamma : ℝ) = 3 ^ 2 by norm_num [weight],
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3)]
    norm_num [Kind.cosine]

theorem inner_kind {M : Gram} {r : Fin 4 → E} (h : Form M) (hr : Realizes M r)
    {i j : Fin 4} (hne : i ≠ j) :
    ⟪r i,r j⟫ = (kind M i j).cosine * ‖r i‖ * ‖r j‖ := by
  rw [hr]
  rcases (table h i j hne).2.2.2 with ⟨hk,he⟩|⟨hk,he,hw⟩
  · simp [hk,he,Kind.cosine]
  have sq (t : Fin 4) : ‖r t‖ ^ 2 = (entries M t t : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, hr]
  have sq' : (‖r i‖ * ‖r j‖)^2 = (weight (kind M i j) : ℝ) := by
    rw [mul_pow,sq,sq,← Int.cast_mul,hw]
  rw [he, Int.cast_one, mul_assoc, ← Real.sqrt_sq (by positivity : 0 ≤ ‖r i‖ * ‖r j‖),
    sq',cosine_weight hk]

end SimpleVertex

end CrystalLean.Classification
end

