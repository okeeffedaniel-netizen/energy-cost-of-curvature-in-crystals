module
public import CrystalLean.Valence
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
@[expose] public section

set_option autoImplicit false
namespace CrystalLean.Classification.Polytope

/-! # Counting the turns of a vertex link
A turn records the squared length of the primitive axis and the angular
deficit in units of π/6. The three fibre bounds and area identity are
geometric inputs. The conclusions retain the indexing of the rays. -/

abbrev Turn := Fin 6

def sq : Turn → ℤ := ![1,1,1,2,3,3]
def units : Turn → ℕ := ![3,6,9,6,4,8]
def fourfold : Turn → ℕ := ![3,2,1,0,0,0]
def twofold : Turn → ℕ := ![0,0,0,1,0,0]
def threefold : Turn → ℕ := ![0,0,0,0,2,1]

structure LinkCount {n : ℕ} (t : Fin n → Turn) : Prop where
  data : ∃ degree : ℕ, 0 < degree ∧ degree + ∑ i, units (t i) = 24 ∧
    (∑ i, fourfold (t i)) ≤ degree ∧ (∑ i, twofold (t i)) ≤ degree ∧
    (∑ i, threefold (t i)) ≤ degree

namespace LinkCount

variable {n : ℕ} {t : Fin n → Turn}

theorem reorder (H : LinkCount t) (e : Equiv.Perm (Fin n)) : LinkCount (t ∘ e) := by
  obtain ⟨d, hp, ha, h₄, h₂, h₃⟩ := H.data
  have he (a : Turn → ℕ) : ∑ i, a ((t ∘ e) i) = ∑ i, a (t i) :=
    Equiv.sum_comp e (fun i => a (t i))
  exact ⟨⟨d, hp, by rw [he, ha], by rw [he]; exact h₄, by rw [he]; exact h₂,
    by rw [he]; exact h₃⟩⟩

def count (t : Fin n → Turn) (j : Turn) : ℕ := ∑ i, if t i = j then 1 else 0

theorem weighted (t : Fin n → Turn) (a : Turn → ℕ) :
    ∑ i, a (t i) = a 0 * count t 0 + a 1 * count t 1 + a 2 * count t 2 +
      a 3 * count t 3 + a 4 * count t 4 + a 5 * count t 5 := by
  simp only [count, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  generalize t i = j
  fin_cases j <;> simp

theorem alternatives (H : LinkCount t) (hn : 4 ≤ n) :
    n = 4 ∨ (n = 5 ∧ count t 0 = 2 ∧ count t 1 = 0 ∧ count t 2 = 0 ∧
      count t 3 = 0 ∧ count t 4 = 3 ∧ count t 5 = 0) := by
  obtain ⟨d, hp, ha, h₄, h₂, h₃⟩ := H.data
  have hsize := weighted t (fun _ => 1)
  simp at hsize
  rw [weighted t units] at ha
  rw [weighted t fourfold] at h₄
  rw [weighted t twofold] at h₂
  rw [weighted t threefold] at h₃
  simp [units, fourfold, twofold, threefold] at ha h₄ h₂ h₃
  rcases Valence.ray_counts _ _ _ _ _ _ n d hsize hn (by omega) hp h₄ h₂ h₃ with
    h | ⟨k, a, b, c, e, f, g, _⟩
  · exact Or.inl h
  · exact Or.inr ⟨k, a, b, c, e, f, g⟩

theorem cases (H : LinkCount t) (hn : 4 ≤ n) : n = 4 ∨ n = 5 :=
  (H.alternatives hn).imp_right And.left

theorem present (t : Fin n → Turn) (i : Fin n) : 0 < count t (t i) := by
  unfold count
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, Finset.mem_univ _, by simp⟩

theorem five {t : Fin 5 → Turn} (H : LinkCount t) (hs : Monotone t) :
    t = ![0,0,4,4,4] := by
  obtain ⟨_, h₀, h₁, h₂, h₃, _, h₅⟩ := (H.alternatives (by decide)).resolve_left (by decide)
  have choice (i : Fin 5) : t i = 0 ∨ t i = 4 := by
    have hp := present t i
    generalize t i = j at hp ⊢
    fin_cases j
    · exact Or.inl rfl
    · exact False.elim (Nat.ne_of_gt hp h₁)
    · exact False.elim (Nat.ne_of_gt hp h₂)
    · exact False.elim (Nat.ne_of_gt hp h₃)
    · exact Or.inr rfl
    · exact False.elim (Nat.ne_of_gt hp h₅)
  simp only [count, Fin.sum_univ_succ] at h₀
  simp at h₀
  have down (i j : Fin 5) (hij : i ≤ j) (hj : t j = 0) : t i = 0 :=
    le_antisymm ((hs hij).trans_eq hj) (Fin.zero_le _)
  have first : t 1 = 0 := by
    by_contra h
    have hn (i : Fin 5) (hi : 1 ≤ i) : t i ≠ 0 := fun he => h (down _ _ hi he)
    simp [h, hn 2 (by decide), hn 3 (by decide), hn 4 (by decide)] at h₀
    split at h₀ <;> contradiction
  have start := down 0 1 (by decide) first
  have second : t 2 ≠ 0 := by
    intro h
    simp [start, first, h] at h₀
    omega
  have tail (i : Fin 5) (hi : 2 ≤ i) : t i = 4 :=
    (choice i).resolve_left (fun he => second (down _ _ hi he))
  funext i
  fin_cases i
  · exact start
  · exact first
  · exact tail 2 (by decide)
  · exact tail 3 (by decide)
  · exact tail 4 (by decide)

end LinkCount
end CrystalLean.Classification.Polytope
