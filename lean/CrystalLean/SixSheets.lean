module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.NormNum
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# Proposition 10.4, the six-sheet monodromy

An elementary rooted classification of the permutation pairs in §10.4.
The two generators and their product have orbit lengths 2, 2 and 3 at
every sheet. These conditions alone force a single alternating hexagon.
-/

namespace CrystalLean.SixSheets
abbrev S := Fin 6
abbrev Perm := Equiv.Perm S

structure Matching (a : Perm) : Prop where
  twice (i : S) : a (a i) = i
  free (i : S) : a i ≠ i

structure Valid (a b : Perm) : Prop where
  left : Matching a
  right : Matching b
  cube (i : S) : a (b (a (b (a (b i))))) = i
  free (i : S) : a (b i) ≠ i

def swapA : Perm :=
  let f : S → S := ![5,2,1,4,3,0]
  ⟨f, f, by decide, by decide⟩

def swapB : Perm :=
  let f : S → S := ![1,0,3,2,5,4]
  ⟨f, f, by decide, by decide⟩

theorem model : Valid swapA swapB := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> decide

def walk (a b : Perm) (x : S) : S → S :=
  ![x, b x, a (b x), b (a (b x)), a (b (a (b x))), b (a (b (a (b x))))]

variable {a b : Perm}

theorem walk_left (h : Valid a b) (x i : S) :
    a (walk a b x i) = walk a b x (swapA i) := by
  fin_cases i
  · exact a.injective ((h.left.twice x).trans (h.cube x).symm)
  · rfl
  · exact h.left.twice _
  · rfl
  · exact h.left.twice _
  · exact h.cube x

theorem walk_right (h : Valid a b) (x i : S) :
    b (walk a b x i) = walk a b x (swapB i) := by
  fin_cases i <;> first | rfl | exact h.right.twice _

theorem hexagon (v : S → S)
    (ha : ∀ i, a (v i) = v (swapA i)) (hb : ∀ i, b (v i) = v (swapB i))
    (h : Valid a b) : Function.Injective v := by
  have h01 : b (v 0) = v 1 := hb 0
  have h10 : b (v 1) = v 0 := hb 1
  have h12 : a (v 1) = v 2 := ha 1
  have h21 : a (v 2) = v 1 := ha 2
  have h23 : b (v 2) = v 3 := hb 2
  have h32 : b (v 3) = v 2 := hb 3
  have h34 : a (v 3) = v 4 := ha 3
  have h43 : a (v 4) = v 3 := ha 4
  have h45 : b (v 4) = v 5 := hb 4
  have h54 : b (v 5) = v 4 := hb 5
  have h50 : a (v 5) = v 0 := ha 5
  have h05 : a (v 0) = v 5 := ha 0
  have ne01 : v 1 ≠ v 0 := h01 ▸ h.right.free (v 0)
  have ne12 : v 2 ≠ v 1 := h12 ▸ h.left.free (v 1)
  have ne02 : v 2 ≠ v 0 := by rw [← h12, ← h01]; exact h.free _
  have ne05 : v 5 ≠ v 0 := h05 ▸ h.left.free (v 0)
  have other : v 3 ≠ v 0 ∧ v 4 ≠ v 0 ∧ v 3 ≠ v 1 ∧ v 4 ≠ v 1 ∧ v 5 ≠ v 1 ∧
      v 3 ≠ v 2 ∧ v 4 ≠ v 2 ∧ v 5 ≠ v 2 ∧ v 4 ≠ v 3 ∧ v 5 ≠ v 3 ∧ v 5 ≠ v 4 := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> grind only
  obtain ⟨n30,n40,n31,n41,n51,n32,n42,n52,n43,n53,n54⟩ := other
  intro i j
  fin_cases i <;> fin_cases j <;> simp_all only [Fin.isValue, Fin.reduceFinMk, ne_eq] <;> grind only


noncomputable def labelling (h : Valid a b) (x : S) : Perm :=
  let inj := hexagon (walk a b x) (walk_left h x) (walk_right h x) h
  Equiv.ofBijective _ ⟨inj, Finite.surjective_of_injective inj⟩

@[simp] theorem labelling_zero (h : Valid a b) (x : S) : labelling h x 0 = x := rfl

theorem unique_labels (h : Valid a b) (e : Perm)
    (ha : ∀ i, a (e i) = e (swapA i)) (hb : ∀ i, b (e i) = e (swapB i)) :
    labelling h (e 0) = e := by
  have h01 : b (e 0) = e 1 := hb 0
  have h12 : a (e 1) = e 2 := ha 1
  have h23 : b (e 2) = e 3 := hb 2
  have h34 : a (e 3) = e 4 := ha 3
  have h45 : b (e 4) = e 5 := hb 4
  apply Equiv.ext
  intro i
  change walk a b (e 0) i = e i
  fin_cases i <;> simp [walk,h01,h12,h23,h34,h45]

/-- Every valid ordered pair, with one sheet distinguished, has a unique
    labelling by the standard alternating hexagon. -/
theorem rooted (h : Valid a b) (x : S) : ∃! e : Perm, e 0 = x ∧
    (∀ i, a (e i) = e (swapA i)) ∧ (∀ i, b (e i) = e (swapB i)) := by
  refine ⟨labelling h x, ⟨rfl, walk_left h x, walk_right h x⟩, ?_⟩
  rintro e ⟨rfl, ha, hb⟩
  exact (unique_labels h e ha hb).symm

def rename (e a : Perm) : Perm := (e.symm.trans a).trans e

@[simp] theorem rename_apply (e a : Perm) (i : S) : rename e a (e i) = e (a i) :=
  by simp [rename]

theorem rename_eq (e : Perm) {a f : Perm} (h : ∀ i, a (e i) = e (f i)) : rename e f = a := by
  apply Equiv.ext
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  rw [rename_apply, h]

theorem rename_valid (e : Perm) (h : Valid a b) : Valid (rename e a) (rename e b) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> intro j <;> obtain ⟨i,rfl⟩ := e.surjective j <;>
    simp only [rename_apply, ne_eq, e.injective.eq_iff]
  · exact h.left.twice _
  · exact h.left.free _
  · exact h.right.twice _
  · exact h.right.free _
  · exact h.cube _
  · exact h.free _

/-- The third monodromy is forced by the sphere relation. The cycle data
    over the three punctures suffice for simultaneous conjugacy to the model. -/
theorem classify {d : Perm} (ha : Matching a) (hb : Matching b)
    (hd : ∀ i, d (d (d i)) = i) (hf : ∀ i, d i ≠ i)
    (hprod : a * b * d = 1) : ∃ e : Perm, a = rename e swapA ∧ b = rename e swapB ∧
      d = rename e (swapA * swapB)⁻¹ := by
  have hinv : a*b = d⁻¹ := eq_inv_of_mul_eq_one_left hprod
  have hstep (i : S) : a (b (d i)) = i := by
    change (a*b) (d i) = _
    rw [hinv]
    simp
  have h : Valid a b := by
    refine ⟨ha,hb,?_,?_⟩
    · intro i
      conv_lhs => rw [← hd i]
      simp only [hstep]
    · intro i he
      have he' : d⁻¹ i = i := by rw [← hinv]; exact he
      exact hf i (by simpa using (congrArg d he').symm)
  let e := labelling h 0
  have h1 : rename e swapA = a := rename_eq e (walk_left h 0)
  have h2 : rename e swapB = b := rename_eq e (walk_right h 0)
  refine ⟨e,h1.symm,h2.symm,?_⟩
  have hm : rename e (swapA * swapB)⁻¹ = (rename e swapA * rename e swapB)⁻¹ := by
    ext i
    simp [rename]
  rw [hm,h1,h2,hinv,inv_inv]

abbrev Pair := {p : Perm × Perm // Valid p.1 p.2}

noncomputable def rootedEquiv : (Pair × S) ≃ Perm where
  toFun p := labelling p.1.2 p.2
  invFun e := (⟨(rename e swapA, rename e swapB), rename_valid e model⟩, e 0)
  left_inv := by
    rintro ⟨⟨⟨a,b⟩,h⟩,x⟩
    apply Prod.ext
    · apply Subtype.ext
      exact Prod.ext (rename_eq (labelling h x) (walk_left h x))
        (rename_eq (labelling h x) (walk_right h x))
    · rfl
  right_inv e := unique_labels (rename_valid e model) e (rename_apply e swapA) (rename_apply e swapB)

/-- Exact count of admissible ordered pairs, without enumerating permutations. -/
theorem count : Nat.card Pair = 120 := by
  classical
  let : Fintype Pair := Fintype.ofFinite _
  have h := Fintype.card_congr rootedEquiv
  rw [Fintype.card_prod, Fintype.card_perm] at h
  rw [Nat.card_eq_fintype_card]
  norm_num [S, Nat.factorial] at h
  omega

end CrystalLean.SixSheets
