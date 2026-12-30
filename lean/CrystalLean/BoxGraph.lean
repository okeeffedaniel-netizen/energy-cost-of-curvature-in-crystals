module
public import CrystalLean.FiveExclusion
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Choose
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace
open Set

/-! # Theorem 10.1, Step 4, from rectangles to a box.
Transport the four incident directed edges across one rectangle at a time.
Connectedness puts every vertex in the box, and flipping the directions
one at a time produces all sixteen corners. -/

namespace BoxGraph
abbrev I := Fin 4

structure Net (X : Type*) where
  p : X → E
  adj : X → X → Prop
  sym : ∀ {x y}, adj x y → adj y x
  connected : ∀ (S : X → Prop), (∃ x, S x) →
    (∀ x y, S x → adj x y → S y) → ∀ y, S y
  degree : ∀ (x : X) (g : I → X), Function.Injective g → (∀ i, adj x (g i)) →
    ∀ y, adj x y → ∃ i, g i = y
  rectangle : ∀ {v x y}, adj v x → adj v y → x ≠ y →
    ∃ z, adj x z ∧ p z - p x = p y - p v

def ray (d : I → E) (s : Finset I) (i : I) := if i ∈ s then -d i else d i

def corner (o : E) (d : I → E) (s : Finset I) := o + ∑ i ∈ s, d i

def flip (s : Finset I) (i : I) := if i ∈ s then s.erase i else insert i s

theorem corner_flip (o : E) (d : I → E) (s : Finset I) (i : I) :
    corner o d (flip s i) = corner o d s + ray d s i := by
  unfold corner flip ray
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi,ite_eq_left hi, ← Finset.add_sum_erase s d hi]
    abel
  · rw [ite_eq_right hi,ite_eq_right hi,Finset.sum_insert hi]
    abel

theorem ray_flip (d : I → E) (s : Finset I) (i : I) :
    ray d (flip s i) i = -ray d s i := by
  by_cases hi : i ∈ s <;> simp [hi,flip,ray]

theorem ray_other (d : I → E) (s : Finset I) {i j : I} (h : j ≠ i) :
    ray d (flip s i) j = ray d s j := by
  by_cases hi : i ∈ s <;> simp [hi,h,flip,ray]

variable {X : Type*} (N : Net X) (o : E) (d : I → E)

/-- A corner labelled by a subset of the four axes, together with the
four edges emanating from that corner. -/
def state (s : Finset I) (x : X) : Prop :=
  N.p x = corner o d s ∧ ∀ i, ∃ y, N.adj x y ∧ N.p y - N.p x = ray d s i

theorem step (hsep : ∀ s, Function.Injective (ray d s))
    {s : Finset I} {x y : X} (hx : state N o d s x) {i : I}
    (hy : N.adj x y) (hi : N.p y - N.p x = ray d s i) :
    state N o d (flip s i) y := by
  constructor
  · rw [corner_flip, ← hx.1, ← hi]
    abel
  intro j
  by_cases h : j = i
  · subst j
    refine ⟨x,N.sym hy,?_⟩
    rw [ray_flip,← hi,neg_sub]
  obtain ⟨z,hz,hj⟩ := hx.2 j
  have hne : y ≠ z := by
    intro e
    subst z
    exact h (hsep s (hj.symm.trans hi))
  obtain ⟨w,hw,he⟩ := N.rectangle hy hz hne
  exact ⟨w,hw,by rw [he,hj,ray_other _ _ h]⟩

theorem box_vertices {v : X} (hv : N.p v = o)
    (hbase : ∀ i, ∃ y, N.adj v y ∧ N.p y - N.p v = d i)
    (hsep : ∀ s, Function.Injective (ray d s)) :
    range N.p = range (corner o d) := by
  have hv₀ : state N o d ∅ v :=
    ⟨by simpa [corner] using hv,by simpa [ray] using hbase⟩
  apply Set.Subset.antisymm
  · let S := fun x => ∃ s, state N o d s x
    have hall : ∀ x, S x := by
      refine N.connected S ⟨v,∅,hv₀⟩ ?_
      rintro x y ⟨s,hx⟩ hy
      choose g ha he using hx.2
      have hg : Function.Injective g := by
        intro i j h
        exact hsep s (by rw [← he i,← he j,h])
      obtain ⟨i, rfl⟩ := N.degree x g hg ha y hy
      exact ⟨flip s i,step N o d hsep hx (ha i) (he i)⟩
    rintro _ ⟨x,rfl⟩
    obtain ⟨s,hs⟩ := hall x
    exact ⟨s,hs.1.symm⟩
  · have reach (s : Finset I) : ∃ x, state N o d s x := by
      induction s using Finset.induction_on with
      | empty => exact ⟨v,hv₀⟩
      | @insert i s hi ih =>
        obtain ⟨x,hx⟩ := ih
        obtain ⟨y,hy,he⟩ := hx.2 i
        exact ⟨y,by simpa only [flip, ite_eq_right hi] using step N o d hsep hx hy he⟩
    rintro _ ⟨s,rfl⟩
    obtain ⟨x,hx⟩ := reach s
    exact ⟨x,hx.1⟩

theorem orthogonal_separates (hn : ∀ i, d i ≠ 0)
    (ho : ∀ i j, i ≠ j → ⟪d i,d j⟫ = 0) :
    ∀ s, Function.Injective (ray d s) := by
  intro s i j h
  by_contra hij
  have he : ⟪ray d s i,ray d s j⟫ = 0 := by
    unfold ray
    split_ifs <;> simp only [inner_neg_left,inner_neg_right,ho i j hij,neg_zero]
  rw [← h, inner_self_eq_zero] at he
  unfold ray at he
  split at he
  · exact hn i (neg_eq_zero.mp he)
  · exact hn i he

end BoxGraph

end CrystalLean.Classification
end

