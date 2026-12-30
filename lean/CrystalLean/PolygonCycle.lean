module
public import CrystalLean.PolygonDegree
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope
open Set

/-! # The boundary walk of a convex polygon
Start anywhere and keep leaving along the edge other than the entry
edge. The first repeated vertex must be the initial vertex, as a repeat
elsewhere would require a third neighbour. Connectedness then shows
that this single cycle visits all vertices and traverses all edges.
-/

structure Cycle (S : Set E) where
  n : ℕ
  g : ℕ → Vertex S
  lower : 3 ≤ n
  inj : Set.InjOn g (Set.Iio n)
  closed : g n = g 0
  side : ∀ i < n, Edge S (g i) (g (i+1))
  cover : ∀ w, ∃ i < n, g i = w
  exhaust : ∀ x y, Edge S x y → ∃ i < n,
    (x = g i ∧ y = g (i+1)) ∨ (y = g i ∧ x = g (i+1))

variable {S : Set E}

private def onward {X : Type*} (step : X → X → X) (a b : X) : ℕ → X
  | 0 => a
  | 1 => b
  | i + 2 => step (onward step a b i) (onward step a b (i+1))

private theorem continue_edges (h : FiniteHull S) (hd : Module.finrank ℝ (vectorSpan ℝ S) = 2) :
    ∃ g : ℕ → Vertex S, (∀ i, Edge S (g i) (g (i+1))) ∧ ∀ i, g i ≠ g (i+2) := by
  have hs : S.Nonempty := by
    by_contra! he
    rw [he, vectorSpan_empty] at hd
    simp at hd
  obtain ⟨x, hx⟩ := h.compact.extremePoints_nonempty hs
  let a : Vertex S := ⟨x,hx⟩
  obtain ⟨b, _, _, hab, _, _⟩ := h.degree_two hd a
  have step (x y : Vertex S) : ∃ z, Edge S y z ∧ x ≠ z := by
    obtain ⟨u, v, huv, hu, hv, _⟩ := h.degree_two hd y
    by_cases e : x = u
    · exact ⟨v, hv, e.symm ▸ huv⟩
    exact ⟨u, hu, e⟩
  choose p hp using step
  let g := onward p a b
  have hnext (i : ℕ) : g (i+2) = p (g i) (g (i+1)) := by
    unfold g
    rw [onward]
  refine ⟨g, ?_, ?_⟩
  · rintro (_ | i)
    · exact hab
    · rw [hnext i]
      exact (hp _ _).1
  · intro i
    rw [hnext]
    exact (hp _ _).2

private theorem first_repetition {X : Type*} [Finite X] (g : ℕ → X) :
    ∃ n k : ℕ, k < n ∧ g n = g k ∧ Set.InjOn g (Set.Iio n) := by
  classical
  have exists_rep : ∃ n : ℕ, ∃ k < n, g n = g k := by
    obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite g
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨j,i,h,he.symm⟩
    · exact ⟨i,j,h,he⟩
  obtain ⟨k, hk, he⟩ := Nat.find_spec exists_rep
  refine ⟨Nat.find exists_rep, k, hk, he, ?_⟩
  intro i hi j hj e
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact Nat.find_min exists_rep hj ⟨i,h,e.symm⟩
  · exact Nat.find_min exists_rep hi ⟨j,h,e⟩

private theorem first_return (h : FiniteHull S) (hd : Module.finrank ℝ (vectorSpan ℝ S) = 2)
    (g : ℕ → Vertex S) (side : ∀ i, Edge S (g i) (g (i+1))) (turn : ∀ i, g i ≠ g (i+2)) :
    ∃ n : ℕ, 3 ≤ n ∧ Set.InjOn g (Set.Iio n) ∧ g n = g 0 := by
  let : Finite (Vertex S) := h.vertices.to_subtype
  obtain ⟨n,k,hkn,he,inj⟩ := first_repetition g
  have h₁ : n ≠ k + 1 := fun e => (side k).1 (he.symm.trans (congrArg g e))
  have h₂ : n ≠ k + 2 := fun e => turn k (he.symm.trans (congrArg g e))
  have hl : k + 3 ≤ n := by omega
  refine ⟨n, by omega, inj, ?_⟩
  cases k with
  | zero => exact he
  | succ k =>
    have hn : Edge S (g (k+1)) (g (n-1)) := by
      have ht := (side (n-1)).symm
      rw [Nat.sub_add_cancel (by omega), he] at ht
      exact ht
    rcases (side k).symm.exhaust_pair hd (side (k+1)) (turn k) _ hn with e | e
    · have hi := inj (show n-1 < n by omega) (show k < n by omega) e
      omega
    · have hi := inj (show n-1 < n by omega) (show k+2 < n by omega) e
      omega

/-- The exposed-edge graph of every finite convex hull of affine
dimension two is one cycle, with every edge accounted for. -/
theorem FiniteHull.cycle (h : FiniteHull S) (hd : Module.finrank ℝ (vectorSpan ℝ S) = 2) :
    Nonempty (Cycle S) := by
  obtain ⟨g, side, turn⟩ := continue_edges h hd
  obtain ⟨n, lower, inj, closed⟩ := first_return h hd g side turn
  have incoming (i : ℕ) (hi : i < n) (y : Vertex S) (hy : Edge S (g i) y) :
      ∃ j < n, (g i = g j ∧ y = g (j+1)) ∨ (y = g j ∧ g i = g (j+1)) := by
    cases i with
    | zero =>
      have hlast := (side (n-1)).symm
      rw [Nat.sub_add_cancel (by omega), closed] at hlast
      have hne : g (n-1) ≠ g 1 := fun e =>
        (show n-1 ≠ 1 by omega) (inj (show n-1 < n by omega) (show 1 < n by omega) e)
      rcases hlast.exhaust_pair hd (side 0) hne y hy with e | e
      · exact ⟨n-1, by omega, Or.inr ⟨e, by rw [Nat.sub_add_cancel (by omega), closed]⟩⟩
      · exact ⟨0, hi, Or.inl ⟨rfl,e⟩⟩
    | succ k =>
      rcases (side k).symm.exhaust_pair hd (side (k+1)) (turn k) y hy with e | e
      · exact ⟨k, by omega, Or.inr ⟨e,rfl⟩⟩
      · exact ⟨k+1, hi, Or.inl ⟨rfl,e⟩⟩
  have cover : ∀ w, ∃ i < n, g i = w := by
    apply h.connected (fun w => ∃ i < n, g i = w) ⟨g 0,0,by omega,rfl⟩
    rintro _ y ⟨i,hi,rfl⟩ he
    obtain ⟨j,hj,hj'⟩ := incoming i hi y he
    rcases hj' with ⟨_,rfl⟩ | ⟨rfl,_⟩
    · rcases (show j+1 ≤ n by omega).eq_or_lt with eq | lt
      · exact ⟨0, by omega, by rw [eq, closed]⟩
      · exact ⟨j+1, lt, rfl⟩
    · exact ⟨j, hj, rfl⟩
  refine ⟨n,g,lower,inj,closed,fun i _ => side i,cover,?_⟩
  intro x y e
  obtain ⟨i,hi,rfl⟩ := cover x
  exact incoming i hi y e

end CrystalLean.Classification.Polytope
end
