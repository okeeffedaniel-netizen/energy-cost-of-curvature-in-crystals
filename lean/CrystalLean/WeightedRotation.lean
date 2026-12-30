module
public import CrystalLean.WeightedCycle

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope.Cycle
open Set CrystalLean.Census FamilyGraph.Graph

/-! # Changing the starting vertex of the projected fan

Rotation of the vertex list preserves every weighted boundary sum.
Choosing the start at one prescribed vertex gives a triangulation
containing any prescribed pair of distinct vertices. -/

variable {P : Set E} {n k i j : ℕ}

private def shift (n k i : ℕ) := if k+i < n then k+i else k+i-n

private theorem shift_lt (hk : k < n) (hi : i < n) : shift n k i < n := by
  unfold shift
  split <;> omega

private theorem shift_inj (hi : i < n) (hj : j < n)
    (e : shift n k i = shift n k j) : i = j := by
  unfold shift at e
  split_ifs at e <;> omega

private theorem shift_surj (hk : k < n) (hj : j < n) : ∃ i < n, shift n k i = j := by
  by_cases h : k ≤ j
  · refine ⟨j-k,by omega,?_⟩
    unfold shift
    split <;> omega
  · refine ⟨n+j-k,by omega,?_⟩
    unfold shift
    split <;> omega

private theorem shift_prev (hk : k < n) (hi : i < n) :
    shift n k (prev n i) = prev n (shift n k i) := by
  unfold shift prev
  split_ifs <;> omega

variable (c : Cycle P)

private theorem shift_succ (hk : k < c.n) (hi : i < c.n) :
    c.g (shift c.n k (i+1)) = c.g (shift c.n k i + 1) := by
  have ht : shift c.n k (i+1) = shift c.n k i + 1 ∨
      shift c.n k (i+1) = 0 ∧ shift c.n k i + 1 = c.n := by
    unfold shift
    split_ifs <;> omega
  rcases ht with he|⟨ha,hb⟩
  · rw [he]
  · rw [ha,hb,c.closed]

private def rotateBy (k : ℕ) (hk : k < c.n) : Cycle P where
  n := c.n
  g := fun i => c.g (shift c.n k i)
  lower := c.lower
  inj := by
    intro i hi j hj e
    exact shift_inj hi hj (c.inj (shift_lt hk hi) (shift_lt hk hj) e)
  closed := by simp [shift,hk]
  side := by
    intro i hi
    rw [c.shift_succ hk hi]
    exact c.side _ (shift_lt hk hi)
  cover := by
    intro w
    obtain ⟨j,hj,rfl⟩ := c.cover w
    obtain ⟨i,hi,he⟩ := shift_surj hk hj
    exact ⟨i,hi,congrArg c.g he⟩
  exhaust := by
    intro x y he
    obtain ⟨j,hj,h⟩ := c.exhaust x y he
    obtain ⟨i,hi,heq⟩ := shift_surj hk hj
    refine ⟨i,hi,?_⟩
    rwa [c.shift_succ hk hi,heq]

theorem rotate_to (x : Vertex P) :
    ∃ d : Cycle P, d.g 0 = x ∧ d.n = c.n ∧
      ∀ W : E → ℝ →ₗ[ℚ] ℝ, d.weightedSum W = c.weightedSum W := by
  obtain ⟨k,hk,rfl⟩ := c.cover x
  refine ⟨c.rotateBy k hk,by simp [rotateBy,shift,hk],rfl,?_⟩
  intro W
  unfold weightedSum point
  simp only [rotateBy]
  refine Finset.sum_bij (fun i _ => shift c.n k i) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_range.mpr (shift_lt hk (Finset.mem_range.mp hi))
  · intro i hi j hj he
    exact shift_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) he
  · intro j hj
    obtain ⟨i,hi,he⟩ := shift_surj hk (Finset.mem_range.mp hj)
    exact ⟨i,Finset.mem_range.mpr hi,he⟩
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [c.shift_succ hk hi',shift_prev hk hi']

theorem fan_pair (x y : Vertex P) (hne : x ≠ y) :
    ∃ d : Cycle P, d.g 0 = x ∧ d.n = c.n ∧
      (∀ W : E → ℝ →ₗ[ℚ] ℝ, d.weightedSum W = c.weightedSum W) ∧
      ∃ k < d.n-2, d.g (k+1) = y ∨ d.g (k+2) = y := by
  obtain ⟨d,hx,hn,hs⟩ := c.rotate_to x
  exact ⟨d,hx,hn,hs,d.fan_cover y (by rwa [hx])⟩

end CrystalLean.Classification.Polytope.Cycle
end
