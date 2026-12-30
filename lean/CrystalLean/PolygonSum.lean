module
public import CrystalLean.Polygonal
public import CrystalLean.AngleSplit

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open EuclideanGeometry Real
open FamilyGraph.Graph

/-! # Angle sum from crossing diagonals

For a strictly convex polygon in cyclic order, the two open diagonals of
each ordered quadruple meet. Triangulate the polygon from vertex zero.
The crossing condition lets us split the angles at the two ends of
each new diagonal. The argument needs no choice of plane coordinates. -/

/-- The angle sum of the polygon on vertices zero through k+2. -/
private theorem fan_sum {n : ℕ} (f : ℕ → E) (hinj : Set.InjOn f (Set.Iio n))
    (hconv : ∀ i j l m : ℕ, i < j → j < l → l < m → m < n →
      ∃ p ∈ openSegment ℝ (f i) (f l), p ∈ openSegment ℝ (f j) (f m))
    (k : ℕ) (hk : k+3 ≤ n) :
    (∑ i ∈ Finset.range (k+1), ∠ (f i) (f (i+1)) (f (i+2))) +
      ∠ (f (k+1)) (f (k+2)) (f 0) + ∠ (f (k+2)) (f 0) (f 1) =
      ((k:ℝ)+1)*π := by
  have hne (i : ℕ) (hi : 0 < i) (hn : i < n) : f i ≠ f 0 := by
    intro h
    exact hi.ne' (hinj hn (by change 0 < n; omega) h)
  induction k with
  | zero =>
    norm_num
    exact angle_add_angle_add_angle_eq_pi (f 2) (hne 1 (by decide) (by omega))
  | succ k ih =>
    have hdiag := hne (k+2) (by omega) (by omega)
    have hs := ih (by omega)
    obtain ⟨p,hp,hp'⟩ := hconv 0 1 (k+2) (k+3) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨q,hq,hq'⟩ := hconv 0 (k+1) (k+2) (k+3)
      (by omega) (by omega) (by omega) (by omega)
    rw [openSegment_symm] at hp' hq
    have h₀ := angle_split_of_openSegment hdiag hp' hp
    have h₂ := angle_split_of_openSegment hdiag.symm hq' hq
    have ht := angle_add_angle_add_angle_eq_pi (f (k+3)) hdiag
    rw [Finset.sum_range_succ]
    change (∑ i ∈ Finset.range (k+1), ∠ (f i) (f (i+1)) (f (i+2))) +
      ∠ (f (k+1)) (f (k+2)) (f (k+3)) + ∠ (f (k+2)) (f (k+3)) (f 0) +
      ∠ (f (k+3)) (f 0) (f 1) = ((k.succ:ℝ)+1)*π
    rw [h₀,h₂,Nat.cast_succ]
    linarith only [hs,ht]

/-- The Euclidean angle sum for a closed polygon whose cyclically ordered
quadruples have intersecting open diagonals. -/
theorem polygon_sum {n : ℕ} (hn : 3 ≤ n) (f : ℕ → E) (hclose : f n = f 0)
    (hinj : Set.InjOn f (Set.Iio n))
    (hconv : ∀ i j k m : ℕ, i < j → j < k → k < m → m < n →
      ∃ p ∈ openSegment ℝ (f i) (f k), p ∈ openSegment ℝ (f j) (f m)) :
    (∑ i ∈ Finset.range n, ∠ (f (prev n i)) (f i) (f (i+1))) = ((n:ℝ)-2)*π := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at hk
  subst n
  rw [Finset.sum_range_succ',Finset.sum_range_succ]
  simp only [prev, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hclose]
  have hs := fan_sum f hinj hconv k le_rfl
  push_cast
  linarith only [hs]

end CrystalLean.Classification
end
