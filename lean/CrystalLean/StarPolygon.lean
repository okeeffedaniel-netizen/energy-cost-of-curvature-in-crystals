module
public import CrystalLean.Stars
public import CrystalLean.PolygonSum

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.FamilyGraph.Graph
open CornerCases
variable {X : Type*} {G : Graph X} {v x y z : X}

/-! # From cofacial edge cycles to polygonal incidence

The corner data follow from the stars. The angle sum is obtained by
triangulation, with the crossing condition discharged by the common
midpoint for parallelograms. -/

private theorem reverse_adj (hx : G.adj v x) : G.adj x v := by
  obtain ⟨k,hk⟩ := hx
  exact ⟨k,G.rev hk⟩

private theorem ne_adj (hx : G.adj v x) : v ≠ x := by
  obtain ⟨_,h⟩ := hx
  exact G.distinct h

namespace Stars
variable (H : G.Stars)
include H

theorem polygon {n : ℕ} (hn : 3 ≤ n) (f : ℕ → X) (hv : f 0 = v) (hx : f 1 = x)
    (hy : f (n-1) = y) (hclose : f n = v) (hinj : Set.InjOn f (Set.Iio n))
    (hadj : ∀ i < n, G.adj (f i) (f (i+1)))
    (hface : ∀ i < n, G.OnStarFace (f i) {f (prev n i), f (i+1)})
    (hconv : ∀ i j k m : ℕ, i < j → j < k → k < m → m < n →
      ∃ p ∈ openSegment ℝ (G.p (f i)) (G.p (f k)), p ∈ openSegment ℝ (G.p (f j)) (G.p (f m))) :
    G.Polygon v x y := by
  have hprev (i : ℕ) (hi : i < n) : G.adj (f i) (f (prev n i)) := by
    have h := reverse_adj (hadj (prev n i) (by unfold prev; split <;> omega))
    by_cases he : i = 0
    · rw [show prev n i + 1 = n by simp [prev,he]; omega,hclose,← hv,← he] at h
      exact h
    · rwa [show prev n i + 1 = i by simp [prev,he]; omega] at h
  have hc (i : ℕ) (hi : i < n) : ∃ a, G.Corner (f i) (f (prev n i)) (f (i+1)) a := by
    refine H.corner (hprev i hi) (hadj i hi) ?_ (hface i hi)
    intro e
    have hp : prev n i < n := by unfold prev; split <;> omega
    rcases (show i+1 < n ∨ i+1 = n by omega) with h|h
    · have ee := hinj hp h e
      unfold prev at ee
      split at ee <;> omega
    · rw [h,hclose,← hv] at e
      have ee := hinj hp (show 0 < n by omega) e
      unfold prev at ee
      split at ee <;> omega
  let a (i : ℕ) := if h : i < n then (hc i h).choose else Kind.right
  have ha (i : ℕ) (hi : i < n) : G.Corner (f i) (f (prev n i)) (f (i+1)) (a i) := by
    simp only [a,dite_eq_left hi]
    exact (hc i hi).choose_spec
  refine ⟨n,f,a,hn,hv,hx,hy,hclose,hadj,ha,?_⟩
  have hs := polygon_sum hn (G.p ∘ f) (by simp [hv,hclose])
    (fun _ hi _ hj he => hinj hi hj (G.inj he)) hconv
  rw [← hs]
  apply Finset.sum_congr rfl
  intro i hi
  have hil := Finset.mem_range.mp hi
  exact (angle_of_cosAt (G.inj.ne (ne_adj (hprev i hil))) (G.inj.ne (ne_adj (hadj i hil)))
    (ha i hil).cosine).symm

theorem triangle (hx : G.adj v x) (hy : G.adj v y) (hxy : G.adj x y)
    (hv : G.OnStarFace v {x,y}) (hu : G.OnStarFace x {v,y}) (hw : G.OnStarFace y {v,x}) :
    G.Polygon v x y := by
  let f (i : ℕ) := if i = 1 then x else if i = 2 then y else v
  refine H.polygon (n := 3) (by decide) f rfl rfl rfl rfl ?_ ?_ ?_ ?_
  · intro i hi j hj
    change i < 3 at hi
    change j < 3 at hj
    have h1 := ne_adj hx
    have h2 := ne_adj hy
    have h3 := ne_adj hxy
    interval_cases i <;> interval_cases j <;> simp [f,h1,h2,h3,h1.symm,h2.symm,h3.symm]
  · intro i hi
    interval_cases i
    · exact hx
    · exact hxy
    · exact reverse_adj hy
  · intro i hi
    interval_cases i
    · rw [Set.pair_comm] at hv
      exact hv
    · exact hu
    · rw [Set.pair_comm] at hw
      exact hw
  · intro i j k m hij hjk hkm hm
    omega

theorem rectangle (hx : G.adj v x) (hy : G.adj v y) (hxz : G.adj x z) (hyz : G.adj y z)
    (hne : x ≠ y) (hnz : v ≠ z) (he : G.p z - G.p y = G.p x - G.p v)
    (hv : G.OnStarFace v {x,y}) (hu : G.OnStarFace x {v,z}) (hw : G.OnStarFace y {v,z})
    (ht : G.OnStarFace z {x,y}) : G.Polygon v x y := by
  let f (i : ℕ) := if i = 1 then x else if i = 2 then z else if i = 3 then y else v
  refine H.polygon (n := 4) (by decide) f rfl rfl rfl rfl ?_ ?_ ?_ ?_
  · intro i hi j hj
    change i < 4 at hi
    change j < 4 at hj
    have h1 := ne_adj hx
    have h2 := ne_adj hy
    have h3 := ne_adj hxz
    have h4 := ne_adj hyz
    interval_cases i <;> interval_cases j <;>
      simp [f,h1,h2,h3,h4,hne,hnz,h1.symm,h2.symm,h3.symm,h4.symm,hne.symm,hnz.symm]
  · intro i hi
    interval_cases i
    · exact hx
    · exact hxz
    · exact reverse_adj hyz
    · exact reverse_adj hy
  · intro i hi
    interval_cases i
    · rw [Set.pair_comm] at hv
      exact hv
    · exact hu
    · exact ht
    · rw [Set.pair_comm] at hw
      exact hw
  · intro i j k m hij hjk hkm hm
    obtain ⟨rfl,rfl,rfl,rfl⟩ : i = 0 ∧ j = 1 ∧ k = 2 ∧ m = 3 := by omega
    have he' : G.p v + G.p z = G.p x + G.p y := by
      rw [sub_eq_iff_eq_add.mp he]
      abel
    refine ⟨midpoint ℝ (G.p v) (G.p z),midpoint_mem_openSegment _ _,?_⟩
    rw [midpoint_eq_smul_add,he',← midpoint_eq_smul_add]
    exact midpoint_mem_openSegment _ _

end Stars
end CrystalLean.Classification.FamilyGraph.Graph
end
