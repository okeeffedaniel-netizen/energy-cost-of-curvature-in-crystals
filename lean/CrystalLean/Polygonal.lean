module
public import CrystalLean.FacetWalk

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace
open Set

open CornerCases Real
namespace FamilyGraph.Graph
variable {X : Type*} {G : Graph X}

/-! # Theorem 10.1 and Lemma 10.5 from a polygonal incidence description
A face is traversed from v to x, then along its other sides to y and
back to v. Its angles are measured at vertices indexed from zero.
We allow an arbitrary side count and use only the polygon angle sum.
-/

def prev (n i : ℕ) := if i = 0 then n-1 else i-1

structure Corner (G : Graph X) (v x y : X) (a : Kind) : Prop where
  fits : ∀ {i j}, G.side v x i → G.side v y j → Fits i j a
  cosine : CosAt (G.p v) (G.p x) (G.p y) a.cosine
  quarter : a = .quarter → G.b v
  right : a = .right → ¬ G.b v

def Polygon (G : Graph X) (v x y : X) : Prop :=
  ∃ (n : ℕ) (f : ℕ → X) (a : ℕ → Kind), 3 ≤ n ∧ f 0 = v ∧ f 1 = x ∧
    f (n-1) = y ∧ f n = v ∧ (∀ i < n, G.adj (f i) (f (i+1))) ∧
    (∀ i < n, Corner G (f i) (f (prev n i)) (f (i+1)) (a i)) ∧
    (∑ i ∈ Finset.range n, (a i).angle) = ((n:ℝ)-2)*π

structure Polygonal (G : Graph X) : Prop where
  census : ∀ v, G.five v ∨ G.four v ∧ (G.pure v ∨ G.b v ∨ G.c v)
  incidence : ∀ {v x y i j}, G.side v x i → G.side v y j → x ≠ y →
    (i ≠ .A ∨ j ≠ .A ∨ ¬ G.five v) → G.Polygon v x y

theorem angle_bound (a : Kind) :
    a.angle ≤ π/2 ∧ (a.angle = π/2 → a = .right) := by
  by_cases h : a = .right
  · subst a
    simp [Kind.angle]
  have ht : a.angle < π/2 := by
    cases a with
    | right => exact False.elim (h rfl)
    | quarter | third => unfold Kind.angle; linarith [pi_pos]
    | alpha | gamma =>
      apply Real.arccos_lt_pi_div_two.mpr
      positivity
  exact ⟨ht.le,fun e => False.elim (ht.ne e)⟩

theorem polygon_count {n : ℕ} (hn : 3 ≤ n) (a : ℕ → Kind)
    (hs : (∑ i ∈ Finset.range n, (a i).angle) = ((n:ℝ)-2)*π) :
    n = 3 ∨ n = 4 ∧ ∀ i < n, a i = .right := by
  have hb (i : ℕ) (_ : i ∈ Finset.range n) := (angle_bound (a i)).1
  have hsum : ∑ _i ∈ Finset.range n, π/2 = (n : ℝ)*(π/2) := by simp
  have hle := Finset.sum_le_sum hb
  rw [hs,hsum] at hle
  have h4 : n ≤ 4 := by
    have hh : (n:ℝ) * π ≤ 4 * π := by linarith
    exact_mod_cast (le_of_mul_le_mul_right hh pi_pos)
  rcases (show n = 3 ∨ n = 4 by omega) with h | h
  · exact .inl h
  refine .inr ⟨h,?_⟩
  intro i hi
  apply (angle_bound (a i)).2
  apply (angle_bound (a i)).1.eq_or_lt.resolve_right
  intro he
  have ht := Finset.sum_lt_sum hb ⟨i,Finset.mem_range.mpr hi,he⟩
  rw [hs,hsum,h] at ht
  norm_num at ht
  linarith

theorem rectangle_completion {v x z y : E}
    (hv : ⟪y-v,x-v⟫ = 0) (hx : ⟪v-x,z-x⟫ = 0)
    (hz : ⟪x-z,y-z⟫ = 0) (hy : ⟪z-y,v-y⟫ = 0) : z-y = x-v := by
  rw [← neg_sub x v,inner_neg_left,neg_eq_zero,real_inner_comm] at hx
  rw [← neg_sub z x,← neg_sub z y,inner_neg_left,inner_neg_right,neg_neg] at hz
  rw [← neg_sub y v,inner_neg_right,neg_eq_zero,real_inner_comm] at hy
  have e : ⟪z-x-(y-v),z-y-(x-v)⟫ = 0 := by
    rw [inner_sub_left,inner_sub_right,hz,hx,inner_sub_right,hy,hv]
    norm_num
  rw [show z-x-(y-v) = z-y-(x-v) by abel,inner_self_eq_zero,sub_eq_zero] at e
  exact e

theorem Corner.perp {v x y : X} {k : Kind} (h : G.Corner v x y k) (he : k = .right) :
    G.Right v x y := by
  subst k
  simpa [Right,CosAt,Kind.cosine] using h.cosine

theorem Corner.swap {v x y : X} {k : Kind} (h : G.Corner v x y k) :
    G.Corner v y x k := by
  refine ⟨fun hy hx => (h.fits hx hy).symm,?_,h.quarter,h.right⟩
  unfold CosAt
  rw [real_inner_comm,h.cosine]
  ring

theorem Polygon.face {v x y : X} {i j : Label} (h : G.Polygon v x y)
    (hx : G.side v x i) (hy : G.side v y j) : G.Face v x y i j := by
  obtain ⟨n,f,a,hn,e₀,e₁,ey,en,edges,corners,hs⟩ := h
  rcases polygon_count hn a hs with e|⟨e,hr⟩
  · subst n
    change f 2 = y at ey
    have hv : G.Corner v y x (a 0) := by
      simpa [prev,e₀,e₁,ey] using corners 0 (by decide)
    have hu : G.Corner x v y (a 1) := by
      simpa [prev,e₀,e₁,ey] using corners 1 (by decide)
    have hw : G.Corner y x v (a 2) := by
      simpa [prev,e₁,ey,en] using corners 2 (by decide)
    obtain ⟨k,hk⟩ : G.adj x y := by simpa [e₁,ey] using edges 1 (by decide)
    exact Or.inl ⟨k,_,_,_,hk,Triangle.of_cos (G.edge_ne hx) (G.edge_ne hy) (G.edge_ne hk)
      (hv.swap.fits hx hy) (hu.fits (G.rev hx) hk) (hw.swap.fits (G.rev hy) (G.rev hk))
      hv.swap.cosine hu.cosine hw.swap.cosine,hv.quarter,hu.quarter,hw.quarter⟩
  · subst n
    change f 3 = y at ey
    have hv : G.Corner v y x (a 0) := by
      simpa [prev,e₀,e₁,ey] using corners 0 (by decide)
    have hu : G.Corner x v (f 2) (a 1) := by
      simpa [prev,e₀,e₁] using corners 1 (by decide)
    have hz : G.Corner (f 2) x y (a 2) := by
      simpa [prev,e₁,ey] using corners 2 (by decide)
    have hw : G.Corner y (f 2) v (a 3) := by
      simpa [prev,ey,en] using corners 3 (by decide)
    have h₀ := hr 0 (by decide)
    have h₃ := hr 3 (by decide)
    refine Or.inr ⟨hv.swap.perp h₀,h₀ ▸ hv.swap.fits hx hy,hv.right h₀,
      f 2,?_,?_,?_,hw.swap.perp h₃,fun k hk => h₃ ▸ hw.swap.fits (G.rev hy) hk⟩
    · simpa [e₁] using edges 1 (by decide)
    · obtain ⟨k,hk⟩ : G.adj (f 2) y := by simpa [ey] using edges 2 (by decide)
      exact ⟨k,G.rev hk⟩
    · exact rectangle_completion (hv.perp h₀) (hu.perp (hr 1 (by decide)))
        (hz.perp (hr 2 (by decide))) (hw.perp h₃)

theorem Polygonal.local_data (h : G.Polygonal) : G.Local :=
  ⟨h.census,fun hx hy hne hp => (h.incidence hx hy hne hp).face hx hy⟩

theorem Polygonal.classification [Nonempty X] (h : G.Polygonal) :
    Listed (convexHull ℝ (range G.p)) :=
  three_families_of_local G h.local_data

end FamilyGraph.Graph

end CrystalLean.Classification
end

