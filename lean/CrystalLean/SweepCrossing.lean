module
public import CrystalLean.LinkHeight
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace
open Set

open CornerCases FamilyGraph
namespace Polytope
variable {P : Set E}

open ModelUnfolding Real CrystalLean.Census

/-! # Crossing a level twice
For an edge whose normalized displacement is neither highest nor lowest,
sweep its transverse polygon. Each direction of sign change occurs on
at least one side. These two sides give distinct facets. -/

private theorem cyclic_change {n : ℕ} (p : ℕ → Prop) (h : p n ↔ p 0)
    (yes : ∃ i < n, p i) (no : ∃ i < n, ¬p i) :
    ∃ i < n, p i ∧ ¬p (i+1) := by
  by_contra! hn
  have all (i j : ℕ) (hi : p i) (hij : i ≤ j) (hj : j ≤ n) : p j := by
    induction j, hij using Nat.le_induction with
    | base => exact hi
    | succ j _ ih => exact hn _ hj (ih (by omega))
  obtain ⟨i,hi,ei⟩ := yes
  obtain ⟨j,hj,ej⟩ := no
  exact ej (all 0 j (h.mp (all i n ei hi.le le_rfl)) (Nat.zero_le _) hj.le)

private theorem crossing (h : FiniteHull P) (c : Cycle P) (f : E →ₗ[ℝ] ℝ)
    (ne : ∀ x : Vertex P, f x ≠ 0) {x y : E} (hx : x ∈ P) (hy : y ∈ P)
    (lo : f x < 0) (up : 0 < f y) :
    ∃ i < c.n, ∃ j < c.n, i ≠ j ∧
      f (c.g i) < 0 ∧ 0 < f (c.g (i+1)) ∧ 0 < f (c.g j) ∧ f (c.g (j+1)) < 0 := by
  let p (i : ℕ) := f (c.g i) < 0
  have yes : ∃ i < c.n, p i := by
    by_contra! H
    have he := h.le_of_vertices (-f).toContinuousLinearMap 0 (fun z => by
      obtain ⟨k,hk,rfl⟩ := c.cover z
      exact neg_nonpos.mpr (not_lt.mp (H k hk))) x hx
    exact not_lt.mpr (neg_nonpos.mp (show -f x ≤ 0 from he)) lo
  have no : ∃ i < c.n, ¬p i := by
    by_contra! H
    exact up.not_ge (h.le_of_vertices f.toContinuousLinearMap 0 (fun z => by
      obtain ⟨k,hk,rfl⟩ := c.cover z
      exact (show f _ < 0 from H k hk).le) y hy)
  have hp : p c.n ↔ p 0 := by simp [p,c.closed]
  obtain ⟨i,hi,fi,gi⟩ := cyclic_change p hp yes no
  obtain ⟨j,hj,fj,gj⟩ := cyclic_change (fun i => ¬p i) (not_congr hp) no
    (yes.imp (fun _ hh => ⟨hh.1,not_not.mpr hh.2⟩))
  exact ⟨i,hi,j,hj,fun he => fj (he ▸ fi),fi,
    lt_of_le_of_ne (not_lt.mp gi) (ne _).symm,lt_of_le_of_ne (not_lt.mp fj) (ne _).symm,
    not_not.mp gj⟩

namespace VertexSection.Sweep
variable {v : Vertex P} {s : VertexSection v} (H : Sweep s)

theorem panel_mixed {w : Ray v} (u : EdgeSection v w.val) (q : Through v w.val)
    {x y : Vertex u.body}
    (hx : (x:E) ∈ u.cut q.val.1) (hy : (y:E) ∈ u.cut q.val.1)
    (hl : H.relative w x < 0) (hh : 0 < H.relative w y) : H.Mixed w (panelOf w q) := by
  obtain ⟨a,av,aw,ea⟩ := u.vertex_generator x
  obtain ⟨b,bv,bw,eb⟩ := u.vertex_generator y
  refine ⟨q.property.2.2,⟨a,u.generator_incident q av aw (by rwa [ea]),?_⟩,
    ⟨b,u.generator_incident q bv bw (by rwa [eb]),?_⟩⟩
  · rw [H.projected w u a,ea]
    exact mul_neg_of_pos_of_neg (u.positive _ av aw) hl
  · rw [H.projected w u b,eb]
    exact mul_pos (u.positive _ bv bw) hh

theorem two_mixed (h : FiniteHull P) (hi : (interior P).Nonempty)
    (w a b : Ray v) (ha : H.height a < H.height w) (hb : H.height w < H.height b) :
    ∃ q r, q ≠ r ∧ H.Mixed w q ∧ H.Mixed w r := by
  let u := w.property.sectionData
  have aw : a.val ≠ w.val := fun e => ha.ne (congrArg H.height (Subtype.ext e))
  have bw : b.val ≠ w.val := fun e => hb.ne' (congrArg H.height (Subtype.ext e))
  have hlo : H.relative w (u.normalize a.val) < 0 := by
    have he := H.projected w u a.val
    rw [H.difference w _ a.property.1.symm] at he
    exact neg_of_mul_neg_right (he ▸ mul_neg_of_pos_of_neg (s.positive a.val a.property.1.symm)
      (sub_neg.mpr ha)) (u.positive a.val a.property.1.symm aw).le
  have hhi : 0 < H.relative w (u.normalize b.val) := by
    have he := H.projected w u b.val
    rw [H.difference w _ b.property.1.symm] at he
    exact pos_of_mul_pos_right (he ▸ mul_pos (s.positive b.val b.property.1.symm)
      (sub_pos.mpr hb)) (u.positive b.val b.property.1.symm bw).le
  obtain ⟨c⟩ := (u.body_finite h).cycle (u.dimension h hi)
  obtain ⟨q,hq⟩ := u.side_equiv h hi c
  obtain ⟨i,ih,j,jh,ne,li,ui,uj,lj⟩ := crossing (u.body_finite h) c (H.relative w)
    (H.avoids w u) (u.mem_body a.property.1.symm aw) (u.mem_body b.property.1.symm bw) hlo hhi
  let k : Fin c.n := ⟨i,ih⟩
  let l : Fin c.n := ⟨j,jh⟩
  refine ⟨panelOf w (q k),panelOf w (q l),?_,
    H.panel_mixed u (q k) ?_ ?_ li ui, H.panel_mixed u (q l) ?_ ?_ lj uj⟩
  · intro e
    have he : q k = q l := Subtype.ext (congrArg (fun a : Panel v => a.val) e)
    exact ne (congrArg Fin.val (q.injective he))
  · rw [hq k]; exact left_mem_segment _ _ _
  · rw [hq k]; exact right_mem_segment _ _ _
  · rw [hq l]; exact right_mem_segment _ _ _
  · rw [hq l]; exact left_mem_segment _ _ _

end VertexSection.Sweep

end Polytope

end CrystalLean.Classification
end

