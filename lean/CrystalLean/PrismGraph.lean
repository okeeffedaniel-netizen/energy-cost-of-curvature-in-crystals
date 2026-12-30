module
public import CrystalLean.PrismCongruence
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

/-! # Theorem 10.1, Step 3.
In the absence of type b, transporting B edges through the right corners
of the disphenoid gives a second copy by translation. -/
namespace PrismGraph
abbrev I := Fin 4

structure Net (X : Type*) extends TriangleRules X where
  adj : X → X → Prop
  B : X → X → Prop
  inj : Function.Injective p
  edge : ∀ {i j}, adj i j → i ≠ j
  symA : ∀ {i j}, A i j → A j i
  symB : ∀ {i j}, B i j → B j i
  edgeA : ∀ {i j}, A i j → adj i j
  edgeB : ∀ {i j}, B i j → adj i j
  edgeC : ∀ {i j}, C i j → adj i j
  separate : ∀ {i j}, B i j → ¬ (A i j ∨ C i j)
  normal : ∀ {v t w}, B v t → (A v w ∨ C v w) → ⟪p t - p v, p w - p v⟫ = 0
  rect : ∀ {v t w}, B v t → (A v w ∨ C v w) →
    ∃ s, B w s ∧ (A t s ∨ C t s) ∧ p s - p w = p t - p v
  degree : ∀ (x : X) (g : I → X), Function.Injective g → (∀ i, adj x (g i)) →
    ∀ y, adj x y → ∃ i, g i = y
  connected : ∀ (S : X → Prop), (∃ x, S x) →
    (∀ x y, S x → adj x y → S y) → ∀ y, S y

variable {X : Type*} (N : Net X)

def cap (q : I → X) := ∀ i j, i ≠ j → N.A (q i) (q j) ∨ N.C (q i) (q j)

theorem side_edge {v w : X} (h : N.A v w ∨ N.C v w) : N.adj v w :=
  h.elim (fun e => N.edgeA e) (fun e => N.edgeC e)

theorem opposite_cap (q : I → X) (hc : cap N q) (t : X) (hb : N.B (q 0) t) :
    ∃ r : I → X, cap N r ∧ (∀ i, N.B (q i) (r i)) ∧
      ∀ i, N.p (r i) - N.p (q i) = N.p t - N.p (q 0) := by
  have hh (i : I) : ∃ s, N.B (q i) s ∧ N.p s - N.p (q i) = N.p t - N.p (q 0) := by
    by_cases hi : 0 = i
    · subst i
      exact ⟨t,hb,rfl⟩
    obtain ⟨s,hs,_,he⟩ := N.rect hb (hc 0 i hi)
    exact ⟨s,hs,he⟩
  choose r hr he using hh
  refine ⟨r,?_,hr,he⟩
  intro i j hij
  obtain ⟨s,_,hs,h⟩ := N.rect (hr i) (hc i j hij)
  have hsr : s = r j := N.inj (sub_left_inj.mp (h.trans ((he i).trans (he j).symm)))
  rwa [← hsr]

private theorem cap_closed (q r : I → X) (hc : cap N q)
    (hb : ∀ i, N.B (q i) (r i)) (i : I) {y : X} (hy : N.adj (q i) y) :
    y = r i ∨ ∃ j, q j = y := by
  have hq : Function.Injective q := by
    intro j k h
    by_contra hj
    exact N.edge (side_edge N (hc j k hj)) h
  have hr (j : I) (h : j ≠ i) : r i ≠ q j := by
    intro e
    have h' := hb i
    rw [e] at h'
    exact N.separate h' (hc i j (Ne.symm h))
  let g := fun j => if j = i then r i else q j
  have hg : Function.Injective g := by
    intro j k e
    unfold g at e
    split_ifs at e with hj hk hk'
    · exact hj.trans hk.symm
    · exact False.elim (hr k hk e)
    · exact False.elim (hr j hj e.symm)
    · exact hq e
  have ha (j : I) : N.adj (q i) (g j) := by
    by_cases h : j = i
    · simpa [g,h] using N.edgeB (hb i)
    · simpa [g,h] using side_edge N (hc i j (Ne.symm h))
  obtain ⟨j,rfl⟩ := N.degree (q i) g hg ha y hy
  by_cases hj : j = i
  · exact .inl (ite_eq_left hj)
  · exact .inr ⟨j,(ite_eq_right hj).symm⟩

def model (L : ℝ) (k : I × Bool) := prismCorner k.1 (if k.2 then L else 0)

theorem prism_vertices (q : I → X) (hc : cap N q) (t : X) (hb : N.B (q 0) t) :
    range N.p = range (fun k : I × Bool =>
      N.p (q k.1) + if k.2 then N.p t - N.p (q 0) else 0) := by
  obtain ⟨r,hr,hb',he⟩ := opposite_cap N q hc t hb
  let S := fun y => (∃ i, q i = y) ∨ (∃ i, r i = y)
  have hall : ∀ y, S y := by
    refine N.connected S ⟨q 0,.inl ⟨0,rfl⟩⟩ ?_
    rintro x y (⟨i,rfl⟩|⟨i,rfl⟩) h
    · rcases cap_closed N q r hc hb' i h with h'|h'
      · exact .inr ⟨i,h'.symm⟩
      · exact .inl h'
    · rcases cap_closed N r q hr (fun j => N.symB (hb' j)) i h with h'|h'
      · exact .inl ⟨i,h'.symm⟩
      · exact .inr h'
  have top (i : I) : N.p (q i) + (N.p t - N.p (q 0)) = N.p (r i) := by
    rw [← he i]
    abel
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    rcases hall x with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact ⟨(i,false),by simp⟩
    · exact ⟨(i,true),by simpa using top i⟩
  · rintro _ ⟨⟨i,b⟩,rfl⟩
    cases b
    · exact ⟨q i,by simp⟩
    · exact ⟨r i,by simpa using (top i).symm⟩

theorem prism_classification (v u w x t : X)
    (vu : N.A v u) (vw : N.C v w) (vx : N.C v x) (vt : N.B v t) (ne : w ≠ x) :
    ∃ (L s : ℝ) (Q : E ≃ₗᵢ[ℝ] E), 0 < L ∧ 0 < s ∧
      (fun y : E => N.p v + Q (s • y)) '' convexHull ℝ (range (model L)) =
        convexHull ℝ (range N.p) := by
  obtain ⟨uw,huw,hu⟩ := N.ac vu vw
  obtain ⟨ux,hux,_⟩ := N.ac vu vx
  obtain ⟨wx,hvx,hwx⟩ := N.cc vw vx ne
  let q : I → X := ![v,u,w,x]
  have hc : cap N q := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [q,vu,N.symA vu,vw,N.symC vw,vx,N.symC vx,uw,N.symC uw,ux,N.symC ux,wx,N.symA wx] at hij ⊢
  let s := ‖N.p u - N.p v‖
  have hs : 0 < s :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (N.inj.ne (Ne.symm (N.edge (N.edgeA vu)))))
  have hd : N.p t - N.p v ≠ 0 := sub_ne_zero.mpr (N.inj.ne (Ne.symm (N.edge (N.edgeB vt))))
  rw [dist_comm (N.p v) (N.p w)] at hu hvx hwx huw
  rw [dist_comm (N.p v) (N.p x)] at hvx hux
  rw [dist_comm (N.p u) (N.p w)] at huw
  rw [dist_comm (N.p u) (N.p x)] at hux
  simp only [dist_eq_norm] at hu hvx hwx huw hux
  obtain ⟨hl,Q,hQ⟩ := prism_similarity (N.p v) (N.p u) (N.p w) (N.p x) (N.p t - N.p v) s hs hd
    rfl (by unfold s; linarith only [hu,hwx]) (by unfold s; linarith only [hu])
    (by unfold s; linarith only [hu,hvx]) (by unfold s; linarith only [hu,huw])
    (by unfold s; linarith only [hu,hvx,hux])
    (N.normal vt (.inl vu)) (N.normal vt (.inr vw)) (N.normal vt (.inr vx))
  refine ⟨_,s,Q,hl,hs,?_⟩
  rw [prism_vertices N q hc t vt]
  apply similarity_hull
  rintro ⟨i,b⟩
  have e : N.p (q i) = ![N.p v,N.p u,N.p w,N.p x] i := by fin_cases i <;> rfl
  cases b
  · simpa [model,e,show q 0 = v from rfl] using hQ i 0
  · simpa [model,e,show q 0 = v from rfl] using hQ i 1

end PrismGraph

end CrystalLean.Classification
end

