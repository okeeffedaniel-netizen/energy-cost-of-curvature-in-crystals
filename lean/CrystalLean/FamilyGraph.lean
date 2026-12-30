module
public import CrystalLean.CornerCases
public import CrystalLean.SimplexModelHull
public import CrystalLean.PrismModelHull
public import CrystalLean.BoxHull
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace
open Set

open CornerCases

/-! # From local vertex and two-face data to the three global families
This reduction has no global shape, vertex count or prescribed lengths
in its hypotheses. Its inputs are the graph and the local incidence and
angle data. Constructing those data from holonomy is a separate assertion.
-/
namespace FamilyGraph

structure Graph (X : Type*) where
  p : X → E
  inj : Function.Injective p
  side : X → X → Label → Prop
  rev : ∀ {v w k}, side v w k → side w v k
  distinct : ∀ {v w k}, side v w k → v ≠ w
  unique : ∀ {v w i j}, side v w i → side v w j → i = j
  connected : ∀ (S : X → Prop), (∃ x, S x) →
    (∀ x y, S x → (∃ k, side x y k) → S y) → ∀ y, S y

namespace Graph
variable {X : Type*} (G : Graph X)

abbrev A (v w : X) := G.side v w .A
abbrev B (v w : X) := G.side v w .B
abbrev C (v w : X) := G.side v w .C
abbrev adj (v w : X) := ∃ k, G.side v w k

def five (v : X) := ∃ u x y z w, G.A v u ∧ G.A v x ∧ u ≠ x ∧
    G.C v y ∧ G.C v z ∧ G.C v w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w

def b (v : X) := ∃ a x y z, G.A v a ∧ G.B v x ∧ G.B v y ∧ G.B v z ∧
    x ≠ y ∧ x ≠ z ∧ y ≠ z

def c (v : X) := ∃ u w x t, G.A v u ∧ G.C v w ∧ G.C v x ∧ G.B v t ∧ w ≠ x

def pure (v : X) := ∀ w, G.adj v w → G.A v w

def four (v : X) := ∃ g : Fin 4 → X, Function.Injective g ∧
    (∀ i, G.adj v (g i)) ∧ (∀ y, G.adj v y → ∃ i, g i = y)

def Right (v x y : X) : Prop := ⟪G.p x - G.p v,G.p y - G.p v⟫ = 0

/-- Every pair used below spans a face. The missing pair at a bipyramid
is the two A rays, which is never used before the five-ray exclusion. -/
def Face (v x y : X) (i j : Label) : Prop :=
  (∃ k a b' c', G.side x y k ∧ Triangle (G.p v) (G.p x) (G.p y) i j k a b' c' ∧
    (a = .quarter → G.b v) ∧ (b' = .quarter → G.b x) ∧ (c' = .quarter → G.b y)) ∨
  (G.Right v x y ∧ Fits i j .right ∧ (¬ G.b v) ∧
    ∃ z, G.adj x z ∧ G.adj y z ∧ G.p z - G.p y = G.p x - G.p v ∧ G.Right y v z ∧
      (∀ k, G.side y z k → Fits j k .right))

structure Local : Prop where
  census : ∀ v, G.five v ∨ G.four v ∧ (G.pure v ∨ G.b v ∨ G.c v)
  faces : ∀ {v x y i j}, G.side v x i → G.side v y j → x ≠ y →
    (i ≠ .A ∨ j ≠ .A ∨ ¬ G.five v) → G.Face v x y i j

theorem edge_ne {v w : X} {k : Label} (e : G.side v w k) : G.p v ≠ G.p w :=
  G.inj.ne (G.distinct e)

theorem different {v x y : X} {i j : Label} (h : G.side v x i)
    (h' : G.side v y j) (hne : i ≠ j) : x ≠ y := by
  intro e
  subst y
  exact hne (G.unique h h')

variable {G} (H : G.Local)
include H

def metricRules : TriangleRules X where
  p := G.p
  A := G.A
  C := G.C
  symC := fun h => G.rev h
  nonzeroC := fun h => G.edge_ne h
  ac := by
    intro v u y ha hc
    rcases H.faces ha hc (G.different ha hc (by decide)) (.inr (.inl (by decide))) with
      ⟨k,a,b,c,hk,ht,_⟩ | ⟨_,hfit,_⟩
    · obtain ⟨rfl,_,_,_,hm⟩ := ht.ac
      obtain ⟨he,hs⟩ := acute_metric hm (G.edge_ne hc) (G.edge_ne hk)
      rw [dist_comm (G.p v) (G.p u)] at hs
      exact ⟨hk,he,hs⟩
    · cases hfit
  cc := by
    intro v y z hy hz ne
    rcases H.faces hy hz ne (.inl (by decide)) with
      ⟨k,a,b,c,hk,ht,_⟩ | ⟨_,hfit,_⟩
    · obtain ⟨rfl,_,_,_,hm⟩ := ht.cc
      obtain ⟨he,hs⟩ := acute_metric hm (G.edge_ne hy).symm (G.edge_ne hz).symm
      rw [dist_comm (G.p z) (G.p v),dist_comm (G.p y) (G.p v)] at he
      rw [dist_comm (G.p y) (G.p v)] at hs
      exact ⟨hk,he,hs⟩
    · cases hfit

theorem no_five (v : X) : ¬ G.five v := by
  rintro ⟨u,x,y,z,w,au,ax,ne,cy,cz,cw,yz,yw,zw⟩
  exact (metricRules H).no_five au ax ne cy cz cw yz yw zw

theorem regular (v : X) : G.four v ∧ (G.pure v ∨ G.b v ∨ G.c v) :=
  (H.census v).resolve_left (no_five H v)

theorem degree (v : X) (g : Fin 4 → X) (hi : Function.Injective g) (he : ∀ i, G.adj v (g i))
    (w : X) (hw : G.adj v w) : ∃ i, g i = w := by
  obtain ⟨f,_,_,hf⟩ := (regular H v).1
  choose j hj using fun i => hf _ (he i)
  have hinj : Function.Injective j := by
    intro a b h
    apply hi
    rw [← hj a,← hj b,h]
  obtain ⟨i,rfl⟩ := hf w hw
  obtain ⟨k,rfl⟩ := Finite.surjective_of_injective hinj i
  exact ⟨k,(hj k).symm⟩

theorem mixed_edges {v : X} (hc : G.c v) :
    (∀ x y, G.B v x → G.B v y → x = y) ∧
    (∀ x y, G.A v x → G.A v y → x = y) := by
  obtain ⟨u,w,x,t,hu,hw,hx,ht,hne⟩ := hc
  have uw := G.different hu hw (by decide)
  have ux := G.different hu hx (by decide)
  have ut := G.different hu ht (by decide)
  have wt := G.different hw ht (by decide)
  have xt := G.different hx ht (by decide)
  let g : Fin 4 → X := ![u,w,x,t]
  have hi : Function.Injective g := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [g,uw,ux,ut,wt,xt,hne,Ne.symm uw,Ne.symm ux,Ne.symm ut,Ne.symm wt,Ne.symm xt,Ne.symm hne]
  have he : ∀ i, G.adj v (g i) := by
    intro i
    fin_cases i
    · exact ⟨_,hu⟩
    · exact ⟨_,hw⟩
    · exact ⟨_,hx⟩
    · exact ⟨_,ht⟩
  have exhaust (a : X) (h : G.adj v a) : a = u ∨ a = w ∨ a = x ∨ a = t := by
    obtain ⟨i,rfl⟩ := degree H v g hi he a h
    fin_cases i <;> simp [g]
  have hb (a : X) (h : G.B v a) : a = t := by
    rcases exhaust a ⟨_,h⟩ with rfl|rfl|rfl|rfl
    · cases G.unique h hu
    · cases G.unique h hw
    · cases G.unique h hx
    · rfl
  have ha (a : X) (h : G.A v a) : a = u := by
    rcases exhaust a ⟨_,h⟩ with rfl|rfl|rfl|rfl
    · rfl
    · cases G.unique h hw
    · cases G.unique h hx
    · cases G.unique h ht
  exact ⟨fun i j a b => (hb i a).trans (hb j b).symm,
    fun i j a b => (ha i a).trans (ha j b).symm⟩

theorem type_of_BB {v x y : X} (h : G.B v x) (h' : G.B v y) (ne : x ≠ y) : G.b v := by
  rcases (regular H v).2 with ha|hb|hc
  · cases G.unique h (ha x ⟨_,h⟩)
  · exact hb
  · exact False.elim (ne ((mixed_edges H hc).1 x y h h'))

def simplexNet : SimplexGraph.Net X where
  p := G.p
  adj := G.adj
  A := G.A
  B := G.B
  b := G.b
  edge := by rintro i j ⟨k,h⟩; exact G.edge_ne h
  sym := by rintro i j ⟨k,h⟩; exact ⟨k,G.rev h⟩
  edgeA := fun h => ⟨_,h⟩
  edgeB := fun h => ⟨_,h⟩
  symB := fun h => G.rev h
  star := fun h => h
  bb := by
    intro v i j _ hi hj hn
    rcases H.faces hi hj hn (.inl (by decide)) with
      ⟨k,a,b,c,hk,ht,_⟩ | ⟨_,hfit,_⟩
    · obtain ⟨rfl,_⟩ := ht.bb
      exact ⟨hk,type_of_BB H (G.rev hi) hk (G.distinct hj),
        type_of_BB H (G.rev hj) (G.rev hk) (G.distinct hi)⟩
    · cases hfit
  ab := by
    intro v a i hv ha hi _
    rcases H.faces ha hi (G.different ha hi (by decide)) (.inr (.inl (by decide))) with
      ⟨k,_,_,_,hk,ht,_⟩ | ⟨_,_,hn,_⟩
    · obtain ⟨rfl,_,_,_,hm⟩ := ht.ab
      exact ⟨G.rev hk,right_metric hm (G.edge_ne ha) (G.edge_ne hk).symm⟩
    · exact False.elim (hn hv)
  degree := degree H
  connected := G.connected

theorem b_rectangle (nb : ∀ v, ¬ G.b v) {v t w : X} (h : G.B v t)
    (hw : G.A v w ∨ G.C v w) :
    G.Right v t w ∧ ∃ s, G.B w s ∧ (G.A t s ∨ G.C t s) ∧ G.p s - G.p w = G.p t - G.p v := by
  have hc : G.c v := by
    rcases (regular H v).2 with ha|hb|hc
    · cases G.unique h (ha t ⟨_,h⟩)
    · exact False.elim (nb v hb)
    · exact hc
  have hcw : G.c w := by
    have ex : ∃ y, G.C w y := by
      rcases hw with ha|hw
      · obtain ⟨_,y,_,_,_,hy,_⟩ := hc
        exact ⟨y,((metricRules H).ac ha hy).1⟩
      · exact ⟨v,G.rev hw⟩
    obtain ⟨y,hy⟩ := ex
    rcases (regular H w).2 with ha|hb|hm
    · cases G.unique hy (ha y ⟨_,hy⟩)
    · exact False.elim (nb w hb)
    · exact hm
  obtain ⟨j,hj,hne⟩ : ∃ j, G.side v w j ∧ Label.B ≠ j := by
    rcases hw with ha|he
    · exact ⟨.A,ha,by decide⟩
    · exact ⟨.C,he,by decide⟩
  rcases H.faces h hj (G.different h hj hne) (.inl (by decide)) with
    ⟨_,_,_,_,_,ht,hq,_⟩ | ⟨hr,_,_,s,⟨i,hi⟩,⟨k,hk⟩,he,hs,hf⟩
  · cases j with
    | A => exact False.elim (nb v (hq ht.swap.ab.2.1))
    | B => exact False.elim (hne rfl)
    | C => exact False.elim ht.bc
  have sv : v ≠ s := by
    intro e
    subst s
    unfold Right at hs
    rw [inner_self_eq_zero, sub_eq_zero] at hs
    exact G.edge_ne hj hs
  have hws : G.B w s := by
    have f := hf k hk
    cases f with
    | aa => exact False.elim (sv ((mixed_edges H hcw).2 v s (G.rev hj) hk))
    | abRight => exact hk
    | baRight => exact False.elim (hne rfl)
    | bc => exact False.elim (hne rfl)
    | cb => exact hk
  refine ⟨hr,s,hws,?_,he⟩
  cases i with
  | A => exact Or.inl hi
  | C => exact Or.inr hi
  | B => exact False.elim (nb t (type_of_BB H (G.rev h) hi sv))

def prismNet (nb : ∀ v, ¬ G.b v) : PrismGraph.Net X where
  toTriangleRules := metricRules H
  adj := G.adj
  B := G.B
  inj := G.inj
  edge := by rintro i j ⟨k,h⟩; exact G.distinct h
  symA := fun h => G.rev h
  symB := fun h => G.rev h
  edgeA := fun h => ⟨_,h⟩
  edgeB := fun h => ⟨_,h⟩
  edgeC := fun h => ⟨_,h⟩
  separate := by
    rintro i j h (ha|hc)
    · cases G.unique h ha
    · cases G.unique h hc
  normal := fun h hw => (b_rectangle H nb h hw).1
  rect := fun h hw => (b_rectangle H nb h hw).2
  degree := degree H
  connected := G.connected

theorem all_rectangles (hp : ∀ v, G.pure v) {v x y : X}
    (hx : G.adj v x) (hy : G.adj v y) (hne : x ≠ y) :
    G.Right v x y ∧ ∃ z, G.adj x z ∧ G.p z - G.p x = G.p y - G.p v := by
  rcases H.faces (hp v x hx) (hp v y hy) hne (.inr (.inr (no_five H v))) with
    ⟨_,_,_,_,hk,ht,_⟩ | ⟨hr,_,_,z,hz,_,he,_⟩
  · obtain ⟨rfl,_⟩ := ht.aa
    cases G.unique hk (hp x y ⟨_,hk⟩)
  · refine ⟨hr,z,hz,?_⟩
    rw [sub_eq_iff_eq_add.mp he]
    abel

def boxNet (hp : ∀ v, G.pure v) : BoxGraph.Net X where
  p := G.p
  adj := G.adj
  sym := by rintro i j ⟨k,h⟩; exact ⟨k,G.rev h⟩
  connected := G.connected
  degree := degree H
  rectangle := fun hx hy hne => (all_rectangles H hp hx hy hne).2

theorem box (hp : ∀ v, G.pure v) (v : X) :
    ∃ (l : Fin 4 → ℝ) (Q : E ≃ₗᵢ[ℝ] E), (∀ i, 0 < l i) ∧
      (fun a : E => G.p v + Q a) '' BoxGraph.brick l = convexHull ℝ (range G.p) := by
  obtain ⟨f,hi,hf,_⟩ := (regular H v).1
  let d := fun i => G.p (f i) - G.p v
  exact BoxGraph.box_classification (boxNet H hp) v d (fun i => ⟨f i,hf i,rfl⟩)
    (fun i => sub_ne_zero.mpr (G.edge_ne (hp v _ (hf i))).symm)
    (fun i j h => (all_rectangles H hp (hf i) (hf j) (hi.ne h)).1)

end Graph
end FamilyGraph

end CrystalLean.Classification
end

