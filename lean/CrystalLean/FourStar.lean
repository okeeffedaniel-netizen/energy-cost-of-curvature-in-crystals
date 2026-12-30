module
public import CrystalLean.GramCorners
public import CrystalLean.FiveStar
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace
open Set

open CrystalLean.Census CornerCases SimpleVertex
namespace FamilyGraph.Graph
variable {X : Type*}

/-- Data before the enumeration. Each scaled ray is a positive multiple
of an incident edge. The permitted rotations include long turns. -/
structure FourStar (G : Graph X) (v : X) where
  g : Fin 4 → X
  inj : Function.Injective g
  exhaust : ∀ x, G.adj v x → ∃ i, g i = x
  r : Fin 4 → E
  aligned : ∀ i, ∃ t : ℝ, 0 < t ∧ r i = t • (G.p (g i) - G.p v)
  independent : LinearIndependent ℝ r
  M : Gram
  axes : AxisData M
  realized : Realizes M r
  allowed : ∀ i, Allowed (entries M i i) (defects r i)
  byAngle : ∀ i (k : Label), defects r i = k.deficit → G.side v (g i) k

namespace FourStar
variable {G : Graph X} {v : X} (s : G.FourStar v)
include s

theorem form : Form s.M :=
  (recognize s.realized s.independent s.axes s.allowed).1

theorem side (i : Fin 4) : G.side v (s.g i) (label s.M i) := by
  apply s.byAngle
  rw [← (recognize s.realized s.independent s.axes s.allowed).2 i,
    ticks_eq s.form i, count_mul]

theorem four : G.four v := ⟨s.g,s.inj,fun i => ⟨_,s.side i⟩,s.exhaust⟩

theorem at_form {M : Gram} (e : s.M = M) (i : Fin 4) :
    G.side v (s.g i) (label M i) := e ▸ s.side i

theorem simplex_b (h : s.M = simplex) : G.b v :=
  ⟨s.g 0, s.g 1, s.g 2, s.g 3, s.at_form h 0, s.at_form h 1, s.at_form h 2,
    s.at_form h 3, s.inj.ne (by decide), s.inj.ne (by decide), s.inj.ne (by decide)⟩

theorem census : G.pure v ∨ G.b v ∨ G.c v := by
  rcases s.form with h|h|h
  · left
    intro w hw
    obtain ⟨i,rfl⟩ := s.exhaust w hw
    have ha : ∀ j, label Census.box j = .A := by decide +kernel
    have he := s.at_form h i
    rw [ha] at he
    exact he
  · exact Or.inr (Or.inl (s.simplex_b h))
  · exact Or.inr (Or.inr ⟨s.g 0,s.g 2,s.g 3,s.g 1,s.at_form h 0,s.at_form h 2,
      s.at_form h 3,s.at_form h 1,s.inj.ne (by decide)⟩)

theorem b_simplex (h : G.b v) : s.M = simplex := by
  obtain ⟨_,x,y,_,_,hx,hy,_,hne,_⟩ := h
  obtain ⟨i,rfl⟩ := s.exhaust x ⟨_,hx⟩
  obtain ⟨j,rfl⟩ := s.exhaust y ⟨_,hy⟩
  by_contra hn
  have h1 : ∀ k, label s.M k = .B → k = 1 := by
    rcases s.form with he|he|he
    · rw [he]; decide +kernel
    · contradiction
    · rw [he]; decide +kernel
  exact hne (congrArg s.g ((h1 _ (G.unique (s.side _) hx)).trans
    (h1 _ (G.unique (s.side _) hy)).symm))

theorem cosine {i j : Fin 4} (hne : i ≠ j) :
    CosAt (G.p v) (G.p (s.g i)) (G.p (s.g j)) (kind s.M i j).cosine := by
  have h := inner_kind s.form s.realized hne
  obtain ⟨a,ha,ea⟩ := s.aligned i
  obtain ⟨b,hb,eb⟩ := s.aligned j
  rw [ea, eb, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
    Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le] at h
  unfold CosAt
  apply mul_left_cancel₀ (mul_pos ha hb).ne'
  linear_combination h

theorem corner {x y : X} (hx : G.adj v x) (hy : G.adj v y) (hne : x ≠ y) :
    ∃ k, G.Corner v x y k := by
  obtain ⟨i,rfl⟩ := s.exhaust x hx
  obtain ⟨j,rfl⟩ := s.exhaust y hy
  have hij : i ≠ j := fun h => hne (congrArg _ h)
  obtain ⟨hf,hq,hr,_⟩ := table s.form i j hij
  refine ⟨_,?_,s.cosine hij,fun e => s.simplex_b (hq e),fun e h => hr e (s.b_simplex h)⟩
  intro k l hk hl
  rw [G.unique hk (s.side i), G.unique hl (s.side j)]
  exact hf

theorem support_pair {x y : X} (hx : G.adj v x) (hy : G.adj v y) :
    ∃ f : E →ₗ[ℝ] ℝ, ∀ z, G.adj v z →
      0 ≤ f (G.p z - G.p v) ∧ (f (G.p z - G.p v) = 0 ↔ z = x ∨ z = y) := by
  obtain ⟨i,rfl⟩ := s.exhaust x hx
  obtain ⟨j,rfl⟩ := s.exhaust y hy
  let b := basisOfLinearIndependentOfCardEqFinrank' s.r s.independent (by simp [E])
  let t := fun k : Fin 4 => if k = i ∨ k = j then (0:ℝ) else 1
  let f := b.constr ℝ t
  have hf (k : Fin 4) : f (s.r k) = t k := by
    have e : b k = s.r k := by simp [b]
    rw [← e]
    simp [f]
  refine ⟨f,fun z hz => ?_⟩
  obtain ⟨k,rfl⟩ := s.exhaust z hz
  obtain ⟨a,ha,ea⟩ := s.aligned k
  specialize hf k
  rw [ea,map_smul,smul_eq_mul] at hf
  rw [s.inj.eq_iff,s.inj.eq_iff]
  unfold t at hf
  split at hf
  · rename_i h
    have he := (mul_eq_zero.mp hf).resolve_left ha.ne'
    exact ⟨he.ge,iff_of_true he h⟩
  · rename_i h
    have hp := pos_of_mul_pos_right (show 0 < a * f (G.p (s.g k) - G.p v) by rw [hf]; norm_num) ha.le
    exact ⟨hp.le,iff_of_false hp.ne' h⟩

end FourStar

end FamilyGraph.Graph

end CrystalLean.Classification
end

