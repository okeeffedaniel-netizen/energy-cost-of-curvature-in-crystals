module
public import CrystalLean.FourStar
public import CrystalLean.FiveSupports
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace
open Set

open CornerCases
namespace FamilyGraph.Graph
variable {X : Type*}

def Stars (G : Graph X) : Prop :=
  ∀ v, Nonempty (G.FourStar v) ∨ Nonempty (G.FiveStar v)

namespace Stars
variable {G : Graph X} (H : G.Stars)
include H

theorem census (v : X) : G.five v ∨ G.four v ∧ (G.pure v ∨ G.b v ∨ G.c v) := by
  rcases H v with hs|hs <;> obtain ⟨s⟩ := hs
  · exact .inr ⟨s.four,s.census⟩
  · exact .inl s.five

theorem corner {v x y : X} (hx : G.adj v x) (hy : G.adj v y)
    (hne : x ≠ y) (hf : G.OnStarFace v {x,y}) : ∃ a, G.Corner v x y a := by
  rcases H v with hs|hs <;> obtain ⟨s⟩ := hs
  · exact s.corner hx hy hne
  · exact s.corner_of_cofacial hx hy hne hf

theorem nonneg {v x y : X} (hx : G.adj v x) (hy : G.adj v y) :
    0 ≤ ⟪G.p x - G.p v, G.p y - G.p v⟫ := by
  rcases H v with hs|hs <;> obtain ⟨s⟩ := hs
  · by_cases he : x = y
    · subst y; exact real_inner_self_nonneg
    obtain ⟨k,hk⟩ := s.corner hx hy he
    rw [hk.cosine]
    cases k <;> unfold Kind.cosine <;> positivity
  · exact s.nonneg hx hy

theorem support_pair {v x y : X} {i j : Label} (hx : G.side v x i) (hy : G.side v y j)
    (hne : x ≠ y) (hp : i ≠ .A ∨ j ≠ .A ∨ ¬ G.five v) :
    ∃ f : E →ₗ[ℝ] ℝ, ∀ z, G.adj v z →
      0 ≤ f (G.p z - G.p v) ∧ (f (G.p z - G.p v) = 0 ↔ z = x ∨ z = y) := by
  rcases H v with hs|hs <;> obtain ⟨s⟩ := hs
  · exact s.support_pair ⟨_,hx⟩ ⟨_,hy⟩
  · apply s.support_pair ⟨_,hx⟩ ⟨_,hy⟩ hne
    apply (s.cofacial_iff ⟨_,hx⟩ ⟨_,hy⟩ hne).mpr
    rintro ⟨hu,hw⟩
    rcases hp with hi|hj|hv
    · exact hi (G.unique hx hu)
    · exact hj (G.unique hy hw)
    · exact hv s.five

theorem third (v x y : X) : ∃ z, G.adj v z ∧ z ≠ x ∧ z ≠ y := by
  have h : ∃ a b c, G.adj v a ∧ G.adj v b ∧ G.adj v c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    rcases H v with hs|hs <;> obtain ⟨s⟩ := hs
    · exact ⟨_,_,_,⟨_,s.side 0⟩,⟨_,s.side 1⟩,⟨_,s.side 2⟩,
        s.inj.ne (by decide),s.inj.ne (by decide),s.inj.ne (by decide)⟩
    · exact ⟨_,_,_,s.adj 0,s.adj 1,s.adj 2,
        s.inj.ne (by decide),s.inj.ne (by decide),s.inj.ne (by decide)⟩
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := h
  by_contra hn
  have hk (k : X) (h : G.adj v k) : k = x ∨ k = y := by
    by_contra! he
    exact hn ⟨_,h,he⟩
  rcases hk a ha with h|h <;> rcases hk b hb with p|p <;>
    rcases hk c hc with q|q <;> grind

end Stars

end FamilyGraph.Graph

end CrystalLean.Classification
end

