module
public import CrystalLean.FamilyGraph
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace
open Set

/-- The three shapes in Proposition 9.1. Lengths vary independently
for boxes, and the last coordinate is the orthogonal prism direction. -/
inductive Model : Set E → Prop where
  | box (l : Fin 4 → ℝ) (hl : ∀ i, 0 < l i) : Model (BoxGraph.brick l)
  | simplex : Model SimplexModelHull.region
  | prism (L : ℝ) (hL : 0 < L) : Model (PrismModelHull.region L)

def Listed (P : Set E) : Prop :=
  ∃ (M : Set E) (o : E) (Q : E ≃ₗᵢ[ℝ] E) (s : ℝ), Model M ∧ 0 < s ∧
    (fun x : E => o + Q (s • x)) '' M = P

open FamilyGraph in
/-- The global implication of §10 assuming the vertex census and
local face data. The proof derives the exclusions, labels, distances,
connected components, and similarity to the literal coordinate sets. -/
theorem three_families_of_local {X : Type*} [Nonempty X] (G : Graph X)
    (H : G.Local) : Listed (convexHull ℝ (range G.p)) := by
  by_cases hb : ∃ v, G.b v
  · obtain ⟨v,hv⟩ := hb
    obtain ⟨a,s,Q,hs,he⟩ := SimplexModelHull.simplex_classification (Graph.simplexNet H) (v := v) hv
    exact ⟨_,G.p a,Q,s,.simplex,hs,he⟩
  have nb := not_exists.mp hb
  by_cases hc : ∃ v, G.c v
  · obtain ⟨v,u,w,x,t,hu,hw,hx,ht,hn⟩ := hc
    obtain ⟨L,s,Q,hL,hs,he⟩ :=
      PrismModelHull.prism_classification (Graph.prismNet H nb) v u w x t hu hw hx ht hn
    exact ⟨_,G.p v,Q,s,.prism L hL,hs,he⟩
  have hp (v : X) : G.pure v :=
    (Graph.regular H v).2.resolve_right (fun h => h.elim (nb v) (not_exists.mp hc v))
  obtain ⟨v⟩ := ‹Nonempty X›
  obtain ⟨l,Q,hl,he⟩ := Graph.box H hp v
  exact ⟨_,G.p v,Q,1,.box l hl,one_pos,by simpa only [one_smul] using he⟩

end CrystalLean.Classification
end

