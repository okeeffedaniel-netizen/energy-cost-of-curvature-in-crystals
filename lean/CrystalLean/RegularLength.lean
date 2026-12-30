module
public import CrystalLean.RegularTransitions
public import Mathlib.Topology.EMetricSpace.PathLength

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.ModelUnfolding
open scoped RealInnerProductSpace unitInterval ENNReal
open Set

/-! # Length preservation on a regular unfolding

For any two times, points on distinct sheets are separated in the
parameter interval by a time on both sheets. Insert that time to
compare endpoint distances with variation on the subinterval. This
works in both directions and allows arbitrarily many ridge crossings. -/

variable {P : Set E}

namespace FoldChart

variable (C : FoldChart P) {γ : I → E} {a b : I}

private theorem sheet_cover {f g : FaceKey P}
    (hf : f.through C.center) (hg : g.through C.center) (hne : f ≠ g)
    {y : E} (hr : RegularAt P y) (hy : y ∈ C.domain) : f.through y ∨ g.through y := by
  obtain ⟨k,hk⟩ := hr.face
  have h := hy k hk
  rcases C.regular.2 with ⟨u,hu⟩|⟨u,v,_,hu⟩
  · exact (hne (((hu _).mp hf).trans ((hu _).mp hg).symm)).elim
  · have h₁ := (hu _).mp hf
    have h₂ := (hu _).mp hg
    have h₃ := (hu _).mp h
    have h₄ : k = f ∨ k = g := by grind
    rcases h₄ with rfl | rfl
    · exact Or.inl hk
    · exact Or.inr hk

private theorem crossing (hc : Continuous γ) (hab : a ≤ b)
    (hr : ∀ t ∈ Icc a b, RegularAt P (γ t))
    (hd : ∀ t ∈ Icc a b, γ t ∈ C.domain)
    {f g : FaceKey P} (hf : f.through (γ a)) (hg : g.through (γ b)) :
    ∃ t ∈ Icc a b, f.through (γ t) ∧ g.through (γ t) := by
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  by_cases he : f = g
  · subst g
    exact ⟨a,ha,hf,hf⟩
  let U (k : FaceKey P) := {t : I | k.through (γ t)}
  have hu (k : FaceKey P) : IsClosed (U k) :=
    isClosed_eq (show Continuous fun t => ⟪k.n,γ t⟫ by fun_prop) continuous_const
  have hs : Icc a b ⊆ U f ∪ U g := fun t ht =>
    C.sheet_cover (hd a ha f hf) (hd b hb g hg) he (hr t ht) (hd t ht)
  obtain ⟨t,ht,h₁,h₂⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc
    (U f) (U g) (hu f) (hu g) hs ⟨a,ha,hf⟩ ⟨b,hb,hg⟩
  exact ⟨t,ht,h₁,h₂⟩

private theorem variation_le {u v : I → E}
    (h : ∀ i j : I, a ≤ i → i ≤ j → j ≤ b → edist (u i) (u j) ≤ arcLength v i j) :
    arcLength u a b ≤ arcLength v a b := by
  apply iSup_le
  rintro ⟨N,t,hm,ht⟩
  calc
    _ ≤ ∑ i ∈ Finset.range N, eVariationOn v (Icc (t i) (t (i+1))) := by
      apply Finset.sum_le_sum
      intro i _
      rw [edist_comm]
      exact h (t i) (t (i+1)) (ht i).1 (hm (Nat.le_succ i)) (ht _).2
    _ = eVariationOn v (Icc (t 0) (t N)) := eVariationOn.sum' v hm
    _ ≤ _ := eVariationOn.mono v (Icc_subset_Icc (ht 0).1 (ht N).2)

private theorem compare_length (hc : Continuous γ)
    (hr : ∀ t ∈ Icc a b, RegularAt P (γ t))
    (hd : ∀ t ∈ Icc a b, γ t ∈ C.domain)
    (u v : I → E)
    (he : ∀ i ∈ Icc a b, ∀ j ∈ Icc a b, ∀ f : FaceKey P,
      f.through (γ i) → f.through (γ j) → edist (u i) (u j) = edist (v i) (v j)) :
    arcLength u a b ≤ arcLength v a b := by
  apply variation_le
  intro i j hai hij hjb
  have hi : i ∈ Icc a b := ⟨hai,hij.trans hjb⟩
  have hj : j ∈ Icc a b := ⟨hai.trans hij,hjb⟩
  obtain ⟨f,hf⟩ := (hr i hi).face
  obtain ⟨g,hg⟩ := (hr j hj).face
  have hs : Icc i j ⊆ Icc a b := Icc_subset_Icc hai hjb
  obtain ⟨t,ht,htf,htg⟩ := C.crossing hc hij (fun t h => hr t (hs h))
    (fun t h => hd t (hs h)) hf hg
  apply (edist_triangle (u i) (u t) (u j)).trans
  rw [he i hi t (hs ht) f hf htf,he t (hs ht) j hj g htg hg,
    ← arcLength_add_arcLength v ht.1 ht.2]
  exact add_le_add (edist_le_arcLength v ht.1) (edist_le_arcLength v ht.2)

theorem arcLength_eq (hc : Continuous γ)
    (hr : ∀ t ∈ Icc a b, RegularAt P (γ t))
    (hd : ∀ t ∈ Icc a b, γ t ∈ C.domain) :
    arcLength (C.unfoldPoint ∘ γ) a b = arcLength γ a b := by
  have he (i : I) (hi : i ∈ Icc a b) (j : I) (hj : j ∈ Icc a b) (f : FaceKey P)
      (hf : f.through (γ i)) (hg : f.through (γ j)) :
      edist (C.unfoldPoint (γ i)) (C.unfoldPoint (γ j)) = edist (γ i) (γ j) := by
    rw [edist_dist,edist_dist,C.unfold_dist (hr i hi) (hr j hj) (hd i hi) (hd j hj) hf hg]
  exact le_antisymm (C.compare_length hc hr hd _ _ he)
    (C.compare_length hc hr hd _ _ (fun i hi j hj f hf hg => (he i hi j hj f hf hg).symm))

end FoldChart

namespace FoldChart
variable (C : FoldChart P) {x y : E}

def unfoldPath (hfin : Set.Finite {q : E × ℝ | Facet P q.1 q.2}) (p : Path x y)
    (hr : ∀ t, RegularAt P (p t)) (hd : ∀ t, p t ∈ C.domain) :
    Path (C.unfoldPoint x) (C.unfoldPoint y) where
  toFun := C.unfoldPoint ∘ p
  continuous_toFun := (C.unfold_continuous hfin).comp_continuous p.continuous
    (fun t => ⟨hd t,hr t⟩)
  source' := by simp
  target' := by simp

theorem unfoldPath_length (hfin : Set.Finite {q : E × ℝ | Facet P q.1 q.2})
    (p : Path x y) (hr : ∀ t, RegularAt P (p t)) (hd : ∀ t, p t ∈ C.domain) :
    (C.unfoldPath hfin p hr hd).length = p.length :=
  C.arcLength_eq p.continuous (fun t _ => hr t) (fun t _ => hd t)

end FoldChart

theorem InCharts.length_eq {γ : I → E} {N : ℕ} {t : ℕ → I} {C : ℕ → FoldChart P}
    (hc : Continuous γ) (hr : ∀ u, RegularAt P (γ u))
    (h : InCharts γ N t C) :
    (∑ i ∈ Finset.range N,
      arcLength ((C i).unfoldPoint ∘ γ) (t i) (t (i+1))) = arcLength γ 0 1 := by
  calc
    _ = ∑ i ∈ Finset.range N, arcLength γ (t i) (t (i+1)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (C i).arcLength_eq hc (fun u _ => hr u) (h.2.2.2 i (Finset.mem_range.mp hi))
    _ = arcLength γ (t 0) (t N) := eVariationOn.sum' γ h.2.1
    _ = _ := by rw [h.1,h.2.2.1]

end CrystalLean.Classification.ModelUnfolding
end
