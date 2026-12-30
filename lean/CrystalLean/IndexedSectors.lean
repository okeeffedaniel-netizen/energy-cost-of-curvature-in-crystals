module
public import CrystalLean.SimpleFacets
public import CrystalLean.SectorOpening
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope.Ordered
open ModelUnfolding
open scoped RealInnerProductSpace

/-! # The three transverse sectors at a simple vertex
The four facets are indexed by their omitted edge. Restricting this
indexing to the three facets containing a given edge is a bijection
onto the entire subtype in the geometric deficit sum. -/

variable {P : Set E} {t : Turns P} {v : Vertex P} {g : Fin 4 → Vertex P}

private theorem other_indices : ∀ i j k l : Fin 4, [i,j,k,l].Nodup →
    (∀ a : Fin 3, i ≠ ![l,k,j] a) ∧
    (∀ a b : Fin 3, ![l,k,j] a = ![l,k,j] b → a = b) ∧
    ∀ b : Fin 4, i ≠ b → ∃ a : Fin 3, ![l,k,j] a = b := by
  decide +kernel

theorem deficit_sum (s : Ordered t v g) (h : FiniteHull P) (hi : (interior P).Nonempty)
    {i j k l : Fin 4} (hd : [i,j,k,l].Nodup) :
    ∃ (q : Fin 4 → E × ℝ),
      (∀ a, Facet P (q a).1 (q a).2 ∧ ⟪(q a).1,(v : E)⟫ = (q a).2 ∧
        ∀ b, ⟪(q a).1,(g b : E)⟫ = (q a).2 ↔ b ≠ a) ∧
      edgeDeficit v (g i) = 2*Real.pi -
        (opening v (g i) (q l).1 (q l).2 + opening v (g i) (q k).1 (q k).2 +
          opening v (g i) (q j).1 (q j).2) := by
  have hex (a : Fin 4) : ∃ q : E × ℝ,
      Facet P q.1 q.2 ∧ ⟪q.1,(v : E)⟫ = q.2 ∧ ∀ b, ⟪q.1,(g b : E)⟫ = q.2 ↔ b ≠ a := by
    obtain ⟨n, d, hf⟩ := s.facet_of_index h hi a
    exact ⟨(n,d), hf⟩
  choose q hq using hex
  refine ⟨q, hq, ?_⟩
  have inj : Function.Injective q := by
    intro a b e
    by_contra hne
    have hit := ((hq b).2.2 a).mpr hne
    rw [← e] at hit
    exact ((hq a).2.2 a).mp hit rfl
  let p : Fin 3 → Fin 4 := ![l,k,j]
  obtain ⟨hp, hpinj, hps⟩ := other_indices i j k l hd
  let I := {z : E × ℝ // Incident v (g i) z.1 z.2}
  let e : Fin 3 → I := fun a => ⟨q (p a), (hq (p a)).1, (hq (p a)).2.1,
    ((hq (p a)).2.2 i).mpr (hp a)⟩
  have he : Function.Bijective e := by
    constructor
    · intro a b hab
      exact hpinj a b (inj (congrArg Subtype.val hab))
    · rintro ⟨⟨n, d⟩, hf, hv, hw⟩
      obtain ⟨b, hb⟩ := s.index_of_facet h hi n d hf hv
      obtain ⟨a, ha⟩ := hps b ((hb i).mp hw)
      change p a = b at ha
      subst b
      obtain ⟨hn, hd'⟩ := s.facet_unique h hi (p a)
        (hq (p a)).1 (hq (p a)).2.1 (hq (p a)).2.2 hf hv hb
      exact ⟨a, Subtype.ext (Prod.ext hn hd')⟩
  let A : I → ℝ := fun z => opening v (g i) z.val.1 z.val.2
  unfold edgeDeficit
  rw [← finsum_comp (g := A) e he, finsum_eq_sum_of_fintype, Fin.sum_univ_three]
  rfl

end CrystalLean.Classification.Polytope.Ordered
end
