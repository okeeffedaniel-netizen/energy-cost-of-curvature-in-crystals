module
public import CrystalLean.PolyRays
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope
open Set Submodule

/-! # Degree two in a convex polygon
The incident edge displacements span the vector space of the polygon.
Two of them are independent by the exposing form of one edge. A third
would be a strictly positive combination of the first two by their
exposing forms, contradicting its own exposing form. -/

variable {S : Set E}

theorem FiniteHull.vectorSpan_le (h : FiniteHull S) (x : Vertex S) (V : Submodule ℝ E)
    (hin : ∀ w, Edge S x w → (w : E) - x ∈ V) : vectorSpan ℝ S ≤ V := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ x.property.1]
  apply Submodule.span_le.mpr
  rintro _ ⟨z, hz, rfl⟩
  exact h.displacement_mem x V hin hz

theorem Edge.independent {x y z : Vertex S} (hy : Edge S x y) (hz : Edge S x z)
    (hne : y ≠ z) : LinearIndependent ℝ ![(y : E) - x, (z : E) - x] := by
  obtain ⟨f, hf, hp⟩ := hz.exposing_form
  apply linearIndependent_fin2.mpr
  refine ⟨sub_ne_zero.mpr (Subtype.val_injective.ne hz.1.symm), ?_⟩
  intro a he
  change a • ((z : E) - x) = (y : E) - x at he
  have ht := hp y hy.1.symm hne
  rw [← he, map_smul, hf, smul_zero] at ht
  exact ht.false

theorem Edge.span_pair (hd : Module.finrank ℝ (vectorSpan ℝ S) = 2)
    {x y z : Vertex S} (hy : Edge S x y) (hz : Edge S x z) (hne : y ≠ z) :
    Submodule.span ℝ {(y : E) - x, (z : E) - x} = vectorSpan ℝ S := by
  have hdim := finrank_span_eq_card (hy.independent hz hne)
  have hr : Set.range ![(y : E) - x, (z : E) - x] = {(y : E) - x, (z : E) - x} := by
    ext u
    simp [or_comm]
  rw [hr, Fintype.card_fin] at hdim
  apply Submodule.eq_of_le_of_finrank_eq _ (hdim.trans hd.symm)
  apply Submodule.span_le.mpr
  intro u hu
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl | rfl
  · exact vsub_mem_vectorSpan ℝ y.property.1 x.property.1
  · exact vsub_mem_vectorSpan ℝ z.property.1 x.property.1

/-- Two distinct neighbours determine the entire neighbourhood. -/
theorem Edge.exhaust_pair (hd : Module.finrank ℝ (vectorSpan ℝ S) = 2)
    {x y z : Vertex S} (hy : Edge S x y) (hz : Edge S x z) (hne : y ≠ z)
    (w : Vertex S) (hw : Edge S x w) : w = y ∨ w = z := by
  by_contra! hn
  have hm : (w : E) - x ∈ vectorSpan ℝ S := vsub_mem_vectorSpan ℝ w.property.1 x.property.1
  rw [← hy.span_pair hd hz hne, Submodule.mem_span_pair] at hm
  obtain ⟨a, b, he⟩ := hm
  obtain ⟨f, hf, pf⟩ := hy.exposing_form
  obtain ⟨g, hg, pg⟩ := hz.exposing_form
  obtain ⟨k, hk, pk⟩ := hw.exposing_form
  have ha : 0 < a := by
    have hp := pg w hw.1.symm hn.2
    rw [← he, map_add, map_smul, map_smul, hg, smul_zero, add_zero, smul_eq_mul] at hp
    exact (mul_pos_iff_of_pos_right (pg y hy.1.symm hne)).mp hp
  have hb : 0 < b := by
    have hp := pf w hw.1.symm hn.1
    rw [← he, map_add, map_smul, map_smul, hf, smul_zero, zero_add, smul_eq_mul] at hp
    exact (mul_pos_iff_of_pos_right (pf z hz.1.symm hne.symm)).mp hp
  rw [← he, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hk
  exact (add_pos (mul_pos ha (pk y hy.1.symm hn.1.symm))
    (mul_pos hb (pk z hz.1.symm hn.2.symm))).ne' hk

theorem FiniteHull.degree_two (h : FiniteHull S) (hd : Module.finrank ℝ (vectorSpan ℝ S) = 2)
    (x : Vertex S) :
    ∃ y z : Vertex S, y ≠ z ∧ Edge S x y ∧ Edge S x z ∧
      ∀ w, Edge S x w → w = y ∨ w = z := by
  have first : ∃ y, Edge S x y := by
    by_contra! hall
    have he := h.vectorSpan_le x ⊥ (fun w hw => False.elim (hall w hw))
    rw [bot_unique he] at hd
    simp at hd
  obtain ⟨y, hy⟩ := first
  have second : ∃ z, Edge S x z ∧ y ≠ z := by
    by_contra! hall
    have he := h.vectorSpan_le x (ℝ ∙ ((y : E) - x)) (by
      intro w hw
      rw [← hall w hw]
      exact Submodule.mem_span_singleton_self _)
    have hle := Submodule.finrank_mono he
    rw [hd, finrank_span_singleton (sub_ne_zero.mpr (Subtype.val_injective.ne hy.1.symm))] at hle
    omega
  obtain ⟨z, hz, hne⟩ := second
  exact ⟨y,z,hne,hy,hz,hy.exhaust_pair hd hz hne⟩

end CrystalLean.Classification.Polytope
end
