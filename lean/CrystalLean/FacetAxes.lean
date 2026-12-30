module
public import CrystalLean.ContainingFacet
public import CrystalLean.PolyPairs
public import CrystalLean.LinkStars
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope
open scoped RealInnerProductSpace

/-! # Cubic coordinates on facets supply the coordinates of supported rays
The same chart is used for all edge directions in a facet. The containing
facet theorem extends any proper vertex support to such a facet. -/

variable {P : Set E}

/-- A chart for each actual facet, shared by all its directed edges. -/
def FacetAxes (t : Turns P) : Prop :=
  ∀ n b, ModelUnfolding.Facet P n b →
    ∃ φ : SimpleVertex.FacetSpace →ₗᵢ[ℝ] E,
      ∀ v w : Vertex P, Edge P v w → ⟪n,(v : E)⟫ = b → ⟪n,(w : E)⟫ = b →
        ∃ u ∈ CrystalLean.Census.axes, φ (SimpleVertex.axisVec u) = scaled t v w

theorem FacetAxes.supported {t : Turns P} (a : FacetAxes t)
    (h : FiniteHull P) (hi : (interior P).Nonempty)
    (v : Vertex P) {n : ℕ} (g : Fin n → Vertex P) (s : Ordered t v g) :
    SimpleVertex.SupportedAxes (scaled t v ∘ g) := by
  intro f hn hp
  have hedge : ∀ w, Edge P v w → 0 ≤ f ((w : E) - v) := by
    intro w hw
    obtain ⟨i, rfl⟩ := s.cover w hw
    obtain ⟨c, hc, he⟩ := s.aligned i
    have hu := hn i
    rw [he, map_smul, smul_eq_mul] at hu
    exact nonneg_of_mul_nonneg_right hu hc
  have hv (w : Vertex P) : 0 ≤ f ((w : E) - v) :=
    h.linear_nonneg v f hedge w.property.1
  have hw : ∃ w : Vertex P, 0 < f ((w : E) - v) := by
    obtain ⟨i, hpos⟩ := hp
    obtain ⟨c, hc, he⟩ := s.aligned i
    rw [he, map_smul, smul_eq_mul] at hpos
    exact ⟨g i, (mul_pos_iff_of_pos_left hc).mp hpos⟩
  obtain ⟨m, b, hf, hm⟩ := h.containing_facet hi v f hv hw
  obtain ⟨φ, hφ⟩ := a m b hf
  refine ⟨φ, ?_⟩
  intro i he
  apply hφ v (g i) (s.edge i) (hm v (by rw [sub_self, map_zero]))
  obtain ⟨c, hc, he'⟩ := s.aligned i
  rw [he', map_smul, smul_eq_mul] at he
  exact hm (g i) ((mul_eq_zero.mp he).resolve_left hc.ne')

/-- Every exposed edge of a full-dimensional finite hull lies in a facet. -/
theorem FiniteHull.edge_facet (h : FiniteHull P) (hi : (interior P).Nonempty)
    {v w : Vertex P} (e : Edge P v w) :
    ∃ n b, ModelUnfolding.Facet P n b ∧ ⟪n,(v : E)⟫ = b ∧ ⟪n,(w : E)⟫ = b := by
  obtain ⟨f, hw, hf⟩ := e.exposing_form
  have hn : ∀ z : Vertex P, 0 ≤ f ((z : E) - v) := by
    intro z
    by_cases hz : z = v
    · rw [hz, sub_self, map_zero]
    by_cases hz' : z = w
    · rw [hz', hw]
    exact (hf z hz hz').le
  have hp : ∃ z : Vertex P, 0 < f ((z : E) - v) := by
    obtain ⟨n, g, s⟩ := Ordered.exists_ordered h (fun _ _ => 0) v
    have hl := s.lower h hi
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    by_cases he : g i = w
    · have hji : j ≠ i := fun e => Nat.one_ne_zero (congrArg Fin.val e)
      exact ⟨g j, hf _ (s.edge j).1.symm (fun hj => s.inj.ne hji (hj.trans he.symm))⟩
    exact ⟨g i, hf _ (s.edge i).1.symm he⟩
  obtain ⟨n, b, hF, hcontact⟩ := h.containing_facet hi v f hn hp
  exact ⟨n, b, hF, hcontact v (by rw [sub_self, map_zero]), hcontact w hw⟩

end CrystalLean.Classification.Polytope
end
