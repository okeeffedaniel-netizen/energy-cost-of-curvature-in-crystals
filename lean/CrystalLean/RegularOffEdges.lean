module
public import CrystalLean.BoundaryCover
public import CrystalLean.RegularCenters
public import Mathlib.Analysis.Convex.Between

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope
open ModelUnfolding Set
open scoped RealInnerProductSpace

/-! # Boundary regularity away from the one-skeleton
An exposed face through a point outside the vertices and edges has three
distinct extreme points. These cannot be collinear. Applying this to
intersections of two and three contact faces identifies the possible
incident facets without a simplicity assumption on the polytope. -/

variable {P F : Set E} {x : E}

/-- No extreme point is between two other extreme points. -/
private theorem extreme_noncollinear {a b c : E}
    (ha : a ∈ F.extremePoints ℝ) (hb : b ∈ F.extremePoints ℝ) (hc : c ∈ F.extremePoints ℝ)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    ¬ Collinear ℝ ({a,b,c} : Set E) := by
  intro h
  rcases h.wbtw_or_wbtw_or_wbtw with h' | h' | h'
  · exact ((mem_extremePoints_iff_forall_segment.mp hb).2 _ ha.1 _ hc.1
      (mem_segment_iff_wbtw.mpr h')).elim hab hcb
  · exact ((mem_extremePoints_iff_forall_segment.mp hc).2 _ hb.1 _ ha.1
      (mem_segment_iff_wbtw.mpr h')).elim hcb.symm hca.symm
  · exact ((mem_extremePoints_iff_forall_segment.mp ha).2 _ hc.1 _ hb.1
      (mem_segment_iff_wbtw.mpr h')).elim hca hab.symm

/-- Every exposed face containing a point off the one-skeleton contains
a noncollinear triple. Singleton and segment faces are excluded by the
actual geometric incidence hypotheses on the point. -/
theorem FiniteHull.exposed_triple (h : FiniteHull P) (hf : IsExposed ℝ P F)
    (hx : x ∈ F) (hv : x ∉ P.extremePoints ℝ)
    (he : ∀ v w : Vertex P, Edge P v w → x ∉ segment ℝ (v : E) (w : E)) :
    ∃ a b c : E, ¬ Collinear ℝ ({a,b,c} : Set E) ∧ a ∈ F ∧ b ∈ F ∧ c ∈ F := by
  have sub := hf.isExtreme.extremePoints_subset_extremePoints
  have fin := h.vertices.subset sub
  have hull := closure_convexHull_extremePoints (hf.isCompact h.compact) (hf.convex h.convex)
  rw [(fin.isCompact_convexHull ℝ).isClosed.closure_eq] at hull
  obtain ⟨a, ha⟩ := (hf.isCompact h.compact).extremePoints_nonempty ⟨x,hx⟩
  have second : ∃ b ∈ F.extremePoints ℝ, a ≠ b := by
    by_contra! hall
    have hs : F.extremePoints ℝ ⊆ {a} := fun b hb => (hall b hb).symm
    have hc := convexHull_mono (𝕜 := ℝ) hs
    rw [hull, convexHull_singleton] at hc
    have ex : x = a := hc hx
    exact hv (ex.symm ▸ sub ha)
  obtain ⟨b, hb, hab⟩ := second
  have third : ∃ c ∈ F.extremePoints ℝ, c ≠ a ∧ c ≠ b := by
    by_contra! hall
    have hs : F.extremePoints ℝ = {a,b} := by
      apply Set.Subset.antisymm
      · intro c hc
        by_cases e : c = a
        · exact Or.inl e
        exact Or.inr (hall c hc e)
      · rintro _ (rfl | h')
        · exact ha
        · exact (show _ = b from h').symm ▸ hb
    rw [hs, convexHull_pair] at hull
    let v : Vertex P := ⟨a, sub ha⟩
    let w : Vertex P := ⟨b, sub hb⟩
    have edge : Edge P v w := ⟨fun h' => hab (congrArg Subtype.val h'), hull.symm ▸ hf⟩
    exact he v w edge (show x ∈ segment ℝ a b by rwa [hull])
  obtain ⟨c, hc, hca, hcb⟩ := third
  exact ⟨a,b,c,extreme_noncollinear ha hb hc hab hca hcb,ha.1,hb.1,hc.1⟩

/-- Every boundary point which is neither a vertex nor on an exposed
edge is incident to one facet, or exactly two facets sharing a ridge. -/
theorem FiniteHull.regular_off_edges (h : FiniteHull P) (hi : (interior P).Nonempty)
    {x : E} (hx : x ∈ frontier P) (hv : x ∉ P.extremePoints ℝ)
    (he : ∀ v w : Vertex P, Edge P v w → x ∉ segment ℝ (v : E) (w : E)) :
    ModelUnfolding.RegularAt P x := by
  have hp : x ∈ P := h.compact.isClosed.frontier_subset hx
  obtain ⟨f, hf⟩ := h.boundary_facet hi hx
  refine ⟨hp, ?_⟩
  by_cases hg : ∃ g : FaceKey P, g.through x ∧ f ≠ g
  · obtain ⟨g, hg, hfg⟩ := hg
    have hne : f.n ≠ g.n := by
      intro en
      have eb : f.b = g.b := hf.symm.trans (by rw [en]; exact hg)
      exact hfg (Subtype.ext (Prod.ext en eb))
    have hadj : Adjacent P f.n f.b g.n g.b := by
      obtain ⟨a,b,c,hn,ha,hb,hc⟩ := h.exposed_triple (f.facet.exposed.inter g.facet.exposed)
        (x := x) ⟨⟨hp,hf⟩,⟨hp,hg⟩⟩ hv he
      refine ⟨f.facet,g.facet,hne,a,b,c,hn,?_⟩
      intro p hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact ⟨ha.1.1,ha.1.2,ha.2.2⟩
      · exact ⟨hb.1.1,hb.1.2,hb.2.2⟩
      · exact ⟨hc.1.1,hc.1.2,hc.2.2⟩
    refine Or.inr ⟨f,g,hadj, fun k => ⟨?_, ?_⟩⟩
    · intro hk
      obtain ⟨a,b,c,hn,ha,hb,hc⟩ := h.exposed_triple
        ((f.facet.exposed.inter g.facet.exposed).inter k.facet.exposed)
        (x := x) ⟨⟨⟨hp,hf⟩,⟨hp,hg⟩⟩,⟨hp,hk⟩⟩ hv he
      exact FaceKey.eq_of_shared_triple hi hfg hn
        ⟨ha.1.1.2,hb.1.1.2,hc.1.1.2⟩ ⟨ha.1.2.2,hb.1.2.2,hc.1.2.2⟩
        ⟨ha.2.2,hb.2.2,hc.2.2⟩
    · rintro (rfl | rfl)
      · exact hf
      · exact hg
  refine Or.inl ⟨f, fun k => ⟨?_, ?_⟩⟩
  · intro hk
    by_contra hne
    exact hg ⟨k,hk,Ne.symm hne⟩
  · rintro rfl
    exact hf

end CrystalLean.Classification.Polytope
end
