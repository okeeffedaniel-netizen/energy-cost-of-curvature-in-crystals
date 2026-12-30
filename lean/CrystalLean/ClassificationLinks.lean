module
public import CrystalLean.PathCriterion
public import CrystalLean.MeridianCircuit
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace
open Set

open CornerCases FamilyGraph
namespace Polytope
variable {P : Set E}

open ModelUnfolding SimpleVertex

/-- The type and angular deficit actually measured by a family of
frames on all incident facets. No short-angle assumption. -/
def Measured (F : Frames P) (t : Turns P) : Prop :=
  ∀ v w, Edge P v w → beta (t v w) = edgeDeficit v w ∧ F.Axial v w (t v w)

/-- Exact remaining spherical link inputs. These are internal proof
obligations, not extra hypotheses of the manuscript's theorem. -/
structure SphericalLinks (P : Set E) : Prop where
  fibres : ∀ F : Frames P, ∀ t : Turns P, Measured F t → ∀ v {n : ℕ}
    (g : Fin n → Vertex P), Ordered t v g → LinkFibres (t v ∘ g)
  metric : ∀ F : Frames P, ∀ t : Turns P, Measured F t → ∀ v
    (g : Fin 5 → Vertex P), Ordered t v g → Short (scaled t v ∘ g)

/-- Classification from the incident wedge geometry, the spherical
link conditions, and the parallel triads. All hull, adjacency, vertex
count, coordinate, corner, two-face and propagation steps are internal. -/
theorem Frames.listed (F : Frames P) (h : FiniteHull P) (hi : (interior P).Nonempty)
    (fans : EdgeFans P) (links : SphericalLinks P) : Listed P := by
  obtain ⟨t,he,hs,ha⟩ := F.turns h hi fans.meridians
  have d : LinkData t := by
    refine ⟨hs,?_,ha.supported h hi,?_,links.metric F t he⟩
    · intro v n g s
      exact (links.fibres F t he v g s).count
    · intro v g s i
      rw [s.actual_deficit h hi,(he v (g i) (s.edge i)).1]
  exact d.listed h hi

/-- Conditional reduction of Theorem 10.1. The left side quantifies
over all continuous loops in the specified regular locus via unfolding
charts. The outstanding geometric inputs are named explicitly. -/
theorem classification_from_links (h : FiniteHull P) (hi : (interior P).Nonempty)
    (fans : EdgeFans P) (links : SphericalLinks P) :
    PathTriads P ↔ Listed P := by
  refine ⟨fun hp => ?_, Listed.paths⟩
  obtain ⟨a,ha,ht⟩ := (path_facet_iff h hi).mp hp
  exact Frames.listed ⟨a,ha,ht⟩ h hi fans links

end Polytope

end CrystalLean.Classification
end

