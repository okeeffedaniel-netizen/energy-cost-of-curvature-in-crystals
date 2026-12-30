module
public import CrystalLean.EdgeMeridians
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace
open Set

open CornerCases FamilyGraph
namespace Polytope
variable {P : Set E}

open CrystalLean.Census ModelUnfolding InnerProductGeometry Real

/-- The set of nonzero transverse displacements in the facet.
The origin on the edge may be taken at an endpoint, since shifting
along the edge does not change the orthogonal projections. -/
def transverse (v w : Vertex P) (n : E) (b : ℝ) : Set E :=
  {u | u ≠ 0 ∧ ∃ x ∈ P, ⟪n,x⟫ = b ∧ projRay ((w:E)-v) (x-v) = u}

def opening (v w : Vertex P) (n : E) (b : ℝ) : ℝ :=
  sSup {θ | ∃ x ∈ transverse v w n b, ∃ y ∈ transverse v w n b, angle x y = θ}

def edgeDeficit (v w : Vertex P) : ℝ :=
  2*π - ∑ᶠ q : {q : E × ℝ // Incident v w q.1 q.2}, opening v w q.val.1 q.val.2

theorem angle_in_wedge {u v x y : E} (hx : x ≠ 0) (hy : y ≠ 0)
    (sx : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ x = a • u + b • v)
    (sy : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ y = a • u + b • v) :
    angle x y ≤ angle u v := by
  obtain ⟨a,b,ha,hb,ex⟩ := sx
  obtain ⟨c,d,hc,hd,ey⟩ := sy
  have ax : angle u v = angle u x + angle x v := by
    apply angle_eq_angle_add_add_angle_add_of_mem_span hx
    rw [Submodule.mem_span_pair]
    exact ⟨⟨a,ha⟩,⟨b,hb⟩,ex.symm⟩
  have ay : angle u v = angle u y + angle y v := by
    apply angle_eq_angle_add_add_angle_add_of_mem_span hy
    rw [Submodule.mem_span_pair]
    exact ⟨⟨c,hc⟩,⟨d,hd⟩,ey.symm⟩
  have h₁ := angle_le_angle_add_angle x u y
  have h₂ := angle_le_angle_add_angle x v y
  rw [angle_comm x u] at h₁
  rw [angle_comm v y] at h₂
  linarith

theorem opening_of_wedge {v w : Vertex P} {n : E} {b : ℝ} {x y : E}
    (hx : x ∈ transverse v w n b) (hy : y ∈ transverse v w n b)
    (hs : ∀ z ∈ transverse v w n b, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z = a • x + b • y) :
    opening v w n b = angle x y := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨_,hx,_,hy,rfl⟩,?_⟩
  rintro _ ⟨p,hp,q,hq,rfl⟩
  exact angle_in_wedge hp.1 hq.1 (hs _ hp) (hs _ hq)

end Polytope

end CrystalLean.Classification
end

