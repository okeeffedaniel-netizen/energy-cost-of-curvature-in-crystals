module
public import CrystalLean.FacetWalk
public import CrystalLean.PolyGraph
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope
open Set
open scoped RealInnerProductSpace

variable {P : Set E}

/-- A single strictly feasible point suffices for a finite family of halfspaces. -/
theorem interior_halfspaces {ι : Type*} [Finite ι] {N : ι → E} {B : ι → ℝ}
    (eq : P = {x | ∀ i, ⟪N i,x⟫ ≤ B i})
    (hi : ∃ x, ∀ i, ⟪N i,x⟫ < B i) : (interior P).Nonempty := by
  obtain ⟨x,hx⟩ := hi
  let U (i : ι) := {y : E | ⟪N i,y⟫ < B i}
  have hu (i : ι) : IsOpen (U i) := isOpen_lt (by fun_prop) continuous_const
  rw [eq]
  refine ⟨x,mem_interior.mpr ⟨⋂ i, U i,?_,isOpen_iInter_of_finite hu,mem_iInter.mpr hx⟩⟩
  exact fun y hy i => (show ⟪N i,y⟫ < B i from mem_iInter.mp hy i).le

theorem model_hull (hm : Model P) : FiniteHull P ∧ (interior P).Nonempty := by
  cases hm with
  | box l hl =>
    exact ⟨⟨_,finite_range _,(BoxGraph.brick_eq_hull l hl).symm⟩,
      interior_halfspaces (BoxTriads.region_halfspaces l) (BoxTriads.strict_point hl)⟩
  | simplex =>
    exact ⟨⟨_,finite_range _,SimplexModelHull.model_hull⟩,
      interior_halfspaces SimplexTriads.region_halfspaces SimplexTriads.strict_point⟩
  | prism L hL =>
    exact ⟨⟨_,finite_range _,PrismModelHull.model_hull hL.le⟩,
      interior_halfspaces (PrismTriads.region_halfspaces L) (PrismTriads.strict_point hL)⟩

/-- Every similarity image in the three families is a full-dimensional polytope. -/
theorem listed_hull (hp : Listed P) : FiniteHull P ∧ (interior P).Nonempty := by
  obtain ⟨M,o,Q,s,hm,hs,rfl⟩ := hp
  obtain ⟨⟨u,hu,he⟩,x,hx⟩ := model_hull hm
  constructor
  · let f : E →ᵃ[ℝ] E := AffineMap.const ℝ E o +
      (Q.toLinearEquiv.toLinearMap.comp (s • (LinearMap.id : E →ₗ[ℝ] E))).toAffineMap
    refine ⟨f '' u,hu.image f,?_⟩
    change convexHull ℝ (f '' u) = f '' M
    rw [← f.image_convexHull,he]
  · let g (y : E) := s⁻¹ • Q.symm (y - o)
    have hg : Continuous g := by unfold g; fun_prop
    refine ⟨o + Q (s • x),mem_interior.mpr
      ⟨g ⁻¹' interior M,?_,isOpen_interior.preimage hg,?_⟩⟩
    · intro y hy
      refine ⟨g y,interior_subset (show g y ∈ interior M from hy),?_⟩
      change o + Q (s • (s⁻¹ • Q.symm (y - o))) = y
      rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul,Q.apply_symm_apply,add_comm,sub_add_cancel]
    · change s⁻¹ • Q.symm (o + Q (s • x) - o) ∈ interior M
      rw [add_sub_cancel_left,Q.symm_apply_apply,smul_smul,inv_mul_cancel₀ hs.ne',one_smul]
      exact hx

end CrystalLean.Classification.Polytope
end
