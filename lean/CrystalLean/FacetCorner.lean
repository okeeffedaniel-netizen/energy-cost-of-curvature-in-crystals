module
public import CrystalLean.FacetSection
public import CrystalLean.CycleAngles

@[expose] public section
/-! The corner angle of a spherical facet polygon equals the opening
measured from all transverse displacements in the original facet. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope
open Set CrystalLean.Census ModelUnfolding InnerProductGeometry
open scoped RealInnerProductSpace InnerProductSpace

variable {P : Set E}

namespace Cycle
open FamilyGraph.Graph

/-- The previous and following sides are the two distinct neighbours
at each vertex, including the wrap at index zero. -/
theorem corner_edges (c : Cycle P) {i : ℕ} (hi : i < c.n) :
    Edge P (c.g i) (c.g (prev c.n i)) ∧ Edge P (c.g i) (c.g (i+1)) ∧
      c.g (prev c.n i) ≠ c.g (i+1) := by
  have hn := c.lower
  refine ⟨?_,c.side i hi,?_⟩
  · have h := (c.side (prev c.n i) (by unfold prev; split <;> omega)).symm
    by_cases hz : i = 0
    · subst i
      rw [show prev c.n 0 + 1 = c.n by simp [prev]; omega,c.closed] at h
      exact h
    · rwa [show prev c.n i + 1 = i by simp [prev,hz]; omega] at h
  · intro eq
    have hp : prev c.n i < c.n := by unfold prev; split <;> omega
    rcases (show i+1 ≤ c.n by omega).eq_or_lt with he|he
    · rw [he,c.closed] at eq
      have := c.inj hp (show 0 < c.n by omega) eq
      unfold prev at this
      split at this <;> omega
    · have := c.inj hp he eq
      unfold prev at this
      split at this <;> omega

end Cycle

namespace VertexSection
variable {v w : Vertex P} {n : E} {b : ℝ} (s : VertexSection v)

theorem corner_cone (h : FiniteHull P) (hi : (interior P).Nonempty)
    (hf : Facet P n b) (hv : ⟪n,(v:E)⟫ = b) {x y z : Vertex (s.cut n b)}
    (ey : Edge (s.cut n b) x y) (ez : Edge (s.cut n b) x z) (hne : y ≠ z)
    {p : E} (hp : p ∈ s.cut n b) :
    ∃ a d : ℝ, 0 ≤ a ∧ 0 ≤ d ∧ p-x = a • ((y:E)-x) + d • ((z:E)-x) := by
  have hd := s.dimension h hi hf hv
  have cover (q : Vertex (s.cut n b)) (eq : Edge (s.cut n b) x q) :
      ∃ i : Fin 2, ![y,z] i = q := by
    rcases ey.exhaust_pair hd ez hne q eq with e | e
    · exact ⟨0,e.symm⟩
    · exact ⟨1,e.symm⟩
  obtain ⟨a,ha,he⟩ := (s.cut_finite h n b).conic x ![y,z] cover hp
  rw [Fin.sum_univ_two] at he
  exact ⟨a 0,a 1,ha 0,ha 1,he⟩

theorem vertex_lift (e : Edge P v w) {x y : Vertex (s.cut n b)}
    (hw : (x:E) = s.normalize w) (ey : Edge (s.cut n b) x y) :
    ∃ a : ℝ, 0 < a ∧ a • projRay ((w:E)-v) (y:E) ∈ transverse v w n b := by
  obtain ⟨u,hu⟩ := extremePoints_convexHull_subset y.property
  change s.normalize u.val = (y:E) at hu
  have hne : u.val ≠ w := by
    intro eq
    apply ey.1
    exact Subtype.ext (hw.trans ((congrArg (fun t : Vertex P => s.normalize t) eq).symm.trans hu))
  have hp := s.positive u.val u.property.1.1.symm
  refine ⟨_,hp,?_⟩
  rw [← hu,normalize,projRay_orthogonal,map_smul,smul_inv_smul₀ hp.ne',← projRay_orthogonal]
  exact ⟨e.proj_ne_zero u.property.1 hne,u.val,u.val.property.1,u.property.2,rfl⟩

theorem projected_cone (h : FiniteHull P) (hi : (interior P).Nonempty)
    (hf : Facet P n b) (hv : ⟪n,(v:E)⟫ = b) {x y z : Vertex (s.cut n b)}
    (ey : Edge (s.cut n b) x y) (ez : Edge (s.cut n b) x z) (hne : y ≠ z)
    (hw : (x:E) = s.normalize w) {u : E} (hu : u ∈ transverse v w n b) :
    ∃ a d : ℝ, 0 ≤ a ∧ 0 ≤ d ∧ u =
      a • projRay ((w:E)-v) (y:E) + d • projRay ((w:E)-v) (z:E) := by
  obtain ⟨_,p,hp,ep,rfl⟩ := hu
  obtain ⟨t,ht,q,hq,eq⟩ := s.conic h hf hv hp ep
  obtain ⟨a,d,ha,hd,ed⟩ := s.corner_cone h hi hf hv ey ez hne hq
  let L := (ℝ ∙ ((w:E)-v))ᗮ.starProjection
  have hx : L (x:E) = 0 := by
    rw [hw,normalize,map_smul]
    unfold L
    rw [Submodule.starProjection_orthogonalComplement_singleton_eq_zero,smul_zero]
  have hq' : L q = a • L (y:E) + d • L (z:E) := by
    have hh := congrArg L ed
    rwa [map_sub,map_add,map_smul,map_smul,map_sub,map_sub,hx,sub_zero,sub_zero,sub_zero] at hh
  refine ⟨t*a,t*d,mul_nonneg ht ha,mul_nonneg ht hd,?_⟩
  simp only [projRay_orthogonal]
  change L (p-v) = (t*a) • L (y:E) + (t*d) • L (z:E)
  rw [eq,map_smul,hq',smul_add,mul_smul,mul_smul]

theorem corner_opening (h : FiniteHull P) (hi : (interior P).Nonempty)
    (hf : Facet P n b) (hv : ⟪n,(v:E)⟫ = b) {x y z : Vertex (s.cut n b)}
    (ey : Edge (s.cut n b) x y) (ez : Edge (s.cut n b) x z) (hne : y ≠ z)
    (e : Edge P v w) (hw : (x:E) = s.normalize w) :
    opening v w n b = rayAngle (x:E) (y:E) (z:E) := by
  obtain ⟨a,ha,hay⟩ := s.vertex_lift e hw ey
  obtain ⟨d,hd,hdz⟩ := s.vertex_lift e hw ez
  have hs (u : E) (hu : u ∈ transverse v w n b) :
      ∃ i j : ℝ, 0 ≤ i ∧ 0 ≤ j ∧ u =
        i • a • projRay ((w:E)-v) (y:E) + j • d • projRay ((w:E)-v) (z:E) := by
    obtain ⟨r,t,hr,ht,eq⟩ := s.projected_cone h hi hf hv ey ez hne hw hu
    refine ⟨r/a,t/d,div_nonneg hr ha.le,div_nonneg ht hd.le,?_⟩
    rw [smul_smul,smul_smul,div_mul_cancel₀ _ ha.ne',div_mul_cancel₀ _ hd.ne',eq]
  have hr := inv_pos.mpr (s.positive w e.1.symm)
  rw [opening_of_wedge hay hdz hs,angle_smul_left_of_pos _ _ ha,angle_smul_right_of_pos _ _ hd,
    hw,normalize,rayAngle]
  have eq (q : E) : projRay ((s.f ((w:E)-v))⁻¹ • ((w:E)-v)) q =
      projRay ((w:E)-v) q := by
    simpa only [one_smul] using projRay_smul ((w:E)-v) q (s := 1) hr.ne'
  rw [eq,eq]

open FamilyGraph.Graph in
theorem cycle_opening (h : FiniteHull P) (hi : (interior P).Nonempty)
    (hf : Facet P n b) (hv : ⟪n,(v:E)⟫ = b) (c : Cycle (s.cut n b))
    {i : ℕ} (hi' : i < c.n) {w : Vertex P} (e : Edge P v w) (hw : (c.g i : E) = s.normalize w) :
    opening v w n b = rayAngle (c.g i : E) (c.g (prev c.n i) : E) (c.g (i+1) : E) := by
  obtain ⟨ey,ez,hne⟩ := c.corner_edges hi'
  exact s.corner_opening h hi hf hv ey ez hne e hw

end VertexSection
end CrystalLean.Classification.Polytope
end
