module
public import CrystalLean.CycleAngles
public import CrystalLean.FanMetric

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope
open scoped RealInnerProductSpace
open Set Submodule CrystalLean.Census FamilyGraph.Graph

/-! # Weighted projected angles on a polygonal face

Vertices lie on the level one plane of a linear functional. Projecting
the diagonals orthogonally to each radial direction preserves the
nonnegative linear relations used to split its angle. The weights
may be different at every vertex, and only additivity in the angle
variable is used. -/

variable {P : Set E}

theorem projRay_ne_of_level (L : E →ₗ[ℝ] ℝ) {x y : E}
    (hx : L x = 1) (hy : L y = 1) (hne : x ≠ y) : projRay x y ≠ 0 := by
  intro he
  have h := sub_eq_zero.mp he
  have hs := congrArg L h
  rw [map_smul,hx,smul_eq_mul,mul_one,hy] at hs
  rw [← hs,one_smul] at h
  exact hne h.symm

theorem rayAngle_split {x y z w : E} {r s : ℝ}
    (hw : projRay y w ≠ 0) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (he : w-y = r • (x-y) + s • (z-y)) :
    rayAngle y x z = rayAngle y x w + rayAngle y w z := by
  unfold rayAngle
  apply InnerProductGeometry.angle_eq_angle_add_add_angle_add_of_mem_span hw
  rw [Submodule.mem_span_pair]
  refine ⟨⟨r,hr⟩,⟨s,hs⟩,?_⟩
  have h := congrArg (ℝ ∙ y)ᗮ.starProjection he
  simp only [map_add,map_smul,map_sub,
    Submodule.starProjection_orthogonalComplement_singleton_eq_zero,sub_zero] at h
  simp only [projRay_orthogonal]
  exact h.symm

theorem independent_of_level (L : E →ₗ[ℝ] ℝ) (hl : ∀ x ∈ P, L x = 1)
    {x y z : Vertex P} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    LinearIndependent ℝ ![(x:E),(y:E),(z:E)] := by
  have hxy' := Subtype.coe_injective.ne hxy
  have hxz' := Subtype.coe_injective.ne hxz
  have hyz' := Subtype.coe_injective.ne hyz
  have hc : ¬ Collinear ℝ ({(x:E),(y:E),(z:E)} : Set E) := by
    intro h
    rcases h.wbtw_or_wbtw_or_wbtw with h|h|h
    · exact ((mem_extremePoints_iff_forall_segment.mp y.property).2 _ x.property.1 _ z.property.1
        (mem_segment_iff_wbtw.mpr h)).elim hxy' hyz'.symm
    · exact ((mem_extremePoints_iff_forall_segment.mp z.property).2 _ y.property.1 _ x.property.1
        (mem_segment_iff_wbtw.mpr h)).elim hyz' hxz'
    · exact ((mem_extremePoints_iff_forall_segment.mp x.property).2 _ z.property.1 _ y.property.1
        (mem_segment_iff_wbtw.mpr h)).elim hxz'.symm hxy'.symm
  have ha := affineIndependent_iff_not_collinear_set.mpr hc
  apply Fintype.linearIndependent_iff.mpr
  intro d hd i
  have hsum : ∑ j, d j = 0 := by
    have hs := congrArg L hd
    simp [Fin.sum_univ_three,map_smul,hl _ x.property.1,hl _ y.property.1,hl _ z.property.1] at hs
    simpa [Fin.sum_univ_three] using hs
  exact ha.eq_zero_of_sum_eq_zero hsum hd i (Finset.mem_univ i)

namespace Cycle

def weightedTriangle (W : E → ℝ →ₗ[ℚ] ℝ) (x y z : E) : ℝ :=
  W y (rayAngle y x z) + W z (rayAngle z y x) + W x (rayAngle x z y)

variable (c : Cycle P) (h : FiniteHull P) (hd : Module.finrank ℝ (vectorSpan ℝ P) = 2)
variable (L : E →ₗ[ℝ] ℝ) (hl : ∀ x ∈ P, L x = 1) (W : E → ℝ →ₗ[ℚ] ℝ)

def weightedSum := ∑ i ∈ Finset.range c.n,
  W (c.point i) (rayAngle (c.point i) (c.point (prev c.n i)) (c.point (i+1)))

include hl in
theorem fan_independent (k : ℕ) (hk : k < c.n-2) :
    LinearIndependent ℝ ![c.point 0,c.point (k+1),c.point (k+2)] := by
  have ne (i j : ℕ) (hi : i < c.n) (hj : j < c.n) (hne : i ≠ j) : c.g i ≠ c.g j :=
    fun he => hne (c.inj hi hj he)
  exact independent_of_level L hl (ne 0 (k+1) (by omega) (by omega) (by omega))
    (ne 0 (k+2) (by omega) (by omega) (by omega))
    (ne (k+1) (k+2) (by omega) (by omega) (by omega))

include h hd hl in
private theorem weighted_aux (k : ℕ) (hk : k+3 ≤ c.n) :
    (∑ i ∈ Finset.range (k+1),
      W (c.point (i+1)) (rayAngle (c.point (i+1)) (c.point i) (c.point (i+2)))) +
    W (c.point (k+2)) (rayAngle (c.point (k+2)) (c.point (k+1)) (c.point 0)) +
    W (c.point 0) (rayAngle (c.point 0) (c.point (k+2)) (c.point 1)) =
    ∑ i ∈ Finset.range (k+1), weightedTriangle W (c.point 0) (c.point (i+1)) (c.point (i+2)) := by
  induction k with
  | zero => simp [weightedTriangle]
  | succ k ih =>
    have hdiag : c.point (k+2) ≠ c.point 0 :=
      fun e => (show k+2 ≠ 0 by omega) (c.point_inj (show k+2 < c.n by omega)
        (show 0 < c.n by omega) e)
    have hs := ih (by omega)
    have hlev (i : ℕ) : L (c.point i) = 1 := hl _ (c.g i).property.1
    obtain ⟨a,b,ha,hb,he⟩ := c.inward h hd k hk
    obtain ⟨u,t,hu,ht,he'⟩ := c.sweep h hd (k+1) hk
    rw [add_comm (u • _ : E)] at he'
    have h₀ := rayAngle_split (projRay_ne_of_level L (hlev 0) (hlev (k+2)) hdiag.symm)
      ht hu he'
    have h₂ := rayAngle_split (projRay_ne_of_level L (hlev (k+2)) (hlev 0) hdiag) ha hb.le he
    rw [Finset.sum_range_succ _ (k+1),
      Finset.sum_range_succ (fun i => weightedTriangle W _ _ _) (k+1)]
    change (∑ i ∈ Finset.range (k+1),
      W (c.point (i+1)) (rayAngle (c.point (i+1)) (c.point i) (c.point (i+2)))) +
      W (c.point (k+2)) (rayAngle (c.point (k+2)) (c.point (k+1)) (c.point (k+3))) +
      W (c.point (k+3)) (rayAngle (c.point (k+3)) (c.point (k+2)) (c.point 0)) +
      W (c.point 0) (rayAngle (c.point 0) (c.point (k+3)) (c.point 1)) =
      (∑ i ∈ Finset.range (k+1),
        weightedTriangle W (c.point 0) (c.point (i+1)) (c.point (i+2))) +
        weightedTriangle W (c.point 0) (c.point (k+2)) (c.point (k+3))
    rw [h₀,h₂,map_add,map_add,← hs]
    unfold weightedTriangle
    ring

include h hd hl in
theorem weighted_triangulate :
    c.weightedSum W = ∑ k ∈ Finset.range (c.n-2),
      weightedTriangle W (c.point 0) (c.point (k+1)) (c.point (k+2)) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le c.lower
  rw [Nat.add_comm] at hk
  have hs := c.weighted_aux h hd L hl W k hk.ge
  have he := c.point_closed
  unfold weightedSum
  rw [hk] at he ⊢
  rw [Finset.sum_range_succ',Finset.sum_range_succ]
  simp only [prev, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, he]
  exact hs

theorem fan_cover (y : Vertex P) (hy : c.g 0 ≠ y) :
    ∃ k < c.n-2, c.g (k+1) = y ∨ c.g (k+2) = y := by
  obtain ⟨i,hi,rfl⟩ := c.cover y
  have hl := c.lower
  have hne : i ≠ 0 := by rintro rfl; exact hy rfl
  by_cases h : i = 1
  · exact ⟨0,by omega,.inl (by rw [h])⟩
  · exact ⟨i-2,by omega,.inr (by rw [Nat.sub_add_cancel (by omega)])⟩

end Cycle
end CrystalLean.Classification.Polytope
end
