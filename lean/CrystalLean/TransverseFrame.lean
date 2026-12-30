module
public import CrystalLean.SectorBuild
public import CrystalLean.PyramidAngles
public import CrystalLean.TransverseOpening

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope.EdgeSection
open scoped RealInnerProductSpace
open ModelUnfolding InnerProductGeometry Real Set

/-! # From section edges to consecutive sector frames

The endpoints of the cut segment determine the ordered rays and
the measured facet opening. Consecutive cuts share an extreme point
of the section. Lifting it gives a common third vertex of the two
facets, in addition to the endpoints of the original edge. -/

variable {P : Set E} {v w : Vertex P} (s : EdgeSection v w)
variable {x y z : Vertex s.body} {q p : Through v w}

def unitRay (x : Vertex s.body) : E := ‖(x:E)‖⁻¹ • (x:E)

theorem unitRay_unit (x : Vertex s.body) : ‖s.unitRay x‖ = 1 := by
  have hn := norm_pos_iff.mpr (s.ne_zero x.property.1)
  rw [unitRay,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le),inv_mul_cancel₀ hn.ne']

theorem unitRay_tangent {n : E} (hx : (x:E) ∈ s.cut n) : ⟪n,s.unitRay x⟫ = 0 := by
  rw [unitRay,real_inner_smul_right,hx.2,mul_zero]

theorem unitRay_axis (x : Vertex s.body) : ⟪direction v w,s.unitRay x⟫ = 0 := by
  rw [direction,unitRay,real_inner_smul_left,real_inner_smul_right,
    s.orthogonal x.property.1,mul_zero,mul_zero]

theorem unitRay_angle (x y : Vertex s.body) :
    angle (s.unitRay x) (s.unitRay y) = angle (x:E) (y:E) := by
  rw [unitRay,unitRay,angle_smul_left_of_pos _ _ (inv_pos.mpr
    (norm_pos_iff.mpr (s.ne_zero x.property.1))),angle_smul_right_of_pos _ _
      (inv_pos.mpr (norm_pos_iff.mpr (s.ne_zero y.property.1)))]

theorem unitRay_sin (hxy : x ≠ y) : 0 < sin (angle (s.unitRay x) (s.unitRay y)) := by
  obtain ⟨hp,hq⟩ := apex_bounds s.f (s.level x.property.1) (s.level y.property.1)
    (Subtype.coe_injective.ne hxy)
  rw [s.unitRay_angle]
  exact Real.sin_pos_of_pos_of_lt_pi hp hq

def frame (q : Through v w) (hxy : x ≠ y)
    (hc : s.cut q.val.1 = segment ℝ (x:E) (y:E)) : SectorFrame v w :=
  SectorFrame.of_rays s.edge q.property (s.unitRay_unit x) (s.unitRay_unit y)
    (s.unitRay_tangent (by rw [hc]; exact left_mem_segment _ _ _))
    (s.unitRay_tangent (by rw [hc]; exact right_mem_segment _ _ _))
    (s.unitRay_axis x) (s.unitRay_axis y) (s.unitRay_sin hxy)

theorem frame_key (hxy : x ≠ y) (hc : s.cut q.val.1 = segment ℝ (x:E) (y:E)) :
    (s.frame q hxy hc).key = q := rfl

theorem frame_theta (h : FiniteHull P) (hxy : x ≠ y)
    (hc : s.cut q.val.1 = segment ℝ (x:E) (y:E)) :
    (s.frame q hxy hc).theta = angle (s.unitRay x) (s.unitRay y) :=
  (s.opening_of_cut h q hc).trans (s.unitRay_angle x y).symm

theorem frame_exit (h : FiniteHull P) (hxy : x ≠ y)
    (hc : s.cut q.val.1 = segment ℝ (x:E) (y:E)) :
    (s.frame q hxy hc).exitRay = s.unitRay y := by
  unfold frame
  apply SectorFrame.of_rays_exit
  exact s.frame_theta h hxy hc

theorem strict_off_cut (q : Through v w) (hxy : x ≠ y) (hxz : x ≠ z)
    (hc : s.cut q.val.1 = segment ℝ (y:E) (z:E)) : ⟪q.val.1,s.unitRay x⟫ < 0 := by
  have hx : ⟪q.val.1,(x:E)⟫ < 0 := by
    refine (s.nonpos q.property x.property.1).lt_of_ne ?_
    intro he
    have hm : (x:E) ∈ s.cut q.val.1 := ⟨x.property.1,he⟩
    rw [hc] at hm
    exact ((mem_extremePoints_iff_forall_segment.mp x.property).2 _ y.property.1 _ z.property.1
      hm).elim (Subtype.coe_injective.ne hxy.symm) (Subtype.coe_injective.ne hxz.symm)
  rw [unitRay,real_inner_smul_right]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr (s.ne_zero x.property.1))) hx

include s in
private theorem generator_noncollinear {u : Vertex P} (hu : u ≠ v) (hu' : u ≠ w) :
    ¬ Collinear ℝ ({(v:E),(w:E),(u:E)} : Set E) := by
  intro hc
  have hvw := Subtype.coe_injective.ne s.edge.1
  have huv := Subtype.coe_injective.ne hu
  have huw := Subtype.coe_injective.ne hu'
  rcases hc.wbtw_or_wbtw_or_wbtw with h|h|h
  · exact ((mem_extremePoints_iff_forall_segment.mp w.property).2 _ v.property.1 _ u.property.1
      (mem_segment_iff_wbtw.mpr h)).elim hvw huw
  · exact ((mem_extremePoints_iff_forall_segment.mp u.property).2 _ w.property.1 _ v.property.1
      (mem_segment_iff_wbtw.mpr h)).elim huw.symm huv.symm
  · exact ((mem_extremePoints_iff_forall_segment.mp v.property).2 _ u.property.1 _ w.property.1
      (mem_segment_iff_wbtw.mpr h)).elim huv hvw.symm

theorem adjacent_of_cut (hxy : x ≠ y) (hxz : x ≠ z)
    (hc : s.cut q.val.1 = segment ℝ (x:E) (y:E))
    (hd : s.cut p.val.1 = segment ℝ (y:E) (z:E)) :
    Adjacent P q.val.1 q.val.2 p.val.1 p.val.2 := by
  have hn : q.val.1 ≠ p.val.1 := by
    intro he
    have hp := s.strict_off_cut p hxy hxz hd
    have h₀ : ⟪q.val.1,s.unitRay x⟫ = 0 :=
      s.unitRay_tangent (by rw [hc]; exact left_mem_segment _ _ _)
    rw [he] at h₀
    exact hp.ne h₀
  obtain ⟨u,hu,hu',he⟩ := s.vertex_generator y
  have hq := s.generator_incident q hu hu' (by rw [he,hc]; exact right_mem_segment _ _ _)
  have hp := s.generator_incident p hu hu' (by rw [he,hd]; exact left_mem_segment _ _ _)
  refine ⟨q.property.1,p.property.1,hn,v,w,u,s.generator_noncollinear hu hu',?_⟩
  intro a ha
  simp only [mem_insert_iff,mem_singleton_iff] at ha
  rcases ha with rfl|rfl|rfl
  · exact ⟨v.property.1,q.property.2.1,p.property.2.1⟩
  · exact ⟨w.property.1,q.property.2.2,p.property.2.2⟩
  · exact ⟨u.property.1,hq,hp⟩

theorem frame_next (h : FiniteHull P) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hc : s.cut q.val.1 = segment ℝ (x:E) (y:E))
    (hd : s.cut p.val.1 = segment ℝ (y:E) (z:E)) :
    (s.frame q hxy hc).Next (s.frame p hyz hd) := by
  apply SectorFrame.next_of_support
  · exact s.adjacent_of_cut hxy hxz hc hd
  · exact s.frame_exit h hxy hc
  · rw [s.frame_theta h hxy hc]
    exact s.unitRay_sin hxy
  · rw [s.frame_theta h hyz hd]
    exact s.unitRay_sin hyz
  · exact s.strict_off_cut p hxy hxz hd
  · rw [s.frame_exit h hyz hd]
    exact s.strict_off_cut q hxz.symm hyz.symm hc

end CrystalLean.Classification.Polytope.EdgeSection
end
