module
public import CrystalLean.FiveExclusion
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Mathlib.Geometry.Euclidean.Triangle
@[expose] public section

/-! §10.5. Splitting a polygon corner along a ray in its closed wedge. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open EuclideanGeometry

/-- A nonzero diagonal in the wedge splits its angle, including a diagonal
which lies on one of the two sides. -/
theorem angle_split {v x y z : E} {r s : ℝ} (hz : z ≠ v)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (h : z-v = r • (x-v) + s • (y-v)) :
    ∠ x v y = ∠ x v z + ∠ z v y := by
  change InnerProductGeometry.angle (x-v) (y-v) =
    InnerProductGeometry.angle (x-v) (z-v) + InnerProductGeometry.angle (z-v) (y-v)
  apply InnerProductGeometry.angle_eq_angle_add_add_angle_add_of_mem_span (sub_ne_zero.mpr hz)
  rw [Submodule.mem_span_pair]
  exact ⟨⟨r,hr⟩, ⟨s,hs⟩, h.symm⟩

/-- The strictly positive version also covers a straight angle when the
weighted vectors happen to cancel. -/
theorem angle_split_pos {v x y z : E} {r s : ℝ} (hy : y ≠ v)
    (hr : 0 < r) (hs : 0 < s) (h : z-v = r • (x-v) + s • (y-v)) :
    ∠ x v y = ∠ x v z + ∠ z v y := by
  have eq := InnerProductGeometry.angle_eq_angle_add_add_angle_add (r • (x-v))
    (smul_ne_zero hs.ne' (sub_ne_zero.mpr hy))
  rw [← h, InnerProductGeometry.angle_smul_left_of_pos _ _ hr,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hs,
    InnerProductGeometry.angle_smul_left_of_pos _ _ hr,
    InnerProductGeometry.angle_smul_left_of_pos _ _ hs,
    InnerProductGeometry.angle_comm (y-v) (z-v)] at eq
  exact eq

/-- A diagonal intersecting the opposite chord splits the corner. -/
theorem angle_split_of_openSegment {x y z w p : E} (hw : w ≠ y)
    (hp : p ∈ openSegment ℝ x z) (hp' : p ∈ openSegment ℝ y w) :
    ∠ x y z = ∠ x y w + ∠ w y z := by
  have shift {i j : E} {r s : ℝ} (hsum : r+s = 1) (hpt : r • i + s • j = p) :
      p-y = r • (i-y) + s • (j-y) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, hpt, ← add_smul, hsum, one_smul]
  obtain ⟨a,b,ha,hb,hab,hxz⟩ := hp
  obtain ⟨c,d,_,hd,hcd,hyw⟩ := hp'
  have hdy := shift hcd hyw
  rw [sub_self, smul_zero, zero_add] at hdy
  have hpy : p ≠ y := sub_ne_zero.mp (hdy ▸ smul_ne_zero hd.ne' (sub_ne_zero.mpr hw))
  have hdy' : d • (w -ᵥ y) = p -ᵥ y := hdy.symm
  rw [angle_split hpy ha.le hb.le (shift hab hxz),
    angle_smul_right_of_pos x hd hdy', angle_smul_left_of_pos z hd hdy']

end CrystalLean.Classification
end
