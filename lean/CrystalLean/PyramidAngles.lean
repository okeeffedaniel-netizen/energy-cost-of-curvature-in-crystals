module
public import CrystalLean.PolygonSum
public import CrystalLean.PolyGraph

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace
open Set

open CornerCases FamilyGraph
namespace Polytope
variable {P : Set E}

open EuclideanGeometry Real FamilyGraph.Graph

/-! # The angular perimeter of a plane section
Compare the lateral triangles of the pyramid from the origin to the
section polygon. Their angles at each polygon vertex strictly exceed
the corresponding plane angle, since the origin is off the section. -/

theorem apex_bounds {x y : E} (L : E →ₗ[ℝ] ℝ) (lx : L x = 1)
    (ly : L y = 1) (hne : x ≠ y) :
    0 < InnerProductGeometry.angle x y ∧ InnerProductGeometry.angle x y < π := by
  constructor
  · refine lt_of_le_of_ne (InnerProductGeometry.angle_nonneg _ _) ?_
    intro he
    obtain ⟨_,r,_,hr⟩ := InnerProductGeometry.angle_eq_zero_iff.mp he.symm
    rw [hr,map_smul,lx,smul_eq_mul,mul_one] at ly
    exact hne (by rw [hr,ly,one_smul])
  · refine lt_of_le_of_ne (InnerProductGeometry.angle_le_pi _ _) ?_
    intro he
    obtain ⟨_,r,hr,heq⟩ := InnerProductGeometry.angle_eq_pi_iff.mp he
    rw [heq,map_smul,lx,smul_eq_mul,mul_one] at ly
    linarith

theorem corner_lt {x y z : E} (L : E →ₗ[ℝ] ℝ) (lx : L x = 1)
    (ly : L y = 1) (lz : L z = 1) (e : E →ₗ[ℝ] ℝ)
    (hy : e y < e x) (hz : e z < e x) :
    ∠ y x z < ∠ y x (0 : E) + ∠ (0 : E) x z := by
  have hne : 0-x ≠ 0 := sub_ne_zero.mpr (by intro h; simp [← h] at lx)
  refine lt_of_le_of_ne (InnerProductGeometry.angle_le_angle_add_angle
    (y-x) (0-x) (z-x)) ?_
  intro he
  rcases (InnerProductGeometry.angle_eq_angle_add_angle_iff hne).mp he with hp | hs
  · obtain ⟨_,r,hr,heq⟩ := InnerProductGeometry.angle_eq_pi_iff.mp hp
    have he' := congrArg e heq
    simp only [vsub_eq_sub,map_sub,map_smul,smul_eq_mul] at he'
    linarith only [hz,he',mul_pos_of_neg_of_neg hr (sub_neg.mpr hy)]
  · obtain ⟨a,b,h⟩ := Submodule.mem_span_pair.mp hs
    have hh := congrArg L h
    simp [NNReal.smul_def,map_sub,lx,ly,lz] at hh

theorem angular_perimeter {n : ℕ} (hn : 3 ≤ n) (p : ℕ → E) (hp : p n = p 0)
    (adj : ∀ i < n, p i ≠ p (i+1)) (L : E →ₗ[ℝ] ℝ) (hl : ∀ i < n, L (p i) = 1)
    (hc : ∀ i < n, ∠ (p (prev n i)) (p i) (p (i+1)) <
      ∠ (p (prev n i)) (p i) (0 : E) + ∠ (0 : E) (p i) (p (i+1)))
    (hs : ∑ i ∈ Finset.range n, ∠ (p (prev n i)) (p i) (p (i+1)) = ((n:ℝ)-2)*π) :
    0 < ∑ i ∈ Finset.range n, InnerProductGeometry.angle (p i) (p (i+1)) ∧
    (∑ i ∈ Finset.range n, InnerProductGeometry.angle (p i) (p (i+1))) < 2*π := by
  have nh := Finset.nonempty_range_iff.mpr (show n ≠ 0 by omega)
  constructor
  · refine Finset.sum_pos ?_ nh
    intro i hi
    have ih := Finset.mem_range.mp hi
    refine (apex_bounds L (hl i ih) ?_ (adj i ih)).1
    by_cases h : i + 1 = n
    · rw [h,hp,hl 0 (by omega)]
    exact hl _ (by omega)
  have ht : (∑ i ∈ Finset.range n, (∠ (p i) (p (i+1)) (0 : E) +
      InnerProductGeometry.angle (p i) (p (i+1)) + ∠ (0 : E) (p i) (p (i+1)))) =
      ∑ _i ∈ Finset.range n, π := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have h := angle_add_angle_add_angle_eq_pi (0 : E) (adj i (Finset.mem_range.mp hi)).symm
    rw [EuclideanGeometry.angle_comm _ (0 : E)] at h
    simpa [EuclideanGeometry.angle] using h
  have hlt := Finset.sum_lt_sum_of_nonempty nh (fun i hi => hc i (Finset.mem_range.mp hi))
  have hrot : (∑ i ∈ Finset.range n, ∠ (p (prev n i)) (p i) (0 : E)) =
      ∑ i ∈ Finset.range n, ∠ (p i) (p (i+1)) (0 : E) := by
    cases n with
    | zero => omega
    | succ k =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ (n := k)]
      simp [prev,hp]
  rw [hs,Finset.sum_add_distrib,hrot] at hlt
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul] at ht
  linarith only [hlt,ht]

end Polytope

end CrystalLean.Classification
end

