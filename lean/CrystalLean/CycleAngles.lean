module
public import CrystalLean.PyramidAngles
public import CrystalLean.PolygonCycle
public import CrystalLean.PolyPairs
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace
open Set

open CornerCases FamilyGraph
namespace Polytope
variable {P : Set E}

open Real EuclideanGeometry FamilyGraph.Graph

/-! # Angles of the edge cycle
The two boundary edges at a vertex generate its tangent cone. Propagating
this relation from vertex 1 shows that the diagonals from vertex 0 occur
in order in its wedge. This gives the two angle splits used in the fan
triangulation without a separate assumption on crossing diagonals. -/

namespace Cycle
variable (c : Cycle P) (h : FiniteHull P) (hd : Module.finrank ℝ (vectorSpan ℝ P) = 2)

def point (i : ℕ) : E := c.g i

theorem point_inj : Set.InjOn c.point (Set.Iio c.n) :=
  fun _ hi _ hj e => c.inj hi hj (Subtype.ext e)

theorem point_closed : c.point c.n = c.point 0 := congrArg Subtype.val c.closed

include h hd in
theorem inward (k : ℕ) (hk : k+3 < c.n) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 < b ∧ c.point 0 - c.point (k+2) =
      a • (c.point (k+1) - c.point (k+2)) + b • (c.point (k+3) - c.point (k+2)) := by
  have h₁ := (c.side (k+1) (by omega)).symm
  have h₂ := c.side (k+2) (by omega)
  have ne (i j : ℕ) (hi : i < c.n) (hj : j < c.n) (hne : i ≠ j) : c.g i ≠ c.g j :=
    fun he => hne (c.inj hi hj he)
  have dif := ne (k+1) (k+3) (by omega) hk (by omega)
  obtain ⟨a,b,ha,hb,he⟩ := (h.pair (c.g (k+2)) (c.g (k+1)) (c.g (k+3)) 0
    (fun _ _ => le_rfl) (fun w e _ => h₁.exhaust_pair hd h₂ dif w e)).2 (c.g 0) rfl
  refine ⟨a,b,ha,lt_of_le_of_ne hb ?_,he⟩
  intro hb0
  obtain ⟨L,hL,hpos⟩ := h₁.exposing_form
  have ht := hpos (c.g 0) (ne _ _ (by omega) (by omega) (by omega))
    (ne _ _ (by omega) (by omega) (by omega))
  rw [he,← hb0,zero_smul,add_zero,map_smul,hL,smul_zero] at ht
  exact (lt_irrefl _ ht)

include h hd in
theorem sweep (k : ℕ) (hk : k+2 < c.n) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ c.point (k+1) - c.point 0 =
      a • (c.point 1 - c.point 0) + b • (c.point (k+2) - c.point 0) := by
  induction k with
  | zero => exact ⟨1,0,zero_le_one,le_rfl,by simp⟩
  | succ k ih =>
    obtain ⟨u,t,hu,_,he⟩ := ih (by omega)
    obtain ⟨a,b,ha,hb,he'⟩ := c.inward h hd k hk
    let d := a+b-1-a*t
    have lin : d • (c.point (k+2) - c.point 0) =
        (a*u) • (c.point 1 - c.point 0) + b • (c.point (k+3) - c.point 0) := by
      unfold d
      linear_combination (norm := module) he' + a • he
    obtain ⟨f,hf⟩ := h.expose (c.g 0)
    have neg (i : ℕ) (hi : 0 < i) (hn : i < c.n) : f (c.point i - c.point 0) < 0 := by
      rw [map_sub]
      exact sub_neg.mpr (hf _ fun e => hi.ne' (c.inj hn (by change 0 < c.n; omega) e))
    have dpos : 0 < d := by
      have hh := congrArg f lin
      simp only [map_smul,map_add,smul_eq_mul] at hh
      by_contra! hn
      have h₁ := mul_nonneg_of_nonpos_of_nonpos hn (neg (k+2) (by omega) (by omega)).le
      have h₂ := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha hu) (neg 1 (by omega) (by omega)).le
      have h₃ := mul_neg_of_pos_of_neg hb (neg (k+3) (by omega) (by omega))
      linarith only [hh,h₁,h₂,h₃]
    refine ⟨d⁻¹*(a*u),d⁻¹*b,by positivity,by positivity,?_⟩
    rw [mul_smul d⁻¹ (a*u),mul_smul d⁻¹ b,← smul_add,← lin,inv_smul_smul₀ dpos.ne']

include h hd in
private theorem triangulate (k : ℕ) (hk : k+3 ≤ c.n) :
    (∑ i ∈ Finset.range (k+1), ∠ (c.point i) (c.point (i+1)) (c.point (i+2))) +
      ∠ (c.point (k+1)) (c.point (k+2)) (c.point 0) + ∠ (c.point (k+2)) (c.point 0) (c.point 1) =
      ((k:ℝ)+1)*π := by
  have hne (i : ℕ) (hi : 0 < i) (hn : i < c.n) : c.point i ≠ c.point 0 := by
    intro h
    exact hi.ne' (c.point_inj hn (by change 0 < c.n; omega) h)
  induction k with
  | zero =>
    norm_num
    exact angle_add_angle_add_angle_eq_pi (c.point 2) (hne 1 (by decide) (by omega))
  | succ k ih =>
    have hdiag := hne (k+2) (by omega) (by omega)
    have hs := ih (by omega)

    obtain ⟨a,b,ha,hb,hbdy⟩ := c.inward h hd k hk
    obtain ⟨u,t,hu,ht',hsweep⟩ := c.sweep h hd (k+1) hk
    rw [add_comm (u • _ : E)] at hsweep
    have h₀ := angle_split hdiag ht' hu hsweep
    have h₂ := angle_split hdiag.symm ha hb.le hbdy
    have ht := angle_add_angle_add_angle_eq_pi (c.point (k+3)) hdiag
    rw [Finset.sum_range_succ]
    change (∑ i ∈ Finset.range (k+1), ∠ (c.point i) (c.point (i+1)) (c.point (i+2))) +
      ∠ (c.point (k+1)) (c.point (k+2)) (c.point (k+3)) + ∠ (c.point (k+2)) (c.point (k+3)) (c.point 0) +
      ∠ (c.point (k+3)) (c.point 0) (c.point 1) = ((k.succ:ℝ)+1)*π
    rw [h₀,h₂,Nat.cast_succ]
    linarith only [hs,ht]


include h hd in
theorem angle_sum :
    ∑ i ∈ Finset.range c.n, ∠ (c.point (prev c.n i)) (c.point i) (c.point (i+1)) =
      ((c.n:ℝ)-2)*π := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le c.lower
  rw [Nat.add_comm] at hk
  have hs := c.triangulate h hd k hk.ge
  have he := c.point_closed
  rw [hk] at he ⊢
  rw [Finset.sum_range_succ',Finset.sum_range_succ]
  simp only [prev, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, he]
  push_cast
  linarith only [hs]

theorem incoming (i : ℕ) (hi : i < c.n) : Edge P (c.g (prev c.n i)) (c.g i) := by
  cases i with
  | zero =>
    have en := c.side (c.n-1) (by omega)
    rw [Nat.sub_add_cancel (by omega),c.closed] at en
    simpa [prev] using en
  | succ i => simpa [prev] using c.side i (by omega)

include h hd in
theorem perimeter (L : E →ₗ[ℝ] ℝ) (hl : ∀ x ∈ P, L x = 1) :
    0 < ∑ i ∈ Finset.range c.n, InnerProductGeometry.angle (c.point i) (c.point (i+1)) ∧
    (∑ i ∈ Finset.range c.n, InnerProductGeometry.angle (c.point i) (c.point (i+1))) < 2*π := by
  refine angular_perimeter c.lower c.point c.point_closed
    (fun i hi => Subtype.coe_injective.ne (c.side i hi).1)
    L (fun i _ => hl _ (c.g i).property.1) ?_ (c.angle_sum h hd)
  intro i hi
  obtain ⟨e,he⟩ := h.expose (c.g i)
  exact corner_lt L (hl _ (c.g i).property.1) (hl _ (c.g _).property.1)
    (hl _ (c.g _).property.1) e.toLinearMap (he _ (c.incoming i hi).1)
    (he _ (c.side i hi).1.symm)

end Cycle

end Polytope

end CrystalLean.Classification
end

