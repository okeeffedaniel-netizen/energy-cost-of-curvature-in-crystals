module
public import CrystalLean.WeightedRotation

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope.Cycle
open Set CrystalLean.Census

/-! # Summing a sharp bound over all fan triangulations

If the boundary attains the bound, every triangle in every fan is
sharp. Rotating the fan tests the equality conditions on every pair,
including pairs which do not form an edge. -/

variable {P : Set E} (c : Cycle P) (h : FiniteHull P) (hd : Module.finrank ℝ (vectorSpan ℝ P) = 2)
variable (L : E →ₗ[ℝ] ℝ) (hl : ∀ x ∈ P, L x = 1)
variable (W B : E → ℝ →ₗ[ℚ] ℝ) (Q : Vertex P → Prop) (R : Vertex P → Vertex P → Prop)

def TriangleBound (W B : E → ℝ →ₗ[ℚ] ℝ) (Q : Vertex P → Prop) (R : Vertex P → Vertex P → Prop) :=
  ∀ x y z : Vertex P, x ≠ y → x ≠ z → y ≠ z →
    25 ≤ weightedTriangle W x y z ∧
    (weightedTriangle W x y z = 25 →
      weightedTriangle B x y z = 210 ∧ Q x ∧ R x y ∧ R x z)

private theorem fan_distinct (k : ℕ) (hk : k < c.n-2) :
    c.g 0 ≠ c.g (k+1) ∧ c.g 0 ≠ c.g (k+2) ∧ c.g (k+1) ≠ c.g (k+2) := by
  have ne (i j : ℕ) (hi : i < c.n) (hj : j < c.n) (hne : i ≠ j) : c.g i ≠ c.g j :=
    fun he => hne (c.inj hi hj he)
  exact ⟨ne _ _ (by omega) (by omega) (by omega),ne _ _ (by omega) (by omega) (by omega),
    ne _ _ (by omega) (by omega) (by omega)⟩

private theorem sum_const (A : ℝ) :
    ∑ _i ∈ Finset.range (c.n-2), A = A * ((c.n:ℝ)-2) := by
  have hl := c.lower
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_sub (by omega),mul_comm]
  norm_num

include h hd hl in
private theorem fan_bound (hb : TriangleBound W B Q R) :
    25 * ((c.n:ℝ)-2) ≤ c.weightedSum W ∧
    (c.weightedSum W = 25*((c.n:ℝ)-2) → ∀ k < c.n-2,
      weightedTriangle B (c.point 0) (c.point (k+1)) (c.point (k+2)) = 210 ∧
      Q (c.g 0) ∧ R (c.g 0) (c.g (k+1)) ∧ R (c.g 0) (c.g (k+2))) := by
  have hb' (k : ℕ) (hk : k ∈ Finset.range (c.n-2)) :
      25 ≤ weightedTriangle W (c.point 0) (c.point (k+1)) (c.point (k+2)) := by
    obtain ⟨h₁,h₂,h₃⟩ := c.fan_distinct k (Finset.mem_range.mp hk)
    exact (hb _ _ _ h₁ h₂ h₃).1
  rw [c.weighted_triangulate h hd L hl W,← c.sum_const 25]
  refine ⟨Finset.sum_le_sum hb',?_⟩
  intro he k hk
  obtain ⟨h₁,h₂,h₃⟩ := c.fan_distinct k hk
  exact (hb _ _ _ h₁ h₂ h₃).2
    (((Finset.sum_eq_sum_iff_of_le hb').mp he.symm) k (Finset.mem_range.mpr hk)).symm

include h hd hl in
theorem weighted_estimate (hb : TriangleBound W B Q R) :
    25 * ((c.n:ℝ)-2) ≤ c.weightedSum W ∧
    (c.weightedSum W = 25*((c.n:ℝ)-2) →
      c.weightedSum B = 210*((c.n:ℝ)-2) ∧ (∀ x, Q x) ∧ ∀ x y, x ≠ y → R x y) := by
  have he := (c.fan_bound h hd L hl W B Q R hb)
  refine ⟨he.1,?_⟩
  intro ht
  refine ⟨?_,?_,?_⟩
  · rw [c.weighted_triangulate h hd L hl B,← c.sum_const 210]
    exact Finset.sum_congr rfl (fun k hk => (he.2 ht k (Finset.mem_range.mp hk)).1)
  · intro x
    obtain ⟨d,rfl,hn,hw⟩ := c.rotate_to x
    have hd' := d.lower
    have he' := (d.fan_bound h hd L hl W B Q R hb).2
      (by rw [hw,hn,ht]) 0 (by omega)
    exact he'.2.1
  · intro x y hxy
    obtain ⟨d,rfl,hn,hw,k,hk,hk'⟩ := c.fan_pair x y hxy
    have he' := (d.fan_bound h hd L hl W B Q R hb).2 (by rw [hw,hn,ht]) k hk
    rcases hk' with rfl|rfl
    · exact he'.2.2.1
    · exact he'.2.2.2

end CrystalLean.Classification.Polytope.Cycle
end
