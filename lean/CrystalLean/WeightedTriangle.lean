module
public import CrystalLean.CubicAngles
public import CrystalLean.RayCoordinates
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Census
open Real CrystalLean.Classification
open scoped RealInnerProductSpace

/-! # Weighted triangle inequality for three independent cubic axes
The integer certificate is applied to the Gram entries of a common
isometric chart. Projection recovers each measured corner, including
the sign determining whether the angle is obtuse. The equality case
retains the three products and the unweighted sum. -/

private theorem real_estimate {a b c x y z A B C : ℤ}
    (h : Cubic.Estimate a b c x y z A B C) :
    25 ≤ (A : ℝ) / weight a + (B : ℝ) / weight b + (C : ℝ) / weight c ∧
      ((A : ℝ) / weight a + (B : ℝ) / weight b + (C : ℝ) / weight c = 25 →
        Cubic.Extremal a b c x y z A B C) := by
  have ha : (0:ℝ) < weight a := by exact_mod_cast weight_pos a
  have hb : (0:ℝ) < weight b := by exact_mod_cast weight_pos b
  have hc : (0:ℝ) < weight c := by exact_mod_cast weight_pos c
  have hp := mul_pos (mul_pos ha hb) hc
  have e : ((A : ℝ) / weight a + (B : ℝ) / weight b + (C : ℝ) / weight c) *
      ((weight a : ℝ) * weight b * weight c) =
      ((A * weight b * weight c + B * weight a * weight c + C * weight a * weight b : ℤ) : ℝ) := by
    push_cast
    field_simp
  constructor
  · apply (mul_le_mul_iff_left₀ hp).mp
    rw [e]
    exact_mod_cast h.1
  · intro he
    rw [he] at e
    apply h.2
    exact_mod_cast e.symm

set_option maxHeartbeats 1000000 in
theorem weighted_triangle (L : ℝ →ₗ[ℚ] ℝ) (hp : L π = 180) (ha : L Bridges.angleA = 52)
    {u v w : E} {a b c : ℤ}
    (hu : ⟪u,u⟫ = (a:ℝ)) (hv : ⟪v,v⟫ = (b:ℝ)) (hw : ⟪w,w⟫ = (c:ℝ))
    (h : SimpleVertex.InChart u v w) (hi : LinearIndependent ℝ ![u,v,w]) :
    25 ≤ L (rayAngle u v w) / weight a + L (rayAngle v u w) / weight b +
      L (rayAngle w u v) / weight c ∧
    (L (rayAngle u v w) / weight a + L (rayAngle v u w) / weight b +
      L (rayAngle w u v) / weight c = 25 →
      a ≠ 2 ∧ b ≠ 2 ∧ c ≠ 2 ∧
      ⟪u,v⟫ = (if a = 1 ∧ b = 1 then 0 else 1) ∧
      ⟪u,w⟫ = (if a = 1 ∧ c = 1 then 0 else 1) ∧
      ⟪v,w⟫ = (if b = 1 ∧ c = 1 then 0 else 1) ∧
      L (rayAngle u v w) + L (rayAngle v u w) + L (rayAngle w u v) = 210) := by
  have hh := h
  obtain ⟨p,_,q,_,r,_,φ,ep,eq,er⟩ := hh
  have hx : ⟪u,v⟫ = (dot p q : ℝ) := by
    rw [← ep, ← eq, φ.inner_map_map, SimpleVertex.axisVec_inner]
  have hy : ⟪u,w⟫ = (dot p r : ℝ) := by
    rw [← ep, ← er, φ.inner_map_map, SimpleVertex.axisVec_inner]
  have hz : ⟪v,w⟫ = (dot q r : ℝ) := by
    rw [← eq, ← er, φ.inner_map_map, SimpleVertex.axisVec_inner]
  have ht := h.triple_of_entries hi hu hv hw hx hy hz
  obtain ⟨ha',hb',hc',_⟩ := ht.prune
  have hpos {d : ℤ} (hd : d ∈ ([1,2,3] : List ℤ)) : 0 < d := by
    simp at hd
    omega
  obtain ⟨h₁,h₂,h₃,he⟩ := Cubic.certify ht
  have e₁ := Cubic.eval_corner L hp ha h₁ (projected_metric (hpos ha') hu hv hw hx hy hz)
  have e₂ := Cubic.eval_corner L hp ha h₂ (projected_metric (hpos hb') hv hu hw
    ((real_inner_comm _ _).trans hx) hz hy)
  have e₃ := Cubic.eval_corner L hp ha h₃ (projected_metric (hpos hc') hw hu hv
    ((real_inner_comm _ _).trans hy) ((real_inner_comm _ _).trans hz) hx)
  rw [e₁,e₂,e₃,hx,hy,hz]
  refine ⟨(real_estimate he).1, ?_⟩
  intro heq
  obtain ⟨ea,eb,ec,ex,ey,ez,es⟩ := (real_estimate he).2 heq
  refine ⟨ea,eb,ec,?_,?_,?_,?_⟩
  · rw [ex]
    split <;> norm_num
  · rw [ey]
    split <;> norm_num
  · rw [ez]
    split <;> norm_num
  · exact_mod_cast es

end CrystalLean.Census
end
