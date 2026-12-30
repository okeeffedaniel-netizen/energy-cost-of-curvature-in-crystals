module
public import CrystalLean.WeightedSection

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope.VertexSection
open Set ModelUnfolding CrystalLean.Census
open scoped RealInnerProductSpace

/-! # The weighted inequality for a facet polygon

The weights are evaluated at actual incident edges. Equality in the
fan sum enforces the same Gram relations on every pair of rays by
rotating the fan to start at either endpoint. -/

variable {P : Set E} {v : Vertex P} {n : E} {b : ℝ} (s : VertexSection v)

private theorem cost_triangle (t : Turns P) (L : ℝ →ₗ[ℚ] ℝ) (x y z : Neighbor v n b) :
    Cycle.weightedTriangle (s.cost n b t L) (s.normalize x.val) (s.normalize y.val)
      (s.normalize z.val) =
      L (rayAngle (scaled t v x.val) (scaled t v y.val) (scaled t v z.val)) /
        weight (sq (t v x.val)) +
      L (rayAngle (scaled t v y.val) (scaled t v x.val) (scaled t v z.val)) /
        weight (sq (t v y.val)) +
      L (rayAngle (scaled t v z.val) (scaled t v x.val) (scaled t v y.val)) /
        weight (sq (t v z.val)) := by
  rw [Cycle.weightedTriangle,s.cost_apply t L y,s.cost_apply t L z,s.cost_apply t L x,
    s.normalized_angle t y x z,s.normalized_angle t z y x,s.normalized_angle t x z y,
    rayAngle_comm (scaled t v z.val) (scaled t v y.val),
    rayAngle_comm (scaled t v x.val) (scaled t v z.val)]
  ring

private theorem plain_triangle (t : Turns P) (L : ℝ →ₗ[ℚ] ℝ) (x y z : Neighbor v n b) :
    Cycle.weightedTriangle (fun _ => L) (s.normalize x.val) (s.normalize y.val)
      (s.normalize z.val) =
      L (rayAngle (scaled t v x.val) (scaled t v y.val) (scaled t v z.val)) +
      L (rayAngle (scaled t v y.val) (scaled t v x.val) (scaled t v z.val)) +
      L (rayAngle (scaled t v z.val) (scaled t v x.val) (scaled t v y.val)) := by
  rw [Cycle.weightedTriangle,
    s.normalized_angle t y x z,s.normalized_angle t z y x,s.normalized_angle t x z y,
    rayAngle_comm (scaled t v z.val) (scaled t v y.val),
    rayAngle_comm (scaled t v x.val) (scaled t v z.val)]
  ring

private theorem bound (h : FiniteHull P) {t : Turns P} (ha : FacetAxes t)
    (hf : Facet P n b) (hv : ⟪n,(v:E)⟫ = b)
    (L : ℝ →ₗ[ℚ] ℝ) (hp : L Real.pi = 180) (hα : L Bridges.angleA = 52)
    (q : Neighbor v n b ≃ Vertex (s.cut n b)) (hq : ∀ w, (q w : E) = s.normalize w.val) :
    Cycle.TriangleBound (s.cost n b t L) (fun _ => L)
      (fun x => sq (t v (q.symm x).val) ≠ 2)
      (fun x y => ⟪scaled t v (q.symm x).val,scaled t v (q.symm y).val⟫ =
        if sq (t v (q.symm x).val) = 1 ∧ sq (t v (q.symm y).val) = 1 then 0 else 1) := by
  intro x y z hxy hxz hyz
  obtain ⟨x,rfl⟩ := q.surjective x
  obtain ⟨y,rfl⟩ := q.surjective y
  obtain ⟨z,rfl⟩ := q.surjective z
  have hsq (w : Neighbor v n b) :
      ⟪scaled t v w.val,scaled t v w.val⟫ = (sq (t v w.val) : ℝ) := by
    rw [real_inner_self_eq_norm_sq,scaled_sq t w.property.1]
  have he := weighted_triangle L hp hα (hsq x) (hsq y) (hsq z)
    (corner_chart ha hf hv x y z)
    (s.scaled_independent h t (fun e => hxy (congrArg q e)) (fun e => hxz (congrArg q e))
      (fun e => hyz (congrArg q e)))
  simp only [hq,q.symm_apply_apply]
  rw [s.cost_triangle t L x y z,s.plain_triangle t L x y z]
  refine ⟨he.1,?_⟩
  intro hz
  obtain ⟨hx,_,_,hp,hq,_,hs⟩ := he.2 hz
  exact ⟨hs,hx,hp,hq⟩

include s in
theorem weighted_polygon (h : FiniteHull P) (hi : (interior P).Nonempty)
    {F : Frames P} {t : Turns P} (hm : Measured F t)
    (hf : Facet P n b) (hv : ⟪n,(v:E)⟫ = b)
    (L : ℝ →ₗ[ℚ] ℝ) (hp : L Real.pi = 180) (ha : L Bridges.angleA = 52)
    [Fintype (Neighbor v n b)] :
    25 * ((Fintype.card (Neighbor v n b):ℝ)-2) ≤
      ∑ w : Neighbor v n b, L (opening v w.val n b) / weight (sq (t v w.val)) ∧
    ((∑ w : Neighbor v n b, L (opening v w.val n b) / weight (sq (t v w.val))) =
        25 * ((Fintype.card (Neighbor v n b):ℝ)-2) →
      (∑ w : Neighbor v n b, L (opening v w.val n b)) =
        210 * ((Fintype.card (Neighbor v n b):ℝ)-2) ∧
      (∀ w : Neighbor v n b, sq (t v w.val) ≠ 2) ∧
      ∀ x y : Neighbor v n b, x ≠ y →
        ⟪scaled t v x.val,scaled t v y.val⟫ =
          if sq (t v x.val) = 1 ∧ sq (t v y.val) = 1 then 0 else 1) := by
  obtain ⟨q,hq⟩ := s.vertex_equiv h hf hv
  have hd := s.dimension h hi hf hv
  have hh := s.cut_finite h n b
  obtain ⟨c⟩ := hh.cycle hd
  have axes : FacetAxes t := F.facet_axes (fun u w e => (hm u w e).2)
  have hb := s.bound h axes hf hv L hp ha q hq
  have ht := c.weighted_estimate hh hd s.f (fun _ hx => s.level hx) _ _ _ _ hb
  obtain ⟨hn,hs⟩ := s.cycle_sum h hi hf hv c
  have he : c.weightedSum (s.cost n b t L) =
      ∑ w : Neighbor v n b, L (opening v w.val n b) / weight (sq (t v w.val)) := by
    rw [hs]
    exact Finset.sum_congr rfl (fun w _ => s.cost_apply t L w _)
  rw [he,hs (fun _ => L),hn] at ht
  refine ⟨ht.1,?_⟩
  intro hcost
  obtain ⟨hu,hx,hy⟩ := ht.2 hcost
  refine ⟨hu,?_,?_⟩
  · intro w
    simpa only [q.symm_apply_apply] using hx (q w)
  · intro x y hxy
    simpa only [q.symm_apply_apply] using hy (q x) (q y) (q.injective.ne hxy)

end CrystalLean.Classification.Polytope.VertexSection
end
