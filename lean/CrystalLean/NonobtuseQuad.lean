module
public import CrystalLean.PolyGraph

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope
open scoped RealInnerProductSpace

/-! # A nonobtuse quadrilateral in a two-ray cone

A fourth vertex in the cone on two rays through a vertex of a finite
convex hull must lie beyond the segment joining the ray endpoints.
If the vertex set is nonobtuse, these four vertices form a rectangle. -/

variable {P : Set E}

theorem FiniteHull.one_lt_sum_of_cone (h : FiniteHull P) {v x y z : Vertex P}
    (hz : z ≠ v) (hzx : z ≠ x) (hzy : z ≠ y) {α β : ℝ}
    (ha : 0 ≤ α) (hb : 0 ≤ β)
    (he : (z:E)-v = α • ((x:E)-v) + β • ((y:E)-v)) : 1 < α + β := by
  obtain ⟨f,hf⟩ := h.expose z
  have hv := sub_pos.mpr (hf v hz.symm)
  have hx := sub_pos.mpr (hf x hzx.symm)
  have hy := sub_pos.mpr (hf y hzy.symm)
  have he' := congrArg f he
  simp only [map_sub, map_add, map_smul, smul_eq_mul] at he'
  have hpos : 0 < α * (f z - f x) + β * (f z - f y) := by
    rcases ha.eq_or_lt with h0|ha'
    · rcases hb.eq_or_lt with h1|hb'
      · rw [← h0,← h1] at he'
        linarith only [hv,he']
      · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx.le) (mul_pos hb' hy)
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)
  apply (mul_lt_mul_iff_left₀ hv).mp
  linarith only [hpos,he']

/-- The nonnegative inner products at x and y bound their two coefficients.
The inner product at z then forces equality throughout. -/
private theorem coefficient_rigidity {α β X Y C : ℝ}
    (ha : 0 ≤ α) (hb : 0 ≤ β) (hab : 1 < α + β)
    (hX : 0 < X) (hY : 0 < Y) (hc : 0 ≤ C)
    (hx : 0 ≤ (1-α)*X - β*C)
    (hy : 0 ≤ (1-β)*Y - α*C)
    (hz : 0 ≤ (1-α-β)*C - α*((1-α)*X - β*C) - β*((1-β)*Y - α*C)) :
    C = 0 ∧ α = 1 ∧ β = 1 := by
  have ha1 : α ≤ 1 := (mul_le_mul_iff_left₀ hX).mp (by linarith only [hx,mul_nonneg hb hc])
  have hb1 : β ≤ 1 := (mul_le_mul_iff_left₀ hY).mp (by linarith only [hy,mul_nonneg ha hc])
  have ha' : 0 < α := by linarith only [hb1,hab]
  have hb' : 0 < β := by linarith only [ha1,hab]
  have hax := mul_nonneg ha hx
  have hby := mul_nonneg hb hy
  have hcc := mul_nonneg (sub_nonneg.mpr hab.le) hc
  have hc0 : C = 0 := by
    by_contra h
    have hp := mul_pos (sub_pos.mpr hab) (hc.lt_of_ne (Ne.symm h))
    linarith only [hz,hax,hby,hp]
  have hx0 : (1-α)*X - β*C = 0 :=
    (mul_eq_zero.mp (show α*((1-α)*X - β*C) = 0 by
      linarith only [hz,hax,hby,hcc])).resolve_left ha'.ne'
  have hy0 : (1-β)*Y - α*C = 0 :=
    (mul_eq_zero.mp (show β*((1-β)*Y - α*C) = 0 by
      linarith only [hz,hax,hby,hcc])).resolve_left hb'.ne'
  rw [hc0,mul_zero,sub_zero] at hx0 hy0
  exact ⟨hc0,(sub_eq_zero.mp ((mul_eq_zero.mp hx0).resolve_right hX.ne')).symm,
    (sub_eq_zero.mp ((mul_eq_zero.mp hy0).resolve_right hY.ne')).symm⟩

private theorem quad_gram {u w t : E} {α β : ℝ}
    (hu : u ≠ 0) (hw : w ≠ 0) (hc : 0 ≤ ⟪u,w⟫)
    (hx : 0 ≤ ⟪-u,t-u⟫) (hy : 0 ≤ ⟪-w,t-w⟫)
    (hz : 0 ≤ ⟪u-t,w-t⟫) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hab : 1 < α + β) (he : t = α • u + β • w) : ⟪u,w⟫ = 0 ∧ t-w = u := by
  have hX : 0 < ⟪u,u⟫ := by rw [real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.mpr hu) _
  have hY : 0 < ⟪w,w⟫ := by rw [real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.mpr hw) _
  subst t
  simp only [inner_sub_left, inner_sub_right, inner_neg_left, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm u w] at hx hy hz
  obtain ⟨h0,rfl,rfl⟩ := coefficient_rigidity ha hb hab hX hY hc
    (by linarith only [hx]) (by linarith only [hy]) (by linarith only [hz])
  exact ⟨h0,by simp⟩

theorem FiniteHull.nonobtuse_quad (h : FiniteHull P) {v x y z : Vertex P}
    (hx : x ≠ v) (hy : y ≠ v) (hz : z ≠ v) (hzx : z ≠ x) (hzy : z ≠ y)
    (hn : ∀ a b c : Vertex P, 0 ≤ ⟪(b:E)-a,(c:E)-a⟫)
    {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β)
    (he : (z:E)-v = α • ((x:E)-v) + β • ((y:E)-v)) :
    ⟪(x:E)-v,(y:E)-v⟫ = 0 ∧ (z:E)-y = (x:E)-v := by
  have hab := h.one_lt_sum_of_cone hz hzx hzy ha hb he
  have hu : (x:E)-v ≠ 0 := sub_ne_zero.mpr (fun e => hx (Subtype.ext e))
  have hw : (y:E)-v ≠ 0 := sub_ne_zero.mpr (fun e => hy (Subtype.ext e))
  obtain ⟨h0,ht⟩ := quad_gram hu hw (hn v x y)
    (by simpa only [neg_sub, sub_sub_sub_cancel_right] using hn x v z)
    (by simpa only [neg_sub, sub_sub_sub_cancel_right] using hn y v z)
    (by simpa only [sub_sub_sub_cancel_right] using hn z x y) ha hb hab he
  exact ⟨h0,by simpa only [sub_sub_sub_cancel_right] using ht⟩

end CrystalLean.Classification.Polytope
end
