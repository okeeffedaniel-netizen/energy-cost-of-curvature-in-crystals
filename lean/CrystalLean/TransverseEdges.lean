module
public import CrystalLean.TransverseFacets

@[expose] public section
/-! Every exposed edge of the transverse polygon lifts to exactly one
facet containing the original edge. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope.EdgeSection
open Set CrystalLean.Census ModelUnfolding
open scoped RealInnerProductSpace
open Submodule

variable {P : Set E} {v w : Vertex P} {n m : E} {b c : ℝ}
variable (s : EdgeSection v w)

/-- A transverse vertex comes from an original vertex other than the
two endpoints. -/
theorem vertex_source (x : Vertex s.body) :
    ∃ z : Vertex P, z ≠ v ∧ z ≠ w ∧ s.normalize z = (x:E) := by
  have hm : (x:E) ∈ s.generators := extremePoints_convexHull_subset x.property
  obtain ⟨z,⟨hz,hv,hw⟩,e⟩ := hm
  exact ⟨⟨z,hz⟩, fun h => hv (congrArg Subtype.val h), fun h => hw (congrArg Subtype.val h), e⟩

theorem normalize_mem_cut (hn : Incident v w n b) {z : Vertex P}
    (hv : z ≠ v) (hw : z ≠ w) : s.normalize z ∈ s.cut n ↔ ⟪n,(z:E)⟫ = b := by
  change s.normalize z ∈ s.body ∧ ⟪n,s.normalize z⟫ = 0 ↔ _
  rw [and_iff_right (s.mem_body hv hw),s.eval_normalize hn,mul_eq_zero,
    or_iff_right (inv_ne_zero (s.positive z hv hw).ne'),sub_eq_zero]

/-- The transverse edge determines all the original contact vertices. -/
theorem cut_unique (h : FiniteHull P) (hi : (interior P).Nonempty)
    (hn : Incident v w n b) (hm : Incident v w m c) (he : s.cut n = s.cut m) :
    n = m ∧ b = c := by
  apply hn.1.ext hm.1 h hi
  intro z
  by_cases hv : z = v
  · rw [hv,hn.2.1,hm.2.1]
    simp
  by_cases hw : z = w
  · rw [hw,hn.2.2,hm.2.2]
    simp
  rw [← s.normalize_mem_cut hn hv hw,← s.normalize_mem_cut hm hv hw,he]

theorem outside (h : FiniteHull P) (hi : (interior P).Nonempty) (x y : Vertex s.body) :
    ∃ z ∈ s.generators, z ∉ segment ℝ (x:E) (y:E) := by
  by_contra! hex
  have hs : s.body ⊆ segment ℝ (x:E) (y:E) :=
    convexHull_min (fun z hz => hex z hz) (convex_segment _ _)
  let V := ℝ ∙ (x:E) ⊔ ℝ ∙ (y:E)
  have hseg : segment ℝ (x:E) (y:E) ⊆ (V : Set E) :=
    V.convex.segment_subset (mem_sup_left (mem_span_singleton_self _))
      (mem_sup_right (mem_span_singleton_self _))
  have hle := Submodule.finrank_mono (span_le.mpr (hs.trans hseg) : span ℝ s.body ≤ V)
  have hr := finrank_sup_add_finrank_inf_eq (ℝ ∙ (x:E)) (ℝ ∙ (y:E))
  rw [finrank_span_singleton (s.ne_zero x.property.1),
    finrank_span_singleton (s.ne_zero y.property.1)] at hr
  rw [s.rank_span h hi] at hle
  unfold V at hle
  omega

/-- Extend the supporting function of an edge of the polygon to the
original displacement space, subtracting its affine level. -/
def liftForm (l : E →L[ℝ] ℝ) (x : E) : E →ₗ[ℝ] ℝ :=
  l x • s.f - l.toLinearMap.comp (ℝ ∙ ((w:E)-v))ᗮ.starProjection.toLinearMap

theorem lift_axial (l : E →L[ℝ] ℝ) (x : E) : s.liftForm l x ((w:E)-v) = 0 := by
  change l x * s.f ((w:E)-v) - l ((ℝ ∙ ((w:E)-v))ᗮ.starProjection ((w:E)-v)) = 0
  rw [s.axial,mul_zero,Submodule.starProjection_orthogonalComplement_singleton_eq_zero,
    map_zero,sub_zero]

theorem lift_eval (l : E →L[ℝ] ℝ) (x : E) {z : Vertex P} (hv : z ≠ v) (hw : z ≠ w) :
    s.liftForm l x ((z:E)-v) = s.f ((z:E)-v) * (l x - l (s.normalize z)) := by
  change l x * s.f ((z:E)-v) - l ((ℝ ∙ ((w:E)-v))ᗮ.starProjection ((z:E)-v)) = _
  rw [normalize,projRay_orthogonal,map_smul,smul_eq_mul,mul_sub,← mul_assoc,
    mul_inv_cancel₀ (s.positive z hv hw).ne',one_mul,mul_comm (l x)]

theorem cut_of_endpoints (h : FiniteHull P) (hi : (interior P).Nonempty)
    {x y : Vertex s.body} (hne : x ≠ y) (hn : Incident v w n b)
    (hx : (x:E) ∈ s.cut n) (hy : (y:E) ∈ s.cut n) :
    s.cut n = segment ℝ (x:E) (y:E) := by
  obtain ⟨a,d,_,he⟩ := s.cut_edge h hi hn
  have endpoints (z : Vertex s.body) (hz : (z:E) ∈ s.cut n) : a = z ∨ d = z := by
    have hmem := (mem_extremePoints_iff_forall_segment.mp z.property).2 _ a.property.1
      _ d.property.1 (he ▸ hz)
    exact hmem.imp Subtype.ext Subtype.ext
  rcases endpoints x hx with rfl | rfl <;> rcases endpoints y hy with rfl | rfl
  · exact (hne rfl).elim
  · exact he
  · exact he.trans (segment_symm _ _ _)
  · exact (hne rfl).elim

/-- Every polygon edge lifts to an incident facet. The exposing form of
the edge is a proper support after lifting, hence belongs to a facet. -/
theorem incident_of_edge (h : FiniteHull P) (hi : (interior P).Nonempty)
    {x y : Vertex s.body} (e : Edge s.body x y) :
    ∃ (n : E) (b : ℝ), Incident v w n b ∧ s.cut n = segment ℝ (x:E) (y:E) := by
  have hx := left_mem_segment ℝ (x:E) (y:E)
  have hy := right_mem_segment ℝ (x:E) (y:E)
  obtain ⟨l,hl⟩ := e.2 ⟨x,hx⟩
  have hx' := hx
  rw [hl] at hx' hy
  have le : ∀ z ∈ s.body, l z ≤ l x := hx'.2
  have hxy := le_antisymm (le y hy.1) (hy.2 _ hx'.1)
  have hn (z : Vertex P) : 0 ≤ s.liftForm l x ((z:E)-v) := by
    by_cases hv : z = v
    · rw [hv,sub_self,map_zero]
    by_cases hw : z = w
    · rw [hw,s.lift_axial]
    rw [s.lift_eval l x hv hw]
    exact mul_nonneg (s.positive z hv hw).le (sub_nonneg.mpr (le _ (s.mem_body hv hw)))
  obtain ⟨_,⟨z,⟨hz,hv,hw⟩,rfl⟩,hout⟩ := s.outside h hi x y
  let u : Vertex P := ⟨z,hz⟩
  have huv : u ≠ v := fun he => hv (congrArg Subtype.val he)
  have huw : u ≠ w := fun he => hw (congrArg Subtype.val he)
  have hlt : l (s.normalize u) < l x := by
    apply lt_of_le_of_ne (le _ (s.mem_body huv huw))
    intro eq
    apply hout
    rw [hl]
    exact ⟨s.mem_body huv huw, fun p hp => (le _ hp).trans_eq eq.symm⟩
  have hp : 0 < s.liftForm l x ((u:E)-v) := by
    rw [s.lift_eval _ _ huv huw]
    exact mul_pos (s.positive _ huv huw) (sub_pos.mpr hlt)
  obtain ⟨n,b,hf,he⟩ := h.containing_facet hi v (s.liftForm l x) hn ⟨u,hp⟩
  have inc : Incident v w n b :=
    ⟨hf,he v (by rw [sub_self,map_zero]),he w (s.lift_axial l x)⟩
  have tight (q : Vertex s.body) (hq : l q = l x) : (q:E) ∈ s.cut n := by
    obtain ⟨z,hzv,hzw,eq⟩ := s.vertex_source q
    rw [← eq, s.normalize_mem_cut inc hzv hzw]
    apply he
    rw [s.lift_eval _ _ hzv hzw,eq,hq,sub_self,mul_zero]
  exact ⟨n,b,inc,s.cut_of_endpoints h hi e.1 inc (tight x rfl) (tight y hxy)⟩

end CrystalLean.Classification.Polytope.EdgeSection
end
