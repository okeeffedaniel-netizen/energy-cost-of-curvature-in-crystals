module
public import CrystalLean.SimilarityTriads
public import CrystalLean.SimplexTriads
public import CrystalLean.PrismTriads
public import CrystalLean.BoxTriads
public import CrystalLean.ShellNormals
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace
open Set

open ModelUnfolding

theorem Model.triads {P : Set E} (h : Model P) : HasTriads P := by
  cases h with
  | box l hl => exact BoxTriads.hasTriads hl
  | simplex => exact SimplexTriads.hasTriads
  | prism L hL => exact PrismTriads.hasTriads hL

theorem Listed.triads {P : Set E} (h : Listed P) : HasTriads P := by
  obtain ⟨M,o,Q,s,hm,hs,rfl⟩ := h
  exact HasTriads.similarity o Q s hm.triads hs

namespace ModelUnfolding

/-- A finite sequence of facet changes. Contact is sufficient for
all listed models. This includes any sequence of crossings at ridges. -/
inductive Walk (P : Set E) (n : E) (b : ℝ) :
    E → ℝ → (E ≃ₗᵢ[ℝ] E) → Prop where
  | start (hf : Facet P n b) : Walk P n b n b (LinearIsometryEquiv.refl ℝ E)
  | step {m u : E} {c d : ℝ} {T : E ≃ₗᵢ[ℝ] E} (prev : Walk P n b m c T)
      (hf : Facet P u d) (hne : m ≠ u) (hit : ∃ x ∈ P, ⟪m,x⟫ = c ∧ ⟪u,x⟫ = d) :
      Walk P n b u d (T.trans (turn m u))

variable {P : Set E} {n m : E} {b c : ℝ} {T : E ≃ₗᵢ[ℝ] E}

theorem Facet.support {x : E} (h : Facet P n b) (hx : ⟪n,x⟫ = b) :
    Shell.UnitOuter P x n := by
  refine ⟨h.1,fun y hy => ?_⟩
  rw [inner_sub_right,hx]
  exact sub_nonpos.mpr (h.2.1 y hy)

theorem contact_not_opposite (hi : (interior P).Nonempty)
    (hf : Facet P n b) (hg : Facet P m c) (hit : ∃ x ∈ P, ⟪n,x⟫ = b ∧ ⟪m,x⟫ = c) :
    n + m ≠ 0 := by
  obtain ⟨x,_,hx,hy⟩ := hit
  obtain ⟨y,h⟩ := hi
  have ht := add_lt_add ((hf.support hx).strict h) ((hg.support hy).strict h)
  intro he
  rw [← inner_add_left,he,inner_zero_left,add_zero] at ht
  exact lt_irrefl _ ht

theorem Walk.final_facet (w : Walk P n b m c T) : Facet P m c := by
  cases w with
  | start h => exact h
  | step _ h _ _ => exact h

theorem Walk.proper (hi : (interior P).Nonempty) (w : Walk P n b m c T) :
    T n = m ∧ T.toLinearMap.det = 1 := by
  induction w with
  | start _ =>
    refine ⟨rfl,?_⟩
    exact LinearMap.det_id
  | @step m u c d T prev hf _ hit ih =>
    have hm := prev.final_facet
    have hn : m ≠ 0 := norm_ne_zero_iff.mp (by rw [hm.1]; norm_num)
    constructor
    · rw [LinearIsometryEquiv.trans_apply,ih.1,turn_normal (hm.1.trans hf.1.symm)]
    · change ((turn m u).toLinearMap.comp T.toLinearMap).det = 1
      rw [LinearMap.det_comp,turn_det hn (contact_not_opposite hi hm hf hit),ih.2,mul_one]

theorem HasTriads.walks (h : HasTriads P) :
    ∃ A : E → ℝ → Fin 3 → E, (∀ n b, Facet P n b → Triad n (A n b)) ∧
      ∀ n b m c T, Walk P n b m c T → T '' lines (A n b) = lines (A m c) := by
  obtain ⟨A,ha,hc⟩ := h
  refine ⟨A,ha,?_⟩
  intro n b m c T w
  induction w with
  | start _ =>
    exact image_id _
  | @step m u c d T prev hf hne hit ih =>
    have hm := prev.final_facet
    change ((turn m u) ∘ T) '' _ = _
    rw [image_comp,ih]
    exact (hc _ _ _ _ hm hf hne hit).lines_image (ha _ _ hm) (ha _ _ hf)

end ModelUnfolding

/-- All closed walks of facet unfoldings preserve the same triad at
the initial facet. The normal is fixed and the determinant is positive. -/
theorem Listed.closed_walks {P : Set E} (hl : Listed P) (hi : (interior P).Nonempty)
    {n : E} {b : ℝ} (hf : Facet P n b) :
    ∃ a, Triad n a ∧ ∀ T, Walk P n b n b T →
      T n = n ∧ T.toLinearMap.det = 1 ∧ T '' lines a = lines a := by
  obtain ⟨A,hA,hw⟩ := hl.triads.walks
  exact ⟨A n b,hA _ _ hf,fun T w => ⟨(w.proper hi).1,(w.proper hi).2,hw _ _ _ _ T w⟩⟩

end CrystalLean.Classification
end

