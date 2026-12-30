module
public import CrystalLean.BoundaryCover
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace
open Set

open CornerCases FamilyGraph
namespace Polytope
variable {P : Set E}

open ModelUnfolding
open scoped InnerProductSpace

/-- The 1-skeleton, in terms of the actual vertices and exposed segments. -/
def skeleton (P : Set E) : Set E :=
  P.extremePoints ℝ ∪ {x | ∃ v w : Vertex P, Edge P v w ∧ x ∈ segment ℝ (v:E) (w:E)}

def regularBoundary (P : Set E) := frontier P \ skeleton P

/-- At a chart point, every extreme set containing it contains the same
small two-dimensional disk. -/
theorem FiniteHull.face_dimension (h : FiniteHull P) (hi : (interior P).Nonempty)
    {x : E} (hx : RegularAt P x) {F : Set E} (hf : IsExtreme ℝ P F) (hxf : x ∈ F)
    (L : Submodule ℝ E) (hl : ∀ y ∈ F, y - x ∈ L) : 2 ≤ Module.finrank ℝ L := by
  obtain ⟨D,ε,hd,he,hp⟩ := h.local_plane hi hx
  suffices D ≤ L from hd.trans (Submodule.finrank_mono this)
  intro u hu
  let t := ε / (‖u‖ + 1)
  have ht : 0 < t := by unfold t; positivity
  have htu : ‖t • u‖ < ε := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    unfold t
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  have hm := hp _ (D.smul_mem t hu) htu
  have hn := hp _ (D.neg_mem (D.smul_mem t hu)) (by rwa [norm_neg])
  have hz := hf.left_mem_of_mem_openSegment hm hn hxf
    ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by module⟩
  have hy := hl _ hz
  rw [add_sub_cancel_left] at hy
  exact (L.smul_mem_iff ht.ne').mp hy

theorem FiniteHull.regular_subset (h : FiniteHull P) (hi : (interior P).Nonempty)
    {x : E} (hx : RegularAt P x) : x ∈ regularBoundary P := by
  obtain ⟨f,hf⟩ := hx.face
  refine ⟨(f.facet.support hf).frontier hx.1,?_⟩
  rintro (hv|⟨v,w,e,hxseg⟩)
  · have hl := h.face_dimension hi hx (isExtreme_singleton.mpr hv) (mem_singleton x)
      (⊥ : Submodule ℝ E) (by simp)
    simp at hl
  · let L := ℝ ∙ ((w:E)-v)
    have he : (w:E)-v ≠ 0 := sub_ne_zero.mpr (Subtype.coe_injective.ne e.1.symm)
    have ht (p : E) (hp : p ∈ segment ℝ (v:E) (w:E)) : p - v ∈ L := by
      obtain ⟨a,b,_,_,hab,rfl⟩ := hp
      apply Submodule.mem_span_singleton.mpr
      refine ⟨b,?_⟩
      rw [show a = 1 - b by linarith]
      module
    have hL : 2 ≤ Module.finrank ℝ L :=
      h.face_dimension hi hx e.2.isExtreme hxseg L fun y hy => by
        rw [← sub_sub_sub_cancel_right y x (v:E)]
        exact L.sub_mem (ht _ hy) (ht _ hxseg)
    rw [show Module.finrank ℝ L = 1 from finrank_span_singleton he] at hL
    omega

end Polytope

end CrystalLean.Classification
end

