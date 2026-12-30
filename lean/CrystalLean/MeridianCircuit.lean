module
public import CrystalLean.SectorMotion
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace
open Set

open CornerCases FamilyGraph
namespace Polytope
variable {P : Set E}

open ModelUnfolding Real

/-- A cyclic list visiting each incident facet once, with the inward
and outward transverse directions of its occupied wedge. -/
def Circuit (v w : Vertex P) :=
  ∃ (F : SectorFrame v w) (l : List (Through v w)), F.Steps F l ∧
    l.Nodup ∧ ∀ q, q ∈ l

structure EdgeFans (P : Set E) : Prop where
  positive : ∀ v w : Vertex P, Edge P v w →
    0 < edgeDeficit v w ∧ edgeDeficit v w < 2*π
  circuit : ∀ v w : Vertex P, Edge P v w → Circuit v w

theorem RotationAt.move {T U : E ≃ₗᵢ[ℝ] E} {n m u : E} {b : ℝ}
    (h : RotationAt T n u b) (hn : U n = m) (hu : U u = u) :
    RotationAt ((U.symm.trans T).trans U) m u b := by
  intro x hx hx'
  let y := U.symm x
  have hy : U y = x := U.apply_symm_apply x
  have he : ⟪n,y⟫ = 0 := by rw [← U.inner_map_map n y,hn,hy,hx]
  have hs : ⟪y,u⟫ = ⟪x,u⟫ := by rw [← U.inner_map_map y u,hy,hu]
  have hr := h y he ((U.symm.norm_map x).trans hx')
  rw [hs] at hr
  change ⟪x,U (T y)⟫ = _
  calc
    _ = ⟪U y,U (T y)⟫ := by rw [hy]
    _ = _ := (U.inner_map_map _ _).trans hr

/-- Compute the holonomy using the actual sum of the openings.
Changing the base facet conjugates the product without changing the axis. -/
theorem EdgeFans.meridians (h : EdgeFans P) :
    Meridians (P := P) edgeDeficit := by
  refine ⟨fun v w _ => edgeDeficit_symm v w, h.positive, ?_, ?_⟩
  · intro v w e n b hn
    obtain ⟨F,l,p,hd,hc⟩ := h.circuit v w e
    obtain ⟨T,hm⟩ := p.motion
    let q : Through v w := ⟨(n,b),hn⟩
    obtain ⟨U,hw,hu⟩ := p.reach q (hc q)
    have he := hm.rotation
    rw [SectorFrame.total_eq hd hc] at he
    exact ⟨_,(hw.reverse.append hm.walk).append hw,he.move hw.normal hu⟩
  · intro v w e n b m c hn hm
    obtain ⟨F,l,p,_,hc⟩ := h.circuit v w e
    let q : Through v w := ⟨(n,b),hn⟩
    let r : Through v w := ⟨(m,c),hm⟩
    obtain ⟨U,hw,hu⟩ := p.reach q (hc q)
    obtain ⟨V,hz,hv⟩ := p.reach r (hc r)
    refine ⟨_,hw.reverse.append hz,?_⟩
    have hu' : U.symm (direction v w) = direction v w :=
      U.symm_apply_eq.mpr hu.symm
    rw [LinearIsometryEquiv.trans_apply,hu',hv]

end Polytope

end CrystalLean.Classification
end

