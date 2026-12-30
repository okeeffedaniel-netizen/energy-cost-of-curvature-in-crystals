module
public import CrystalLean.ShellInterior
public import CrystalLean.ShellSelection
@[expose] public section
/-! Boundary incidence is closed even for limits of lower dimension. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

open TopologicalSpace

theorem closed_membership :
    IsClosed {z : Body × V | z.2 ∈ (z.1 : Set V)} :=
  NonemptyCompacts.isClosed_setOfPred_mem.preimage
    (continuous_snd.prodMk continuous_fst)

theorem closed_boundary :
    IsClosed {z : Body × V | Convex ℝ (z.1 : Set V) ∧ z.2 ∈ frontier (z.1 : Set V)} := by
  rw [isClosed_iff_frequently]
  rintro ⟨K,x⟩ h
  have hc := (isClosed_iff_frequently.mp (closed_convex.preimage
    (continuous_fst : Continuous (Prod.fst : Body × V → Body))) (K,x))
    (h.mono fun _ h' => h'.1)
  have hx := isClosed_iff_frequently.mp closed_membership (K,x)
    (h.mono fun z h' => z.1.isCompact.isClosed.frontier_subset h'.2)
  refine ⟨hc,subset_closure hx,?_⟩
  intro hi
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp (show x ∈ interior (K : Set V) from hi))
  have hprod : ∀ᶠ z : Body × V in 𝓝 (K,x), dist K z.1 < r/2 ∧ dist z.2 x < r/2 := by
    filter_upwards [ball_mem_nhds (K,x) (half_pos hr)] with z hz
    rw [mem_ball,Prod.dist_eq,max_lt_iff] at hz
    exact ⟨by rw [dist_comm]; exact hz.1,hz.2⟩
  obtain ⟨z,⟨hc',hf⟩,hd,hd'⟩ := (h.and_eventually hprod).exists
  exact hf.2 (interior_persists hc' hb hd hd')

theorem boundary_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {K : ι → Body} {x : ι → V} {L : Body} {y : V}
    (hk : Tendsto K l (𝓝 L)) (hx : Tendsto x l (𝓝 y))
    (hc : ∀ᶠ i in l, Convex ℝ (K i : Set V)) (hf : ∀ᶠ i in l, x i ∈ frontier (K i : Set V)) :
    y ∈ frontier (L : Set V) :=
  (closed_boundary.mem_of_tendsto (hk.prodMk_nhds hx) (hc.and hf)).2

end CrystalLean.Shell
end
