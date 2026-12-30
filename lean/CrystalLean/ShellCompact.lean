module
public import CrystalLean.ShellDilation
public import CrystalLean.ShellDiameter
public import CrystalLean.ShellIncidence
public import CrystalLean.ShellTranslate
@[expose] public section
/-! §22.4. Compactness and closed boundary incidence for convex shells
with fixed surface area and prescribed positive lower volume. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

variable {A v : ℝ} {K : Body}

theorem admissible_limit {ι : Type*} {l : Filter ι} [l.NeBot] {B : ι → Body}
    (hv : 0 < v) (ht : Tendsto B l (𝓝 K)) (hb : ∀ᶠ i in l, admissible A v (B i)) :
    admissible A v K := by
  have hcv := hb.mono fun _ hi => hi.1
  have hc : Convex ℝ (K : Set V) := closed_convex.mem_of_tendsto ht hcv
  have hm : ENNReal.ofReal v ≤ volume (K : Set V) :=
    (closed_volume_ge _).mem_of_tendsto ht (hb.mono fun _ hi => hi.2.1)
  have hi := nonempty_interior hc ((ENNReal.ofReal_pos.mpr hv).trans_le hm)
  refine ⟨hc,hm,tendsto_nhds_unique (surface_limit ht hc hi hcv) ?_⟩
  exact tendsto_const_nhds.congr' (hb.mono fun _ h => h.2.2.symm)

theorem closed_admissible (A : ℝ) (hv : 0 < v) :
    IsClosed {K : Body | admissible A v K} := by
  rw [isClosed_iff_forall_filter]
  intro K l hl hd ht
  exact admissible_limit (K := K) (B := id) hv ht (le_principal_iff.mp hd)

theorem closed_normalized (A : ℝ) (hv : 0 < v) :
    IsClosed (normalized A v) :=
  (closed_admissible A hv).inter closed_zero

theorem bounded_normalized (hA : 0 < A) (hv : 0 < v) (hK : K ∈ normalized A v) :
    (K : Set V) ⊆ closedBall (0:V) (coarseRadius A v) := by
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  exact coarse_radius hA hv hK hx

theorem compact_normalized (hA : 0 < A) (hv : 0 < v) : IsCompact (normalized A v) :=
  (compact_bounded (coarseRadius A v)).of_isClosed_subset (closed_normalized A hv)
    (fun _ h => bounded_normalized hA hv h)

theorem compact_boundary_incidence (hA : 0 < A) (hv : 0 < v) :
    IsCompact {z : Body × V | z.1 ∈ normalized A v ∧ z.2 ∈ frontier (z.1 : Set V)} := by
  have hp := (compact_normalized hA hv).prod
    (isCompact_closedBall (0:V) (coarseRadius A v))
  have he : {z : Body × V | z.1 ∈ normalized A v ∧ z.2 ∈ frontier (z.1 : Set V)} =
      (normalized A v ×ˢ closedBall (0:V) (coarseRadius A v)) ∩
      {z : Body × V | Convex ℝ (z.1 : Set V) ∧ z.2 ∈ frontier (z.1 : Set V)} := by
    ext z
    exact ⟨fun h => ⟨⟨h.1, bounded_normalized hA hv h.1
      (z.1.isCompact.isClosed.frontier_subset h.2)⟩,h.1.1.1,h.2⟩,
      fun h => ⟨h.1.1,h.2.2⟩⟩
  rw [he]
  exact hp.inter_right closed_boundary

end CrystalLean.Shell
end
