module
public import CrystalLean.ShellProjection

@[expose] public section

/-!
# Limits of normals under Hausdorff convergence

The normals lemma of Part III. Hausdorff convergence is the metric
convergence of nonempty compact sets. The proof works for arbitrary
filters in real inner product spaces, without a convexity assumption.
-/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell
open TopologicalSpace Metric Set Filter Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} {x y n : E}

/-- The unit and supporting half-space conditions at x. -/
def UnitOuter (K : Set E) (x n : E) : Prop :=
  ‖n‖ = 1 ∧ ∀ z ∈ K, ⟪n,z-x⟫ ≤ 0

theorem UnitOuter.strict (hn : UnitOuter K x n) (hy : y ∈ interior K) :
    ⟪n,y-x⟫ < 0 := by
  have hf : Continuous (fun t : ℝ => t • n + y) := by fun_prop
  have h₀ : (0:ℝ) • n + y ∈ interior K := by simpa using hy
  have hnb : ∀ᶠ s in 𝓝[>] (0:ℝ), s • n + y ∈ interior K :=
    (hf.continuousAt.continuousWithinAt).eventually (isOpen_interior.eventually_mem h₀)
  obtain ⟨s,hgt,hs⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and hnb).exists
  have h := hn.2 _ (interior_subset hs)
  rw [add_sub_assoc,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_mul_norm,
    hn.1,one_mul,mul_one] at h
  linarith only [hgt,h]

theorem UnitOuter.frontier (hn : UnitOuter K x n) (hx : x ∈ K) : x ∈ frontier K := by
  refine ⟨subset_closure hx, fun hi => ?_⟩
  simpa using hn.strict hi

omit [InnerProductSpace ℝ E] in
/-- Every point in the Hausdorff limit is approximated along the entire filter. -/
theorem hausdorff_approx {ι : Type*} {l : Filter ι} {L : NonemptyCompacts E}
    {B : ι → NonemptyCompacts E} (hB : Tendsto B l (𝓝 L)) (hy : y ∈ (L : Set E)) :
    ∃ z : ι → E, (∀ i, z i ∈ (B i : Set E)) ∧ Tendsto z l (𝓝 y) := by
  choose z hz hd using fun i => (B i).isCompact.exists_infDist_eq_dist (B i).nonempty y
  refine ⟨z,hz,tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  refine squeeze_zero (fun i => dist_nonneg) (fun i => ?_)
    (tendsto_iff_dist_tendsto_zero.mp hB)
  rw [dist_comm,← hd i,dist_comm,TopologicalSpace.NonemptyCompacts.dist_eq]
  exact infDist_le_hausdorffDist_of_mem hy (edist_ne_top L (B i))

/-- Part III, Normals. In particular take the filter at infinity on the
natural numbers, with E any finite-dimensional Euclidean space. -/
theorem normals {ι : Type*} {l : Filter ι} [l.NeBot] {L : NonemptyCompacts E}
    {B : ι → NonemptyCompacts E} {p u : ι → E}
    (hB : Tendsto B l (𝓝 L)) (hp : Tendsto p l (𝓝 x)) (hu : Tendsto u l (𝓝 n))
    (hf : ∀ᶠ i in l, p i ∈ frontier (B i : Set E))
    (ho : ∀ᶠ i in l, UnitOuter (B i : Set E) (p i) (u i)) :
    x ∈ frontier (L : Set E) ∧ UnitOuter (L : Set E) x n := by
  have hx : x ∈ (L : Set E) :=
    NonemptyCompacts.isClosed_setOfPred_mem.mem_of_tendsto (hp.prodMk_nhds hB)
      (hf.mono fun i hi => (B i).isCompact.isClosed.frontier_subset hi)
  have hn : UnitOuter (L : Set E) x n := by
    refine ⟨tendsto_nhds_unique_of_eventuallyEq hu.norm tendsto_const_nhds
      (ho.mono fun _ hi => hi.1),fun y hy => ?_⟩
    obtain ⟨z,hz,hzy⟩ := hausdorff_approx hB hy
    exact le_of_tendsto (hu.inner (hzy.sub hp)) (ho.mono fun i hi => hi.2 (z i) (hz i))
  exact ⟨hn.frontier hx,hn⟩

end CrystalLean.Shell
end
