module
public import CrystalLean.ShellCharts
public import CrystalLean.ShellInterior

@[expose] public section

/-! # Hausdorff limits of upper graphs and their normals, Lemma 13.2 -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell.Chart
open TopologicalSpace Metric Set Filter Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : E} {D : Set (Base e)} {L : NonemptyCompacts E}
  {ι : Type*} {l : Filter ι} [l.NeBot] {B : ι → NonemptyCompacts E}

omit [l.NeBot] in
theorem lift_persists {w : E} {u : ι → E} (hw : w ∈ interior (L : Set E))
    (hB : Tendsto B l (𝓝 L)) (hu : Tendsto u l (𝓝 w))
    (hc : ∀ᶠ i in l, Convex ℝ (B i : Set E)) :
    ∀ᶠ i in l, u i ∈ interior (B i : Set E) := by
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp hw)
  filter_upwards [hc,hB.eventually (ball_mem_nhds L (half_pos hr)),
    hu.eventually (ball_mem_nhds w (half_pos hr))] with i hci hBi hui
  rw [dist_comm] at hBi
  exact interior_persists hci hb hBi hui

/-- A single interior point on the limit fiber can be moved parallel to
nearby base displacements, forcing the approximating normals to point up. -/
theorem pairs_limit (he : ‖e‖ = 1) (hc : Convex ℝ (L : Set E))
    (hi : (interior (L : Set E)).Nonempty)
    (hD : IsClosed D) (hd : D ⊆ interior (project e '' (L : Set E)))
    (hB : Tendsto B l (𝓝 L)) (hcB : ∀ᶠ i in l, Convex ℝ (B i : Set E))
    {p : ι → E × E} {q : E × E} (hp : Tendsto p l (𝓝 q))
    (hpB : ∀ᶠ i in l, p i ∈ pairs (B i : Set E) e D) : q ∈ pairs (L : Set E) e D := by
  have hz : project e q.1 ∈ D :=
    hD.mem_of_tendsto (((project e).continuous.tendsto q.1).comp hp.fst_nhds)
      (hpB.mono fun _ h => h.2.1)
  obtain ⟨hf,hn⟩ := normals hB hp.fst_nhds hp.snd_nhds
    (hpB.mono fun _ h => Upper.frontier he h.1) (hpB.mono fun _ h => h.2.2)
  obtain ⟨w,hw,hwz⟩ := interior_lift hc hi (hd hz)
  let u := fun i => w + (p i).1 - q.1
  have hwu : Tendsto u l (𝓝 w) := by
    simpa [u] using (tendsto_const_nhds (x := w) |>.add hp.fst_nhds).sub
      (tendsto_const_nhds (x := q.1))
  have hne : 0 ≤ ⟪q.2,e⟫ := by
    apply ge_of_tendsto (hp.snd_nhds.inner tendsto_const_nhds)
    filter_upwards [hpB,lift_persists hw hB hwu hcB] with i hpi hui
    have hu : project e (u i) = project e (p i).1 := by
      unfold u
      rw [map_sub,map_add,hwz]
      abel
    have h := hpi.2.2.strict hui
    rw [fiber_height he hu,real_inner_smul_right] at h
    by_contra! hneg
    exact h.not_ge (mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (hpi.1.2 _ (interior_subset hui) hu)) hneg.le)
  exact ⟨upper_of_nonneg he hc hi (hd hz) (L.isCompact.isClosed.frontier_subset hf) hn hne,hz,hn⟩

variable [FiniteDimensional ℝ E]

/-- Every neighborhood of the limit graph-normal pairs contains all
approximating pairs eventually. No smoothness of the bodies is needed. -/
theorem pairs_eventually (he : ‖e‖ = 1) (hc : Convex ℝ (L : Set E))
    (hi : (interior (L : Set E)).Nonempty)
    (hD : IsClosed D) (hd : D ⊆ interior (project e '' (L : Set E)))
    {K : ℕ → NonemptyCompacts E} (hK : Tendsto K atTop (𝓝 L))
    (hcK : ∀ᶠ i in atTop, Convex ℝ (K i : Set E))
    {U : Set (E × E)} (hU : ∀ q ∈ pairs (L : Set E) e D, U ∈ 𝓝 q) :
    ∀ᶠ i in atTop, pairs (K i : Set E) e D ⊆ U := by
  by_contra h
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  choose p hp ho using fun i => not_subset.mp (hbad i)
  obtain ⟨R,hR⟩ := L.isCompact.isBounded.subset_ball (0:E)
  have hb : ∀ᶠ i in atTop, (K (φ i) : Set E) ⊆ ball (0:E) R :=
    (hK.comp hφ.tendsto_atTop).eventually
      ((NonemptyCompacts.isOpen_subsets_of_isOpen isOpen_ball).mem_nhds hR)
  have hp' : ∀ᶠ i in atTop, p i ∈ closedBall (0:E) R ×ˢ sphere (0:E) 1 := by
    filter_upwards [hb] with i hbi
    exact ⟨ball_subset_closedBall (hbi (hp i).1.1),by simpa [mem_sphere] using (hp i).2.2.1⟩
  obtain ⟨q,_,ψ,hψ,hq⟩ := ((isCompact_closedBall _ _).prod
    (isCompact_sphere _ _)).tendsto_subseq' hp'.frequently
  have hsub := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hq' := pairs_limit he hc hi hD hd (hK.comp hsub) (hsub.eventually hcK) hq
    (Eventually.of_forall fun i => hp (ψ i))
  obtain ⟨i,hui⟩ := (hq.eventually (hU q hq')).exists
  exact ho (ψ i) hui

variable {K : ℕ → NonemptyCompacts E}

/-- Lemma 13.2(c) in uniform ε form. N is the union of the unit normal
sets above D. The estimate holds for *every* choice of upper normal. -/
theorem normals_uniform (he : ‖e‖ = 1) (hc : Convex ℝ (L : Set E))
    (hi : (interior (L : Set E)).Nonempty)
    (hD : IsClosed D) (hd : D ⊆ interior (project e '' (L : Set E)))
    (hK : Tendsto K atTop (𝓝 L)) (hcK : ∀ᶠ i in atTop, Convex ℝ (K i : Set E))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ p ∈ pairs (K i : Set E) e D,
      infDist p.2 (Prod.snd '' pairs (L : Set E) e D) < ε := by
  let N := Prod.snd '' pairs (L : Set E) e D
  apply pairs_eventually he hc hi hD hd hK hcK (U := {p | infDist p.2 N < ε})
  intro q hq
  have hqN : q.2 ∈ N := ⟨q,hq,rfl⟩
  filter_upwards [(continuous_snd.tendsto q).eventually (ball_mem_nhds q.2 hε)] with p hp
  exact (infDist_le_dist_of_mem hqN).trans_lt hp

theorem normals_floor (he : ‖e‖ = 1) (hc : Convex ℝ (L : Set E))
    (hi : (interior (L : Set E)).Nonempty)
    (hD : IsClosed D) (hd : D ⊆ interior (project e '' (L : Set E)))
    (hK : Tendsto K atTop (𝓝 L)) (hcK : ∀ᶠ i in atTop, Convex ℝ (K i : Set E))
    {κ : ℝ} (hκ : 0 < κ) (hmin : ∀ p ∈ pairs (L : Set E) e D, κ ≤ ⟪p.2,e⟫) :
    ∀ᶠ i in atTop, ∀ p ∈ pairs (K i : Set E) e D, κ / 2 ≤ ⟪p.2,e⟫ := by
  apply pairs_eventually he hc hi hD hd hK hcK (U := {p | κ / 2 ≤ ⟪p.2,e⟫})
  intro q hq
  have hf : Continuous (fun p : E × E => ⟪p.2,e⟫) := continuous_snd.inner continuous_const
  filter_upwards [(hf.tendsto q).eventually
    (lt_mem_nhds ((half_lt_self hκ).trans_le (hmin q hq)))] with p hp
  exact le_of_lt hp

omit [FiniteDimensional ℝ E] in
/-- The projection patch is eventually in the domain. -/
theorem projected_domain (hD : IsClosed D) (hd : D ⊆ interior (project e '' (L : Set E)))
    (hK : Tendsto K atTop (𝓝 L)) (hcK : ∀ᶠ i in atTop, Convex ℝ (K i : Set E)) :
    ∀ᶠ i in atTop, D ⊆ interior (project e '' (K i : Set E)) := by
  have hC := (L.isCompact.image (project e).continuous).of_isClosed_subset hD
    (hd.trans interior_subset)
  let P := NonemptyCompacts.map (project e) (project e).continuous
  have hP : Continuous P := (project e).continuous.nonemptyCompacts_map
  obtain ⟨δ,hδ,ht⟩ := hC.exists_cthickening_subset_open isOpen_interior hd
  have h := ((hP.tendsto L).comp hK).eventually (ball_mem_nhds (P L) (half_pos hδ))
  filter_upwards [hcK,h] with i hci hi
  intro y hy
  have hb : closedBall y δ ⊆ (P L : Set (Base e)) := by
    intro z hz
    exact interior_subset (ht (mem_cthickening_of_dist_le z y δ D hy (mem_closedBall.mp hz)))
  have hpc : Convex ℝ (P (K i) : Set (Base e)) := hci.linear_image (project e).toLinearMap
  rw [dist_comm] at hi
  exact interior_persists hpc hb hi (mem_ball_self (half_pos hδ))

open Classical in
/-- Upper graph and height. Their values outside the projection are
irrelevant and never used in the assertions. -/
def psi (K : NonemptyCompacts E) (e : E) (z : Base e) : E :=
  if hz : z ∈ project e '' (K : Set E) then (upper_exists K.isCompact hz).choose else 0

def height (K : NonemptyCompacts E) (e : E) (z : Base e) : ℝ := ⟪e,psi K e z⟫

omit [FiniteDimensional ℝ E] in
theorem psi_spec {z : Base e} (hz : z ∈ project e '' (L : Set E)) :
    Upper (L : Set E) e (psi L e z) ∧ project e (psi L e z) = z := by
  rw [psi,dite_eq_left hz]
  exact (upper_exists L.isCompact hz).choose_spec

omit [FiniteDimensional ℝ E] in
theorem psi_eq (he : ‖e‖ = 1) {z : Base e} (hz : z ∈ project e '' (L : Set E)) :
    psi L e z = z.val + height L e z • e := by
  have hz' : project e z.val = z := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self z
  have ho : ⟪e,z.val⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.property
  have h := fiber_height he ((psi_spec hz).2.trans hz'.symm)
  rw [ho,sub_zero] at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

omit [FiniteDimensional ℝ E] in
theorem height_max (he : ‖e‖ = 1) {z : Base e} (hz : z ∈ project e '' (L : Set E)) :
    IsGreatest {t : ℝ | z.val + t • e ∈ (L : Set E)} (height L e z) := by
  obtain ⟨hx,hxz⟩ := psi_spec hz
  refine ⟨show z.val + _ ∈ (L : Set E) by rw [← psi_eq he hz]; exact hx.1,?_⟩
  intro t ht
  have hp : project e e = 0 :=
    Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero e
  have h := hx.2 (z.val + t • e) ht (by rw [hxz,map_add,map_smul,hp,smul_zero,add_zero]
                                        exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self z)
  have ho : ⟪e,z.val⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.property
  rw [inner_add_right,ho,zero_add,real_inner_smul_right,real_inner_self_eq_norm_mul_norm,he,
    one_mul,mul_one] at h
  exact h

omit [FiniteDimensional ℝ E] in
theorem vertical_error (he : ‖e‖ = 1) {M : NonemptyCompacts E} {x y n : E}
    {b : ℝ} (hb : 0 < b) (hn : UnitOuter (L : Set E) x n) (hge : b ≤ ⟪n,e⟫)
    (hy : y ∈ (M : Set E)) (hp : project e y = project e x) :
    ⟪e,y⟫ - ⟪e,x⟫ ≤ dist M L / b := by
  obtain ⟨w,hw,hd⟩ := L.isCompact.exists_infDist_eq_dist L.nonempty y
  have h₀ : dist y w ≤ dist M L := by
    rw [← hd,TopologicalSpace.NonemptyCompacts.dist_eq]
    exact infDist_le_hausdorffDist_of_mem hy (edist_ne_top M L)
  have h₁ := real_inner_le_norm n (y-w)
  rw [hn.1,one_mul,← dist_eq_norm] at h₁
  have h₂ : ⟪n,y-x⟫ ≤ dist M L := by
    rw [show y - x = y - w + (w - x) by abel,inner_add_right]
    exact (add_le_of_nonpos_right (hn.2 w hw)).trans (h₁.trans h₀)
  rw [fiber_height he hp,real_inner_smul_right] at h₂
  rcases le_total (⟪e,y⟫ - ⟪e,x⟫) 0 with h|h
  · exact h.trans (div_nonneg dist_nonneg hb.le)
  · exact (le_div_iff₀ hb).mpr ((mul_le_mul_of_nonneg_left hge h).trans h₂)

/-- Quantitative convergence of the graph functions on any closed
interior patch. At each z the height error is at most 2d_H / κ. -/
theorem height_estimate (he : ‖e‖ = 1) (hc : Convex ℝ (L : Set E))
    (hi : (interior (L : Set E)).Nonempty)
    (hD : IsClosed D) (hd : D ⊆ interior (project e '' (L : Set E)))
    (hK : Tendsto K atTop (𝓝 L)) (hcK : ∀ᶠ i in atTop, Convex ℝ (K i : Set E))
    {κ : ℝ} (hκ : 0 < κ) (hmin : ∀ p ∈ pairs (L : Set E) e D, κ ≤ ⟪p.2,e⟫) :
    ∀ᶠ i in atTop, ∀ z ∈ D, |height (K i) e z - height L e z| ≤ dist (K i) L / (κ/2) := by
  filter_upwards [projected_domain hD hd hK hcK,hcK,
    normals_floor he hc hi hD hd hK hcK hκ hmin] with i hdi hci hfi
  intro z hz
  obtain ⟨hx,hxz⟩ := psi_spec (interior_subset (hd hz))
  obtain ⟨hy,hyz⟩ := psi_spec (interior_subset (hdi hz))
  obtain ⟨n,hn⟩ := supporting_normal L.isCompact hc (Upper.frontier he hx)
  obtain ⟨m,hm⟩ := supporting_normal (K i).isCompact hci (Upper.frontier he hy)
  have hpx : (psi L e z,n) ∈ pairs (L : Set E) e D :=
    ⟨hx,show project e (psi L e z) ∈ D by rwa [hxz],hn⟩
  have hpy : (psi (K i) e z,m) ∈ pairs (K i : Set E) e D :=
    ⟨hy,show project e (psi (K i) e z) ∈ D by rwa [hyz],hm⟩
  rw [abs_sub_le_iff]
  constructor
  · exact vertical_error he (half_pos hκ) hn
      ((half_lt_self hκ).le.trans (hmin _ hpx)) hy.1 (hyz.trans hxz.symm)
  · rw [dist_comm]
    exact vertical_error he (half_pos hκ) hm (hfi _ hpy) hx.1 (hxz.trans hyz.symm)

theorem height_uniform (he : ‖e‖ = 1) (hc : Convex ℝ (L : Set E))
    (hi : (interior (L : Set E)).Nonempty)
    (hD : IsClosed D) (hd : D ⊆ interior (project e '' (L : Set E)))
    (hK : Tendsto K atTop (𝓝 L)) (hcK : ∀ᶠ i in atTop, Convex ℝ (K i : Set E)) :
    TendstoUniformlyOn (fun i => height (K i) e) (height L e) atTop D := by
  rcases D.eq_empty_or_nonempty with rfl|hne
  · simp [Metric.tendstoUniformlyOn_iff]
  obtain ⟨κ,hκ,hmin⟩ := kappa_pos he L.isCompact hc hi hD hne hd
  have he' := height_estimate he hc hi hD hd hK hcK hκ
    (fun p hp => hmin.2 (show ⟪p.2,e⟫ ∈ (fun q : E × E => ⟪q.2,e⟫) ''
      pairs (L : Set E) e D from ⟨p,hp,rfl⟩))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [he',hK.eventually (ball_mem_nhds L (mul_pos hε (half_pos hκ)))] with i hi hd
  intro z hz
  rw [dist_comm,Real.dist_eq]
  exact (hi z hz).trans_lt ((div_lt_iff₀ (half_pos hκ)).mpr hd)

end CrystalLean.Shell.Chart
end
