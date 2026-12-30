module
public import CrystalLean.ShellScale
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Surface area under inclusion

For the compactness argument in §22.4. Projection onto a nonempty closed
convex set is nonexpanding. Every projected exterior point is attained by
projecting a point on the frontier of a compact superset. Closure then
gives coverage of the entire inner frontier, even for empty interior.
-/

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K L : Set E} {p q x y : E}

/-- The variational condition for p to be a nearest point of K to x. -/
def Nearest (K : Set E) (x p : E) : Prop :=
  p ∈ K ∧ ∀ z ∈ K, ⟪x - p, z - p⟫ ≤ 0

theorem nearest_iff (hc : Convex ℝ K) (hp : p ∈ K) :
    Nearest K x p ↔ ‖x - p‖ = ⨅ z : K, ‖x - z.val‖ :=
  (and_iff_right hp).trans (norm_eq_iInf_iff_real_inner_le_zero hc hp).symm

theorem nearest_exists [CompleteSpace E] (hK : IsClosed K) (hc : Convex ℝ K) (hne : K.Nonempty) (x : E) :
    ∃ p, Nearest K x p := by
  obtain ⟨p,hp,he⟩ := exists_norm_eq_iInf_of_complete_convex hne hK.isComplete hc x
  exact ⟨p,(nearest_iff hc hp).mpr he⟩

theorem Nearest.self (hx : x ∈ K) : Nearest K x x :=
  ⟨hx,fun _ _ => by simp⟩

theorem Nearest.dist_le (hp : Nearest K x p) (hq : Nearest K y q) :
    dist p q ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  by_cases he : p = q
  · rw [he, sub_self, norm_zero]
    exact norm_nonneg _
  have h₁ := hp.2 q hq.1
  rw [← neg_sub p q, inner_neg_right] at h₁
  have h₂ := hq.2 p hp.1
  have h₃ : ‖p-q‖ * ‖p-q‖ ≤ ⟪x-y,p-q⟫ := by
    rw [show x-y = (x-p)+(p-q)-(y-q) by abel,
      inner_sub_left,inner_add_left,real_inner_self_eq_norm_mul_norm]
    linarith only [h₁,h₂]
  exact le_of_mul_le_mul_right (h₃.trans (real_inner_le_norm _ _))
    (norm_pos_iff.mpr (sub_ne_zero.mpr he))

theorem Nearest.unique (hp : Nearest K x p) (hq : Nearest K x q) : p = q :=
  dist_le_zero.mp ((hp.dist_le hq).trans_eq (dist_self x))

theorem Nearest.ray (hp : Nearest K x p) {t : ℝ} (ht : 0 ≤ t) :
    Nearest K (t • (x-p) + p) p := by
  refine ⟨hp.1,fun z hz => ?_⟩
  rw [add_sub_cancel_right, real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos ht (hp.2 z hz)

/-- The nonexpanding projection, fixed on all of K. -/
structure Projection (K : Set E) where
  proj : E → E
  nearest : ∀ x, Nearest K x (proj x)

def nearestProjection [CompleteSpace E] (hK : IsClosed K) (hc : Convex ℝ K) (hne : K.Nonempty) :
    Projection K where
  proj x := (nearest_exists hK hc hne x).choose
  nearest x := (nearest_exists hK hc hne x).choose_spec

theorem Projection.nonexpanding (P : Projection K) : LipschitzWith 1 P.proj := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [NNReal.coe_one, one_mul] using (P.nearest x).dist_le (P.nearest y)

theorem Projection.fixed (P : Projection K) (hx : x ∈ K) : P.proj x = x :=
  (P.nearest x).unique (Nearest.self hx)

theorem Projection.ray (P : Projection K) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    P.proj (t • (x - P.proj x) + P.proj x) = P.proj x :=
  (P.nearest _).unique ((P.nearest x).ray ht)


/-- A ray starting in a compact set exits through its frontier. -/
theorem ray_hits_frontier (hL : IsCompact L) (hp : p ∈ L) {u : E} (hu : u ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ t • u + p ∈ frontier L := by
  let f := fun t : ℝ => t • u + p
  let S := Ici (0:ℝ) ∩ f ⁻¹' L
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨R,hR⟩ := hL.isBounded.subset_closedBall p
  have hs : S ⊆ Icc 0 (R / ‖u‖) := by
    rintro t ⟨ht,hm⟩
    refine ⟨ht,(le_div_iff₀ (norm_pos_iff.mpr hu)).mpr ?_⟩
    have hd : dist (t • u + p) p ≤ R := hR hm
    rwa [dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht] at hd
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Ici.inter (hL.isClosed.preimage hf)) hs
  obtain ⟨t,ht,hmax⟩ := hS.exists_isMaxOn
    (show S.Nonempty from ⟨0,le_rfl, by simpa [f] using hp⟩) continuous_id.continuousOn
  refine ⟨t,ht.1,subset_closure ht.2,?_⟩
  intro hi
  have hnb : ∀ᶠ s in 𝓝[>] t, f s ∈ interior L :=
    (hf.continuousAt.continuousWithinAt).eventually (isOpen_interior.eventually_mem hi)
  obtain ⟨s,hgt,hs'⟩ := ((show ∀ᶠ s in 𝓝[>] t, t < s from self_mem_nhdsWithin).and hnb).exists
  exact hgt.not_ge (hmax (show s ∈ S from ⟨le_trans ht.1 hgt.le,show f s ∈ L from interior_subset hs'⟩))

theorem Projection.exterior (P : Projection K) (hL : IsCompact L) (h : K ⊆ L) (hx : x ∉ K) :
    P.proj x ∈ P.proj '' frontier L := by
  have hne : x - P.proj x ≠ 0 := sub_ne_zero.mpr fun he => hx (he.symm ▸ (P.nearest x).1)
  obtain ⟨t,ht,hf⟩ := ray_hits_frontier hL (h (P.nearest x).1) hne
  exact ⟨_,hf,P.ray x ht⟩

theorem Projection.covers_frontier (P : Projection K) (hK : IsClosed K) (hL : IsCompact L)
    (h : K ⊆ L) : frontier K ⊆ P.proj '' frontier L := by
  have hc := P.nonexpanding.continuous
  have hF : IsCompact (frontier L) := hL.of_isClosed_subset isClosed_frontier
    hL.isClosed.frontier_subset
  have hs : P.proj '' Kᶜ ⊆ P.proj '' frontier L := by
    rintro _ ⟨x,hx,rfl⟩
    exact P.exterior hL h hx
  intro x hx
  have hx₁ := hK.frontier_subset hx
  rw [frontier_eq_closure_inter_closure] at hx
  have hx₂ := image_closure_subset_closure_image (s := Kᶜ) hc ⟨x,hx.2,rfl⟩
  rw [P.fixed hx₁] at hx₂
  exact closure_minimal hs (hF.image hc).isClosed hx₂

theorem surface_mono {K L : Set V} (hK : IsCompact K) (hc : Convex ℝ K) (hL : IsCompact L) (h : K ⊆ L) :
    surface K ≤ surface L := by
  rcases K.eq_empty_or_nonempty with rfl|hne
  · simp [surface]
  let P := nearestProjection hK.isClosed hc hne
  unfold surface
  apply mul_le_mul_of_nonneg_left _ (bot_le : (0:ℝ≥0∞) ≤ _)
  apply (measure_mono (P.covers_frontier hK.isClosed hL h)).trans
  simpa using P.nonexpanding.hausdorffMeasure_image_le (d := 3) (by norm_num) (frontier L)


/-- Every frontier point admits a unit supporting normal. Project from
the boundary of any enclosing ball with K strictly inside. -/
theorem supporting_normal [FiniteDimensional ℝ E]
    (hK : IsCompact K) (hc : Convex ℝ K) (hx : x ∈ frontier K) :
    ∃ u : E, ‖u‖ = 1 ∧ ∀ z ∈ K, ⟪u,z-x⟫ ≤ 0 := by
  have h₀ := hK.isClosed.frontier_subset hx
  let P := nearestProjection hK.isClosed hc ⟨x,h₀⟩
  obtain ⟨R,hR⟩ := hK.isBounded.subset_ball (0:E)
  obtain ⟨y,hy,he⟩ := P.covers_frontier hK.isClosed (isCompact_closedBall 0 R)
    (hR.trans ball_subset_closedBall) hx
  have hyx : y ≠ x := by
    rintro rfl
    exact hy.2 (interior_maximal ball_subset_closedBall isOpen_ball (hR h₀))
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
  refine ⟨‖y-x‖⁻¹ • (y-x),?_,fun z hz => ?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  · have hv := (P.nearest y).2 z hz
    rw [he] at hv
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hp.le) hv

end CrystalLean.Shell
end
