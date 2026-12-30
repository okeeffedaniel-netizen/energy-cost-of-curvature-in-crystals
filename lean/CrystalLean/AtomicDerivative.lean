module
public import CrystalLean.Atomic
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section
open MeasureTheory Set Filter Topology Function
open scoped ContDiff
/-!
# Lemma 3.4, the distributional step

On a bounded open segment we test the atomic derivative against smooth
compactly supported functions. The representative chosen at atoms is the
left limit. Equality of the original function is only asserted almost
everywhere, since changing isolated values does not change a distribution.
-/

noncomputable section
namespace CrystalLean.Jumps
variable {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {a b : ℝ} {τ : ι → ℝ} {D : ι → V} {F : ℝ → V}

def primitive (τ : ι → ℝ) (D : ι → V) (x : ℝ) := partialSum D {i | τ i < x}

def Test (a b : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ioo a b

def AtomicDerivative (a b : ℝ) (F : ℝ → V) (τ : ι → ℝ) (D : ι → V) : Prop :=
  ∀ φ : ℝ → ℝ, Test a b φ →
    (∫ x in Ioo a b, deriv φ x • F x) = -∑' i, φ (τ i) • D i

omit [NormedSpace ℝ V] in
theorem steps (hs : Summable fun i => ‖D i‖) (τ : ι → ℝ) (x : ℝ) :
    HasSum (fun i => (Ioi (τ i)).indicator (fun _ => D i) x) (primitive τ D x) := by
  have h : Summable D := .of_norm_bounded hs (fun _ => le_rfl)
  have e : (fun i => (Ioi (τ i)).indicator (fun _ => D i) x) = {i | τ i < x}.indicator D := by
    funext i
    by_cases hi : τ i < x <;> simp [hi]
  rw [e]
  exact (h.indicator _).hasSum

omit [NormedSpace ℝ V] in
theorem primitive_integrable [Countable ι] (hs : Summable fun i => ‖D i‖) (τ : ι → ℝ) :
    IntegrableOn (primitive τ D) (Ioo a b) := by
  have hm : AEStronglyMeasurable (primitive τ D) volume := by
    let f (s : Finset ι) (x : ℝ) := ∑ i ∈ s, (Ioi (τ i)).indicator (fun _ => D i) x
    apply aestronglyMeasurable_of_tendsto_ae (f := f) atTop
    · intro s
      simp only [f, ← Finset.sum_apply]
      exact (Finset.stronglyMeasurable_sum s fun i _ =>
        (stronglyMeasurable_const (b := D i)).indicator (measurableSet_Ioi (a := τ i))).aestronglyMeasurable
    · exact Eventually.of_forall (steps hs τ)
  have hconst : IntegrableOn (fun _ : ℝ => ∑' i, ‖D i‖) (Ioo a b) :=
    integrableOn_const (by simp)
  refine hconst.mono' hm.restrict (Eventually.of_forall fun x => ?_)
  have h := mass_control D hs (Set.empty_subset {i | τ i < x})
  have h' := mass_control D hs (Set.subset_univ {i | τ i < x})
  have hle := sub_nonneg.mp ((norm_nonneg _).trans h')
  simp only [partialSum,mass,indicator_empty,tsum_zero,sub_zero,indicator_univ] at h hle
  exact h.trans hle

theorem primitive_integral [Countable ι] (hs : Summable fun i => ‖D i‖)
    (ht : ∀ i, τ i ∈ Ioo a b) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ x in Ioo a b, g x • primitive τ D x) =
      ∑' i, (∫ x in Ioo (τ i) b, g x) • D i := by
  let f (i : ι) := (Ioi (τ i)).indicator (fun x => g x • D i)
  have hi : IntegrableOn g (Ioo a b) := (hg.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hlim (x : ℝ) : HasSum (fun i => f i x) (g x • primitive τ D x) := by
    have he : (fun i => f i x) =
        fun i => g x • (Ioi (τ i)).indicator (fun _ => D i) x := by
      funext i
      by_cases h : τ i < x <;> simp [f,h]
    rw [he]
    exact (steps hs τ x).const_smul (g x)
  have hsum : HasSum (fun i => ∫ x in Ioo a b, f i x)
      (∫ x in Ioo a b, g x • primitive τ D x) := by
    refine hasSum_integral_of_dominated_convergence (fun i x => ‖g x‖ * ‖D i‖)
      (fun i => ((hi.smul_const (D i)).indicator measurableSet_Ioi).aestronglyMeasurable)
      ?_ (Eventually.of_forall fun x => hs.mul_left _) ?_ (Eventually.of_forall hlim)
    · intro i
      filter_upwards with x
      by_cases h : τ i < x
      · simp [f,h,norm_smul]
      · simp [f,h]; positivity
    · simp_rw [tsum_mul_left]
      exact hi.norm.mul_const _
  rw [← hsum.tsum_eq]
  apply tsum_congr
  intro i
  unfold f
  rw [setIntegral_indicator measurableSet_Ioi,Ioo_inter_Ioi,max_eq_right (ht i).1.le,
    integral_smul_const]

theorem primitive_derivative [Countable ι] (hs : Summable fun i => ‖D i‖)
    (ht : ∀ i, τ i ∈ Ioo a b) : AtomicDerivative a b (primitive τ D) τ D := by
  intro φ hφ
  have hd := contDiff_infty_iff_deriv.mp hφ.1
  have hb : φ b = 0 := by
    by_contra hn
    exact (lt_irrefl b) (hφ.2.2 (subset_tsupport φ hn)).2
  rw [primitive_integral hs ht hd.2.continuous, ← tsum_neg]
  apply tsum_congr
  intro i
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (ht i).2.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (hd.1 x).hasDerivAt)
      (hd.2.continuous.intervalIntegrable _ _),hb,zero_sub,neg_smul]

theorem test_integral {g : ℝ → ℝ} (hg : Test a b g)
    (hz : (∫ x in Ioo a b, g x) = 0) : ∃ φ, Test a b φ ∧ deriv φ = g := by
  have hg0 (x : ℝ) (hx : g x ≠ 0) := hg.2.2 (subset_tsupport g hx)
  have hz' : (∫ x, g x) = 0 := by
    rw [← hz]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x h =>
      by by_contra hn; exact h (hg0 x hn)).symm
  by_cases hne : (tsupport g).Nonempty
  · obtain ⟨c,hc⟩ := hg.2.1.isCompact.exists_isLeast hne
    obtain ⟨d,hd⟩ := hg.2.1.isCompact.exists_isGreatest hne
    obtain ⟨r,har,hrc⟩ := exists_between (hg.2.2 hc.1).1
    have hrd := hrc.trans_le (hd.2 hc.1)
    let φ : ℝ → ℝ := fun x => ∫ y in r..x, g y
    have hφ (x : ℝ) : HasDerivAt φ (g x) x :=
      intervalIntegral.integral_hasDerivAt_right (hg.1.continuous.intervalIntegrable _ _)
        (hg.1.continuous.stronglyMeasurableAtFilter _ _) hg.1.continuous.continuousAt
    have he : deriv φ = g := funext fun x => (hφ x).deriv
    have hs : tsupport φ ⊆ Icc r d := by
      apply closure_minimal _ isClosed_Icc
      intro x hx
      change φ x ≠ 0 at hx
      by_contra h
      rcases not_and_or.mp (show ¬(r ≤ x ∧ x ≤ d) from h) with h | h
      · apply hx
        unfold φ
        rw [intervalIntegral.integral_symm,intervalIntegral.integral_of_le (not_le.mp h).le,
          neg_eq_zero]
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro y hy
        by_contra hy'
        exact (not_le.mpr hrc) ((hc.2 (subset_tsupport g hy')).trans hy.2)
      · apply hx
        have hdx := not_le.mp h
        unfold φ
        rw [intervalIntegral.integral_of_le (hrd.trans hdx).le,
          setIntegral_eq_integral_of_forall_compl_eq_zero, hz']
        intro y hy
        by_contra hy'
        have hys := subset_tsupport g hy'
        exact hy ⟨hrc.trans_le (hc.2 hys),(hd.2 hys).trans hdx.le⟩
    refine ⟨φ,⟨contDiff_infty_iff_deriv.mpr ⟨fun x => (hφ x).differentiableAt,
      he.symm ▸ hg.1⟩,isCompact_Icc.of_isClosed_subset (isClosed_tsupport φ) hs,?_⟩,he⟩
    intro x hx
    exact ⟨har.trans_le (hs hx).1,(hs hx).2.trans_lt (hg.2.2 hd.1).2⟩
  · refine ⟨g,hg,?_⟩
    have hzero : g = 0 := by
      funext x
      by_contra hn
      exact hne ⟨x,subset_tsupport g hn⟩
    rw [hzero]
    simp

theorem test_sub {g p : ℝ → ℝ} (hg : Test a b g) (hp : Test a b p) (c : ℝ) :
    Test a b (fun x => g x - c • p x) := by
  have ht : tsupport (fun x => c • p x) ⊆ tsupport p :=
    tsupport_smul_subset_right (fun _ => c) p
  refine ⟨hg.1.sub ((contDiff_const (c := c)).smul hp.1),hg.2.1.sub
    (hp.2.1.isCompact.of_isClosed_subset (isClosed_tsupport _) ht),?_⟩
  exact (tsupport_sub g (fun x => c • p x)).trans (union_subset hg.2.2 (ht.trans hp.2.2))

omit [CompleteSpace V] in
theorem test_weight (hf : IntegrableOn F (Ioo a b)) {g : ℝ → ℝ} (hg : Test a b g) :
    IntegrableOn (fun x => g x • F x) (Ioo a b) := by
  exact (Integrable.locallyIntegrable hf).integrable_smul_left_of_hasCompactSupport
    hg.1.continuous hg.2.1

/-- Vanishing on the kernel of integration forces a vector-valued function
to agree almost everywhere with a constant. -/
theorem weak_constant (hf : IntegrableOn F (Ioo a b))
    (hw : ∀ g, Test a b g → (∫ x in Ioo a b, g x) = 0 →
      (∫ x in Ioo a b, g x • F x) = 0) :
    ∃ c : V, ∀ᵐ x ∂volume.restrict (Ioo a b), F x = c := by
  have hfactor : ∃ c : V, ∀ g, Test a b g →
      (∫ x in Ioo a b, g x • F x) = (∫ x in Ioo a b, g x) • c := by
    by_cases hp : ∃ p, Test a b p ∧ (∫ x in Ioo a b, p x) ≠ 0
    · obtain ⟨p,hp,hpn⟩ := hp
      let m := ∫ x in Ioo a b, p x
      refine ⟨m⁻¹ • (∫ x in Ioo a b, p x • F x),?_⟩
      intro g hg
      let r := (∫ x in Ioo a b, g x) / m
      have h0 : (∫ x in Ioo a b, (g x - r • p x)) = 0 := by
        have hgi : IntegrableOn g (Ioo a b) :=
          (hg.1.continuous.integrable_of_hasCompactSupport hg.2.1).integrableOn
        have hpi : IntegrableOn p (Ioo a b) :=
          (hp.1.continuous.integrable_of_hasCompactSupport hp.2.1).integrableOn
        rw [integral_sub (g := fun x => r • p x) hgi (hpi.smul r),integral_smul,smul_eq_mul]
        simp only [r,m,div_mul_cancel₀ _ hpn,sub_self]
      have h1 := hw _ (test_sub hg hp r) h0
      simp only [sub_smul,smul_assoc] at h1
      rw [integral_sub (g := fun x => r • (p x • F x)) (test_weight hf hg) ((test_weight hf hp).smul r),
        integral_smul,sub_eq_zero] at h1
      rw [← mul_smul, ← div_eq_mul_inv]
      exact h1
    · refine ⟨0,?_⟩
      intro g hg
      rw [smul_zero]
      exact hw g hg (by by_contra hn; exact hp ⟨g,hg,hn⟩)
  obtain ⟨c,hc⟩ := hfactor
  have hi : IntegrableOn (fun _ : ℝ => c) (Ioo a b) := integrableOn_const (by simp)
  have h := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hf.sub hi).locallyIntegrableOn
  refine ⟨c, (ae_restrict_iff' measurableSet_Ioo).mpr ?_⟩
  suffices hz : ∀ᵐ x ∂volume, x ∈ Ioo a b → (F - (fun _ : ℝ => c)) x = 0 by
    simpa [sub_eq_zero] using hz
  apply h
  intro g hgd hgc hgs
  have hg : Test a b g := ⟨hgd,hgc,hgs⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo a b)]
  · simp only [Pi.sub_apply,smul_sub]
    rw [integral_sub (test_weight hf hg) (test_weight hi hg),hc g hg,integral_smul_const,sub_self]
  · intro x hx
    have he : g x = 0 := by
      by_contra hn
      exact hx (hgs (subset_tsupport g hn))
    simp [he]

theorem representation [Countable ι] (hs : Summable fun i => ‖D i‖)
    (ht : ∀ i, τ i ∈ Ioo a b) (hf : IntegrableOn F (Ioo a b))
    (hw : AtomicDerivative a b F τ D) :
    ∃ c : V, ∀ᵐ x ∂volume.restrict (Ioo a b), F x = c + primitive τ D x := by
  have hi : IntegrableOn (primitive τ D) (Ioo a b) := primitive_integrable hs τ
  have hc : ∃ c : V, ∀ᵐ x ∂volume.restrict (Ioo a b), (F - primitive τ D) x = c := by
    apply weak_constant (hf.sub hi)
    intro g hg hz
    obtain ⟨φ,hφ,he⟩ := test_integral hg hz
    simp only [Pi.sub_apply,smul_sub]
    rw [integral_sub (test_weight hf hg) (test_weight hi hg),← he,hw φ hφ,
      primitive_derivative hs ht φ hφ,sub_self]
  obtain ⟨c,hc⟩ := hc
  exact ⟨c,hc.mono fun _ hx => sub_eq_iff_eq_add.mp hx⟩


omit [NormedSpace ℝ V] in
theorem left_limit (hs : Summable fun i => ‖D i‖) (τ : ι → ℝ) (x : ℝ) :
    Tendsto (primitive τ D) (𝓝[<] x) (𝓝 (partialSum D {i | τ i < x})) := by
  apply tendsto_tsum_of_dominated_convergence
    (f := fun y i => {k | τ k < y}.indicator D i) hs
  · intro i
    apply tendsto_const_nhds.congr'
    by_cases hi : τ i < x
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hi)] with y hy
      simp [hi,show τ i < y from hy]
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have h : ¬τ i < y := fun hn => hi (hn.trans hy)
      simp [hi,h]
  · filter_upwards with y i
    by_cases h : τ i < y <;> simp [h]

omit [NormedSpace ℝ V] in
theorem right_limit (hs : Summable fun i => ‖D i‖) (τ : ι → ℝ) (x : ℝ) :
    Tendsto (primitive τ D) (𝓝[>] x) (𝓝 (partialSum D {i | τ i ≤ x})) := by
  apply tendsto_tsum_of_dominated_convergence
    (f := fun y i => {k | τ k < y}.indicator D i) hs
  · intro i
    apply tendsto_const_nhds.congr'
    by_cases hi : τ i ≤ x
    · filter_upwards [self_mem_nhdsWithin] with y hy
      simp [hi,hi.trans_lt (show x < y from hy)]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (not_le.mp hi))] with y hy
      simp [hi,not_lt.mpr (show y < τ i from hy).le]
  · filter_upwards with y i
    by_cases h : τ i < y <;> simp [h]

theorem ae_inside {p : ℝ → Prop}
    (hp : ∀ᵐ x ∂volume.restrict (Ioo a b), p x)
    {s t : ℝ} (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    ∃ x ∈ Ioo s t, p x := by
  by_contra! hn
  have hzero := ae_iff.mp ((ae_restrict_iff' measurableSet_Ioo).mp hp)
  have hpos : 0 < volume (Ioo s t) := isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hst)
  apply hpos.ne'
  refine measure_mono_null ?_ hzero
  intro x hx he
  exact hn x hx (he ⟨has.trans_lt hx.1,hx.2.trans_le htb⟩)

omit [NormedSpace ℝ V] [CompleteSpace V] in
theorem ae_left {H : ℝ → V} {x : ℝ} {u v : V}
    (he : ∀ᵐ t ∂volume.restrict (Ioo a b), F t = H t) (hax : a < x) (hxb : x ≤ b)
    (hu : Tendsto F (𝓝[<] x) (𝓝 u)) (hv : Tendsto H (𝓝[<] x) (𝓝 v)) : u = v := by
  apply tendsto_nhds_unique_of_frequently_eq hu hv
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨s,hs,hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hU
  obtain ⟨t,ht,h⟩ := ae_inside he (le_max_left a s) (max_lt hax hs) hxb
  exact ⟨t,hsub ⟨(le_max_right _ _).trans_lt ht.1,ht.2⟩,h⟩

omit [NormedSpace ℝ V] [CompleteSpace V] in
theorem ae_right {H : ℝ → V} {x : ℝ} {u v : V}
    (he : ∀ᵐ t ∂volume.restrict (Ioo a b), F t = H t) (hax : a ≤ x) (hxb : x < b)
    (hu : Tendsto F (𝓝[>] x) (𝓝 u)) (hv : Tendsto H (𝓝[>] x) (𝓝 v)) : u = v := by
  apply tendsto_nhds_unique_of_frequently_eq hu hv
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨s,hs,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  obtain ⟨t,ht,h⟩ := ae_inside he hax (lt_min hxb hs) (min_le_left b s)
  exact ⟨t,hsub ⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩,h⟩

variable [LinearOrder ι]

omit [NormedSpace ℝ V] in
theorem sum_jump (hs : Summable fun i => ‖D i‖) (i : ι) :
    partialSum D (Iic i) - partialSum D (Iio i) = D i := by
  have h : Summable D := .of_norm_bounded hs (fun _ => le_rfl)
  unfold partialSum
  rw [← (h.indicator (Iic i)).tsum_sub (h.indicator (Iio i)), tsum_eq_single i]
  · simp
  · intro j hj
    rcases lt_or_gt_of_ne hj with h | h
    · simp [h,h.le]
    · simp [not_le.mpr h,not_lt.mpr h.le]

variable [Countable ι]

theorem traces (hab : a < b) (hs : Summable fun i => ‖D i‖)
    (ht : ∀ i, τ i ∈ Ioo a b) (hm : StrictMono τ) (hf : IntegrableOn F (Ioo a b))
    (hw : AtomicDerivative a b F τ D)
    {x y : V} {u w : ι → V}
    (hx : Tendsto F (𝓝[>] a) (𝓝 x)) (hy : Tendsto F (𝓝[<] b) (𝓝 y))
    (hu : ∀ i, Tendsto F (𝓝[<] τ i) (𝓝 (u i)))
    (hv : ∀ i, Tendsto F (𝓝[>] τ i) (𝓝 (w i))) :
    (∀ i, u i = x + partialSum D (Iio i)) ∧
    (∀ i, w i = x + partialSum D (Iic i)) ∧
    (∀ i, D i = w i - u i) ∧ y = x + partialSum D univ := by
  obtain ⟨c,hc⟩ := representation hs ht hf hw
  have hx' := ae_right (H := fun t => c + primitive τ D t) hc le_rfl hab hx
    (tendsto_const_nhds.add (right_limit hs τ a))
  have he : {i | τ i ≤ a} = ∅ := by
    ext i
    simp [(ht i).1.not_ge]
  rw [he] at hx'
  have hxc : x = c := by simpa [partialSum] using hx'
  subst c
  have hl (i : ι) : u i = x + partialSum D (Iio i) := by
    have h := ae_left (H := fun t => x + primitive τ D t) hc (ht i).1 (ht i).2.le
      (hu i) (tendsto_const_nhds.add (left_limit hs τ (τ i)))
    simpa only [hm.lt_iff_lt, Iio] using h
  have hr (i : ι) : w i = x + partialSum D (Iic i) := by
    have h := ae_right (H := fun t => x + primitive τ D t) hc (ht i).1.le (ht i).2
      (hv i) (tendsto_const_nhds.add (right_limit hs τ (τ i)))
    simpa only [hm.le_iff_le, Iic] using h
  refine ⟨hl,hr,?_,?_⟩
  · intro i
    rw [hl,hr,add_sub_add_left_eq_sub,sum_jump hs]
  · have h := ae_left (H := fun t => x + primitive τ D t) hc hab le_rfl hy
      (tendsto_const_nhds.add (left_limit hs τ b))
    have he' : {i | τ i < b} = univ := Set.eq_univ_iff_forall.mpr (fun i => (ht i).2)
    rw [he'] at h
    exact h

/-- Recover all analytic fields of Atomic directly from the distributional
formula and the meaning of the specified traces as one-sided limits. -/
theorem Atomic.of_derivative {G Y : Type*} [Group G] [MetricSpace G] [MetricSpace Y]
    [MulAction G Y] {W : ι → G} {T : Y → V} {x y : Y} {pre : ι → Y} {L : ℝ}
    (hab : a < b) (hs : Summable fun i => ‖D i‖)
    (ht : ∀ i, τ i ∈ Ioo a b) (hm : StrictMono τ) (hf : IntegrableOn F (Ioo a b))
    (hw : AtomicDerivative a b F τ D)
    (hx : Tendsto F (𝓝[>] a) (𝓝 (T x))) (hy : Tendsto F (𝓝[<] b) (𝓝 (T y)))
    (hu : ∀ i, Tendsto F (𝓝[<] τ i) (𝓝 (T (pre i))))
    (hv : ∀ i, Tendsto F (𝓝[>] τ i) (𝓝 (T (W i • pre i))))
    (hL : 0 ≤ L)
    (comparison : ∀ u v, dist u v ≤ L * ‖T v - T u‖)
    (action : ∀ g : G, ∀ u v : Y, dist (g • u) (g • v) = dist u v)
    (exactAngle : ∀ i, cost W i = dist (pre i) (W i • pre i)) :
    Atomic W T x y D pre L := by
  obtain ⟨hl,hr,hj,he⟩ := traces hab hs ht hm hf hw hx hy hu hv
  exact ⟨hs,hL,comparison,action,exactAngle,hj,hl,hr,he⟩

end CrystalLean.Jumps
