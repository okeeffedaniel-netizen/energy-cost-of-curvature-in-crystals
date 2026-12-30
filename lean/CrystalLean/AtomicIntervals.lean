module
public import CrystalLean.AtomicDerivative
public import Mathlib.Topology.EMetricSpace.BoundedVariation

@[expose] public section
/-!
# Lemma 3.4, pointwise representative and interval increments

The left-continuous representative has bounded variation on the whole line.
Values at arbitrary modified points are not determined by a distribution.
-/
noncomputable section
namespace CrystalLean.Jumps
open MeasureTheory Set Filter Topology
variable {ι V : Type*} [NormedAddCommGroup V] [CompleteSpace V]
  {τ : ι → ℝ} {D : ι → V} {s t : ℝ}

def precise (τ : ι → ℝ) (D : ι → V) (c : V) (x : ℝ) := c + primitive τ D x

theorem precise_continuous (hs : Summable fun i => ‖D i‖) (c : V) (h : t ∉ range τ) :
    ContinuousAt (precise τ D c) t := by
  have he : {i | τ i ≤ t} = {i | τ i < t} := by
    ext i
    change τ i ≤ t ↔ τ i < t
    exact ⟨fun hl => lt_of_le_of_ne hl (fun e => h ⟨i,e⟩),fun hl => le_of_lt hl⟩
  have hr := right_limit hs τ t
  rw [he] at hr
  exact continuousAt_iff_continuous_left'_right'.mpr
    ⟨tendsto_const_nhds.add (left_limit hs τ t),tendsto_const_nhds.add hr⟩

/-- At every atom the actual jump of the representative equals D i.
The indexing need not be ordered, and the atom set may be dense. -/
theorem precise_jump (hs : Summable fun i => ‖D i‖) (c : V)
    (hinj : Function.Injective τ) (i : ι) :
    Tendsto (precise τ D c) (𝓝[<] τ i) (𝓝 (precise τ D c (τ i))) ∧
    Tendsto (precise τ D c) (𝓝[>] τ i) (𝓝 (precise τ D c (τ i) + D i)) := by
  have hd : Summable D := .of_norm_bounded hs (fun _ => le_rfl)
  have he : partialSum D {j | τ j ≤ τ i} = partialSum D {j | τ j < τ i} + D i := by
    rw [← sub_eq_iff_eq_add']
    unfold partialSum
    rw [← (hd.indicator _).tsum_sub (hd.indicator _),tsum_eq_single i]
    · simp
    · intro j hj
      rcases lt_or_gt_of_ne (hinj.ne hj) with h | h
      · simp [h,h.le]
      · simp [h.not_ge,h.not_gt]
  have hr := right_limit hs τ (τ i)
  rw [he] at hr
  constructor
  · exact tendsto_const_nhds.add (left_limit hs τ (τ i))
  · unfold precise primitive
    rw [add_assoc]
    exact tendsto_const_nhds.add hr

/-- The formula in the opening line of the proof, for the representative. -/
theorem precise_increment (hs : Summable fun i => ‖D i‖) (c : V)
    (hst : s < t) (h : s ∉ range τ) :
    precise τ D c t - precise τ D c s = partialSum D {i | τ i ∈ Ioo s t} := by
  have hd : Summable D := .of_norm_bounded hs (fun _ => le_rfl)
  unfold precise primitive partialSum
  rw [add_sub_add_left_eq_sub,← (hd.indicator _).tsum_sub (hd.indicator _)]
  apply tsum_congr
  intro i
  rcases lt_or_gt_of_ne (show τ i ≠ s from fun e => h ⟨i,e⟩) with hi | hi
  · simp [hi,hi.trans hst,hi.not_gt]
  · by_cases ht : τ i < t <;> simp [hi,hi.not_gt,ht]

theorem precise_variation (hs : Summable fun i => ‖D i‖) (τ : ι → ℝ) (c : V) :
    eVariationOn (precise τ D c) univ ≤ ENNReal.ofReal (∑' i, ‖D i‖) := by
  apply iSup_le
  rintro ⟨n,⟨u,hu,_⟩⟩
  let A (k : ℕ) := {i | τ i < u k}
  let M (k : ℕ) := mass D (A k)
  have inc (k : ℕ) :
      ‖partialSum D (A (k+1)) - partialSum D (A k)‖ ≤ M (k+1) - M k :=
    mass_control D hs (fun _ hi => lt_of_lt_of_le hi (hu (Nat.le_succ k)))
  calc
    _ ≤ ∑ k ∈ Finset.range n, ENNReal.ofReal (M (k+1) - M k) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [edist_dist,dist_eq_norm,precise,precise,add_sub_add_left_eq_sub]
      exact ENNReal.ofReal_le_ofReal (inc k)
    _ = ENNReal.ofReal (M n - M 0) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => (norm_nonneg _).trans (inc k)),
        Finset.sum_range_sub]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hm : M n ≤ mass D univ :=
        sub_nonneg.mp ((norm_nonneg _).trans (mass_control D hs (subset_univ (A n))))
      have hz : mass D ∅ ≤ M 0 :=
        sub_nonneg.mp ((norm_nonneg _).trans (mass_control D hs (empty_subset (A 0))))
      simp [mass] at hm hz
      exact (sub_le_self _ hz).trans hm

variable [NormedSpace ℝ V] [Countable ι] {a b : ℝ} {F : ℝ → V}

theorem exists_precise (hs : Summable fun i => ‖D i‖) (ht : ∀ i, τ i ∈ Ioo a b)
    (hf : IntegrableOn F (Ioo a b)) (hw : AtomicDerivative a b F τ D) :
    ∃ H : ℝ → V, (∀ᵐ x ∂volume.restrict (Ioo a b), F x = H x) ∧
      BoundedVariationOn H univ ∧ (∀ x ∉ range τ, ContinuousAt H x) ∧
      (∀ s t, s < t → s ∉ range τ → H t - H s = partialSum D {i | τ i ∈ Ioo s t}) := by
  obtain ⟨c,hc⟩ := representation hs ht hf hw
  exact ⟨precise τ D c,hc,((precise_variation hs τ c).trans_lt ENNReal.ofReal_lt_top).ne,
    fun _ => precise_continuous hs c,fun _ _ => precise_increment hs c⟩

theorem continuous_increment (hs : Summable fun i => ‖D i‖)
    (ht : ∀ i, τ i ∈ Ioo a b) (hf : IntegrableOn F (Ioo a b))
    (hw : AtomicDerivative a b F τ D) (has : a < s) (hst : s < t) (htb : t < b)
    (hx : ContinuousAt F s) (hy : ContinuousAt F t) (h : s ∉ range τ) :
    F t - F s = partialSum D {i | τ i ∈ Ioo s t} := by
  obtain ⟨c,hc⟩ := representation hs ht hf hw
  have hs' : F s = precise τ D c s := ae_left (H := precise τ D c) hc has (hst.trans htb).le
    hx.continuousWithinAt (tendsto_const_nhds.add (left_limit hs τ s))
  have ht' : F t = precise τ D c t := ae_left (H := precise τ D c) hc (has.trans hst) htb.le
    hy.continuousWithinAt (tendsto_const_nhds.add (left_limit hs τ t))
  rw [ht',hs',precise_increment hs c hst h]

end CrystalLean.Jumps
