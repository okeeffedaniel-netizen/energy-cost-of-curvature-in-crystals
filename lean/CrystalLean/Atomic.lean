module

public import CrystalLean.Jumps
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
/-!
§3, Lemma 3.4. The pure-jump representation is given in tensor coordinates.
A cut is a set of jump times. From summability of the vector increments,
the trace identities and the comparison of metrics, derive convergence,
endpoint transport and the distance estimate. This file does not prove
the BV representation or the comparison-of-distances lemma on rotations.
-/
set_option autoImplicit false
namespace CrystalLean.Jumps
open Filter Topology
noncomputable section
variable {ι G Y V : Type*} [NormedAddCommGroup V] [CompleteSpace V]

def partialSum (D : ι → V) (A : Set ι) := ∑' i, A.indicator D i
def mass (D : ι → V) (A : Set ι) := ∑' i, A.indicator (fun k => ‖D k‖) i

/-- Total variation controls a segment between any two nested cuts. -/
theorem mass_control (D : ι → V) (hs : Summable fun i => ‖D i‖)
    {A B : Set ι} (h : A ⊆ B) :
    ‖partialSum D B - partialSum D A‖ ≤ mass D B - mass D A := by
  have ht : Summable D := .of_norm_bounded hs fun _ => le_rfl
  have e : (fun i => ‖B.indicator D i - A.indicator D i‖) =
      (fun i => B.indicator (fun k => ‖D k‖) i - A.indicator (fun k => ‖D k‖) i) := by
    funext i
    by_cases hi : i ∈ A
    · simp [hi,h hi]
    by_cases hj : i ∈ B <;> simp [hi,hj]
  have hn : Summable fun i => ‖B.indicator D i - A.indicator D i‖ := by
    rw [e]
    exact (hs.indicator B).sub (hs.indicator A)
  unfold partialSum mass
  rw [← (ht.indicator B).tsum_sub (ht.indicator A), ← (hs.indicator B).tsum_sub (hs.indicator A)]
  exact (norm_tsum_le_tsum_norm hn).trans_eq (congrArg (fun f : ι → ℝ => ∑' i, f i) e)

variable [LinearOrder ι]
omit [CompleteSpace V] in
theorem mass_step (D : ι → V) (hs : Summable fun i => ‖D i‖) (i : ι) :
    mass D (Set.Iic i) = mass D (Set.Iio i) + ‖D i‖ := by
  rw [← sub_eq_iff_eq_add']
  unfold mass
  rw [← (hs.indicator (Set.Iic i)).tsum_sub (hs.indicator (Set.Iio i)), tsum_eq_single i]
  · simp
  · intro j hj
    rcases lt_or_gt_of_ne hj with h | h
    · simp [h,h.le]
    · simp [not_le.mpr h,not_lt.mpr h.le]

variable [Group G] [MetricSpace G] [MetricSpace Y] [MulAction G Y]

/-- Exact trace data in the paper's parallel chart on a fixed interval.
    The class before the jump at i is pre i. -/
structure Atomic (W : ι → G) (T : Y → V) (x y : Y) (D : ι → V)
    (pre : ι → Y) (L : ℝ) : Prop where
  summable : Summable fun i => ‖D i‖
  factor : 0 ≤ L
  comparison : ∀ u v, dist u v ≤ L * ‖T v - T u‖
  action : ∀ g : G, ∀ u v : Y, dist (g • u) (g • v) = dist u v
  exactAngle : ∀ i, cost W i = dist (pre i) (W i • pre i)
  increments : ∀ i, D i = T (W i • pre i) - T (pre i)
  before : ∀ i, T (pre i) = T x + partialSum D (Set.Iio i)
  after : ∀ i, T (W i • pre i) = T x + partialSum D (Set.Iic i)
  finish : T y = T x + partialSum D Set.univ

variable {W : ι → G} {T : Y → V} {x y : Y} {D : ι → V} {pre : ι → Y} {L : ℝ}

omit [CompleteSpace V] in
theorem Atomic.cost_summable (a : Atomic W T x y D pre L) : Summable (cost W) := by
  refine Summable.of_nonneg_of_le (fun _ => dist_nonneg) (fun i => ?_) (a.summable.mul_left L)
  rw [a.exactAngle i,a.increments i]
  exact a.comparison _ _

theorem Atomic.segment (a : Atomic W T x y D pre L) {S R : Set ι} (h : S ⊆ R)
    {u v : Y} (hu : T u = T x + partialSum D S) (hv : T v = T x + partialSum D R) :
    dist u v ≤ L * (mass D R - mass D S) := by
  apply (a.comparison u v).trans
  rw [hu,hv,add_sub_add_left_eq_sub]
  exact mul_le_mul_of_nonneg_left (mass_control D a.summable h) a.factor

/-- Following the retained jumps exactly leaves only the omitted variation. -/
theorem Atomic.remove (a : Atomic W T x y D pre L)
    (l : List ι) (ordered : List.Pairwise (· < ·) l) (S : Set ι)
    (before : ∀ i ∈ l, S ⊆ Set.Iio i) (u : Y) (hu : T u = T x + partialSum D S) :
    dist (word W l • u) y ≤
      L * (mass D Set.univ - mass D S - (l.map (fun i => ‖D i‖)).sum) := by
  induction l generalizing S u with
  | nil =>
    simpa [word] using a.segment (Set.subset_univ S) hu a.finish
  | cons i l ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ordered
    have tail := ih rest (Set.Iic i) (by
      intro j hj k hk
      exact lt_of_le_of_lt (show k ≤ i from hk) (first j hj))
      _ (a.after i)
    have front := a.segment (before i (by simp)) hu (a.before i)
    simp only [word,List.map_cons,List.sum_cons,mul_smul]
    have tri := dist_triangle (word W l • W i • u) (word W l • W i • pre i) y
    rw [a.action,a.action] at tri
    rw [mass_step D a.summable i] at tail
    linarith

theorem Atomic.residual (a : Atomic W T x y D pre L) (K : Finset ι) :
    dist (net W K • x) y ≤ L * ((∑' i, ‖D i‖) - ∑ i ∈ K, ‖D i‖) := by
  have r := a.remove (K.sort (· ≤ ·)) K.sortedLT_sort.pairwise ∅
    (fun _ _ => Set.empty_subset _) x (by simp [partialSum])
  rw [← List.sum_toFinset _ (K.sort_nodup _), Finset.sort_toFinset] at r
  simpa [net,mass] using r

theorem Atomic.transports (a : Atomic W T x y D pre L)
    {p : G} (hp : Tendsto (net W) atTop (𝓝 p))
    (cont : Continuous fun g : G => g • x) : p • x = y := by
  have h : Tendsto (fun K : Finset ι => ∑ i ∈ K, ‖D i‖) atTop (𝓝 (∑' i, ‖D i‖)) :=
    a.summable.hasSum
  have hl := le_of_tendsto_of_tendsto
    ((cont.continuousAt.tendsto.comp hp).dist (tendsto_const_nhds (x := y)))
    ((tendsto_const_nhds (x := L)).mul ((tendsto_const_nhds (x := ∑' i, ‖D i‖)).sub h))
    (Eventually.of_forall a.residual)
  rw [sub_self,mul_zero] at hl
  exact dist_le_zero.mp hl

theorem Atomic.path [CompleteSpace G] (a : Atomic W T x y D pre L) (b : Bi G)
    (cont : Continuous fun g : G => g • x)
    (orbit : ∀ g : G, dist x (g • x) ≤ dist 1 g) :
    Summable (cost W) ∧ ∃ p, Tendsto (net W) atTop (𝓝 p) ∧
      p • x = y ∧ dist 1 p ≤ ∑' i, cost W i ∧ dist x y ≤ ∑' i, cost W i := by
  obtain ⟨p,t,hp⟩ := ordered_limit W b a.cost_summable
  have e := a.transports t cont
  exact ⟨a.cost_summable,p,t,e,hp,by rw [← e]; exact (orbit p).trans hp⟩

theorem Atomic.loop_law [CompleteSpace G] {H : G}
    (a : Atomic W T x (H⁻¹ • x) D pre L) (b : Bi G)
    (cont : Continuous fun g : G => g • x) :
    ∃ p, Tendsto (net W) atTop (𝓝 p) ∧ (H*p) • x = x ∧
      Metric.infDist H {g : G | g • x = x} ≤ dist 1 p ∧ dist 1 p ≤ ∑' i, cost W i := by
  obtain ⟨p,t,hp⟩ := ordered_limit W b a.cost_summable
  have fix : (H*p) • x = x := by rw [mul_smul, a.transports t cont, smul_inv_smul]
  exact ⟨p,t,fix,(Metric.infDist_le_dist_of_mem (y := H*p) fix).trans_eq (b.angle H p),hp⟩
end
end CrystalLean.Jumps
