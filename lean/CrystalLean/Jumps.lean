module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Group

@[expose] public section
/-!
Part I. Lemma 2.3, the ordered-product argument of Lemma 3.4 and
the holonomy inequality of Theorem 5.2(b). The metric is bi-invariant.
Even a dense order on jump indices is permitted. The analytic work of
obtaining jump data and a residual bound from BV slices is separate.
-/
set_option autoImplicit false
namespace CrystalLean.Jumps
open Filter Topology
noncomputable section
variable {G : Type*} [Group G] [MetricSpace G]

structure Bi (G : Type*) [Group G] [MetricSpace G] : Prop where
  left : ∀ x y z : G, dist (x * y) (x * z) = dist y z
  right : ∀ x y z : G, dist (y * x) (z * x) = dist y z

theorem Bi.angle (b : Bi G) (x y : G) : dist x (x*y) = dist 1 y := by
  simpa using b.left x 1 y

/-- Lemma 2.3(a) in representatives. If the target orbit consists of
the representatives q' * g, this gives a minimising connecting rotation. -/
theorem connecting (b : Bi G) (s : Finset G) (hs : s.Nonempty) (q r : G) :
    ∃ W g, g ∈ s ∧ W * q = r * g ∧
      dist 1 W = Metric.infDist q ((fun u => r * u) '' (s : Set G)) := by
  obtain ⟨g,hg,hm⟩ := s.exists_min_image (fun u => dist q (r * u)) hs
  let W := (r * g) * q⁻¹
  have eq : W * q = r * g := by simp [W]
  have distEq : dist 1 W = dist q (r*g) := by
    simpa only [one_mul,eq] using (b.right q 1 W).symm
  refine ⟨W,g,hg,eq,?_⟩
  rw [distEq]
  have hit : r*g ∈ (fun u => r * u) '' (s : Set G) := ⟨g,hg,rfl⟩
  apply le_antisymm _ (Metric.infDist_le_dist_of_mem hit)
  rw [Metric.le_infDist ⟨_,hit⟩]
  rintro _ ⟨u,hu,rfl⟩
  exact hm u hu

theorem angular_gap (S : Set G) (one : (1 : G) ∈ S) (δ : ℝ)
    (gap : ∀ g ∈ S, g ≠ 1 → δ ≤ dist 1 g) (R : G) :
    min (dist 1 R) (δ - dist 1 R) ≤ Metric.infDist R S := by
  rw [Metric.le_infDist ⟨_,one⟩]
  intro g hg
  by_cases h : g = 1
  · rw [h,dist_comm R 1]
    exact min_le_left _ _
  · apply (min_le_right _ _).trans
    linarith [gap g hg h, dist_triangle (1:G) R g]

theorem small_angle (S : Set G) (one : (1 : G) ∈ S) (δ : ℝ)
    (gap : ∀ g ∈ S, g ≠ 1 → δ ≤ dist 1 g) (R : G) (h : dist 1 R ≤ δ/2) :
    Metric.infDist R S = dist 1 R := by
  apply le_antisymm
  · rw [dist_comm 1 R]
    exact Metric.infDist_le_dist_of_mem one
  · exact (le_min le_rfl (by linarith)).trans (angular_gap S one δ gap R)

variable {ι : Type*} (W : ι → G)
def cost (i : ι) : ℝ := dist 1 (W i)
def word : List ι → G
  | [] => 1
  | i :: l => word l * W i

/-- Delete any subcollection without reordering retained rotations. -/
theorem insertion (b : Bi G) {l r : List ι} (h : l.Sublist r) :
    dist (word W l) (word W r) + (l.map (cost W)).sum ≤ (r.map (cost W)).sum := by
  induction h with
  | slnil => simp [word]
  | @cons l r i h ih =>
    have tri := dist_triangle (word W l) (word W r) (word W r * W i)
    rw [b.angle] at tri
    simp only [word, List.map_cons, List.sum_cons, cost] at *
    linarith
  | cons_cons i _ ih =>
    simp only [word, List.map_cons, List.sum_cons, b.right]
    linarith

variable [LinearOrder ι]

def net (K : Finset ι) := word W (K.sort (· ≤ ·))
def budget (K : Finset ι) := ∑ i ∈ K, cost W i

theorem net_dist (b : Bi G) {K L : Finset ι} (h : K ⊆ L) :
    dist (net W K) (net W L) + budget W K ≤ budget W L := by
  have sub : K.sort (· ≤ ·) ⊆ L.sort (· ≤ ·) := by
    intro i hi
    simp only [Finset.mem_sort] at *
    exact h hi
  have p := List.sublist_of_subperm_of_sortedLE
    ((K.sort_nodup _).subperm sub) (K.pairwise_sort _).sortedLE (L.pairwise_sort _).sortedLE
  have e := insertion W b p
  rw [← List.sum_toFinset _ (K.sort_nodup _), ← List.sum_toFinset _ (L.sort_nodup _),
      Finset.sort_toFinset, Finset.sort_toFinset] at e
  exact e

omit [LinearOrder ι] in
theorem budget_le (s : Summable (cost W)) (K : Finset ι) :
    budget W K ≤ ∑' i, cost W i := s.sum_le_tsum K fun _ _ => dist_nonneg

theorem net_cauchy (b : Bi G) (s : Summable (cost W)) :
    Cauchy (Filter.map (net W) atTop) := by
  refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
  intro ε hε
  have tend : Tendsto (budget W) atTop (𝓝 (∑' i, cost W i)) := s.hasSum
  obtain ⟨K,hK⟩ := (Metric.tendsto_nhds.mp tend (ε/2) (by linarith)).exists
  rw [Real.dist_eq,abs_lt] at hK
  refine ⟨net W '' Set.Ici K, ?_, ?_⟩
  · exact Filter.image_mem_map (Ici_mem_atTop K)
  · rintro _ ⟨L,hL,rfl⟩ _ ⟨M,hM,rfl⟩
    have hl := net_dist W b (show K ⊆ L from hL)
    have hm := net_dist W b (show K ⊆ M from hM)
    have tri := dist_triangle (net W L) (net W K) (net W M)
    rw [dist_comm (net W L) (net W K)] at tri
    linarith [budget_le W s L, budget_le W s M]

/-- The net indexed by *all* finite subsets converges, with no choice of
    enumeration. This proves the product and cost conclusion in 3.4(a). -/
theorem ordered_limit [CompleteSpace G] (b : Bi G) (s : Summable (cost W)) :
    ∃ p, Tendsto (net W) atTop (𝓝 p) ∧ dist 1 p ≤ ∑' i, cost W i := by
  obtain ⟨p,hp⟩ := cauchy_iff_exists_le_nhds.mp (net_cauchy W b s)
  have t : Tendsto (net W) atTop (𝓝 p) := hp
  refine ⟨p,t,le_of_tendsto (tendsto_const_nhds.dist t) (Eventually.of_forall fun K => ?_)⟩
  have bound := net_dist W b (Finset.empty_subset K)
  have zero : net W ∅ = 1 := by simp [net,word]
  have nil : budget W ∅ = 0 := by simp [budget]
  rw [zero,nil,add_zero] at bound
  exact bound.trans (budget_le W s K)

/-- Limit argument of 3.4(b) and (c). The residual estimate for finite
    products is the input supplied in the paper by cancellation on slices. -/
theorem endpoint {Y : Type*} [MetricSpace Y] [MulAction G Y]
    (s : Summable (cost W)) {p : G} (t : Tendsto (net W) atTop (𝓝 p))
    (x y : Y) (cont : Continuous fun g : G => g • x)
    (res : ∀ K, dist (net W K • x) y ≤ (∑' i, cost W i) - budget W K) :
    p • x = y := by
  have h : Tendsto (budget W) atTop (𝓝 (∑' i, cost W i)) := s.hasSum
  have hs := le_of_tendsto_of_tendsto
    ((cont.continuousAt.tendsto.comp t).dist (tendsto_const_nhds (x := y)))
    ((tendsto_const_nhds (x := ∑' i, cost W i)).sub h) (Eventually.of_forall res)
  rw [sub_self] at hs
  exact dist_le_zero.mp hs

/-- The loop conclusion after slicing. H is the holonomy, x the base
    class. The proof retains the order H * p, including in dimension 3. -/
theorem loop [CompleteSpace G] {Y : Type*} [MetricSpace Y] [MulAction G Y]
    (b : Bi G) (s : Summable (cost W)) (H : G) (x : Y)
    (cont : Continuous fun g : G => g • x)
    (res : ∀ K, dist (net W K • x) (H⁻¹ • x) ≤ (∑' i, cost W i) - budget W K) :
    ∃ p, Tendsto (net W) atTop (𝓝 p) ∧ (H*p) • x = x ∧
      Metric.infDist H {g : G | g • x = x} ≤ dist 1 p ∧ dist 1 p ≤ ∑' i, cost W i := by
  obtain ⟨p,hp,bd⟩ := ordered_limit W b s
  have he := endpoint W s hp x (H⁻¹ • x) cont res
  have fix : (H*p) • x = x := by rw [mul_smul, he, smul_inv_smul]
  exact ⟨p,hp,fix,(Metric.infDist_le_dist_of_mem (y := H*p) fix).trans_eq (b.angle H p),bd⟩

end
end CrystalLean.Jumps
