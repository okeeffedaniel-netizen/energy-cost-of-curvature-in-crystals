module

public import CrystalLean.ShellModel
public import Mathlib.Analysis.Convex.Measure

@[expose] public section

/-! # Hausdorff selection for bounded convex bodies (Lemma 22.4)

The compact ambient region consists of all nonempty compact subsets of a
fixed closed ball. Convexity, inclusion of the origin and the lower volume
bound cut out closed subfamilies. Positive volume then ensures that the
limit is full-dimensional. No surface area constraint is imposed here.
-/
noncomputable section
namespace CrystalLean.Shell
open TopologicalSpace Set MeasureTheory Filter
open scoped ENNReal Topology


theorem body_distance (K L : Body) :
    dist K L = Metric.hausdorffDist (K : Set V) (L : Set V) :=
  NonemptyCompacts.dist_eq

theorem compact_bounded (R : ℝ) :
    IsCompact {K : Body | (K : Set V) ⊆ Metric.closedBall (0:V) R} :=
  NonemptyCompacts.isCompact_subsets_of_isCompact (isCompact_closedBall _ _)

theorem closed_zero : IsClosed {K : Body | (0:V) ∈ (K : Set V)} := by
  simpa only [singleton_subset_iff] using NonemptyCompacts.isClosed_supersets ({0} : Set V)

def blend (a b : ℝ) (u : V × V) : V := a • u.1 + b • u.2

theorem continuous_blend (a b : ℝ) : Continuous (blend a b) := by
  unfold blend
  fun_prop

def blends (a b : ℝ) (K : Body) : Body :=
  NonemptyCompacts.map (blend a b) (continuous_blend a b) (K ×ˢ K)

theorem continuous_blends (a b : ℝ) : Continuous (blends a b) :=
  (continuous_blend a b).nonemptyCompacts_map.comp
    (NonemptyCompacts.continuous_prod.comp (continuous_id.prodMk continuous_id))

theorem convex_iff_blends (K : Body) :
    Convex ℝ (K : Set V) ↔
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 → blends a b K ≤ K := by
  constructor
  · intro h a b ha hb hs
    change (blends a b K : Set V) ⊆ (K : Set V)
    rw [blends,NonemptyCompacts.coe_map,NonemptyCompacts.coe_prod]
    rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    exact h hx hy ha hb hs
  · intro h x hx y hy a b ha hb hs
    have he : (blends a b K : Set V) ⊆ (K : Set V) := h a b ha hb hs
    rw [blends,NonemptyCompacts.coe_map,NonemptyCompacts.coe_prod] at he
    exact he ⟨(x,y),⟨hx,hy⟩,rfl⟩

theorem closed_convex : IsClosed {K : Body | Convex ℝ (K : Set V)} := by
  simp_rw [convex_iff_blends,Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun b =>
    isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_le (continuous_blends a b) continuous_id

/-- Upper semicontinuity of volume on arbitrary compact sets. -/
theorem open_volume_lt (v : ℝ≥0∞) :
    IsOpen {K : Body | volume (K : Set V) < v} := by
  rw [isOpen_iff_mem_nhds]
  intro K hK
  obtain ⟨U,hKU,hU,hv⟩ := (K : Set V).exists_isOpen_lt_of_lt v hK
  exact Filter.mem_of_superset
    ((NonemptyCompacts.isOpen_subsets_of_isOpen hU).mem_nhds hKU)
    (fun _ h => (measure_mono h).trans_lt hv)

theorem closed_volume_ge (v : ℝ≥0∞) :
    IsClosed {K : Body | v ≤ volume (K : Set V)} := by
  simpa only [Set.compl_ofPred,not_lt] using (open_volume_lt v).isClosed_compl

theorem nonempty_interior {K : Body} (hK : Convex ℝ (K : Set V))
    (hv : 0 < volume (K : Set V)) : (interior (K : Set V)).Nonempty := by
  by_contra h
  have he := Set.not_nonempty_iff_eq_empty.mp h
  have hn := hK.addHaar_frontier volume
  rw [frontier,he,sdiff_empty,K.isCompact.isClosed.closure_eq] at hn
  exact hv.ne' hn

theorem compact_class (R : ℝ) (v : ℝ≥0∞) :
    IsCompact {K : Body | (K : Set V) ⊆ Metric.closedBall (0:V) R ∧
      Convex ℝ (K : Set V) ∧ (0:V) ∈ (K : Set V) ∧ v ≤ volume (K : Set V)} :=
  (compact_bounded R).inter_right (closed_convex.inter (closed_zero.inter (closed_volume_ge v)))

/-- Hausdorff selection with all constraints needed before the argument
for continuity of surface area. -/
theorem select_body {R : ℝ} {v : ℝ≥0∞} (hv : 0 < v) (K : ℕ → Body)
    (hR : ∀ m, (K m : Set V) ⊆ Metric.closedBall (0:V) R)
    (hc : ∀ m, Convex ℝ (K m : Set V)) (hz : ∀ m, (0:V) ∈ (K m : Set V))
    (hvol : ∀ m, v ≤ volume (K m : Set V)) :
    ∃ L : Body, (L : Set V) ⊆ Metric.closedBall (0:V) R ∧
      Convex ℝ (L : Set V) ∧ (0:V) ∈ (L : Set V) ∧ v ≤ volume (L : Set V) ∧
      (interior (L : Set V)).Nonempty ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (K ∘ φ) atTop (𝓝 L) := by
  obtain ⟨L,⟨h₁,h₂,h₃,h₄⟩,hs⟩ :=
    (compact_class R v).tendsto_subseq (x := K) (fun m => ⟨hR m,hc m,hz m,hvol m⟩)
  exact ⟨L,h₁,h₂,h₃,h₄,nonempty_interior h₂ (hv.trans_le h₄),hs⟩

theorem admissible_interior {A v : ℝ} {K : Body} (hv : 0 < v) (hK : admissible A v K) :
    (interior (K : Set V)).Nonempty :=
  nonempty_interior hK.1 ((ENNReal.ofReal_pos.mpr hv).trans_le hK.2.1)

end CrystalLean.Shell
