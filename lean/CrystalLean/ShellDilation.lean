module
public import CrystalLean.ShellInterior
public import CrystalLean.ShellProjection
public import Mathlib.Topology.Instances.ENNReal.Lemmas
@[expose] public section
/-! Hausdorff continuity of volume and surface for full-dimensional limits. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

open TopologicalSpace

def dilate (c : V) (t : ℝ) : Body → Body :=
  NonemptyCompacts.map _ (AffineMap.homothety_continuous c t)

theorem continuous_dilate (c : V) (t : ℝ) : Continuous (dilate c t) :=
  (AffineMap.homothety_continuous c t).nonemptyCompacts_map

theorem dilate_coe (K : Body) (c : V) (t : ℝ) :
    (dilate c t K : Set V) = AffineMap.homothety c t '' (K : Set V) := rfl

variable {K : Body} {c : V} {t : ℝ}

theorem dilation_bounds (hc : Convex ℝ (K : Set V)) (hi : c ∈ interior (K : Set V))
    (ht : 1 < t) :
    ∀ᶠ L : Body in 𝓝 K, Convex ℝ (L : Set V) →
      (K : Set V) ⊆ (dilate c t L : Set V) ∧ (L : Set V) ⊆ (dilate c t K : Set V) := by
  have h : (K : Set V) ⊆ interior (dilate c t K : Set V) :=
    hc.subset_interior_image_homothety_of_one_lt hi _ ht
  have hl := ((continuous_dilate c t).tendsto K).eventually
    (compact_persists K.isCompact h)
  have hu := (NonemptyCompacts.isOpen_subsets_of_isOpen
    (isOpen_interior (s := (dilate c t K : Set V)))).mem_nhds (x := K) h
  filter_upwards [hl,hu] with L h₁ h₂ hcv
  exact ⟨h₁ (hcv.affine_image (AffineMap.homothety c t)),Set.Subset.trans h₂ interior_subset⟩

theorem scale_limit (n : ℕ) (q : ℝ≥0∞) :
    Tendsto (fun t : ℝ => ENNReal.ofReal t ^ n * q) (𝓝[>] 1) (𝓝 q) := by
  have ht : Tendsto ENNReal.ofReal (𝓝[>] (1:ℝ)) (𝓝 1) := by
    simpa using (ENNReal.continuous_ofReal.tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Ioi 1))
  simpa using (ENNReal.Tendsto.mul_const (b := q) (ENNReal.Tendsto.pow (n := n) ht)
    (Or.inl (by simp)))

theorem scale_strict (n : ℕ) {a b : ℝ≥0∞} (hab : a < b) :
    ∃ t : ℝ, 1 < t ∧ ENNReal.ofReal t ^ n * a < b :=
  (eventually_mem_nhdsWithin.and ((scale_limit n a).eventually (gt_mem_nhds hab))).exists

/-- The order proof also covers the values zero and infinity. -/
theorem homogeneous_limit (f : Set V → ℝ≥0∞) (n : ℕ)
    (mono : ∀ K L : Body, Convex ℝ (K : Set V) → (K : Set V) ⊆ (L : Set V) →
      f (K : Set V) ≤ f (L : Set V))
    (scale : ∀ (K : Body) (c : V) (t : ℝ), 0 < t →
      f (dilate c t K : Set V) = ENNReal.ofReal t ^ n * f (K : Set V))
    {ι : Type*} {l : Filter ι} {B : ι → Body} (ht : Tendsto B l (𝓝 K))
    (hc : Convex ℝ (K : Set V)) (hi : (interior (K : Set V)).Nonempty)
    (hb : ∀ᶠ i in l, Convex ℝ (B i : Set V)) :
    Tendsto (fun i => f (B i : Set V)) l (𝓝 (f (K : Set V))) := by
  obtain ⟨c,hc'⟩ := hi
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨t,ht',he⟩ := scale_strict n ha
    filter_upwards [hb,ht.eventually (dilation_bounds hc hc' ht')] with i hbi hd
    have hu := mono K _ hc (hd hbi).1
    rw [scale _ _ _ (zero_lt_one.trans ht')] at hu
    by_contra! h
    exact he.not_ge (hu.trans (mul_le_mul_of_nonneg_left h bot_le))
  · intro a ha
    obtain ⟨t,ht',he⟩ := scale_strict n ha
    filter_upwards [hb,ht.eventually (dilation_bounds hc hc' ht')] with i hbi hd
    have hu := mono (B i) _ hbi (hd hbi).2
    rw [scale _ _ _ (zero_lt_one.trans ht')] at hu
    exact hu.trans_lt he

variable {ι : Type*} {l : Filter ι} {B : ι → Body}

theorem surface_limit (ht : Tendsto B l (𝓝 K))
    (hc : Convex ℝ (K : Set V)) (hi : (interior (K : Set V)).Nonempty)
    (hb : ∀ᶠ i in l, Convex ℝ (B i : Set V)) :
    Tendsto (fun i => surface (B i : Set V)) l (𝓝 (surface (K : Set V))) :=
  homogeneous_limit surface 3
    (fun K L h => surface_mono K.isCompact h L.isCompact)
    (fun K c _ ha => surface_scale K c ha) ht hc hi hb

theorem volume_scale (K : Body) (c : V) (t : ℝ) (ht : 0 < t) :
    volume (dilate c t K : Set V) = ENNReal.ofReal t ^ 4 * volume (K : Set V) := by
  rw [dilate_coe,Measure.addHaar_image_homothety,abs_of_pos (by positivity),
    ENNReal.ofReal_pow ht.le]
  simp [V]

theorem volume_limit (ht : Tendsto B l (𝓝 K))
    (hc : Convex ℝ (K : Set V)) (hi : (interior (K : Set V)).Nonempty)
    (hb : ∀ᶠ i in l, Convex ℝ (B i : Set V)) :
    Tendsto (fun i => volume (B i : Set V)) l (𝓝 (volume (K : Set V))) :=
  homogeneous_limit volume 4 (fun _ _ _ h => measure_mono h) volume_scale ht hc hi hb

end CrystalLean.Shell
end
