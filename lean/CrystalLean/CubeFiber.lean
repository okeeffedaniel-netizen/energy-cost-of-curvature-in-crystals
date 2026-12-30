module

public import CrystalLean.CubeSymmetry

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell.Steiner
open MeasureTheory Set
open scoped ENNReal

/-!
Coordinate symmetrisation in dimension three. A compact real fibre and its
reflection about its least element are disjoint up to a singleton. After
scaling by 1/2 these copies fit in the half-difference set. Fubini then gives
the volume comparison, without any convexity assumption.
-/

/-- A one-dimensional volume comparison for a half-difference set. -/
theorem half_difference_volume {S T : Set ℝ} (hc : IsCompact S)
    (hT : ∀ x ∈ S, ∀ y ∈ S, (x-y)/2 ∈ T) : volume S ≤ volume T := by
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨m,hm,hmin⟩ := hc.exists_isMinOn h (f := id) continuousOn_id
  let A := (fun z : ℝ => m + z) ⁻¹' S
  let B := (fun z : ℝ => (-1) * z) ⁻¹' A
  have hA : volume A = volume S := measure_preimage_add volume m S
  have hB : volume B = volume S := by
    unfold B
    rw [Real.volume_preimage_mul_left (by norm_num : (-1:ℝ) ≠ 0) A, hA]
    norm_num
  have ha : MeasurableSet A := hc.measurableSet.preimage (measurable_const.add measurable_id)
  have hd : AEDisjoint volume A B := by
    have hs : A ∩ B ⊆ {0} := by
      rintro z ⟨hz,hz'⟩
      have h₁ : m ≤ m + z := hmin hz
      have h₂ : m ≤ m + (-1) * z := hmin hz'
      exact mem_singleton_iff.mpr (by linarith)
    exact measure_mono_null hs (measure_singleton 0)
  have hsub : A ∪ B ⊆ (fun z : ℝ => (1/2) * z) ⁻¹' T := by
    rintro z (hz | hz) <;> change (1:ℝ)/2 * z ∈ T
    · rw [show (1:ℝ)/2 * z = ((m + z) - m) / 2 by ring]
      exact hT _ hz _ hm
    · rw [show (1:ℝ)/2 * z = (m - (m + (-1) * z)) / 2 by ring]
      exact hT _ hm _ hz
  have hv := measure_mono (μ := volume) hsub
  rw [measure_union₀' ha.nullMeasurableSet hd, hA, hB, ← two_mul,
    Real.volume_preimage_mul_left (by norm_num : (1:ℝ)/2 ≠ 0) T] at hv
  apply (ENNReal.mul_le_mul_iff_right (a := 2) (by norm_num) (by norm_num)).mp
  norm_num at hv
  exact hv

/-- Insert a real parameter along the selected coordinate line. -/
def lineAt (i : Fin 3) (b : Fin 2 → ℝ) (t : ℝ) : W3 :=
  WithLp.toLp 2 (i.insertNth (α := fun _ => ℝ) t b)

theorem lineAt_same (i : Fin 3) (b : Fin 2 → ℝ) (t : ℝ) : lineAt i b t i = t :=
  Fin.insertNth_apply_same (α := fun _ => ℝ) i t b

theorem lineAt_other (i : Fin 3) (b : Fin 2 → ℝ) (t : ℝ) (j : Fin 2) :
    lineAt i b t (i.succAbove j) = b j :=
      Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i t b j

theorem continuous_lineAt (i : Fin 3) (b : Fin 2 → ℝ) : Continuous (lineAt i b) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (f := fun t : ℝ =>
    i.insertNth (α := fun _ => ℝ) t b) (continuous_pi ?_)
  rw [i.forall_iff_succAbove]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  exact ⟨continuous_id, fun _ => continuous_const⟩

theorem compact_slice (i : Fin 3) (b : Fin 2 → ℝ) {S : Set W3} (hc : IsCompact S) :
    IsCompact (lineAt i b ⁻¹' S) := by
  have hi := hc.image (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i)
  apply hi.of_isClosed_subset (hc.isClosed.preimage (continuous_lineAt i b))
  exact fun t ht => ⟨lineAt i b t, ht, lineAt_same i b t⟩

/-- Fubini along the ith coordinate, with the other coordinates indexed by Fin 2. -/
theorem volume_by_slices (i : Fin 3) {S : Set W3} (hs : MeasurableSet S) :
    volume S = ∫⁻ b : Fin 2 → ℝ, volume (lineAt i b ⁻¹' S) := by
  have hp := (PiLp.volume_preserving_toLp (Fin 3)).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
  rw [← hp.measure_preimage hs.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply_symm (hs.preimage hp.measurable)]
  rfl

/-- Symmetrisation never decreases the volume of a compact set. -/
theorem symm_volume (i : Fin 3) {S : Set W3} (hc : IsCompact S) :
    volume S ≤ volume (symm i S) := by
  rw [volume_by_slices i hc.measurableSet, volume_by_slices i (symm_compact i hc).measurableSet]
  apply lintegral_mono
  intro b
  refine half_difference_volume (compact_slice i b hc) (fun x hx y hy => ?_)
  refine ⟨lineAt i b x, hx, lineAt i b y, hy, ?_, ?_⟩
  · simp [lineAt_same]
  · intro j hj
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
    simp [lineAt_other]

end CrystalLean.Shell.Steiner
end
