module
public import CrystalLean.PeriodTransform
public import CrystalLean.DualTriangular
public import CrystalLean.ProfileTensor
public import Mathlib.Geometry.Euclidean.PerpBisector
public import Mathlib.Topology.MetricSpace.HausdorffDistance
@[expose] public section

/-!
# Areas of periodic Voronoi cells in §49.1

The period lattice is the image of the contact lattice under an arbitrary
invertible real linear map. The representatives are distinct modulo that
lattice. Closed cells may meet, but every intersection of cells at distinct
sites lies in a perpendicular bisector of zero Lebesgue measure.
-/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Planar
open MeasureTheory Set Filter AffineSubspace Module ZSpan
open CrystalLean.Covolume CrystalLean.ProfileVariation CrystalLean.FirstVariation
open scoped Pointwise ENNReal

/-- A basis of the triangular contact lattice. -/
def contactBasis : Basis (Fin 2) ℝ Plane :=
  deformedBasis zeroMatrix 0 (by rw [detPath_zero]; norm_num)

theorem contact_span : Covolume.lattice contactBasis = Lambda :=
  (deformed_span zeroMatrix 0 _).symm

theorem primal_mem_iff (x : Plane) : x ∈ Lambda ↔ ∃ k : ℤ × ℤ, primalSite k = x := by
  rw [lambda_mem]
  refine exists_congr fun k => ?_
  have he : toEucl 2 ![(Lattices.direction k).1, (Lattices.direction k).2] = primalSite k := by
    ext i
    fin_cases i <;> simp [toEucl_apply, Lattices.direction, primalSite]
  rw [he]

def periodBasis (A : Plane ≃L[ℝ] Plane) := contactBasis.map A.toLinearEquiv
abbrev periods (A : Plane ≃L[ℝ] Plane) := Covolume.lattice (periodBasis A)

theorem period_mem (A : Plane ≃L[ℝ] Plane) (x : Plane) :
    x ∈ periods A ↔ ∃ k : ℤ × ℤ, A (primalSite k) = x := by
  have he : x ∈ periods A ↔ ∃ y ∈ Covolume.lattice contactBasis, A y = x := by
    unfold periods Covolume.lattice
    rw [Submodule.mem_span_range_iff_exists_fun]
    have eq (c : Fin 2 → ℤ) :
        ∑ i, c i • periodBasis A i = A (∑ i, c i • contactBasis i) := by
      simp [periodBasis, map_zsmul]
    constructor
    · rintro ⟨c,rfl⟩
      exact ⟨_, (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨c,rfl⟩, (eq c).symm⟩
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hy
      exact ⟨c,eq c⟩
  rw [he,contact_span]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨k,rfl⟩ := (primal_mem_iff _).mp hy
    exact ⟨k,rfl⟩
  · rintro ⟨k,rfl⟩
    exact ⟨_,(primal_mem_iff _).mpr ⟨k,rfl⟩,rfl⟩

theorem period_covolume (A : Plane ≃L[ℝ] Plane) :
    ZLattice.covolume (periods A) = periodArea A := by
  have hb : volume.real (fundamentalDomain contactBasis) = Lattices.height := by
    rw [contactBasis, volume_domain, ProfileVariation.area, detPath_zero, abs_one, mul_one]
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
      (ZSpan.isAddFundamentalDomain (periodBasis A) volume),
    periodBasis, ← ZSpan.map_fundamentalDomain]
  change (volume (A '' fundamentalDomain contactBasis)).toReal = _
  rw [Measure.addHaar_image_continuousLinearEquiv, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]
  exact congrArg (fun z => |periodDet A| * z) hb

variable {m : ℕ}

/-- A site translated by a period vector. -/
def periodicPoint (A : Plane ≃L[ℝ] Plane) (X : Fin m → Plane) (i : Fin m) (g : periods A) :=
  g.val + X i

theorem periodic_distinct (A : Plane ≃L[ℝ] Plane) (X : Fin m → Plane)
    (hsep : ∀ (i j : Fin m) (k : ℤ × ℤ), X i - X j + A (primalSite k) = 0 → i = j ∧ k = 0)
    (i j : Fin m) (g h : periods A) (he : periodicPoint A X i g = periodicPoint A X j h) :
    i = j ∧ g = h := by
  obtain ⟨k,hk⟩ := (period_mem A _).mp ((periods A).sub_mem g.property h.property)
  have e : X i - X j + A (primalSite k) = 0 := by
    rw [hk]
    change g.val + X i = h.val + X j at he
    calc
      _ = (g.val + X i) - (h.val + X j) := by abel
      _ = 0 := sub_eq_zero.mpr he
  obtain ⟨hi,h0⟩ := hsep i j k e
  rw [h0,primalSite_zero,map_zero] at hk
  exact ⟨hi, Subtype.ext (sub_eq_zero.mp hk.symm)⟩

def shiftedCell (A : Plane ≃L[ℝ] Plane) (X : Fin m → Plane) (i : Fin m) (g : periods A) :
    Set Plane :=
  {x | ∀ j, ∀ h : periods A,
    dist x (periodicPoint A X i g) ≤ dist x (periodicPoint A X j h)}

def periodCell (A : Plane ≃L[ℝ] Plane) (X : Fin m → Plane) (i : Fin m) :=
  shiftedCell A X i 0

theorem mem_periodCell (A : Plane ≃L[ℝ] Plane) (X : Fin m → Plane) (i : Fin m) (x : Plane) :
    x ∈ periodCell A X i ↔
    ∀ (j : Fin m) (k : ℤ × ℤ), dist x (X i) ≤ dist x (X j + A (primalSite k)) := by
  constructor
  · intro h j k
    have e := h j ⟨_,(period_mem A _).mpr ⟨k,rfl⟩⟩
    simpa [periodicPoint, add_comm] using e
  · intro h j g
    obtain ⟨k,hk⟩ := (period_mem A _).mp g.property
    simpa [periodicPoint, hk, add_comm] using h j k

theorem periodCell_closed (A : Plane ≃L[ℝ] Plane) (X : Fin m → Plane) (i : Fin m) :
    IsClosed (periodCell A X i) := by
  rw [periodCell, shiftedCell, Set.ofPred_forall]
  refine isClosed_iInter fun j => ?_
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_le
    (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)


theorem shiftedCell_translate (A : Plane ≃L[ℝ] Plane) (X : Fin m → Plane) (i : Fin m)
    (g h : periods A) (x : Plane) (hx : x ∈ shiftedCell A X i g) :
    h +ᵥ x ∈ shiftedCell A X i (h+g) := by
  intro j p
  change dist (h.val + x) ((h.val+g.val) + X i) ≤ dist (h.val + x) (p.val + X j)
  rw [add_assoc,dist_add_left]
  apply (hx j (-h+p)).trans_eq
  rw [periodicPoint,Submodule.coe_add, Submodule.coe_neg, ← dist_add_left h.val x,
    ← add_assoc h.val,add_neg_cancel_left]

theorem nearest_periodic (A : Plane ≃L[ℝ] Plane) (hm : 0 < m) (X : Fin m → Plane)
    (x : Plane) : ∃ i g, x ∈ shiftedCell A X i g := by
  have hc : IsClosed (periods A : Set Plane) :=
    AddSubgroup.isClosed_of_discreteTopology (U := (periods A).toAddSubgroup)
  have hloc (i : Fin m) : ∃ g : periods A, ∀ h : periods A,
      dist x (periodicPoint A X i g) ≤ dist x (periodicPoint A X i h) := by
    obtain ⟨y,hy,he⟩ := hc.exists_infDist_eq_dist ⟨0,(periods A).zero_mem⟩ (x - X i)
    refine ⟨⟨y,hy⟩,fun h => ?_⟩
    have e : dist (x - X i) y ≤ dist (x - X i) h.val :=
      he.symm.trans_le (Metric.infDist_le_dist_of_mem h.property)
    rw [← dist_add_right (x-X i) y (X i), ← dist_add_right (x-X i) h.val (X i),
      sub_add_cancel] at e
    exact e
  choose g hg using hloc
  have h₀ : Finset.univ.Nonempty (α := Fin m) := ⟨⟨0,hm⟩,Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image _
    (fun j => dist x (periodicPoint A X j (g j))) h₀
  exact ⟨i, g i, fun j h => (hi j (Finset.mem_univ _)).trans (hg j h)⟩

theorem shiftedCell_aedisjoint (A : Plane ≃L[ℝ] Plane) (X : Fin m → Plane)
    (hsep : ∀ (i j : Fin m) (k : ℤ × ℤ), X i - X j + A (primalSite k) = 0 → i = j ∧ k = 0)
    (i j : Fin m) (g h : periods A) (hne : i ≠ j ∨ g ≠ h) :
    AEDisjoint volume (shiftedCell A X i g) (shiftedCell A X j h) := by
  have hn : perpBisector (periodicPoint A X i g) (periodicPoint A X j h) ≠ ⊤ := by
    rw [Ne, perpBisector_eq_top]
    intro he
    obtain ⟨e₁,e₂⟩ := periodic_distinct A X hsep i j g h he
    exact hne.elim (fun a => a e₁) (fun a => a e₂)
  apply measure_mono_null _ (Measure.addHaar_affineSubspace volume _ hn)
  rintro x ⟨hx,hy⟩
  exact mem_perpBisector_iff_dist_eq.mpr (le_antisymm (hx j h) (hy i g))

theorem cells_fundamental (A : Plane ≃L[ℝ] Plane) (hm : 0 < m) (X : Fin m → Plane)
    (hsep : ∀ (i j : Fin m) (k : ℤ × ℤ), X i - X j + A (primalSite k) = 0 → i = j ∧ k = 0) :
    IsAddFundamentalDomain (periods A) (⋃ i, periodCell A X i) volume where
  nullMeasurableSet := NullMeasurableSet.iUnion
    (fun i => (periodCell_closed A X i).measurableSet.nullMeasurableSet)
  ae_covers := by
    refine Eventually.of_forall fun x => ?_
    obtain ⟨i,g,hg⟩ := nearest_periodic A hm X x
    refine ⟨-g, Set.mem_iUnion.mpr ⟨i,?_⟩⟩
    simpa only [neg_add_cancel,periodCell] using shiftedCell_translate A X i g (-g) x hg
  aedisjoint := by
    intro g h hne
    have sub (z : periods A) :
        z +ᵥ (⋃ i, periodCell A X i) ⊆ ⋃ i, shiftedCell A X i z := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := Set.mem_vadd_set.mp hx
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
      exact Set.mem_iUnion.mpr ⟨i,by
        simpa only [add_zero] using shiftedCell_translate A X i 0 z y hi⟩
    refine AEDisjoint.mono ?_ (sub g) (sub h)
    rw [AEDisjoint.iUnion_left_iff]
    intro i
    rw [AEDisjoint.iUnion_right_iff]
    exact fun j => shiftedCell_aedisjoint A X hsep i j g h (Or.inr hne)

theorem period_cells_area (A : Plane ≃L[ℝ] Plane) (hm : 0 < m) (X : Fin m → Plane)
    (hsep : ∀ (i j : Fin m) (k : ℤ × ℤ), X i - X j + A (primalSite k) = 0 → i = j ∧ k = 0) :
    ∑ i, volume.real (periodCell A X i) = periodArea A := by
  have ha : volume.real (⋃ i, periodCell A X i) = periodArea A :=
    (ZLattice.covolume_eq_measure_fundamentalDomain _ volume
      (cells_fundamental A hm X hsep)).symm.trans (period_covolume A)
  have hf : volume (⋃ i, periodCell A X i) ≠ ∞ :=
    (ENNReal.toReal_pos_iff.mp ((periodArea_pos A).trans_eq ha.symm)).2.ne
  have hd : Pairwise (fun i j => AEDisjoint volume (periodCell A X i) (periodCell A X j)) :=
    fun i j h => shiftedCell_aedisjoint A X hsep i j 0 0 (Or.inl h)
  rw [Measure.real, measure_iUnion₀ hd
      (fun i => (periodCell_closed A X i).measurableSet.nullMeasurableSet),
    tsum_fintype, ENNReal.toReal_sum
      (fun i _ => measure_ne_top_of_subset (Set.subset_iUnion (periodCell A X) i) hf)] at ha
  exact ha

end CrystalLean.Planar
end
