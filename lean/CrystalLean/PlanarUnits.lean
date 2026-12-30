module
public import CrystalLean.PlanarAction
public import CrystalLean.Dyadic
public import CrystalLean.ContactUnits
public import CrystalLean.ProfileTensor
public import Mathlib.Geometry.Euclidean.PerpBisector
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
@[expose] public section

/-! # Planar gauges and site energies in §48

The surface cell distances and the interaction distances are separate inputs,
so chord interactions may still use geodesic cells. Among equally near sites
the smallest label receives the point.
-/

set_option autoImplicit false
noncomputable section
namespace CrystalLean.PlanarUnits
open MeasureTheory Real Set Filter
open CrystalLean.Lattices CrystalLean.ProfileVariation CrystalLean.Series.Planar
open CrystalLean.Dyadic CrystalLean.PlanarAction
open scoped ENNReal

def omega2 (t : ℝ) := t * log (exp 1 / t)

@[simp] theorem omega2_zero : omega2 0 = 0 := by simp [omega2]

theorem angle_range (x y : Orbit) : dist x y ∈ Icc (0:ℝ) (π / 6) := by
  refine ⟨dist_nonneg, ?_⟩
  rw [phase_dist, Angular.angle2]
  norm_num
  exact div_le_div_of_nonneg_right (Real.arccos_le_pi _) (by norm_num)

theorem compare_gauges {t : ℝ} (ht : t ∈ Icc (0:ℝ) (π/6)) :
    omega2 t ≤ cost t ∧ cost t ≤ (1 + log π) * omega2 t := by
  rcases ht.1.eq_or_lt with he | hp
  · subst t
    simp
  have hb : t ≤ 1 := by linarith [ht.2, pi_le_four]
  have hc : 1 ≤ log (exp 1 / t) := by
    have he : exp 1 ≤ exp 1 / t := by
      rw [le_div_iff₀ hp]
      exact mul_le_of_le_one_right (exp_pos _).le hb
    simpa using log_le_log (exp_pos _) he
  have hπ := Real.log_nonneg (by linarith [two_le_pi] : 1 ≤ π)
  have eq : cost t = omega2 t + t * log π := by
    rw [cost, omega2, show exp 1 * π / t = exp 1 / t * π by ring,
      log_mul (by positivity) pi_pos.ne', mul_add]
  have he := mul_le_mul_of_nonneg_left hc (mul_nonneg hp.le hπ)
  rw [eq]
  exact ⟨le_add_of_nonneg_right (mul_nonneg hp.le hπ), by unfold omega2; linarith only [he]⟩

theorem angle_gauges (x y : Orbit) :
    omega2 (dist x y) ≤ cost (dist x y) ∧
    cost (dist x y) ≤ (1 + log π) * omega2 (dist x y) := compare_gauges (angle_range x y)

/-- Finiteness of either jump cost is equivalent, for any measure on the
interface and any pair of one-sided planar orientation traces. -/
theorem finite_gauge_iff {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (u v : X → Orbit) :
    (∫⁻ x, ENNReal.ofReal (omega2 (dist (u x) (v x))) ∂μ) < ∞ ↔
    (∫⁻ x, ENNReal.ofReal (cost (dist (u x) (v x))) ∂μ) < ∞ := by
  constructor
  · intro h
    have hπ := Real.log_nonneg (by linarith [two_le_pi] : 1 ≤ π)
    have hC : 0 ≤ 1 + log π := by linarith
    apply lt_of_le_of_lt (lintegral_mono (fun x =>
      ENNReal.ofReal_le_ofReal (angle_gauges (u x) (v x)).2))
    simp_rw [ENNReal.ofReal_mul hC]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h
  · exact fun h => lt_of_le_of_lt (lintegral_mono (fun x =>
      ENNReal.ofReal_le_ofReal (angle_gauges (u x) (v x)).1)) h

/-! ## Finite Voronoi partitions -/

variable {N : ℕ} {X : Type*}

def cell (r : Fin N → X → ℝ) (i : Fin N) : Set X :=
  {x | ∀ j, r i x < r j x ∨ (r i x = r j x ∧ i ≤ j)}

theorem cells_cover (hN : 0 < N) (r : Fin N → X → ℝ) :
    (⋃ i, cell r i) = univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  have h₀ : Finset.univ.Nonempty (α := Fin N) := ⟨⟨0,hN⟩, Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image _ (fun j => r j x) h₀
  let tied := Finset.univ.filter fun j => r j x = r i x
  have hn : tied.Nonempty := ⟨i, by simp [tied]⟩
  let k := tied.min' hn
  have he : r k x = r i x := (Finset.mem_filter.mp (tied.min'_mem hn)).2
  refine ⟨k,fun j => ?_⟩
  rw [he]
  rcases (hi j (Finset.mem_univ j)).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h,tied.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.symm⟩)⟩

theorem cells_disjoint (r : Fin N → X → ℝ) :
    Pairwise (fun i j => Disjoint (cell r i) (cell r j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  rcases hi j with h | ⟨h,ha⟩ <;> rcases hj i with g | ⟨g,hb⟩
  · exact h.not_ge g.le
  · exact h.ne g.symm
  · exact g.ne h.symm
  · exact hij (le_antisymm ha hb)

variable [MeasurableSpace X]

theorem measurable_cell {r : Fin N → X → ℝ} (hr : ∀ i, Measurable (r i)) (i : Fin N) :
    MeasurableSet (cell r i) := by
  unfold cell
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun j => ?_
  rw [ofPred_or, ofPred_and]
  exact (measurableSet_lt (hr i) (hr j)).union
    ((measurableSet_eq_fun (hr i) (hr j)).inter (MeasurableSet.const _))

theorem cells_area (hN : 0 < N) (μ : Measure X) [IsFiniteMeasure μ]
    {r : Fin N → X → ℝ} (hr : ∀ i, Measurable (r i)) :
    ∑ i, μ.real (cell r i) = μ.real univ := by
  rw [← measureReal_iUnion_fintype (cells_disjoint r) (measurable_cell hr), cells_cover hN]


/-! ## Total areas in contact units and cancellation of the pressure -/

open CrystalLean.ContactUnits

theorem zoom_area {A : ℝ} (hA : 0 < A) (hN : 0 < N) :
    zoom A N ^ 2 * A = height * N := by
  have hb := height_pos
  rw [zoom, contactLength, ← Real.sqrt_eq_rpow, div_pow,
    Real.sq_sqrt (by positivity)]
  field_simp

def cellArea (μ : Measure X) (r : Fin N → X → ℝ) (i : Fin N) :=
  zoom (μ.real univ) N ^ 2 * μ.real (cell r i)

theorem total_area (hN : 0 < N) (μ : Measure X) [IsFiniteMeasure μ]
    (hA : 0 < μ.real univ) {r : Fin N → X → ℝ} (hr : ∀ i, Measurable (r i)) :
    ∑ i, cellArea μ r i = height * N := by
  unfold cellArea
  rw [← Finset.mul_sum, cells_area hN μ hr, zoom_area hA hN]

def localEnergy (Φ : ℝ → ℝ) (interaction area : ℝ) :=
  interaction - Z Φ + pressure (deriv Φ) * (area - height)

def row (Φ : ℝ → ℝ) (H : ℝ) (d : Fin N → Fin N → ℝ) (i : Fin N) :=
  ∑ j ∈ Finset.univ.erase i, Φ (H * d i j)

def siteEnergy (Φ : ℝ → ℝ) (μ : Measure X) (r : Fin N → X → ℝ)
    (d : Fin N → Fin N → ℝ) (i : Fin N) :=
  localEnergy Φ (row Φ (zoom (μ.real univ) N) d i) (cellArea μ r i)

/-- Equation p2-sumw. The ordered interaction distances d may differ from
the distances r defining the measurable nearest-site partition. -/
theorem sumw (hN : 0 < N) (μ : Measure X) [IsFiniteMeasure μ]
    (hA : 0 < μ.real univ) {r : Fin N → X → ℝ} (hr : ∀ i, Measurable (r i))
    (Φ : ℝ → ℝ) (d : Fin N → Fin N → ℝ) :
    ∑ i, siteEnergy Φ μ r d i =
    (∑ i, ∑ j ∈ Finset.univ.erase i, Φ (zoom (μ.real univ) N * d i j)) - N * Z Φ := by
  unfold siteEnergy localEnergy row
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, total_area hN μ hA hr]
  simp [mul_comm]

/-- In a metric space with its Borel sets, the distance to every site
is measurable. This applies in particular to an intrinsic distance. -/
theorem metric_sumw {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    (hN : 0 < N) (μ : Measure M) [IsFiniteMeasure μ] (hA : 0 < μ.real univ)
    (x : Fin N ↪ M) (Φ : ℝ → ℝ) (d : M → M → ℝ) :
    ∑ i, siteEnergy Φ μ (fun j y => dist y (x j)) (fun k j => d (x k) (x j)) i =
    (∑ i, ∑ j ∈ Finset.univ.erase i, Φ (zoom (μ.real univ) N * d (x i) (x j))) -
      N * Z Φ :=
  sumw hN μ hA (fun i => (continuous_id.dist (continuous_const (y := x i))).measurable) Φ _


/-! ## Actual Euclidean Voronoi cells of the reference lattice -/

open CrystalLean.Covolume AffineSubspace
open scoped Pointwise

abbrev Plane := Eucl 2

def voronoi (L : Submodule ℤ Plane) (p : L) : Set Plane :=
  {x | ∀ q : L, dist x p.val ≤ dist x q.val}

theorem voronoi_closed (L : Submodule ℤ Plane) (p : L) : IsClosed (voronoi L p) := by
  rw [voronoi, Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_le
    (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)

theorem voronoi_translate (L : Submodule ℤ Plane) (p g : L) (x : Plane)
    (hx : x ∈ voronoi L p) : g +ᵥ x ∈ voronoi L (g+p) := by
  intro q
  change dist (g.val+x) (g.val+p.val) ≤ dist (g.val+x) q.val
  rw [dist_add_left]
  refine (hx (-g+q)).trans_eq ?_
  rw [Submodule.coe_add, Submodule.coe_neg, ← dist_add_left g.val x (-g.val+q.val),
    add_neg_cancel_left]

/-- Boundaries can overlap only along perpendicular bisectors, which are
proper affine subspaces and therefore have zero area. -/
theorem voronoi_domain (L : Submodule ℤ Plane) [DiscreteTopology L] (p : L) :
    IsAddFundamentalDomain L (voronoi L p) volume where
  nullMeasurableSet := (voronoi_closed L p).measurableSet.nullMeasurableSet
  ae_covers := by
    have hd : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
    have hc : IsClosed (L : Set Plane) := AddSubgroup.isClosed_of_discreteTopology (U := L.toAddSubgroup)
    refine Eventually.of_forall fun x => ?_
    obtain ⟨y,hy,he⟩ := hc.exists_infDist_eq_dist ⟨0,L.zero_mem⟩ x
    let q : L := ⟨y,hy⟩
    have hq : x ∈ voronoi L q := by
      intro a
      change dist x y ≤ dist x a.val
      rw [← he]
      exact Metric.infDist_le_dist_of_mem a.property
    refine ⟨p-q, ?_⟩
    simpa only [sub_add_cancel] using voronoi_translate L q (p-q) x hq
  aedisjoint := by
    intro g h hne
    have hn : perpBisector (g+p).val (h+p).val ≠ ⊤ := by
      rw [Ne, perpBisector_eq_top]
      exact fun e => hne (add_right_cancel (Subtype.ext e))
    apply measure_mono_null _ (Measure.addHaar_affineSubspace volume _ hn)
    rintro x ⟨hg,hh⟩
    obtain ⟨y,hy,rfl⟩ := Set.mem_vadd_set.mp hg
    obtain ⟨z,hz,hz'⟩ := Set.mem_vadd_set.mp hh
    apply mem_perpBisector_iff_dist_eq.mpr
    exact le_antisymm (voronoi_translate L p g y hy (h+p))
      (by rw [← hz']; exact voronoi_translate L p h z hz (g+p))

theorem voronoi_area (L : Submodule ℤ Plane) [DiscreteTopology L] [IsZLattice ℝ L] (p : L) :
    volume.real (voronoi L p) = ZLattice.covolume L :=
  (ZLattice.covolume_eq_measure_fundamentalDomain L volume (voronoi_domain L p)).symm

theorem reference_area (p : Lambda) : volume.real (voronoi Lambda p) = height := by
  have he := deformed_span zeroMatrix 0 (by rw [FirstVariation.detPath_zero]; norm_num)
  rw [← lambda_covolume]
  revert p
  unfold Lambda
  rw [he]
  exact voronoi_area _

/-- Translate nonzero Euclidean lattice vectors to all neighbours of p. -/
def neighbours (p : Lambda) : Punctured ≃ {q : Lambda // q ≠ p} where
  toFun z := ⟨⟨p.val+z.val,Lambda.add_mem p.property z.property.1⟩, by
    intro h
    have he : p.val + z.val = p.val := congrArg Subtype.val h
    exact z.property.2 (add_left_cancel (he.trans (add_zero _).symm))⟩
  invFun q := ⟨q.val.val - p.val, Lambda.sub_mem q.val.property p.property,
    fun h => q.property (Subtype.ext (sub_eq_zero.mp h))⟩
  left_inv z := Subtype.ext (add_sub_cancel_left _ _)
  right_inv q := Subtype.ext (Subtype.ext (add_sub_cancel _ _))

def referenceRow (Φ : ℝ → ℝ) (p : Lambda) :=
  ∑' q : {q : Lambda // q ≠ p}, Φ (dist p.val q.val.val)

theorem reference_row (Φ : ℝ → ℝ) (p : Lambda) : referenceRow Φ p = Z Φ := by
  rw [referenceRow, ← (neighbours p).tsum_eq, ← latticeEnergy_zero Φ zeroMatrix]
  unfold latticeEnergy
  apply tsum_congr
  intro z
  change Φ (dist p.val (p.val + z.val)) = Φ ‖z.val‖
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg]

theorem reference_zero (Φ : ℝ → ℝ) (p : Lambda) :
    localEnergy Φ (referenceRow Φ p) (volume.real (voronoi Lambda p)) = 0 := by
  rw [localEnergy, reference_row, reference_area]
  ring

/-- Conversion of the individual Riesz row to the unit-covolume
normalisation. The argument u is the unscaled physical area of the cell. -/
theorem riesz_row_conversion {A s : ℝ} (hA : 0 < A) (hN : 0 < N) (hs : 2 < s)
    (d : Fin N → Fin N → ℝ) (hd : ∀ i j, i ≠ j → 0 < d i j) (i : Fin N) (u : ℝ) :
    localEnergy (phi s) (row (phi s) (zoom A N) d i) (zoom A N ^ 2 * u) =
      height ^ (-s/2) * ((∑ j ∈ Finset.univ.erase i, (d i j / spacing A N) ^ (-s)) -
        riesz triBasis s + s * riesz triBasis s / 2 * (u / spacing A N ^ 2 - 1)) := by
  have hh := spacing_pos hA hN
  have hb := height_pos
  have hc := contact_pos hA hN
  have hrow : (∑ j ∈ Finset.univ.erase i, (d i j / spacing A N) ^ (-s)) =
      height ^ (s/2) * row (phi s) (zoom A N) d i := by
    rw [row, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h := hd i j (Finset.mem_erase.mp hj).1.symm
    rw [Real.div_rpow h.le hh.le, Real.rpow_neg hh.le, div_inv_eq_mul, mul_comm]
    exact cost_eq hA hN (by linarith) h
  have harea : u / spacing A N ^ 2 = zoom A N ^ 2 * u / height := by
    rw [spacing_eq hA hN, ← Real.sqrt_eq_rpow, mul_pow, Real.sq_sqrt hb.le, zoom]
    field_simp
  rw [hrow, harea, pressure_eq hs, Z_eq hs, Real.rpow_add hb, Real.rpow_one,
    show -s/2 = -(s/2) by ring, Real.rpow_neg hb.le]
  unfold localEnergy contactZ contactP
  have hd' := Real.rpow_pos_of_pos hb (s/2)
  field_simp

end CrystalLean.PlanarUnits
end
