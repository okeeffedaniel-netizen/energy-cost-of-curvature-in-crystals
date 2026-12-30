module

public import CrystalLean.ProfileVariation
public import CrystalLean.RieszProfile
public import CrystalLean.LatticeSum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Algebra.Order.Field.Basic

@[expose] public section
/-!
# §48, planar conversion between contact and unit-covolume conventions

Configurations are labelled by Fin N and injective in a metric space.
All pair sums are ordered and exclude the diagonal. We first prove the
pointwise energy identity, then the equivalence of minimizers and equality
of the rescaled infima. These conversions do not require a compactness
hypothesis. For a compact space with N distinct points we prove attainment.
-/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.ContactUnits
open CrystalLean.Gaussian CrystalLean.Lattices
open Real Filter Topology

def spacing (A : ℝ) (N : ℕ) : ℝ := (A / N) ^ (1/2 : ℝ)
def contactLength (A : ℝ) (N : ℕ) : ℝ := (A / (height * N)) ^ (1/2 : ℝ)
def zoom (A : ℝ) (N : ℕ) : ℝ := 1 / contactLength A N

variable {A s r : ℝ} {N : ℕ}

theorem spacing_pos (hA : 0 < A) (hN : 0 < N) : 0 < spacing A N := by
  unfold spacing
  positivity

theorem contact_pos (hA : 0 < A) (hN : 0 < N) : 0 < contactLength A N := by
  have := height_pos
  unfold contactLength
  positivity

theorem zoom_pos (hA : 0 < A) (hN : 0 < N) : 0 < zoom A N := one_div_pos.mpr (contact_pos hA hN)

theorem spacing_eq (hA : 0 < A) (hN : 0 < N) :
    spacing A N = height ^ (1/2 : ℝ) * contactLength A N := by
  unfold spacing contactLength
  have hb := height_pos
  rw [← Real.mul_rpow hb.le (by positivity)]
  congr 1
  field_simp

theorem cost_eq (hA : 0 < A) (hN : 0 < N) (hs : 0 < s) (hr : 0 < r) :
    spacing A N ^ s * r ^ (-s) =
      height ^ (s/2) * profile (rieszMeasure s) (zoom A N * r) := by
  have hz := zoom_pos hA hN
  have hc := contact_pos hA hN
  rw [riesz_profile_eq hs (mul_pos hz hr), spacing_eq hA hN,
    Real.mul_rpow (Real.rpow_nonneg height_pos.le _) hc.le,
    Real.mul_rpow hz.le hr.le,← Real.rpow_mul height_pos.le,
    show (1/2:ℝ)*s = s/2 by ring, zoom, one_div, Real.inv_rpow hc.le,
    Real.rpow_neg hc.le,inv_inv,mul_assoc]

variable {X : Type*} [MetricSpace X]

def rawEnergy (s : ℝ) (x : Fin N ↪ X) :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, dist (x i) (x j) ^ (-s)

def contactEnergy (A s : ℝ) (x : Fin N ↪ X) :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, profile (rieszMeasure s) (zoom A N * dist (x i) (x j))

theorem energy_eq (hA : 0 < A) (hN : 0 < N) (hs : 0 < s) (x : Fin N ↪ X) :
    spacing A N ^ s * rawEnergy s x = height ^ (s/2) * contactEnergy A s x := by
  unfold rawEnergy contactEnergy
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  exact cost_eq hA hN hs (dist_pos.mpr (x.injective.ne (Finset.mem_erase.mp hj).1.symm))

def rawInf (X : Type*) [MetricSpace X] (s : ℝ) (N : ℕ) : ℝ :=
  ⨅ x : Fin N ↪ X, rawEnergy s x

def contactInf (X : Type*) [MetricSpace X] (A s : ℝ) (N : ℕ) : ℝ :=
  ⨅ x : Fin N ↪ X, contactEnergy A s x

theorem inf_eq (X : Type*) [MetricSpace X] (hA : 0 < A) (hN : 0 < N) (hs : 0 < s) :
    spacing A N ^ s * rawInf X s N = height ^ (s/2) * contactInf X A s N := by
  unfold rawInf contactInf
  rw [Real.mul_iInf_of_nonneg (Real.rpow_nonneg (spacing_pos hA hN).le _),
    Real.mul_iInf_of_nonneg (Real.rpow_nonneg height_pos.le _)]
  exact iInf_congr fun x => energy_eq hA hN hs x

theorem minimizers_eq (hA : 0 < A) (hN : 0 < N) (hs : 0 < s) (x : Fin N ↪ X) :
    (∀ y : Fin N ↪ X, rawEnergy s x ≤ rawEnergy s y) ↔
      (∀ y : Fin N ↪ X, contactEnergy A s x ≤ contactEnergy A s y) := by
  apply forall_congr'
  intro y
  rw [← mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos (spacing_pos hA hN) s),
    energy_eq hA hN hs,energy_eq hA hN hs,mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos height_pos _)]

open CrystalLean.ProfileVariation CrystalLean.Series.Planar
open CrystalLean.Covolume

/-- The unit-covolume and the contact lattice use the same integer pair. -/
theorem lattice_scale (w : Site2) :
    ‖(triEquiv w).val‖ = a2 * length w := by
  change ‖toEucl 2 (pairCoords w.val)‖ = _
  rw [tri_norm,L2_length,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq a2_pos.le,
    ← contact_sq,length]

def phi (s : ℝ) := profile (rieszMeasure s)
def contactZ (s : ℝ) := Z (phi s)
def contactP (s : ℝ) := pressure (deriv (phi s))

theorem lattice_term (hs : 0 < s) (w : Site2) :
    ‖(triEquiv w).val‖ ^ (-s) = height ^ (s/2) * phi s (length w) := by
  rw [phi,riesz_profile_eq hs (length_pos w),lattice_scale,Real.mul_rpow a2_pos.le (length_pos w).le,
    a2,← Real.rpow_mul height_pos.le, show -(1:ℝ)/2 * (-s) = s/2 by ring]

theorem summable_contact (hs : 2 < s) : Summable (fun w => phi s (length w)) := by
  have hc := (triEquiv.summable_iff).mpr (tri_convergence hs)
  have hb := (Real.rpow_pos_of_pos height_pos (s/2)).ne'
  refine (hc.mul_left (height ^ (s/2))⁻¹).congr fun w => ?_
  simp only [Function.comp_apply,lattice_term (by linarith : 0 < s),inv_mul_cancel_left₀ hb]

theorem Z_eq (hs : 2 < s) :
    riesz triBasis s = height ^ (s/2) * contactZ s := by
  unfold riesz contactZ Z
  rw [← triEquiv.tsum_eq,← tsum_mul_left]
  exact tsum_congr (lattice_term (by linarith))

theorem phi_derivative (hs : 0 < s) (hr : 0 < r) :
    HasDerivAt (phi s) (-s * r ^ (-s-1)) r := by
  apply (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with t ht
  exact riesz_profile_eq hs ht

theorem weighted_derivative (hs : 0 < s) (hr : 0 < r) :
    r * deriv (phi s) r = -s * phi s r := by
  rw [(phi_derivative hs hr).deriv,phi,riesz_profile_eq hs hr,Real.rpow_sub_one hr.ne']
  field_simp

theorem moment_eq (hs : 0 < s) : moment (deriv (phi s)) = -s * contactZ s := by
  unfold moment contactZ Z
  rw [← tsum_mul_left]
  exact tsum_congr fun w => weighted_derivative hs (length_pos w)

theorem contactP_eq (hs : 2 < s) :
    contactP s = s * contactZ s / (2*height) := by
  rw [contactP,pressure,moment_eq (by linarith)]
  ring

theorem contactZ_pos (hs : 2 < s) : 0 < contactZ s := by
  have h (w : Site2) : 0 < phi s (length w) := by
    rw [phi,riesz_profile_eq (by linarith : 0 < s) (length_pos w)]
    exact Real.rpow_pos_of_pos (length_pos w) _
  exact (summable_contact hs).tsum_pos (fun w => (h w).le) ⟨(1,0),by decide⟩ (h _)

theorem contactP_pos (hs : 2 < s) : 0 < contactP s := by
  rw [contactP_eq hs]
  exact div_pos (mul_pos (by linarith) (contactZ_pos hs)) (mul_pos (by norm_num) height_pos)

theorem pressure_eq (hs : 2 < s) :
    s * riesz triBasis s / 2 = height ^ (s/2+1) * contactP s := by
  rw [Z_eq hs,contactP_eq hs,Real.rpow_add height_pos,Real.rpow_one]
  have := height_pos
  field_simp

/-- Explicit inverse-power instantiation of the contact-unit first variation. -/
theorem inverse_variation (hs : 3 < s) (B : Mat2) :
    HasDerivAt (energy (phi s) B) (-(s * contactZ s / 2) * (B.a+B.d)) 0 := by
  have hp : 0 < s := by linarith
  have h : Decay s (phi s) (deriv (phi s)) := by
    refine ⟨s,hp,?_⟩
    intro t ht
    have ht' : 0 < t := by linarith
    have he : phi s t = t ^ (-s) := riesz_profile_eq hp ht'
    have hpos := Real.rpow_pos_of_pos ht' (-s)
    constructor
    · rw [he,abs_of_pos hpos]
      exact le_mul_of_one_le_left hpos.le (by linarith)
    · rw [show t * |deriv (phi s) t| = |t * deriv (phi s) t| by rw [abs_mul,abs_of_pos ht'],
        weighted_derivative hp ht',he,abs_mul,
        abs_neg,abs_of_pos hp,abs_of_pos hpos]
  have hvar := first_variation_moment hs
    (fun _ ht => (phi_derivative hp ht).deriv.symm ▸ phi_derivative hp ht) h B
  rw [moment_eq hp] at hvar
  convert hvar using 1
  ring

/-- The quantity D in the introduction, with d = 2. -/
def excess (X : Type*) [MetricSpace X] (A s : ℝ) (N : ℕ) :=
  spacing A N * (spacing A N ^ s * rawInf X s N - N * riesz triBasis s)

theorem interface_factor (hA : 0 < A) (hN : 0 < N) (s : ℝ) :
    spacing A N * height ^ (s/2) = height ^ ((s+1)/2) / zoom A N := by
  rw [spacing_eq hA hN, show (s+1)/2 = 1/2 + s/2 by ring,Real.rpow_add height_pos,zoom,one_div (contactLength A N),div_inv_eq_mul]
  ring

theorem excess_eq (X : Type*) [MetricSpace X] (hA : 0 < A) (hN : 0 < N) (hs : 2 < s) :
    excess X A s N = height ^ ((s+1)/2) * ((contactInf X A s N - N * contactZ s) / zoom A N) := by
  rw [excess,inf_eq X hA hN (by linarith : 0 < s),Z_eq hs]
  calc
    _ = (spacing A N * height ^ (s/2)) * (contactInf X A s N - N * contactZ s) := by ring
    _ = _ := by rw [interface_factor hA hN]; ring

/-- A continuous auxiliary energy on all configurations, including collisions. -/
def capped (δ s : ℝ) (x : Fin N → X) :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, (max δ (dist (x i) (x j))) ^ (-s)

theorem capped_continuous {δ : ℝ} (hδ : 0 < δ) :
    Continuous (fun x : Fin N → X => capped δ s x) := by
  unfold capped
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  apply (continuous_const.max ((continuous_apply i).dist (continuous_apply j))).rpow_const
  intro x
  exact Or.inl (hδ.trans_le (le_max_left _ _)).ne'

theorem capped_le (δ : ℝ) (hs : 0 < s) (x : Fin N ↪ X) :
    capped δ s x ≤ rawEnergy s x := by
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
  exact Real.rpow_le_rpow_of_nonpos (dist_pos.mpr (x.injective.ne (Finset.mem_erase.mp hj).1.symm))
    (le_max_right _ _) (neg_nonpos.mpr hs.le)

theorem capped_separation {δ : ℝ} (hδ : 0 < δ) (x : Fin N → X)
    (h : capped δ s x < δ ^ (-s)) {i j : Fin N} (hne : i ≠ j) : δ < dist (x i) (x j) := by
  by_contra! hle
  have hn (i j : Fin N) : 0 ≤ (max δ (dist (x i) (x j))) ^ (-s) :=
    Real.rpow_nonneg (hδ.le.trans (le_max_left _ _)) _
  have hrow (i : Fin N) : 0 ≤ ∑ j ∈ Finset.univ.erase i, (max δ (dist (x i) (x j))) ^ (-s) :=
    Finset.sum_nonneg fun j _ => hn i j
  apply h.not_ge
  calc
    _ = (max δ (dist (x i) (x j))) ^ (-s) := by rw [max_eq_left hle]
    _ ≤ ∑ k ∈ Finset.univ.erase i, (max δ (dist (x i) (x k))) ^ (-s) :=
      Finset.single_le_sum (fun k _ => hn i k) (Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ _⟩)
    _ ≤ _ := Finset.single_le_sum (fun k _ => hrow k) (Finset.mem_univ _)

/-- A competitor bounds the energy of the capped minimizer below the
cost of a single close pair. Thus the minimizer is injective and no
pair in it is capped. -/
theorem exists_raw_min [CompactSpace X] (hs : 0 < s) (u : Fin N ↪ X) :
    ∃ x : Fin N ↪ X, ∀ y : Fin N ↪ X, rawEnergy s x ≤ rawEnergy s y := by
  have hE : 0 ≤ rawEnergy s u := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg dist_nonneg _
  let δ := (rawEnergy s u + 1) ^ (-s)⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  have hcut : δ ^ (-s) = rawEnergy s u + 1 :=
    Real.rpow_inv_rpow (by positivity) (neg_ne_zero.mpr hs.ne')
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn
    (show (Set.univ : Set (Fin N → X)).Nonempty from ⟨u,Set.mem_univ _⟩)
    (capped_continuous (s := s) hδ).continuousOn
  have hmin (y : Fin N ↪ X) : capped δ s x ≤ rawEnergy s y :=
    (hx (Set.mem_univ (y : Fin N → X))).trans (capped_le δ hs y)
  have hc : capped δ s x < δ ^ (-s) := by rw [hcut]; linarith [hmin u]
  have hinj : Function.Injective x := by
    intro i j hij
    by_contra hne
    exact (dist_pos.mp (hδ.trans (capped_separation hδ x hc hne))) hij
  let w : Fin N ↪ X := ⟨x,hinj⟩
  have he : rawEnergy s w = capped δ s x := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    rw [max_eq_right (capped_separation hδ x hc (Finset.mem_erase.mp hj).1.symm).le]
    rfl
  exact ⟨w,fun y => he.trans_le (hmin y)⟩

/-- Both infima in the change-of-units theorem are minima. -/
theorem joint_attainment [CompactSpace X] (hA : 0 < A) (hN : 0 < N) (hs : 0 < s)
    (u : Fin N ↪ X) :
    ∃ x : Fin N ↪ X, rawInf X s N = rawEnergy s x ∧ contactInf X A s N = contactEnergy A s x := by
  obtain ⟨x,hx⟩ := exists_raw_min hs u
  have hx' := (minimizers_eq hA hN hs x).mp hx
  have : Nonempty (Fin N ↪ X) := ⟨x⟩
  exact ⟨x,ciInf_eq_of_forall_ge_of_forall_gt_exists_lt hx (fun _ h => ⟨x,h⟩),
    ciInf_eq_of_forall_ge_of_forall_gt_exists_lt hx' (fun _ h => ⟨x,h⟩)⟩

/-- The change of units for the limit in the implication to (P2).
The contact-unit limit itself is an input here. -/
theorem excess_limit (X : Type*) [MetricSpace X] (hA : 0 < A) (hs : 2 < s) (c : ℝ)
    (h : Tendsto (fun N : ℕ => (contactInf X A s N - N * contactZ s) / zoom A N)
      atTop (𝓝 c)) :
    Tendsto (excess X A s) atTop (𝓝 (height ^ ((s+1)/2) * c)) := by
  apply (tendsto_const_nhds.mul h).congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (excess_eq X hA hN hs).symm

end CrystalLean.ContactUnits
