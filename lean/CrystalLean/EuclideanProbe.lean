module
public import CrystalLean.Octahedron
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Theorem 25.1, flat minimum in Euclidean space

This transfers the coordinate proof to metric closed balls. Energies are
ordered sums in ℝ≥0∞, including collisions. The spacing uses Lebesgue
volume of the closed ball. The equality case uses an orthonormal basis.
-/
noncomputable section
namespace CrystalLean.EuclideanProbe
open CrystalLean.Observers.Probe
open MeasureTheory Finset
open scoped RealInnerProductSpace ENNReal

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Sites := Fin 6 → E
abbrev Triad := OrthonormalBasis (Fin 3) ℝ E

def coord (P : Sites) (k : Fin 3) : Six := fun i => P i k

lemma norm_sq (P : Sites) (i : Fin 6) :
    n (coord P 0) (coord P 1) (coord P 2) i = ‖P i‖^2 := by
  simp [EuclideanSpace.real_norm_sq_eq, coord, n, Fin.sum_univ_succ, add_assoc]

lemma dist_sq (P : Sites) (i j : Fin 6) :
    q (coord P 0) (coord P 1) (coord P 2) i j = dist (P i) (P j) ^ 2 := by
  rw [q_distance, dist_eq_norm]
  simp [EuclideanSpace.real_norm_sq_eq, coord, Fin.sum_univ_succ, add_assoc]

def vertices (b : Triad) : Sites := ![b 0, -b 0, b 1, -b 1, b 2, -b 2]

theorem vertices_unit (b : Triad) (i : Fin 6) : ‖vertices b i‖ = 1 := by
  fin_cases i <;> simp [vertices, b.norm_eq_one]

set_option maxHeartbeats 1200000 in
theorem vertices_dist (b : Triad) (i j : Fin 6) :
    dist (vertices b i) (vertices b j)^2 = q X Y Z i j := by
  rw [dist_eq_norm, norm_sub_sq_real, vertices_unit, vertices_unit]
  have ho := orthonormal_iff_ite.mp b.orthonormal
  fin_cases i <;> fin_cases j <;>
    norm_num [vertices, q, n, X, Y, Z, inner_neg_left, inner_neg_right, ho]

theorem vertices_injective (b : Triad) : Function.Injective (vertices b) := by
  intro i j he
  by_contra ne
  have h := standard_admissible.2 i j ne
  rw [← vertices_dist b, he, dist_self] at h
  norm_num at h

/-- The six sites are exactly the positive and negative axes of some
orthonormal basis, in an arbitrary order. -/
def Regular (P : Sites) := ∃ b : Triad, Set.range P = Set.range (vertices b)

theorem regular_iff_labelled (P : Sites) :
    Regular P ↔ ∃ b : Triad, ∃ e : Equiv.Perm (Fin 6), ∀ i, P (e i) = vertices b i := by
  constructor
  · rintro ⟨b, hr⟩
    have hex (i) : ∃ j, P j = vertices b i := by
      change vertices b i ∈ Set.range P
      rw [hr]
      exact Set.mem_range_self _
    choose f hf using hex
    have hi : Function.Injective f := by
      intro i j hij
      apply vertices_injective b
      rw [← hf, ← hf, hij]
    exact ⟨b, Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi), hf⟩
  · rintro ⟨b,e,he⟩
    refine ⟨b, Set.ext fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨j,rfl⟩
      exact ⟨e.symm j, by rw [← he, e.apply_symm_apply]⟩
    · rintro ⟨i,rfl⟩
      exact ⟨e i, he i⟩

theorem regular_injective {P : Sites} (h : Regular P) : Function.Injective P := by
  obtain ⟨b, e, he⟩ := (regular_iff_labelled P).mp h
  intro i j
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  rw [he, he]
  exact fun h' => congrArg e (vertices_injective b h')

set_option maxHeartbeats 900000 in
theorem octa_iff (P : Sites) :
    Octa (coord P 0) (coord P 1) (coord P 2) ↔ Regular P := by
  rw [regular_iff_labelled]
  constructor
  · rintro ⟨hu,e,he⟩
    simp only [norm_sq] at hu
    simp only [dist_sq, dist_eq_norm, norm_sub_sq_real, hu] at he
    have hi (i j) : ⟪P (e i), P (e j)⟫ = (2 - q X Y Z i j)/2 := by linarith [he i j]
    let v : Fin 3 → E := ![P (e 0), P (e 2), P (e 4)]
    have hv : Orthonormal ℝ v := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num [v, hi, q, n, X, Y, Z, hu]
    have hs := hv.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [E])
    let b : Triad := OrthonormalBasis.mk hv hs.ge
    have hb : ⇑b = v := OrthonormalBasis.coe_mk _ _
    have ha (i j) (hij : q X Y Z i j = 4) : P (e i) = -P (e j) := by
      have h0 : ‖P (e i) + P (e j)‖^2 = 0 := by
        rw [norm_add_sq_real, hu, hu, hi, hij]
        norm_num
      exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
    refine ⟨b,e,fun i => ?_⟩
    fin_cases i <;> simp [vertices, hb, v] <;> apply ha <;> norm_num [q, n, X, Y, Z]
  · rintro ⟨b,e,he⟩
    refine ⟨fun i => ?_,e,fun i j => ?_⟩
    · obtain ⟨i,rfl⟩ := e.surjective i
      rw [norm_sq, he, vertices_unit, one_pow]
    · rw [dist_sq, he, he, vertices_dist]


/-! ## Ordered energy extended at zero -/

def raw (P : Sites) (s : ℝ) : ℝ≥0∞ :=
  ∑ i, ∑ j, if i = j then 0 else (ENNReal.ofReal (dist (P i) (P j))) ^ (-s)

def optimum (s : ℝ) : ℝ :=
  let t := (2 : ℝ)^(-s/2)
  6*t*(4+t)

lemma optimum_pos (s : ℝ) : 0 < optimum s := by
  unfold optimum
  dsimp
  positivity

lemma raw_collision {P : Sites} {s : ℝ} (hs : 0 < s)
    (h : ¬Function.Injective P) : raw P s = ⊤ := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,he,hij⟩ := h
  let f (i j : Fin 6) : ℝ≥0∞ :=
    if i = j then 0 else (ENNReal.ofReal (dist (P i) (P j))) ^ (-s)
  have ht : f i j = ⊤ := by
    simp [f, hij, he, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hs)]
  apply top_unique
  rw [← ht]
  calc
    _ ≤ ∑ k, f i k := single_le_sum (f := f i) (fun _ _ => bot_le) (mem_univ j)
    _ ≤ ∑ l, ∑ k, f l k := single_le_sum (f := fun l => ∑ k, f l k)
      (fun _ _ => bot_le) (mem_univ i)

theorem raw_coordinate {P : Sites} (hi : Function.Injective P) (s : ℝ) :
    raw P s = ENNReal.ofReal (energy (fun r : ℝ => r^(-s/2))
      (coord P 0) (coord P 1) (coord P 2)) := by
  unfold raw energy
  simp_rw [dist_sq]
  have hn (i j : Fin 6) : (0:ℝ) ≤
      (if i = j then 0 else (dist (P i) (P j)^2)^(-s/2)) := by
    split <;> positivity
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sum_nonneg fun j _ => hn i j)]
  apply sum_congr rfl
  intro i _
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hn i j)]
  apply sum_congr rfl
  intro j _
  split
  · exact ENNReal.ofReal_zero.symm
  · next hij =>
      have hp := dist_pos.mpr (hi.ne hij)
      rw [ENNReal.ofReal_rpow_of_pos hp, ← Real.rpow_natCast_mul hp.le]
      norm_num
      rw [show (2:ℝ)*(-s/2) = -s by ring]

theorem unit_ball {P : Sites} {s : ℝ} (hs : 0 < s)
    (hc : ∀ i, P i ∈ Metric.closedBall (0:E) 1) :
    ENNReal.ofReal (optimum s) ≤ raw P s ∧
      (raw P s = ENNReal.ofReal (optimum s) ↔ Regular P) := by
  by_cases hi : Function.Injective P
  · have hb (i) : n (coord P 0) (coord P 1) (coord P 2) i ≤ 1 := by
      rw [norm_sq]
      have hu : ‖P i‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hc i
      nlinarith [norm_nonneg (P i)]
    have hsep (i j) (h : i ≠ j) :
        0 < q (coord P 0) (coord P 1) (coord P 2) i j := by
      rw [dist_sq]
      exact pow_pos (dist_pos.mpr (hi.ne h)) _
    have hle := (six_riesz_bound s hs _ _ _ hb hsep).1
    rw [raw_coordinate hi]
    refine ⟨ENNReal.ofReal_le_ofReal hle, ?_⟩
    rw [ENNReal.ofReal_eq_ofReal_iff ((optimum_pos s).le.trans hle) (optimum_pos s).le]
    exact (equality_iff_octa s hs _ _ _ hb hsep).trans (octa_iff P)
  · rw [raw_collision hs hi]
    refine ⟨le_top, iff_of_false ?_ (fun h => hi (regular_injective h))⟩
    exact Ne.symm ENNReal.ofReal_ne_top

theorem unit_minimum {s : ℝ} (hs : 0 < s) :
    IsLeast {e | ∃ P : Sites, (∀ i, P i ∈ Metric.closedBall (0:E) 1) ∧ raw P s = e}
      (ENNReal.ofReal (optimum s)) := by
  constructor
  · let b : Triad := EuclideanSpace.basisFun (Fin 3) ℝ
    have h (i) : vertices b i ∈ Metric.closedBall (0:E) 1 := by
      simp [Metric.mem_closedBall, vertices_unit]
    exact ⟨vertices b, h, (unit_ball hs h).2.mpr ⟨b,rfl⟩⟩
  · rintro _ ⟨P,h,rfl⟩
    exact (unit_ball hs h).1


/-! ## Equation (25.1) on a Euclidean closed ball -/

def spacing (p : E) (ρ : ℝ) : ℝ :=
  ((volume (Metric.closedBall p ρ)).toReal / 6)^((1:ℝ)/3)

theorem spacing_eq (p : E) {ρ : ℝ} (hρ : 0 < ρ) :
    spacing p ρ = ρ * (2*Real.pi/9)^((1:ℝ)/3) := by
  have hc : (ρ^3)^((1:ℝ)/3) = ρ := by
    rw [← Real.rpow_natCast_mul hρ.le]
    norm_num
  rw [spacing, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ.le, ENNReal.toReal_ofReal (by positivity),
    show ρ^3 * (Real.pi * 4 / 3) / 6 = ρ^3 * (2*Real.pi/9) by ring,
    Real.mul_rpow (by positivity) (by positivity), hc]

def localise (p : E) (ρ : ℝ) (P : Sites) : Sites := fun i => ρ⁻¹ • (P i - p)

theorem local_dist (p : E) {ρ : ℝ} (hρ : 0 < ρ) (P : Sites) (i j : Fin 6) :
    dist (localise p ρ P i) (localise p ρ P j) = dist (P i) (P j) / ρ := by
  unfold localise
  rw [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hρ), inv_mul_eq_div, dist_eq_norm]

theorem local_ball (p : E) {ρ : ℝ} (hρ : 0 < ρ) (P : Sites) (i : Fin 6) :
    localise p ρ P i ∈ Metric.closedBall (0:E) 1 ↔ P i ∈ Metric.closedBall p ρ := by
  rw [Metric.mem_closedBall, dist_zero_right, localise, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hρ), inv_mul_eq_div, div_le_iff₀ hρ, one_mul,
    Metric.mem_closedBall, dist_eq_norm]

def probe (p : E) (ρ s : ℝ) (P : Sites) : ℝ≥0∞ :=
  ∑ i, ∑ j, if i = j then 0 else
    (ENNReal.ofReal (spacing p ρ) / ENNReal.ofReal (dist (P i) (P j))) ^ s

theorem probe_factor (p : E) {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) (P : Sites) :
    probe p ρ s P = ENNReal.ofReal ((2*Real.pi/9)^(s/3)) * raw (localise p ρ P) s := by
  unfold probe raw
  simp_rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split
  · simp
  · rw [local_dist p hρ, ENNReal.ofReal_div_of_pos hρ, ENNReal.rpow_neg,
      ← ENNReal.inv_rpow, ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top)
        (Or.inl (ENNReal.ofReal_pos.mpr hρ).ne'),
      spacing_eq p hρ, mul_comm ρ, ENNReal.ofReal_mul (by positivity), mul_div_assoc,
      ENNReal.mul_rpow_of_nonneg _ _ hs.le, ENNReal.ofReal_rpow_of_pos (by positivity),
      ← Real.rpow_mul (by positivity), show (1:ℝ)/3 * s = s/3 by ring]

theorem flat_minimum (p : E) {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) :
    IsLeast {e | ∃ P : Sites, (∀ i, P i ∈ Metric.closedBall p ρ) ∧ probe p ρ s P = e}
      (ENNReal.ofReal ((2*Real.pi/9)^(s/3) * optimum s)) := by
  rw [ENNReal.ofReal_mul (by positivity)]
  constructor
  · obtain ⟨P,hP,hE⟩ := (unit_minimum hs).1
    let X : Sites := fun i => ρ • P i + p
    have hloc : localise p ρ X = P := by
      funext i
      simp [X,localise,smul_smul,hρ.ne']
    refine ⟨X, fun i => (local_ball p hρ X i).mp ?_, ?_⟩
    · rw [hloc]
      exact hP i
    · rw [probe_factor p hρ hs, hloc, hE]
  · rintro _ ⟨P,hP,rfl⟩
    rw [probe_factor p hρ hs]
    have h (i) := (local_ball p hρ P i).mpr (hP i)
    exact mul_le_mul_of_nonneg_left (unit_ball hs h).1 bot_le

end CrystalLean.EuclideanProbe
end
