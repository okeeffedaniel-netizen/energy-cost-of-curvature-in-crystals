module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# Part V, pointwise algebra in an orthonormal frame

This file treats a symmetric covariant tensor at a point in real coordinates.
It takes the reading identity κ(u) = G(u,u), and the reduction of stationarity
to vanishing strain contractions, as the starting interpretations. It does
not formalise geodesic expansions, the Einstein–Hilbert variation, localisation
of integral identities or the contracted Bianchi argument for constancy in p.
See sections/part5.tex in the edition dated 28 December 2026.
-/
namespace CrystalLean.Observers

open Filter Topology

noncomputable section

abbrev Vec := Fin 4 → ℝ

/-- Ten independent components in order 00, 01, 02, 03, 11, 22, 33, 12, 13, 23. -/
abbrev Tensor := Fin 10 → ℝ

def mink : Tensor := ![-1, 0, 0, 0, 1, 1, 1, 0, 0, 0]

def dot (u w : Vec) : ℝ :=
  -u 0 * w 0 + u 1 * w 1 + u 2 * w 2 + u 3 * w 3

def form (A : Tensor) (u w : Vec) : ℝ :=
  A 0 * u 0 * w 0 + A 1 * (u 0 * w 1 + u 1 * w 0) +
  A 2 * (u 0 * w 2 + u 2 * w 0) + A 3 * (u 0 * w 3 + u 3 * w 0) +
  A 4 * u 1 * w 1 + A 5 * u 2 * w 2 + A 6 * u 3 * w 3 +
  A 7 * (u 1 * w 2 + u 2 * w 1) + A 8 * (u 1 * w 3 + u 3 * w 1) +
  A 9 * (u 2 * w 3 + u 3 * w 2)

def Q (A : Tensor) (t x y z : ℝ) : ℝ :=
  A 0 * t^2 + 2 * t * (A 1 * x + A 2 * y + A 3 * z) +
  A 4 * x^2 + A 5 * y^2 + A 6 * z^2 +
  2 * (A 7 * x * y + A 8 * x * z + A 9 * y * z)

theorem quadratic (A : Tensor) (u : Vec) :
    form A u u = Q A (u 0) (u 1) (u 2) (u 3) := by
  unfold form Q
  ring

theorem metric_form (c : ℝ) (u w : Vec) : form (c • mink) u w = c * dot u w := by
  simp [mink, form, dot]
  ring

/-- At a single point, G + Λg = 0 with Λ allowed to depend on the point. -/
def Einstein (A : Tensor) : Prop := ∃ c : ℝ, A = c • mink

/-- Scalar in these coordinates is minus the Lorentzian trace of G. -/
def scalar (A : Tensor) : ℝ := A 0 - A 4 - A 5 - A 6

private theorem of_components (A : Tensor)
    (h1 : A 1 = 0) (h2 : A 2 = 0) (h3 : A 3 = 0)
    (h4 : A 4 = -A 0) (h5 : A 5 = -A 0) (h6 : A 6 = -A 0)
    (h7 : A 7 = 0) (h8 : A 8 = 0) (h9 : A 9 = 0) :
    Einstein A := by
  refine ⟨-A 0, ?_⟩
  funext i
  fin_cases i <;> simp [mink, *]

/-! ## Corollary 26.2(a,b), reconstruction and the five-observer formula -/

/-- The measured data here are the readings multiplied by γ⁻². The
reconstruction is algebraic and consequently works for any nonzero spacing. -/
def ten (A : Tensor) (d : ℝ) : Fin 10 → ℝ :=
  ![Q A 1 0 0 0, Q A 1 d 0 0, Q A 1 (-d) 0 0,
    Q A 1 0 d 0, Q A 1 0 (-d) 0, Q A 1 0 0 d, Q A 1 0 0 (-d),
    Q A 1 d d 0, Q A 1 d 0 d, Q A 1 0 d d]

/-- Explicit inverse. -/
def rebuild (r : Fin 10 → ℝ) (d : ℝ) : Tensor :=
  ![r 0, (r 1 - r 2) / (4*d), (r 3 - r 4) / (4*d), (r 5 - r 6) / (4*d),
    (r 1 + r 2 - 2*r 0) / (2*d^2), (r 3 + r 4 - 2*r 0) / (2*d^2),
    (r 5 + r 6 - 2*r 0) / (2*d^2), (r 7 - r 1 - r 3 + r 0) / (2*d^2),
    (r 8 - r 1 - r 5 + r 0) / (2*d^2), (r 9 - r 3 - r 5 + r 0) / (2*d^2)]

set_option maxHeartbeats 800000 in
theorem recover_ten (A : Tensor) {d : ℝ} (hd : d ≠ 0) :
    rebuild (ten A d) d = A := by
  funext i
  fin_cases i <;> simp [rebuild, ten, Q] <;> field_simp <;> ring

def tilt (x y z : ℝ) : Vec := ![Real.sqrt 7 / 2, x / 2, y / 2, z / 2]

theorem tilt_unit {x y z : ℝ} (hx : x^2 = 1) (hy : y^2 = 1) (hz : z^2 = 1) :
    dot (tilt x y z) (tilt x y z) = -1 := by
  simp [dot, tilt]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)]

def tiltedReading (A : Tensor) (x y z : ℝ) : ℝ :=
  form A (tilt x y z) (tilt x y z)

set_option maxHeartbeats 800000 in
theorem recover_five (A : Tensor) :
    8 * Q A 1 0 0 0 -
      (tiltedReading A 1 1 1 + tiltedReading A 1 (-1) (-1) +
       tiltedReading A (-1) 1 (-1) + tiltedReading A (-1) (-1) 1) = scalar A := by
  simp only [tiltedReading, quadratic]
  simp [tilt, scalar, Q]
  linear_combination -A 0 * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7))


/-! ## Corollary 26.2(c), no recovery from four timelike readings

The witness below avoids any linearity assumption on the putative recovery rule.
It is built from one vector normal to the first three observers and its
projection to the fourth rest space. -/

def sym (u w : Vec) : Tensor :=
  ![2*u 0*w 0, -(u 0*w 1 + u 1*w 0), -(u 0*w 2 + u 2*w 0), -(u 0*w 3 + u 3*w 0),
    2*u 1*w 1, 2*u 2*w 2, 2*u 3*w 3, u 1*w 2 + u 2*w 1,
    u 1*w 3 + u 3*w 1, u 2*w 3 + u 3*w 2]

theorem sym_eval (u w a b : Vec) :
    form (sym u w) a b = dot u a * dot w b + dot w a * dot u b := by
  simp [sym, form, dot]
  ring

theorem sym_scalar (u w : Vec) : scalar (sym u w) = -2 * dot u w := by
  simp [scalar, sym, dot]
  ring

theorem dot_comm (u v : Vec) : dot u v = dot v u := by
  unfold dot
  ring

/-- Positivity of the metric on the rest space of a unit timelike vector. -/
theorem rest_positive {u w : Vec} (hu : dot u u = -1) (hw : w ≠ 0)
    (h : dot w u = 0) : 0 < dot w w := by
  unfold dot at hu h ⊢
  by_contra! hn
  have key := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (u 0)) hn
  have hsum : (w 1)^2 + (w 2)^2 + (w 3)^2 ≤ 0 := by
    have he :
        (u 0)^2 * (-w 0*w 0 + w 1*w 1 + w 2*w 2 + w 3*w 3) =
        (w 1)^2 + (w 2)^2 + (w 3)^2 + (w 1*u 2 - w 2*u 1)^2 +
        (w 1*u 3 - w 3*u 1)^2 + (w 2*u 3 - w 3*u 2)^2 := by
      linear_combination
        -((w 1)^2 + (w 2)^2 + (w 3)^2) * hu +
        (w 0*u 0 + w 1*u 1 + w 2*u 2 + w 3*u 3) * h
    rw [he] at key
    linarith only [key, sq_nonneg (w 1*u 2 - w 2*u 1), sq_nonneg (w 1*u 3 - w 3*u 1),
      sq_nonneg (w 2*u 3 - w 3*u 2)]
  have hw1 : w 1 = 0 := by nlinarith only [hsum, sq_nonneg (w 2), sq_nonneg (w 3)]
  have hw2 : w 2 = 0 := by nlinarith only [hsum, sq_nonneg (w 1), sq_nonneg (w 3)]
  have hw3 : w 3 = 0 := by nlinarith only [hsum, sq_nonneg (w 1), sq_nonneg (w 2)]
  have hu0 : u 0 ≠ 0 := by
    intro heq
    rw [heq] at hu
    nlinarith only [hu, sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]
  have hw0 : w 0 = 0 := by simpa [hw1, hw2, hw3, hu0] using h
  apply hw
  funext i
  fin_cases i <;> simp [hw0, hw1, hw2, hw3]

private def firstThree (u : Fin 4 → Vec) : Vec →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x i := dot x (u i.castSucc)
  map_add' x y := by funext i; simp [dot]; ring
  map_smul' a x := by funext i; simp [dot]; ring

theorem four_insufficient (u : Fin 4 → Vec) (hu : ∀ i, dot (u i) (u i) = -1) :
    ∃ A B : Tensor, (∀ i, form A (u i) (u i) = form B (u i) (u i)) ∧ scalar A ≠ scalar B := by
  have hn : ¬ Function.Injective (firstThree u) := by
    intro hi
    have h := LinearMap.finrank_le_finrank_of_injective hi
    norm_num [Vec, Module.finrank_pi] at h
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨a, b, hab, hne⟩ := hn
  let w := a - b
  have hw : w ≠ 0 := sub_ne_zero.mpr hne
  have hwperp (i : Fin 3) : dot w (u i.castSucc) = 0 := by
    have hh : firstThree u w = 0 := by rw [show w = a - b from rfl, map_sub, hab, sub_self]
    exact congrFun hh i
  let z := w + dot w (u 3) • u 3
  have hz : dot z (u 3) = 0 := by
    have he : dot z (u 3) = dot w (u 3) * (1 + dot (u 3) (u 3)) := by
      simp [z, dot]
      ring
    rw [he, hu]
    ring
  have hpos : 0 < dot w z := by
    have he : dot w z = dot w w + dot w (u 3) ^ 2 := by simp [z, dot]; ring
    rw [he]
    exact add_pos_of_pos_of_nonneg (rest_positive (hu 0) hw (hwperp 0)) (sq_nonneg _)
  refine ⟨sym w z, 0, ?_, ?_⟩
  · intro i
    have hr : form (0 : Tensor) (u i) (u i) = 0 := by simp [form]
    rw [sym_eval, hr]
    have h0 : dot w (u 0) = 0 := hwperp 0
    have h1 : dot w (u 1) = 0 := hwperp 1
    have h2 : dot w (u 2) = 0 := hwperp 2
    fin_cases i <;> simp [h0, h1, h2, hz]
  · rw [sym_scalar, show scalar 0 = 0 from by simp [scalar]]
    exact mul_ne_zero (by norm_num) hpos.ne'


/-! ## Theorem 26.3, the observer agreement equivalence at each point -/

def isotropic (A : Tensor) : Prop :=
  ∃ c : ℝ, ∀ u : Vec, dot u u = -1 → form A u u = c

def lightLimit (A : Tensor) : Prop :=
  ∀ x y z : ℝ, x^2 + y^2 + z^2 = 1 →
    Tendsto (fun v : ℝ => Q A 1 (v*x) (v*y) (v*z)) (𝓝[<] 1) (𝓝 0)

/-- Multiplying the boosted observer components by γ, then undoing γ²
in the reading, gives exactly the polynomial used in the limit. -/
theorem scale_reading (A : Tensor) (x y z : ℝ) {g : ℝ} (hg : g ≠ 0) :
    form A ![g, g*x, g*y, g*z] ![g, g*x, g*y, g*z] / g^2 = Q A 1 x y z := by
  rw [quadratic, div_eq_iff (pow_ne_zero 2 hg)]
  simp [Q]
  ring

theorem isotropic_light {A : Tensor} (h : isotropic A) : lightLimit A := by
  obtain ⟨c, hc⟩ := h
  intro x y z hu
  have ht : Tendsto (fun v : ℝ => c * (1 - v^2)) (𝓝[<] 1) (𝓝 0) := by
    have hcont : Continuous (fun v : ℝ => c * (1 - v^2)) := by fun_prop
    simpa using (hcont.continuousWithinAt (s := Set.Iio 1) (x := 1)).tendsto
  apply ht.congr'
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ) < 1)] with v hv
  have hp : 0 < 1 - v^2 := by nlinarith [hv.1, hv.2]
  let g := (Real.sqrt (1 - v^2))⁻¹
  have hg : g ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hp).ne'
  have he : g^2 = (1 - v^2)⁻¹ := by
    unfold g
    rw [inv_pow, Real.sq_sqrt hp.le]
  let u : Vec := ![g, g * (v*x), g * (v*y), g * (v*z)]
  have hu' : dot u u = -1 := by
    have haux : dot u u = -(g^2 * (1 - v^2)) := by
      simp [u, dot]
      linear_combination g^2 * v^2 * hu
    rw [haux, he, inv_mul_cancel₀ hp.ne']
  rw [← scale_reading A _ _ _ hg, hc u hu', he, div_inv_eq_mul]

/-- Nine rational unit directions suffice for the null-cone argument.
Pythagorean triples avoid square-root simplifications. -/
theorem null_rigidity (A : Tensor)
    (h : ∀ x y z : ℝ, x^2 + y^2 + z^2 = 1 → Q A 1 x y z = 0) :
    Einstein A := by
  have hx := h 1 0 0 (by norm_num)
  have hX := h (-1) 0 0 (by norm_num)
  have hy := h 0 1 0 (by norm_num)
  have hY := h 0 (-1) 0 (by norm_num)
  have hz := h 0 0 1 (by norm_num)
  have hZ := h 0 0 (-1) (by norm_num)
  have hxy := h (3/5) (4/5) 0 (by norm_num)
  have hxz := h (3/5) 0 (4/5) (by norm_num)
  have hyz := h 0 (3/5) (4/5) (by norm_num)
  simp [Q] at hx hX hy hY hz hZ hxy hxz hyz
  apply of_components A
  · linarith only [hx, hX]
  · linarith only [hy, hY]
  · linarith only [hz, hZ]
  · linarith only [hx, hX]
  · linarith only [hy, hY]
  · linarith only [hz, hZ]
  · linarith only [hx, hX, hy, hY, hxy]
  · linarith only [hx, hX, hz, hZ, hxz]
  · linarith only [hy, hY, hz, hZ, hyz]

theorem light_einstein {A : Tensor} (h : lightLimit A) : Einstein A := by
  apply null_rigidity
  intro x y z hu
  have hcont : Continuous (fun v : ℝ => Q A 1 (v*x) (v*y) (v*z)) := by
    unfold Q
    fun_prop
  simpa using tendsto_nhds_unique
    (hcont.continuousWithinAt (s := Set.Iio 1) (x := 1)).tendsto (h x y z hu)

theorem einstein_isotropic {A : Tensor} (h : Einstein A) : isotropic A := by
  obtain ⟨c, rfl⟩ := h
  refine ⟨-c, fun u hu => ?_⟩
  rw [metric_form, hu, mul_neg_one]

theorem observer_agreement (A : Tensor) :
    (isotropic A ↔ lightLimit A) ∧ (lightLimit A ↔ Einstein A) :=
  ⟨⟨isotropic_light, fun h => einstein_isotropic (light_einstein h)⟩,
   ⟨light_einstein, fun h => isotropic_light (einstein_isotropic h)⟩⟩


/-! ## Theorem 28.1, nine pointwise tests and lower bounds on the counts -/

def e1 : Vec := ![0, 1, 0, 0]
def e2 : Vec := ![0, 0, 1, 0]
def e3 : Vec := ![0, 0, 0, 1]
def boost (v g : ℝ) : Vec := ![g, g*v, 0, 0]
def axis (v g : ℝ) : Vec := ![g*v, g, 0, 0]

theorem boosted_frame (v g : ℝ) (h : g^2 * (1 - v^2) = 1) :
    dot (boost v g) (boost v g) = -1 ∧
    dot (axis v g) (axis v g) = 1 ∧
    dot (boost v g) (axis v g) = 0 ∧
    dot (boost v g) e2 = 0 ∧ dot (boost v g) e3 = 0 ∧
    dot (axis v g) e2 = 0 ∧ dot (axis v g) e3 = 0 := by
  simp [dot, boost, axis, e2, e3]
  constructor
  · linear_combination -h
  constructor
  · linear_combination h
  ring

/-- The exact nine contractions in the specified three rest spaces. -/
def nine (A : Tensor) (v g : ℝ) : Prop :=
  form A e1 e1 = form A e2 e2 ∧ form A e1 e1 = form A e3 e3 ∧
  form A e1 e2 = 0 ∧ form A e1 e3 = 0 ∧ form A e2 e3 = 0 ∧
  form A (axis v g) e2 = 0 ∧ form A (axis v g) e3 = 0 ∧
  form A (axis v g) (axis v g) = form A e2 e2 ∧
  form A (axis (-v) g) (axis (-v) g) = form A e2 e2

set_option maxHeartbeats 800000 in
theorem nine_iff (A : Tensor) {v g : ℝ} (hv : v ≠ 0) (hg : g^2 * (1 - v^2) = 1) :
    nine A v g ↔ Einstein A := by
  have gn : g ≠ 0 := by intro hz; simp [hz] at hg
  constructor
  · intro h
    simp [nine, form, axis, e1, e2, e3] at h
    obtain ⟨d2, d3, h7, h8, h9, b2, b3, hp, hm⟩ := h
    rw [h7] at b2
    rw [h8] at b3
    have h2 : A 2 = 0 := by simpa [hv, gn] using b2
    have h3 : A 3 = 0 := by simpa [hv, gn] using b3
    have h1 : A 1 = 0 := by
      apply mul_left_cancel₀ (show 4*g^2*v ≠ 0 by positivity)
      linear_combination hp - hm
    have h4 : A 4 = -A 0 := by
      apply mul_left_cancel₀ (show 2*g^2*v^2 ≠ 0 by positivity)
      linear_combination hp + hm - 2*A 4 * hg - 2*d2
    exact of_components A h1 h2 h3 h4 (d2.symm.trans h4) (d3.symm.trans h4) h7 h8 h9
  · rintro ⟨c, rfl⟩
    simp [nine, metric_form, dot, e1, e2, e3, axis]
    linear_combination c * hg

/-- A physical speed gives the preceding normalisation with γ = 1 / √(1−v²). -/
theorem nine_at_speed (A : Tensor) {v : ℝ} (hv : 0 < v) (hv' : v < 1) :
    nine A v (Real.sqrt (1-v^2))⁻¹ ↔ Einstein A := by
  apply nine_iff A hv.ne'
  have h : 0 < 1 - v^2 := by nlinarith
  rw [inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

/-- For *any* eight homogeneous linear tests there is a non-Einstein
tensor in their common kernel. -/
theorem eight_insufficient (F : Tensor →ₗ[ℝ] (Fin 8 → ℝ)) :
    ∃ A, F A = 0 ∧ ¬ Einstein A := by
  let L : Tensor →ₗ[ℝ] ((Fin 8 → ℝ) × ℝ) := F.prod (LinearMap.proj 0)
  have hn : ¬ Function.Injective L := by
    intro hi
    have h := LinearMap.finrank_le_finrank_of_injective hi
    norm_num [Tensor, Module.finrank_pi] at h
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨a, b, he, hne⟩ := hn
  have hk : L (a - b) = 0 := by rw [map_sub, he, sub_self]
  refine ⟨a - b, congrArg Prod.fst hk, ?_⟩
  rintro ⟨c, hc⟩
  have h0 : (a-b) 0 = 0 := congrArg Prod.snd hk
  rw [hc] at h0
  have hz : c = 0 := by simpa [mink] using h0
  exact sub_ne_zero.mpr hne (hc.trans (by rw [hz, zero_smul]))

def restZero (A : Tensor) (u : Vec) : Prop :=
  ∀ a b : Vec, dot u a = 0 → dot u b = 0 → form A a b = 0

/-- Any two observers miss a non-Einstein tensor, even if allowed all
spatial bilinear evaluations on either rest space. -/
theorem two_insufficient (u w : Vec) (hu : dot u u = -1) (hw : dot w w = -1) :
    ∃ A, restZero A u ∧ restZero A w ∧ ¬ Einstein A := by
  refine ⟨sym u w, ?_, ?_, ?_⟩
  · intro a b ha hb
    simp [sym_eval, ha, hb]
  · intro a b ha hb
    simp [sym_eval, ha, hb]
  · rintro ⟨c, hc⟩
    have h0 := congrFun hc 0
    have h1 := congrFun hc 4
    simp [mink, sym] at h0 h1
    unfold dot at hu hw
    have hnu : u 1 ^ 2 < u 0 ^ 2 := by
      nlinarith only [hu, sq_nonneg (u 2), sq_nonneg (u 3)]
    have hnw : w 1 ^ 2 < w 0 ^ 2 := by
      nlinarith only [hw, sq_nonneg (w 2), sq_nonneg (w 3)]
    have hm : u 1 ^ 2 * w 1 ^ 2 < u 0 ^ 2 * w 0 ^ 2 := by
      calc
        _ ≤ u 0 ^ 2 * w 1 ^ 2 := mul_le_mul_of_nonneg_right hnu.le (sq_nonneg _)
        _ < _ := mul_lt_mul_of_pos_left hnw ((sq_nonneg _).trans_lt hnu)
    have he : u 1 * w 1 = -(u 0 * w 0) := by linarith
    rw [← mul_pow, ← mul_pow, he, neg_sq] at hm
    exact lt_irrefl _ hm


/-! ## Theorem 25.1, the six-particle moment bound

Centred coordinates x,y,z below are independent real arrays of length six.
The only geometric quantity needed from confinement in the unit ball is
the upper bound 6 on their combined squared lengths. The one-variable
interpolation estimate on the pair potential is a separate input.
-/

namespace Probe
open Finset

abbrev Six := Fin 6 → ℝ
def n (x y z : Six) (i : Fin 6) := x i ^ 2 + y i ^ 2 + z i ^ 2
def S (x y z : Six) := ∑ i, n x y z i
def q (x y z : Six) (i j : Fin 6) :=
  n x y z i + n x y z j - 2 * (x i*x j + y i*y j + z i*z j)

theorem q_distance (x y z : Six) (i j : Fin 6) :
    q x y z i j = (x i - x j)^2 + (y i - y j)^2 + (z i - z j)^2 := by
  unfold q n
  ring

def mean (x : Six) := (∑ i, x i) / 6
def centre (x : Six) : Six := fun i => x i - mean x

theorem centred (x : Six) : ∑ i, centre x i = 0 := by
  simp [centre, mean, Finset.sum_sub_distrib]
  ring

theorem q_centre (x y z : Six) (i j : Fin 6) :
    q (centre x) (centre y) (centre z) i j = q x y z i j := by
  rw [q_distance, q_distance]
  simp [centre]

private theorem shift (x : Six) :
    (∑ i, centre x i ^ 2) = (∑ i, x i ^ 2) - 6 * mean x ^ 2 := by
  have he (i : Fin 6) : centre x i ^ 2 = x i ^ 2 - (2 * mean x) * x i + mean x ^ 2 := by
    unfold centre
    ring
  simp_rw [he]
  simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, mean]
  ring

theorem spread_le (x y z : Six) (h : ∀ i, n x y z i ≤ 1) :
    S (centre x) (centre y) (centre z) ≤ 6 := by
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simp [S, n, Finset.sum_add_distrib, shift] at hb ⊢
  nlinarith [sq_nonneg (mean x), sq_nonneg (mean y), sq_nonneg (mean z)]

theorem first_moment (x y z : Six) (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0)
    (hz : ∑ i, z i = 0) : (∑ i, ∑ j, q x y z i j) = 12 * S x y z := by
  simp [q, S, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hx, hy, hz]
  ring

private theorem variance (a : Six) :
    (∑ i, a i)^2 ≤ 6 * (∑ i, a i ^ 2) := by
  have h := Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (centre a i))
  rw [shift] at h
  unfold mean at h
  linarith

set_option maxHeartbeats 1000000 in
theorem second_moment (x y z : Six) (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0)
    (hz : ∑ i, z i = 0) :
    16 / 3 * (S x y z)^2 ≤ ∑ i, ∑ j, q x y z i j ^ 2 := by
  let a := n x y z
  have he (i j : Fin 6) : q x y z i j ^ 2 =
      a i ^ 2 + a j ^ 2 + 2 * (a i * a j)
      + 4 * (x i ^ 2 * x j ^ 2 + y i ^ 2 * y j ^ 2 + z i ^ 2 * z j ^ 2)
      + 8 * (x i*y i * (x j*y j) + x i*z i * (x j*z j) + y i*z i * (y j*z j))
      - 4 * ((a i*x i)*x j + (a i*y i)*y j + (a i*z i)*z j)
      - 4 * (x i*(a j*x j) + y i*(a j*y j) + z i*(a j*z j)) := by
    unfold q a
    ring
  have ha : (∑ i, a i) = (∑ i, x i ^ 2) + (∑ i, y i ^ 2) + (∑ i, z i ^ 2) := by
    simp [a, n, Finset.sum_add_distrib]
  change 16 / 3 * (∑ i, a i)^2 ≤ _
  simp_rw [he]
  simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hx, hy, hz]
  have hdiag : (∑ i, a i)^2 ≤
      3 * ((∑ i, x i ^ 2)^2 + (∑ i, y i ^ 2)^2 + (∑ i, z i ^ 2)^2) := by
    rw [ha]
    nlinarith only [sq_nonneg ((∑ i, x i ^ 2) - (∑ i, y i ^ 2)),
      sq_nonneg ((∑ i, x i ^ 2) - (∑ i, z i ^ 2)),
      sq_nonneg ((∑ i, y i ^ 2) - (∑ i, z i ^ 2))]
  nlinarith only [variance a, hdiag, sq_nonneg (∑ i, x i*y i),
    sq_nonneg (∑ i, x i*z i), sq_nonneg (∑ i, y i*z i)]


/-- Ordered off-diagonal pairs. -/
def energy (f : ℝ → ℝ) (x y z : Six) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else f (q x y z i j)

def H (t d c r : ℝ) : ℝ := t + d * (r - 2) + c * (r - 2)^2

theorem H_energy (x y z : Six) (t d c : ℝ) :
    energy (H t d c) x y z =
      30 * (t - 2*d + 4*c) + (d - 4*c) * (∑ i, ∑ j, q x y z i j)
      + c * (∑ i, ∑ j, q x y z i j^2) := by
  have he (i j : Fin 6) :
      (if i = j then 0 else H t d c (q x y z i j)) =
      (t - 2*d + 4*c) + (d - 4*c) * q x y z i j + c * q x y z i j ^ 2 -
        (if i = j then t - 2*d + 4*c else 0) := by
    split
    · subst j
      simp [q_distance]
    · unfold H
      ring
  unfold energy
  simp_rw [he]
  simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- The Hermite quadratic gives a strict extra cost when the spread is below 6. -/
theorem polynomial_gap (x y z : Six) (hb : ∀ i, n x y z i ≤ 1)
    (t d c : ℝ) (hc : 0 < c) (hd : c < -d/2)
    (h4 : H t d c 4 = t^2) :
    6*t*(4+t) + 8*c*(6 - S (centre x) (centre y) (centre z)) ≤
      energy (H t d c) x y z := by
  let a := S (centre x) (centre y) (centre z)
  have hle : a ≤ 6 := spread_le x y z hb
  have ha : 0 ≤ 6-a := sub_nonneg.mpr hle
  have ht : 0 ≤ -12*d - 24*c := by linarith
  have h1 := first_moment _ _ _ (centred x) (centred y) (centred z)
  have h2 := second_moment _ _ _ (centred x) (centred y) (centred z)
  simp_rw [q_centre] at h1 h2
  rw [H_energy, h1]
  unfold H at h4
  linarith only [mul_le_mul_of_nonneg_left h2 hc.le, h4,
    mul_nonneg ht ha, mul_nonneg hc.le (sq_nonneg (6-a))]

/-- The lower bound in Theorem 25.1 assuming only the pairwise
one-variable minorisation and its scalar contact conditions. Here
t = f(2), d = f'(2), H(4) = f(4) = t² in the manuscript. -/
theorem flat_bound (f : ℝ → ℝ) (x y z : Six) (hb : ∀ i, n x y z i ≤ 1)
    (t d c : ℝ) (hc : 0 < c) (hd : c < -d/2) (h4 : H t d c 4 = t^2)
    (hmin : ∀ i j, i ≠ j → H t d c (q x y z i j) ≤ f (q x y z i j)) :
    6*t*(4+t) ≤ energy f x y z ∧
    (energy f x y z = 6*t*(4+t) → S (centre x) (centre y) (centre z) = 6) := by
  have h : energy (H t d c) x y z ≤ energy f x y z := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    split
    · exact le_rfl
    · exact hmin i j ‹i ≠ j›
  have hgap := (polynomial_gap x y z hb t d c hc hd h4).trans h
  have h6 := spread_le x y z hb
  constructor
  · exact (le_add_of_nonneg_right (mul_nonneg (show 0 ≤ 8*c by positivity)
      (sub_nonneg.mpr h6))).trans hgap
  · intro he
    refine le_antisymm h6 (le_of_not_gt ?_)
    intro hlt
    have hp := mul_pos (show 0 < 8*c by positivity) (sub_pos.mpr hlt)
    linarith

/-- Theorem 25.2, Step 4. Simplification and sign of the normalised
curvature coefficient after the asymptotic expansions have been obtained. -/
theorem alpha (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (ht1 : t < 1) :
    s*t / (3*(6*t*(4+t))) - s/90 = s*(1-t) / (90*(4+t)) ∧
    0 < s*(1-t) / (90*(4+t)) := by
  constructor
  · have : 0 < 4+t := by positivity
    field_simp
    ring
  · have : 0 < 1-t := sub_pos.mpr ht1
    positivity

/-- Proposition 25.4, Step 1. Lower bound on each block of the Hessian. -/
theorem hessian_block (s t x y : ℝ) (hs : 0 < s) (ht : 0 < t) :
    s*t*(s+t)/2*(x^2+y^2) ≤ s*t*(s+2+t)/2*(x^2+y^2) + 2*s*t*x*y := by
  linarith only [mul_nonneg (mul_pos hs ht).le (sq_nonneg (x+y))]

end Probe


namespace Probe

private theorem mvt {f g : ℝ → ℝ} (h : ∀ x, 0 < x → HasDerivAt f (g x) x)
    {a b : ℝ} (ha : 0 < a) (hb : a < b) :
    ∃ c ∈ Set.Ioo a b, g c = (f b - f a) / (b - a) :=
  exists_hasDerivAt_eq_slope f g hb
    (fun x hx => (h x (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => h x (ha.trans hx.1))

/-- A strict Hermite sign test by two successive mean-value arguments. -/
private theorem hermite {f g k : ℝ → ℝ}
    (fg : ∀ x, 0 < x → HasDerivAt f (g x) x)
    (gk : ∀ x, 0 < x → HasDerivAt g (k x) x)
    (dec : ∀ a b, 0 < a → a < b → k b < k a)
    (h2 : f 2 = 0) (h4 : f 4 = 0) (h2' : g 2 = 0)
    {x : ℝ} (hx : 0 < x) (h4x : x < 4) (h2x : x ≠ 2) : 0 < f x := by
  by_contra! h
  have impossible : ∀ a b c, 0 < a → a < b → b < c →
      g b ≤ g a → g b ≤ g c → False := by
    intro a b c ha hab hbc hba hbc'
    obtain ⟨p, hp, he⟩ := mvt gk ha hab
    obtain ⟨r, hr, he'⟩ := mvt gk (ha.trans hab) hbc
    have lt := dec p r (ha.trans hp.1) (hp.2.trans hr.1)
    rw [he, he'] at lt
    exact (not_lt_of_ge ((div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hba)
      (sub_nonneg.mpr hab.le)).trans (div_nonneg (sub_nonneg.mpr hbc')
      (sub_nonneg.mpr hbc.le)))) lt
  rcases lt_or_gt_of_ne h2x with left | right
  · obtain ⟨p, hp, he⟩ := mvt fg hx left
    obtain ⟨r, hr, he'⟩ := mvt fg (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) < 4)
    apply impossible p 2 r (hx.trans hp.1) hp.2 hr.1
    · rw [h2', he, h2]
      exact div_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr left.le)
    · rw [h2', he', h2, h4]
      norm_num
  · obtain ⟨p, hp, he⟩ := mvt fg (by norm_num : (0:ℝ) < 2) right
    obtain ⟨r, hr, he'⟩ := mvt fg hx h4x
    have hp' : g p ≤ 0 := by
      rw [he, h2, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr right.le)
    apply impossible 2 p r (by norm_num) hp.1 (hp.2.trans hr.1)
    · rwa [h2']
    · rw [he', h4]
      exact hp'.trans (div_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h4x.le))

/-- Coefficient choice and strict interpolation for any negative real power. -/
theorem power_minorant (p : ℝ) (hp : p < 0) :
    ∃ d c : ℝ, 0 < c ∧ c < -d/2 ∧ H (2^p) d c 4 = (2^p)^2 ∧
      ∀ r : ℝ, 0 < r → r ≤ 4 →
        H (2^p) d c r ≤ r^p ∧ (H (2^p) d c r = r^p → r = 2 ∨ r = 4) := by
  let f := fun x : ℝ => x^p
  let fp := fun x : ℝ => p * x^(p-1)
  let d := fp 2
  let c := (f 4 - f 2 - 2*d)/4
  have dh : ∀ x, 0 < x → HasDerivAt f (fp x) x :=
    fun _ hx => Real.hasDerivAt_rpow_const (.inl hx.ne')
  have hc : 0 < c := by
    obtain ⟨a, ha, he⟩ := mvt dh (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) < 4)
    have hlt : d < fp a := mul_lt_mul_of_neg_left
      (Real.rpow_lt_rpow_of_neg (by norm_num) ha.1 (by linarith)) hp
    dsimp only [c]
    linarith
  have hd : c < -d/2 := by
    have hlt : f 4 < f 2 := Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) hp
    dsimp only [c]
    linarith
  have h4 : H (f 2) d c 4 = f 4 := by unfold H c; ring
  have hsq : f 4 = (f 2)^2 := by
    unfold f
    rw [show (4:ℝ) = 2*2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num), sq]
  refine ⟨d,c,hc,hd,h4.trans hsq, ?_⟩
  intro r hr hle
  change H (f 2) d c r ≤ f r ∧ (H (f 2) d c r = f r → r = 2 ∨ r = 4)
  by_cases h : r = 2
  · subst r; simp [H]
  rcases hle.eq_or_lt with rfl | hl
  · simp [h4]
  let G := fun x : ℝ => f x - H (f 2) d c x
  let g := fun x : ℝ => fp x - (d + c * (2 * (x-2)))
  let k := fun x : ℝ => p * ((p-1) * x^(p-1-1)) - c * 2
  have Gg : ∀ x, 0 < x → HasDerivAt G (g x) x := by
    intro x hx
    have hlin := (hasDerivAt_id' x).sub_const (2:ℝ)
    have hq := ((hasDerivAt_const x (f 2)).add
      (hlin.const_mul d)).add ((hlin.pow 2).const_mul c)
    have hh := (dh x hx).sub hq
    simp at hh
    exact hh
  have gk : ∀ x, 0 < x → HasDerivAt g (k x) x := by
    intro x hx
    have hlin := (hasDerivAt_id' x).sub_const (2:ℝ)
    have hq := ((hlin.const_mul 2).const_mul c).const_add d
    have hf := (Real.hasDerivAt_rpow_const (p := p-1) (x := x) (.inl hx.ne')).const_mul p
    have hh := hf.sub hq
    simp at hh
    exact hh
  have dk : ∀ a b, 0 < a → a < b → k b < k a := by
    intro a b ha hab
    apply sub_lt_sub_right
    apply mul_lt_mul_of_neg_left _ hp
    apply mul_lt_mul_of_neg_left _ (by linarith : p-1 < 0)
    exact Real.rpow_lt_rpow_of_neg ha hab (by linarith)
  have lt : H (f 2) d c r < f r := sub_pos.mp (hermite Gg gk dk
    (by simp [G, H]) (by simp [G, h4]) (by simp [g, d]) hr hl h)
  exact ⟨lt.le, fun eq => (lt.ne eq).elim⟩


theorem q_upper (x y z : Six) (hb : ∀ i, n x y z i ≤ 1) (i j : Fin 6) :
    q x y z i j ≤ 4 := by
  rw [q_distance]
  have h := hb i
  have h' := hb j
  unfold n at h h'
  nlinarith only [h, h', sq_nonneg (x i+x j), sq_nonneg (y i+y j), sq_nonneg (z i+z j)]

/-- Theorem 25.1, actual Riesz lower bound on six distinct points of the
closed unit ball. We use the paper's squared distances and ordered pairs.
The implication for equality here concerns the spread. -/
theorem six_riesz_bound (s : ℝ) (hs : 0 < s) (x y z : Six)
    (hb : ∀ i, n x y z i ≤ 1) (hsep : ∀ i j, i ≠ j → 0 < q x y z i j) :
    let t := (2:ℝ)^(-s/2)
    let E := energy (fun r : ℝ => r^(-s/2)) x y z
    6*t*(4+t) ≤ E ∧ (E = 6*t*(4+t) → S (centre x) (centre y) (centre z) = 6) := by
  obtain ⟨d, c, hc, hd, h4, hmin⟩ := power_minorant (-s/2) (by linarith)
  exact flat_bound _ x y z hb _ d c hc hd h4 fun i j hij =>
    (hmin _ (hsep i j hij) (q_upper x y z hb i j)).1


/-- At equality every distinct pair has squared distance 2 or 4. -/
theorem six_equal_distances (s : ℝ) (hs : 0 < s) (x y z : Six)
    (hb : ∀ i, n x y z i ≤ 1) (hsep : ∀ i j, i ≠ j → 0 < q x y z i j)
    (he : energy (fun r : ℝ => r^(-s/2)) x y z = 6*(2:ℝ)^(-s/2)*(4+2^(-s/2))) :
    ∀ i j, i ≠ j → q x y z i j = 2 ∨ q x y z i j = 4 := by
  obtain ⟨d, c, hc, hd, h4, hmin⟩ := power_minorant (-s/2) (by linarith)
  let t := (2:ℝ)^(-s/2)
  let U (i j : Fin 6) := if i = j then 0 else H t d c (q x y z i j)
  let V (i j : Fin 6) := if i = j then 0 else q x y z i j ^ (-s/2)
  have huv (i j : Fin 6) : U i j ≤ V i j := by
    unfold U V
    split
    · exact le_rfl
    · exact (hmin _ (hsep i j ‹_›) (q_upper x y z hb i j)).1
  have hrow (i : Fin 6) : ∑ j, U i j ≤ ∑ j, V i j :=
    Finset.sum_le_sum fun j _ => huv i j
  have hl := (flat_bound (H t d c) x y z hb t d c hc hd h4 (fun _ _ _ => le_rfl)).1
  have eq : (∑ i, ∑ j, U i j) = (∑ i, ∑ j, V i j) :=
    le_antisymm (Finset.sum_le_sum fun i _ => hrow i) (he.le.trans hl)
  intro i j hij
  have hi := (Finset.sum_eq_sum_iff_of_le (fun i _ => hrow i)).mp eq i (Finset.mem_univ i)
  have e := (Finset.sum_eq_sum_iff_of_le (fun j _ => huv i j)).mp hi j (Finset.mem_univ j)
  apply (hmin _ (hsep i j hij) (q_upper x y z hb i j)).2
  simpa [U, V, hij] using e

def X : Six := ![1, -1, 0, 0, 0, 0]
def Y : Six := ![0, 0, 1, -1, 0, 0]
def Z : Six := ![0, 0, 0, 0, 1, -1]

set_option maxHeartbeats 1600000 in
theorem octa_energy (f : ℝ → ℝ) :
    energy f X Y Z = 24 * f 2 + 6 * f 4 := by
  norm_num [energy, Fin.sum_univ_succ, q, n, X, Y, Z]
  ring

theorem octa_attains (s : ℝ) :
    energy (fun r : ℝ => r^(-s/2)) X Y Z = 6*(2:ℝ)^(-s/2)*(4+2^(-s/2)) := by
  rw [octa_energy]
  rw [show (4:ℝ) = 2*2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
  ring

end Probe
end
end CrystalLean.Observers

