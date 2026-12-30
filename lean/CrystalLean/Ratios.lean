module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Volume selection, Proposition 11.1 and the last part of Theorem A(v)

Source: sections/part2.tex, lines 219–232. The shape parameters range over all positive
real lengths. This file proves optimisation of the three explicit ratio functions,
including the precise maxima, their equality cases, and invariance under scaling.

The inputs are scalar formulae for volume and boundary area. Identifying these formulae
with Euclidean and Hausdorff measures, and proving the classification of compatible
polytopes (Theorem 10.1), require separate geometric arguments.
-/

noncomputable section
namespace CrystalLean.Ratios

/-- Four-volume divided by the four-thirds power of boundary three-area. -/
def eta (V A : ℝ) : ℝ := V / A ^ (4 / 3 : ℝ)

private lemma cube_of_area_power {A : ℝ} (ha : 0 < A) :
    (A ^ (4 / 3 : ℝ)) ^ 3 = A ^ (4 : ℕ) := by
  rw [← Real.rpow_mul_natCast ha.le, ← Real.rpow_natCast A 4]
  norm_num

theorem eta_scale (V : ℝ) {A t : ℝ} (ha : 0 < A) (ht : 0 < t) :
    eta (t ^ 4 * V) (t ^ 3 * A) = eta V A := by
  have ht4 : (t ^ 3) ^ (4 / 3 : ℝ) = t ^ (4 : ℕ) := by
    rw [← Real.rpow_pow_comm ht.le, cube_of_area_power ht]
  unfold eta
  rw [Real.mul_rpow (by positivity) ha.le, ht4, mul_div_mul_left _ _ (by positivity)]

/-- A cubic comparison eliminates fractional powers without changing equality. -/
private lemma eta_compare {V A c : ℝ} (hv : 0 < V) (ha : 0 < A) (hc : 0 < c) :
    (eta V A ≤ c ↔ 0 ≤ c ^ 3 * A ^ 4 - V ^ 3) ∧
    (eta V A = c ↔ c ^ 3 * A ^ 4 - V ^ 3 = 0) := by
  have h : 0 ≤ eta V A := (div_pos hv (Real.rpow_pos_of_pos ha _)).le
  constructor
  · rw [← pow_le_pow_iff_left₀ h hc.le (show (3 : ℕ) ≠ 0 by decide), eta, div_pow,
      cube_of_area_power ha, div_le_iff₀ (by positivity), sub_nonneg]
  · rw [← pow_left_inj₀ h hc.le (show (3 : ℕ) ≠ 0 by decide), eta, div_pow,
      cube_of_area_power ha, div_eq_iff (by positivity), sub_eq_zero, eq_comm]

/-- Four-term AM–GM with its equality case, via a sum of squares. -/
private lemma four_terms {x y z w : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) :
    256 * (x*y*z*w) ≤ (x+y+z+w)^4 ∧
    (256 * (x*y*z*w) = (x+y+z+w)^4 ↔ x = y ∧ y = z ∧ z = w) := by
  have h₁ : 0 < (x+y+z+w)^2 + 4*(x+y)*(z+w) := by positivity
  have h₂ : 0 < 16*(z+w)^2 := by positivity
  have h₃ : 0 < 64*x*y := by positivity
  have s₁ := mul_nonneg h₁.le (sq_nonneg (x+y-(z+w)))
  have s₂ := mul_nonneg h₂.le (sq_nonneg (x-y))
  have s₃ := mul_nonneg h₃.le (sq_nonneg (z-w))
  have e : (x+y+z+w)^4 - 256*(x*y*z*w) =
      ((x+y+z+w)^2 + 4*(x+y)*(z+w)) * (x+y-(z+w))^2 +
      (16*(z+w)^2) * (x-y)^2 + (64*x*y) * (z-w)^2 := by ring
  constructor
  · linarith only [e, s₁, s₂, s₃]
  constructor
  · intro he
    have e₁ : x+y-(z+w) = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 2)
      apply (mul_eq_zero.mp (show ((x+y+z+w)^2 + 4*(x+y)*(z+w)) *
        (x+y-(z+w))^2 = 0 from by linarith only [e, he, s₁, s₂, s₃])).resolve_left h₁.ne'
    have e₂ : x-y = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 2)
      exact (mul_eq_zero.mp (show (16*(z+w)^2) * (x-y)^2 = 0 from by
        linarith only [e, he, s₁, s₂, s₃])).resolve_left h₂.ne'
    have e₃ : z-w = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 2)
      exact (mul_eq_zero.mp (show (64*x*y) * (z-w)^2 = 0 from by
        linarith only [e, he, s₁, s₂, s₃])).resolve_left h₃.ne'
    exact ⟨sub_eq_zero.mp e₂, by linarith only [e₁, e₂, e₃], sub_eq_zero.mp e₃⟩
  · rintro ⟨rfl, rfl, rfl⟩
    ring

def boxArea (a b c d : ℝ) := 2 * (a*b*c + a*b*d + a*c*d + b*c*d)
def boxRatio (a b c d : ℝ) := eta (a*b*c*d) (boxArea a b c d)

/-- All side lengths positive. The four opposite facet pairs enforce equality of sides. -/
theorem box_optimum {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    boxRatio a b c d ≤ 1/16 ∧ (boxRatio a b c d = 1/16 ↔ a = b ∧ b = c ∧ c = d) := by
  obtain ⟨hle, heq⟩ := eta_compare (V := a*b*c*d) (A := boxArea a b c d)
    (c := 1/16) (by positivity) (by unfold boxArea; positivity) (by norm_num)
  unfold boxRatio
  rw [hle, heq]
  have h := four_terms (x := a*b*c) (y := a*b*d) (z := a*c*d) (w := b*c*d)
    (by positivity) (by positivity) (by positivity) (by positivity)
  rw [show a*b*c*(a*b*d)*(a*c*d)*(b*c*d) = (a*b*c*d)^3 by ring] at h
  have factor : (1/16 : ℝ)^3 * (boxArea a b c d)^4 - (a*b*c*d)^3 =
      ((a*b*c+a*b*d+a*c*d+b*c*d)^4 - 256*(a*b*c*d)^3) / 256 := by
    unfold boxArea
    ring
  rw [factor]
  refine ⟨div_nonneg (sub_nonneg.mpr h.1) (by norm_num), ?_⟩
  constructor
  · intro e
    obtain ⟨e₁,e₂,e₃⟩ := h.2.mp (by linarith only [e])
    refine ⟨?_, ?_, mul_left_cancel₀ (mul_pos ha hb).ne' e₁⟩
    · exact mul_right_cancel₀ hc.ne' (mul_right_cancel₀ hd.ne' e₃)
    · exact mul_left_cancel₀ ha.ne' (mul_right_cancel₀ hd.ne' e₂)
  · rintro ⟨rfl,rfl,rfl⟩
    ring

def simplexRatio : ℝ := eta (1/24) (4*(1/6) + 1/3)

theorem simplex_value : simplexRatio = 1/24 := by
  unfold simplexRatio eta
  rw [show (4*(1/6) + 1/3 : ℝ) = 1 by norm_num, Real.one_rpow, div_one]

def prismRatio (L : ℝ) := eta (L/12) (1/6 + Real.sqrt 2 * L)
def prismMax : ℝ := (3/2 : ℝ) ^ (1/3 : ℝ) / (16 * Real.sqrt 2)
def bestLength : ℝ := 1 / (2 * Real.sqrt 2)

private lemma prismMax_cube : prismMax ^ 3 = (3/2) / (16 * Real.sqrt 2)^3 := by
  rw [prismMax, div_pow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3/2)]
  norm_num

/-- Exact comparison with a double root at the best prism length. -/
theorem prism_optimum {L : ℝ} (hl : 0 < L) :
    prismRatio L ≤ prismMax ∧ (prismRatio L = prismMax ↔ L = bestLength) := by
  obtain ⟨hle, heq⟩ := eta_compare (V := L/12) (A := 1/6 + Real.sqrt 2 * L)
    (c := prismMax) (by positivity) (by positivity) (by unfold prismMax; positivity)
  let t := Real.sqrt 2 * L
  have ht : 0 < t := by unfold t; positivity
  have fact : prismMax^3 * (1/6 + Real.sqrt 2 * L)^4 - (L/12)^3 =
      (2*t-1)^2 * (324*t^2+28*t+1) / (3538944 * (Real.sqrt 2)^3) := by
    rw [prismMax_cube]
    unfold t
    field_simp
    ring
  unfold prismRatio
  rw [hle, heq, fact]
  have hq : 0 < 324*t^2+28*t+1 := by positivity
  have hd : 0 < 3538944 * (Real.sqrt 2)^3 := by positivity
  refine ⟨div_nonneg (mul_nonneg (sq_nonneg _) hq.le) hd.le, ?_⟩
  rw [div_eq_iff hd.ne', zero_mul, mul_eq_zero, or_iff_left hq.ne']
  rw [bestLength, eq_div_iff (by positivity)]
  constructor
  · intro h
    have e : 2*t-1 = 0 := eq_zero_of_pow_eq_zero h
    unfold t at e
    linarith only [e]
  · intro e
    have h : 2*t - 1 = 0 := by unfold t; linarith only [e]
    rw [h]
    norm_num

theorem prism_below_cube : prismMax < 1/16 := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have hs2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hs1 : 1 < Real.sqrt 2 := by nlinarith
  rw [← pow_lt_pow_iff_left₀ (show 0 ≤ prismMax by unfold prismMax; positivity)
    (show (0:ℝ) ≤ 1/16 by norm_num) (show (3:ℕ) ≠ 0 by decide),
    prismMax_cube, div_lt_iff₀ (by positivity), mul_pow, pow_succ (Real.sqrt 2) 2, hs2]
  linarith only [hs1]

theorem prism_greatest :
    IsGreatest (prismRatio '' Set.Ioi 0) prismMax := by
  have h : 0 < bestLength := by unfold bestLength; positivity
  refine ⟨⟨bestLength, h, (prism_optimum h).2.mpr rfl⟩, ?_⟩
  rintro _ ⟨L, hL, rfl⟩
  exact (prism_optimum hL).1

theorem box_greatest :
    IsGreatest {r : ℝ | ∃ a b c d : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      boxRatio a b c d = r} (1/16) := by
  have ho : (0:ℝ) < 1 := by norm_num
  refine ⟨⟨1, 1, 1, 1, ho, ho, ho, ho, (box_optimum ho ho ho ho).2.mpr
    ⟨rfl, rfl, rfl⟩⟩, ?_⟩
  rintro _ ⟨a,b,c,d,ha,hb,hc,hd,rfl⟩
  exact (box_optimum ha hb hc hd).1

/-- The three lists of scalar parameters in Prop. 11.1, before a common rescaling.
The constructors do not assert that a given polytope falls into the list. -/
inductive Model where
  | box (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
  | simplex
  | prism (L : ℝ) (hl : 0 < L)

def Model.volume : Model → ℝ
  | .box a b c d _ _ _ _ => a*b*c*d
  | .simplex => 1/24
  | .prism L _ => L/12

def Model.area : Model → ℝ
  | .box a b c d _ _ _ _ => boxArea a b c d
  | .simplex => 4*(1/6) + 1/3
  | .prism L _ => 1/6 + Real.sqrt 2 * L

def Model.IsCube : Model → Prop
  | .box a b c d _ _ _ _ => a = b ∧ b = c ∧ c = d
  | .simplex | .prism _ _ => False

/-- The comparison and the exact equality class on every rescaled model. -/
theorem model_selection (P : Model) {t : ℝ} (ht : 0 < t) :
    eta (t^4 * P.volume) (t^3 * P.area) ≤ 1/16 ∧
    (eta (t^4 * P.volume) (t^3 * P.area) = 1/16 ↔ P.IsCube) := by
  have hp : 0 < P.area := by
    cases P <;> simp only [Model.area, boxArea] <;> positivity
  rw [eta_scale _ hp ht]
  cases P with
  | box a b c d ha hb hc hd => exact box_optimum ha hb hc hd
  | simplex =>
    change simplexRatio ≤ 1/16 ∧ (simplexRatio = 1/16 ↔ False)
    rw [simplex_value]
    norm_num
  | prism L hl =>
    have h := lt_of_le_of_lt (prism_optimum hl).1 prism_below_cube
    exact ⟨h.le, iff_false_intro h.ne⟩

/-- At the limiting volume floor the only admissible parameters describe a cube. -/
theorem critical_volume (P : Model) {t A : ℝ} (ht : 0 < t) (hA : 0 < A)
    (area_eq : t^3 * P.area = A) :
    A ^ (4/3 : ℝ) / 16 ≤ t^4 * P.volume ↔ P.IsCube := by
  obtain ⟨h, eq⟩ := model_selection P ht
  rw [area_eq] at h eq
  rw [← eq, le_antisymm_iff, and_iff_right h, eta,
    le_div_iff₀ (Real.rpow_pos_of_pos hA _)]
  rw [show (1/16:ℝ) * A ^ (4/3 : ℝ) = A ^ (4/3 : ℝ) / 16 by ring]

/-- The side selected by the prescribed area constraint. -/
theorem cube_side {a A : ℝ} (ha : 0 < a) (hA : boxArea a a a a = A) :
    a = (A/8) ^ (1/3 : ℝ) := by
  have ha3 : A/8 = a^3 := by rw [← hA]; unfold boxArea; ring
  rw [ha3, one_div, ← Nat.cast_ofNat (R := ℝ) (n := 3)]
  exact (Real.pow_rpow_inv_natCast ha.le (by decide : (3 : ℕ) ≠ 0)).symm

end CrystalLean.Ratios
