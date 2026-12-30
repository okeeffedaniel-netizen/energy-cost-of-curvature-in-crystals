module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Reference lattices, Lemma 22.1

The coordinates of each shell are exhaustive over the whole integer
lattice. A size argument bounds each coordinate before a finite kernel
calculation. The triangular coordinates refer to coefficients of the
two lattice generators. FCC coordinates are in D₃ before scaling.
-/
namespace CrystalLean.Lattices

abbrev Pair := ℤ × ℤ
abbrev Triple := ℤ × ℤ × ℤ

def triQ (v : Pair) := v.1^2 + v.1*v.2 + v.2^2
def fccQ (v : Triple) := v.1^2 + v.2.1^2 + v.2.2^2
def D3 (v : Triple) : Prop := (v.1 + v.2.1 + v.2.2) % 2 = 0

instance (v : Triple) : Decidable (D3 v) := by unfold D3; infer_instance

def triFirst : Finset Pair := {(1,0), (-1,0), (0,1), (0,-1), (1,-1), (-1,1)}
def triSecond : Finset Pair := {(1,1), (-1,-1), (1,-2), (-1,2), (2,-1), (-2,1)}
def fccFirst : Finset Triple :=
  {(1,1,0), (-1,1,0), (1,-1,0), (-1,-1,0),
   (1,0,1), (-1,0,1), (1,0,-1), (-1,0,-1),
   (0,1,1), (0,-1,1), (0,1,-1), (0,-1,-1)}
def fccSecond : Finset Triple :=
  {(2,0,0), (-2,0,0), (0,2,0), (0,-2,0), (0,0,2), (0,0,-2)}

theorem shell_counts :
    triFirst.card = 6 ∧ triSecond.card = 6 ∧ fccFirst.card = 12 ∧ fccSecond.card = 6 := by
  decide +kernel

private def coord (i : Fin 5) : ℤ := (i.val : ℤ) - 2

private theorem small {x : ℤ} (hx : x^2 ≤ 4) : ∃ i : Fin 5, coord i = x := by
  have h₁ : -2 ≤ x := by
    by_contra! h
    have hb : x ≤ -3 := by omega
    nlinarith [sq_nonneg (x+3)]
  have h₂ : x ≤ 2 := by
    by_contra! h
    have hb : 3 ≤ x := by omega
    nlinarith [sq_nonneg (x-3)]
  refine ⟨⟨(x+2).toNat, by omega⟩,?_⟩
  unfold coord
  dsimp
  omega

set_option maxHeartbeats 2000000 in
private theorem tri_check : ∀ i j : Fin 5,
    let v := (coord i, coord j)
    triQ v ≤ 3 → v = (0,0) ∨ (v ∈ triFirst ∧ triQ v = 1) ∨
      (v ∈ triSecond ∧ triQ v = 3) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem fcc_check : ∀ i j k : Fin 5,
    let v := (coord i, coord j, coord k)
    D3 v → fccQ v ≤ 4 → v = (0,0,0) ∨ (v ∈ fccFirst ∧ fccQ v = 2) ∨
      (v ∈ fccSecond ∧ fccQ v = 4) := by
  decide +kernel

theorem triangular_classification (v : Pair) (h : triQ v ≤ 3) :
    v = (0,0) ∨ (v ∈ triFirst ∧ triQ v = 1) ∨ (v ∈ triSecond ∧ triQ v = 3) := by
  obtain ⟨x,y⟩ := v
  simp only [triQ] at h
  obtain ⟨i, rfl⟩ := small (x := x) (by nlinarith [sq_nonneg (x+2*y)])
  obtain ⟨j, rfl⟩ := small (x := y) (by nlinarith [sq_nonneg (2*coord i+y)])
  exact tri_check i j h

theorem cubic_classification (v : Triple) (hd : D3 v) (h : fccQ v ≤ 4) :
    v = (0,0,0) ∨ (v ∈ fccFirst ∧ fccQ v = 2) ∨ (v ∈ fccSecond ∧ fccQ v = 4) := by
  obtain ⟨x,y,z⟩ := v
  simp only [fccQ] at h
  obtain ⟨i, rfl⟩ := small (x := x) (by nlinarith [sq_nonneg y, sq_nonneg z])
  obtain ⟨j, rfl⟩ := small (x := y) (by nlinarith [sq_nonneg (coord i), sq_nonneg z])
  obtain ⟨k, rfl⟩ := small (x := z) (by nlinarith [sq_nonneg (coord i), sq_nonneg (coord j)])
  exact fcc_check i j k hd h

theorem triangle_first (v : Pair) : v ∈ triFirst ↔ triQ v = 1 := by
  constructor
  · intro hv
    have eq : triFirst.filter (fun u => triQ u = 1) = triFirst := by decide +kernel
    rw [← eq, Finset.mem_filter] at hv
    exact hv.2
  · intro h
    rcases triangular_classification v (by omega) with rfl | h₁ | h₂
    · norm_num [triQ] at h
    · exact h₁.1
    · omega

theorem triangle_second (v : Pair) : v ∈ triSecond ↔ triQ v = 3 := by
  constructor
  · intro hv
    have eq : triSecond.filter (fun u => triQ u = 3) = triSecond := by decide +kernel
    rw [← eq, Finset.mem_filter] at hv
    exact hv.2
  · intro h
    rcases triangular_classification v (by omega) with rfl | h₁ | h₂
    · norm_num [triQ] at h
    · omega
    · exact h₂.1

theorem cubic_first (v : Triple) : v ∈ fccFirst ↔ D3 v ∧ fccQ v = 2 := by
  constructor
  · intro hv
    have eq : fccFirst.filter (fun u => D3 u ∧ fccQ u = 2) = fccFirst := by decide +kernel
    rw [← eq, Finset.mem_filter] at hv
    exact hv.2
  · rintro ⟨hd,h⟩
    rcases cubic_classification v hd (by omega) with rfl | h₁ | h₂
    · norm_num [fccQ] at h
    · exact h₁.1
    · omega

theorem cubic_second (v : Triple) : v ∈ fccSecond ↔ D3 v ∧ fccQ v = 4 := by
  constructor
  · intro hv
    have eq : fccSecond.filter (fun u => D3 u ∧ fccQ u = 4) = fccSecond := by decide +kernel
    rw [← eq, Finset.mem_filter] at hv
    exact hv.2
  · rintro ⟨hd,h⟩
    rcases cubic_classification v hd (by omega) with rfl | h₁ | h₂
    · norm_num [fccQ] at h
    · omega
    · exact h₂.1

/-- The D₃ basis columns are (1,1,0), (1,0,1), (0,1,1). -/
theorem d3_basis (v : Triple) :
    D3 v ↔ ∃ a b c : ℤ, v = (a+b,a+c,b+c) := by
  obtain ⟨x,y,z⟩ := v
  simp only [D3, Prod.mk.injEq]
  constructor
  · intro h
    refine ⟨(x+y-z)/2,(x+z-y)/2,(y+z-x)/2,?_⟩
    omega
  · rintro ⟨a,b,c,ha,hb,hc⟩
    omega

theorem fcc_even (v : Triple) (hd : D3 v) : Even (fccQ v) := by
  obtain ⟨a,b,c,rfl⟩ := (d3_basis v).mp hd
  exact ⟨a^2 + b^2 + c^2 + a*b + b*c + a*c, by simp only [fccQ]; ring⟩

noncomputable section
def height : ℝ := Real.sqrt 3 / 2
def a2 : ℝ := height ^ (-(1 : ℝ) / 2)
def a3 : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 3)

def L2 (v : Pair) : ℝ × ℝ :=
  (a2 * ((v.1:ℝ) + (v.2:ℝ) / 2), a2 * height * v.2)
def L3 (v : Triple) : ℝ × ℝ × ℝ := (a3 * v.1, a3 * v.2.1, a3 * v.2.2)
def sq2 (u : ℝ × ℝ) : ℝ := u.1 ^ 2 + u.2 ^ 2
def sq3 (u : ℝ × ℝ × ℝ) : ℝ := u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2

theorem height_pos : 0 < height := by unfold height; positivity
theorem a2_pos : 0 < a2 := Real.rpow_pos_of_pos height_pos _
theorem a3_pos : 0 < a3 := by unfold a3; positivity

theorem L2_injective : Function.Injective L2 := by
  rintro ⟨x,y⟩ ⟨u,v⟩ eq
  simp only [L2, Prod.mk.injEq] at eq
  have hy : (y:ℝ) = v := mul_left_cancel₀ (mul_pos a2_pos height_pos).ne' eq.2
  have hx := mul_left_cancel₀ a2_pos.ne' eq.1
  have hx' : (x:ℝ) = u := by linarith
  exact Prod.ext (by exact_mod_cast hx') (by exact_mod_cast hy)

theorem L3_injective : Function.Injective L3 := by
  rintro ⟨x,y,z⟩ ⟨u,v,w⟩ eq
  simp only [L3, Prod.mk.injEq, mul_right_inj' a3_pos.ne', Int.cast_inj] at eq
  simp_all

theorem L2_length (v : Pair) : sq2 (L2 v) = a2 ^ 2 * (triQ v : ℝ) := by
  have h : height ^ 2 = 3 / 4 := by
    unfold height
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  simp only [sq2,L2,triQ]
  push_cast
  rw [mul_pow (a2 * height), mul_pow a2 height, h]
  ring

theorem L3_length (v : Triple) : sq3 (L3 v) = a3 ^ 2 * (fccQ v : ℝ) := by
  simp only [sq3,L3,fccQ]
  push_cast
  ring

/-- Absolute determinant of the scaled planar basis. -/
theorem triangular_area :
    |(L2 (1,0)).1 * (L2 (0,1)).2 - (L2 (0,1)).1 * (L2 (1,0)).2| = 1 := by
  have hh : a2 ^ 2 * height = 1 := by
    unfold a2
    rw [← Real.rpow_mul_natCast height_pos.le, show -(1:ℝ) / 2 * (↑(2:ℕ) : ℝ) = -1 by
      push_cast; ring, Real.rpow_neg_one, inv_mul_cancel₀ height_pos.ne']
  simp only [L2, Int.cast_one, Int.cast_zero, zero_div, add_zero, mul_one, mul_zero, sub_zero]
  rw [← mul_assoc, ← sq, hh, abs_one]

def det3 (u v w : ℝ × ℝ × ℝ) : ℝ :=
  u.1 * (v.2.1*w.2.2 - v.2.2*w.2.1) -
  v.1 * (u.2.1*w.2.2 - u.2.2*w.2.1) +
  w.1 * (u.2.1*v.2.2 - u.2.2*v.2.1)

/-- Absolute determinant of the three scaled D₃ generators. -/
theorem cubic_volume : |det3 (L3 (1,1,0)) (L3 (1,0,1)) (L3 (0,1,1))| = 1 := by
  have hh : a3 ^ 3 = 1 / 2 := by
    unfold a3
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      show -(1:ℝ) / 3 * (↑(3:ℕ) : ℝ) = -1 by push_cast; ring, Real.rpow_neg_one]
    norm_num
  have hdet : det3 (L3 (1,1,0)) (L3 (1,0,1)) (L3 (0,1,1)) = -1 := by
    simp only [det3, L3, Int.cast_zero, Int.cast_one]
    linarith only [hh]
  rw [hdet, abs_neg, abs_one]

theorem tri_first_length (v : Pair) (h : v ∈ triFirst) :
    Real.sqrt (sq2 (L2 v)) = a2 := by
  rw [L2_length, (triangle_first v).mp h, Int.cast_one, mul_one, Real.sqrt_sq a2_pos.le]

private theorem scaled_length (v : Triple) (p : ℝ) (h : (fccQ v : ℝ) = (2:ℝ) ^ p) :
    Real.sqrt (sq3 (L3 v)) = (2:ℝ) ^ ((-2 / 3 + p) / 2) := by
  rw [L3_length, h]
  have ht : (0:ℝ) < 2 := by norm_num
  have hsq : a3 ^ 2 * (2:ℝ) ^ p = ((2:ℝ) ^ ((-2 / 3 + p) / 2)) ^ 2 := by
    unfold a3
    rw [← Real.rpow_mul_natCast ht.le, ← Real.rpow_mul_natCast ht.le, ← Real.rpow_add ht]
    congr 1
    push_cast
    ring
  rw [hsq, Real.sqrt_sq (by positivity)]

theorem fcc_first_length (v : Triple) (h : v ∈ fccFirst) :
    Real.sqrt (sq3 (L3 v)) = (2:ℝ) ^ ((1:ℝ) / 6) := by
  have hh : (fccQ v : ℝ) = (2:ℝ) ^ (1:ℝ) := by
    rw [((cubic_first v).mp h).2, Real.rpow_one]
    norm_num
  rw [scaled_length v 1 hh]
  norm_num

theorem fcc_second_length (v : Triple) (h : v ∈ fccSecond) :
    Real.sqrt (sq3 (L3 v)) = (2:ℝ) ^ ((2:ℝ) / 3) := by
  have hh : (fccQ v : ℝ) = (2:ℝ) ^ (2:ℝ) := by
    rw [((cubic_second v).mp h).2, Real.rpow_two]
    norm_num
  rw [scaled_length v 2 hh]
  norm_num

/-- Every other nonzero lattice point lies strictly outside the second shell. -/
theorem cubic_gap (v : Triple) (hd : D3 v) (nz : v ≠ (0,0,0))
    (h₁ : v ∉ fccFirst) (h₂ : v ∉ fccSecond) :
    6 * a3 ^ 2 ≤ sq3 (L3 v) := by
  have h : 4 < fccQ v := by
    by_contra! ht
    rcases cubic_classification v hd ht with hz|hc|hc
    · exact nz hz
    · exact h₁ hc.1
    · exact h₂ hc.1
  obtain ⟨n,hn⟩ := fcc_even v hd
  have hh : (6:ℝ) ≤ fccQ v := by exact_mod_cast (show 6 ≤ fccQ v by omega)
  rw [L3_length, mul_comm (6:ℝ)]
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

theorem triangular_gap (v : Pair) (nz : v ≠ (0,0))
    (h₁ : v ∉ triFirst) (h₂ : v ∉ triSecond) :
    4 * a2 ^ 2 ≤ sq2 (L2 v) := by
  have h : 3 < triQ v := by
    by_contra! ht
    rcases triangular_classification v ht with hz|hc|hc
    · exact nz hz
    · exact h₁ hc.1
    · exact h₂ hc.1
  rw [L2_length, mul_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show 4 ≤ triQ v by omega)) (sq_nonneg _)

/- Cardinalities after embedding into Euclidean space. -/
open Classical in
theorem embedded_counts :
    (triFirst.image L2).card = 6 ∧ (triSecond.image L2).card = 6 ∧
    (fccFirst.image L3).card = 12 ∧ (fccSecond.image L3).card = 6 := by
  simpa only [Finset.card_image_of_injective _ L2_injective,
    Finset.card_image_of_injective _ L3_injective] using shell_counts

/-- First column of the planar rotation associated to a unit lattice vector. -/
def direction (p : Pair) : ℝ × ℝ := ((p.1:ℝ) + p.2 / 2, height * p.2)

def rot (c : ℝ × ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (c.1 * u.1 - c.2 * u.2, c.2 * u.1 + c.1 * u.2)

theorem direction_injective : Function.Injective direction := by
  intro p q eq
  apply L2_injective
  have h : ∀ v, L2 v = (a2 * (direction v).1, a2 * (direction v).2) := by
    intro v
    simp [direction, L2, mul_assoc]
  rw [h p, h q, eq]

theorem direction_length (p : Pair) : sq2 (direction p) = (triQ p : ℝ) := by
  have h : height ^ 2 = 3 / 4 := by
    unfold height
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  unfold sq2 direction triQ
  dsimp
  push_cast
  rw [mul_pow height, h]
  ring

/-- Integer multiplication in the triangular basis. -/
def turn (p v : Pair) : Pair :=
  (p.1 * v.1 - p.2 * v.2, p.2 * v.1 + (p.1 + p.2) * v.2)

theorem turn_formula (p v : Pair) : rot (direction p) (L2 v) = L2 (turn p v) := by
  have h : height ^ 2 = 3 / 4 := by
    unfold height
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  simp only [rot, L2, direction, turn, Prod.mk.injEq]
  push_cast
  constructor
  · linarith only [congrArg (fun r : ℝ => a2 * (p.2:ℝ) * (v.2:ℝ) * r) h]
  · ring

theorem turn_surjective (p : Pair) (hp : p ∈ triFirst) : Function.Surjective (turn p) := by
  have h := (triangle_first p).mp hp
  unfold triQ at h
  intro v
  refine ⟨turn (p.1+p.2,-p.2) v, ?_⟩
  apply Prod.ext
  · simp only [turn]
    linarith only [congrArg (fun r : ℤ => v.1 * r) h]
  · simp only [turn]
    linarith only [congrArg (fun r : ℤ => v.2 * r) h]

/-- A unit complex rotation preserves the scaled lattice exactly when
its first column is one of the six directions. The reverse inclusion
of the two ranges is included, so the rotated lattice is onto. -/
theorem triangular_rotations (c : ℝ × ℝ) :
    (sq2 c = 1 ∧ Set.range (fun v => rot c (L2 v)) = Set.range L2) ↔
    ∃ p ∈ triFirst, direction p = c := by
  constructor
  · rintro ⟨hu,hR⟩
    have hv : rot c (L2 (1,0)) ∈ Set.range L2 := by
      rw [← hR]
      exact ⟨(1,0),rfl⟩
    obtain ⟨p,hp⟩ := hv
    have he : direction p = c := by
      simp only [L2, rot, Int.cast_zero, Int.cast_one, zero_div, add_zero, mul_one,
        mul_zero, sub_zero, Prod.mk.injEq] at hp
      apply Prod.ext
      · apply mul_left_cancel₀ a2_pos.ne'
        simp only [direction]
        linarith only [hp.1]
      · apply mul_left_cancel₀ a2_pos.ne'
        simp only [direction]
        linarith only [hp.2]
    refine ⟨p,(triangle_first p).mpr ?_,he⟩
    have h : (triQ p:ℝ) = 1 := by rw [← direction_length,he,hu]
    exact_mod_cast h
  · rintro ⟨p,hp,rfl⟩
    refine ⟨by rw [direction_length,(triangle_first p).mp hp,Int.cast_one],?_⟩
    ext u
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨turn p v,(turn_formula p v).symm⟩
    · rintro ⟨v,rfl⟩
      obtain ⟨w,rfl⟩ := turn_surjective p hp v
      exact ⟨w,turn_formula p w⟩

/- Six *distinct* planar rotations, specified by their first columns. -/
open Classical in
theorem direction_count : (triFirst.image direction).card = 6 := by
  rw [Finset.card_image_of_injective _ direction_injective]
  exact shell_counts.1

def cubicLattice : Set (ℝ × ℝ × ℝ) := L3 '' {v | D3 v}
def signedAxes : Set (ℝ × ℝ × ℝ) := L3 '' {v | v ∈ fccSecond}

/-- The six axes of the second shell are exactly the points of
squared length 4a₃². -/
theorem axes_iff (u : ℝ × ℝ × ℝ) :
    u ∈ signedAxes ↔ u ∈ cubicLattice ∧ sq3 u = a3^2 * 4 := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨hd,h⟩ := (cubic_second v).mp hv
    refine ⟨⟨v,hd,rfl⟩,?_⟩
    rw [L3_length, h]
    norm_num
  · rintro ⟨⟨v,hd,rfl⟩,he⟩
    refine ⟨v,(cubic_second v).mpr ⟨hd,?_⟩,rfl⟩
    rw [L3_length] at he
    have hh := mul_left_cancel₀ (sq_pos_of_pos a3_pos).ne' he
    exact_mod_cast hh

/-- Necessity in the rotational assertion of Lemma 22.1(b).
Every length-preserving map preserving the FCC lattice permutes the
six scaled signed coordinate axes as a set. -/
theorem preserves_signed_axes (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (iso : ∀ v, sq3 (f v) = sq3 v) (hf : f '' cubicLattice = cubicLattice) :
    f '' signedAxes = signedAxes := by
  ext u
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨hv,hq⟩ := (axes_iff v).mp hv
    refine (axes_iff _).mpr ⟨?_, (iso v).trans hq⟩
    rw [← hf]
    exact ⟨v,hv,rfl⟩
  · intro hu
    obtain ⟨hu,hq⟩ := (axes_iff u).mp hu
    rw [← hf] at hu
    obtain ⟨v,hv,rfl⟩ := hu
    exact ⟨v,(axes_iff v).mpr ⟨hv,(iso v).symm.trans hq⟩,rfl⟩

/-- The parity condition can be read off from squared length. Thus every
integral orthogonal change of coordinates preserves D₃, including every
signed permutation. -/
theorem parity_iff (v : Triple) : D3 v ↔ Even (fccQ v) := by
  refine ⟨fcc_even v, ?_⟩
  have odd : ∀ n : ℤ, Even (n^2 - n) := by
    intro n
    rcases Int.even_or_odd n with ⟨m,rfl⟩ | ⟨m,rfl⟩
    · exact ⟨2*m^2 - m, by ring⟩
    · exact ⟨2*m^2 + m, by ring⟩
  rintro ⟨r,hr⟩
  obtain ⟨p,hp⟩ := odd v.1
  obtain ⟨q,hq⟩ := odd v.2.1
  obtain ⟨t,ht⟩ := odd v.2.2
  unfold fccQ at hr
  unfold D3
  omega

theorem integral_symmetry (f : Triple → Triple) (hf : Function.Surjective f)
    (iso : ∀ v, fccQ (f v) = fccQ v) :
    f '' {v | D3 v} = {v | D3 v} := by
  have mem (v : Triple) : D3 (f v) ↔ D3 v := by rw [parity_iff,iso,← parity_iff]
  ext u
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact (mem v).mpr hv
  · intro hu
    obtain ⟨v,rfl⟩ := hf u
    exact ⟨v,(mem v).mp hu,rfl⟩

/-- Sufficiency in coordinates. An isometry of squared lengths that
acts through a surjection on the scaled integer grid preserves L₃. -/
theorem grid_symmetry (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (g : Triple → Triple)
    (iso : ∀ v, sq3 (f v) = sq3 v) (onto : Function.Surjective g)
    (coordAct : ∀ v, f (L3 v) = L3 (g v)) : f '' cubicLattice = cubicLattice := by
  have q (v : Triple) : fccQ (g v) = fccQ v := by
    have h := iso (L3 v)
    rw [coordAct, L3_length, L3_length] at h
    have hh := mul_left_cancel₀ (sq_pos_of_pos a3_pos).ne' h
    exact_mod_cast hh
  have comm : f ∘ L3 = L3 ∘ g := funext coordAct
  unfold cubicLattice
  rw [Set.image_image]
  change (f ∘ L3) '' {v | D3 v} = _
  rw [comm, Set.image_comp, integral_symmetry g onto q]

end
end CrystalLean.Lattices
