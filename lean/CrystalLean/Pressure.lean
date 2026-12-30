module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Pressure correction in the three-dimensional estimates

Source: sections/part6i.tex, proof of Corollary 38.4, steps 2–3, and
sections/part6n.tex, proposition labelled prop:p3-affine.
Counts are represented by real numbers, so the estimates also apply to the
casts of natural counts. Energies count ordered pairs in §38 and half rows in §42.

The editing estimates take as inputs the cost per deletion and per insertion.
Their geometric justification (nearest kept point, packing and covering), the
construction of the net and the Γ-limit are outside these lemmas.
-/

namespace CrystalLean.Pressure

/-- The uniform per-edit credit in (38.2). -/
noncomputable def credit (Z p : ℝ) : ℝ := min 1 ((Z + p) / 2)

theorem credit_pos {Z p : ℝ} (h : 0 < Z + p) : 0 < credit Z p :=
  lt_min zero_lt_one (half_pos h)

/-- Both lower bounds in (38.2). X, X₀ and Y denote the three scalar energies
in units of the original spacing. M is the repaired count, d deletions, a additions. -/
theorem edit_bounds {X X₀ Y N M d a Z p : ℝ}
    (hd : 0 ≤ d) (ha : 0 ≤ a) (count : M = N - d + a)
    (del : X₀ + (Z + p + 1) * d ≤ X)
    (ins : Y ≤ X₀ + (Z + p) / 2 * a) :
    (Y - M * Z + p * (N - M) + d + (Z + p) / 2 * a ≤ X - N * Z) ∧
    (Y - M * Z + p * (N - M) + credit Z p * (d + a) ≤
      Y - M * Z + p * (N - M) + d + (Z + p) / 2 * a) := by
  constructor
  · rw [count]
    linarith only [del, ins]
  · have hd' := mul_le_mul_of_nonneg_right (show credit Z p ≤ 1 from min_le_left _ _) hd
    have ha' := mul_le_mul_of_nonneg_right (show credit Z p ≤ (Z + p) / 2 from min_le_right _ _) ha
    linarith only [hd', ha']

/-- The tangent-plane remainder for the change of particle count. -/
noncomputable def remainder (u s : ℝ) : ℝ :=
  u ^ (1 + s / 3) - 1 - (1 + s / 3) * (u - 1)

theorem remainder_nonneg {u s : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s) :
    0 ≤ remainder u s := by
  have h := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ u - 1 by linarith) (show 1 ≤ 1 + s / 3 by linarith)
  rw [show 1 + (u - 1) = u by ring] at h
  unfold remainder
  linarith only [h]

/-- Strictness is independent of any model for the interparticle energy. -/
theorem remainder_pos {u s : ℝ} (hu : 0 ≤ u) (hs : 0 < s) (hne : u ≠ 1) :
    0 < remainder u s := by
  have h := one_add_mul_self_lt_rpow_one_add
    (show -1 ≤ u - 1 by linarith) (sub_ne_zero.mpr hne) (show 1 < 1 + s / 3 by linarith)
  rw [show 1 + (u - 1) = u by ring] at h
  unfold remainder
  linarith only [h]

/-- Exact pressure cancellation (38.3), with R the repaired energy at its own count. -/
theorem rescale_identity {u N M : ℝ} (hu : 0 < u) (count : M = u * N)
    (s Z R : ℝ) :
    u ^ (s / 3) * R - M * Z + s * Z / 3 * (N - M) =
      u ^ (s / 3) * (R - M * Z) + N * Z * remainder u s := by
  unfold remainder
  rw [Real.rpow_add hu, Real.rpow_one, count]
  ring

/-- Conversion from the old spacing h to h times u^(-1/3). -/
theorem spacing_identity {u : ℝ} (hu : 0 < u) (s h : ℝ) :
    u ^ ((s + 2) / 3) * (h * u ^ (-(1 : ℝ) / 3)) ^ 2 = h ^ 2 * u ^ (s / 3) := by
  rw [mul_pow, ← Real.rpow_mul_natCast hu.le]
  calc
    _ = h ^ 2 * (u ^ ((s + 2) / 3) * u ^ ((-(1 : ℝ) / 3) * (↑(2 : ℕ) : ℝ))) := by ring
    _ = _ := by
      rw [← Real.rpow_add hu,
        show (s + 2) / 3 + (-(1 : ℝ) / 3) * (↑(2 : ℕ) : ℝ) = s / 3 by push_cast; ring]

/-- The full scalar estimate (38.4), instantiated with the actual power law
for the spacing. R is E_{h'}(Y). The rescaling of each energy term is built
into the insertion bound. No bounded-excess hypothesis is needed. -/
theorem scaled_edit_bound {X X₀ R N M d a Z s h u : ℝ}
    (hd : 0 ≤ d) (ha : 0 ≤ a) (count : M = N - d + a) (ratio : M = u * N)
    (hN : 0 ≤ N) (hZ : 0 ≤ Z) (hs : 0 ≤ s) (hu : 0 < u)
    (del : X₀ + (Z + s * Z / 3 + 1) * d ≤ X)
    (ins : u ^ (s / 3) * R ≤ X₀ + (Z + s * Z / 3) / 2 * a) :
    u ^ ((s + 2) / 3) * ((h * u ^ (-(1 : ℝ) / 3)) ^ 2 * (R - M * Z)) +
      credit Z (s * Z / 3) * h ^ 2 * (d + a) ≤ h ^ 2 * (X - N * Z) := by
  obtain ⟨e₁,e₂⟩ := edit_bounds hd ha count del ins
  have e := e₂.trans e₁
  rw [rescale_identity hu ratio s Z R] at e
  have pos := mul_nonneg (mul_nonneg hN hZ) (remainder_nonneg hu.le hs)
  have h₁ := mul_le_mul_of_nonneg_left e (sq_nonneg h)
  have h₂ := mul_nonneg (sq_nonneg h) pos
  rw [← mul_assoc (u ^ ((s + 2) / 3)), spacing_identity hu]
  linarith only [h₁,h₂]

/-- Applying the net lower bound to (38.4) controls edits and total charge
simultaneously. Here A is the original excess, r = u^(s/3), Q = ∑qᵢ, and
B is the additive error in units of the repaired spacing. -/
theorem edit_charge_budget {r A R g J c Q B : ℝ}
    (hr : 0 ≤ r) (edit : r * R + g * J ≤ A) (net : c * Q - B ≤ R) :
    g * J + r * c * Q ≤ A + r * B := by
  linarith only [edit, mul_le_mul_of_nonneg_left net hr]

/-! ## Affine deformations (prop:p3-affine)

The contact bound below is for arbitrary real exponents. It uses a rational
bound on the exponential instead of integrating the derivative. -/

/-- The exponential estimate for the positive branch, with 2+x in the
denominator, which is slightly stronger than the 2(1+x) needed here. -/
theorem exp_contact {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 / (2 + x) ≤ Real.exp (-x) - 1 + x := by
  have h : 2 - x ≤ Real.exp (-x) * (2 + x) := by
    by_cases hlt : x < 2
    · have hb := (le_div_iff₀ (show 0 < 2 - x by linarith)).mp
        (Real.exp_le_two_add_div_two_sub hx hlt)
      rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _), mul_comm]
      exact hb
    · exact le_trans (by linarith : 2 - x ≤ 0) (by positivity)
  rw [div_le_iff₀ (by positivity : 0 < 2 + x)]
  linarith only [h]

/-- Step 3, one contact. -/
theorem contact {s d : ℝ} (hs : 0 ≤ s) (hd : |d| ≤ 1 / 100) :
    (s ^ 2 * d ^ 2) / (2 * (1 + s / 100)) ≤ (1 + d) ^ (-s) - 1 + s * d := by
  obtain ⟨hd₁,hd₂⟩ := abs_le.mp hd
  have hpos : 0 < 1 + d := by linarith
  have e : Real.exp (-(s * d)) ≤ (1 + d) ^ (-s) := by
    rw [Real.rpow_def_of_pos hpos, Real.exp_le_exp]
    have hl : Real.log (1 + d) ≤ d := by linarith [Real.log_le_sub_one_of_pos hpos]
    linarith only [mul_le_mul_of_nonneg_left hl hs]
  rw [← mul_pow]
  rcases le_total (s * d) 0 with hn | hp
  · have b := Real.quadratic_le_exp_of_nonneg (neg_nonneg.mpr hn)
    calc
      _ ≤ (s * d) ^ 2 / 2 := by
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
      _ ≤ _ := by linarith only [b,e]
  · have hx : s * d ≤ s / 100 := by
      linarith only [mul_le_mul_of_nonneg_left hd₂ hs]
    calc
      _ ≤ (s * d) ^ 2 / (2 + s * d) := by
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
      _ ≤ _ := by linarith only [exp_contact hp,e]

/-- Lower bound linear in s after fixing the threshold s ≥ 12. -/
theorem contact_uniform {s d : ℝ} (hs : 12 ≤ s) (hd : |d| ≤ 1 / 100) :
    (75 / 14) * s * d ^ 2 ≤ (1 + d) ^ (-s) - 1 + s * d := by
  have hs' : 0 ≤ s := by linarith
  refine le_trans ?_ (contact hs' hd)
  rw [le_div_iff₀ (by positivity : 0 < 2 * (1 + s / 100))]
  linarith only [mul_le_mul_of_nonneg_right hs (mul_nonneg hs' (sq_nonneg d))]

/-- Sum over the contacts. D and L denote the squared strains and the sum
of their longitudinal parts. H denotes the *squared* Frobenius norm. -/
theorem contact_sum {ι : Type*} (U : Finset ι) (d : ι → ℝ) {s L H : ℝ}
    (hs : 12 ≤ s) (hd : ∀ i ∈ U, |d i| ≤ 1 / 100)
    (hlin : (∑ i ∈ U, d i) ≤ L + 100 / 99 * H) :
    (75 / 14) * s * (∑ i ∈ U, d i ^ 2) - s * L - (100 / 99) * s * H ≤
      ∑ i ∈ U, ((1 + d i) ^ (-s) - 1) := by
  have h := Finset.sum_le_sum (s := U) (fun i hi => contact_uniform hs (hd i hi))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  linarith only [h, mul_le_mul_of_nonneg_left hlin (show 0 ≤ s by linarith)]

/-- Step 4, the coercive lower bound using the actual contact sum.
The hypotheses are the strain bounds of step 1 and the two non-contact
estimates of step 3, including the first-variation identity. Y is the change
in half-row from the other vectors, P the volume correction, T the trace.
This does not establish the bounds on those two terms for an infinite lattice. -/
theorem affine_lower {ι : Type*} (U : Finset ι) (d : ι → ℝ) {s L H e T Y P : ℝ}
    (hs : 12 ≤ s) (hH : 0 ≤ H) (hd : ∀ i ∈ U, |d i| ≤ 1 / 100)
    (hlin : (∑ i ∈ U, d i) ≤ L + 100 / 99 * H)
    (strain : 12 / 25 * H ≤ ∑ i ∈ U, d i ^ 2)
    (other : -(s / 3 * e * T) + s * L - 7 / 72 * s * H ≤ Y)
    (press : s / 3 * e * T - 37 / 36 * (101 / 100) * s * H ≤ P) :
    s / 5 * (∑ i ∈ U, d i ^ 2) ≤ (∑ i ∈ U, ((1 + d i) ^ (-s) - 1)) + Y + P := by
  have hs' : 0 ≤ s := by linarith
  linarith only [contact_sum U d hs hd hlin, other, press,
    mul_le_mul_of_nonneg_left strain hs', mul_nonneg hs' hH]

/-- Step 5 after the Taylor estimate for the full half-row and the upper
determinant bound. X denotes the row increment and D the sum of d². -/
theorem affine_upper {s H e T X P D : ℝ}
    (hs : 12 ≤ s) (hH : 0 ≤ H) (he : 0 ≤ e) (strain : 12 / 25 * H ≤ D)
    (row : X ≤ -(s / 3 * e * T) +
      (1 / 2) * s * (s+1) * (100 / 99 : ℝ) ^ (s+2) * e * H)
    (press : P ≤ s / 3 * e * T + s / 3 * e * (101 / 100) * H) :
    X + P ≤ 25 / 12 * e * (s * (s+1) * (100 / 99 : ℝ) ^ (s+2) + s) * D := by
  have hs' : 0 ≤ s := by linarith
  have hQ : 0 ≤ s * (s+1) * (100 / 99 : ℝ) ^ (s+2) := by positivity
  linarith only [row, press, mul_le_mul_of_nonneg_left strain
    (mul_nonneg he (add_nonneg hQ hs')), mul_nonneg (mul_nonneg he hQ) hH,
    mul_nonneg (mul_nonneg he hs') hH]

/-! ## The six FCC strains in coordinates

The matrix S has diagonal x, y, z and off-diagonal entries a = S₁₂,
b = S₁₃, c = S₂₃. Coordinates are in the reference lattice axes.
Each antipodal pair is represented by (eᵢ ± eⱼ)/√2 with i < j.
-/

structure Strain where
  x : ℝ
  y : ℝ
  z : ℝ
  a : ℝ
  b : ℝ
  c : ℝ

namespace Strain
noncomputable section

def sizeSq (S : Strain) : ℝ :=
  S.x ^ 2 + S.y ^ 2 + S.z ^ 2 + 2 * (S.a ^ 2 + S.b ^ 2 + S.c ^ 2)

def tr (S : Strain) : ℝ := S.x + S.y + S.z

/-- Expansion of (u⋅Su, |Su|²) in the local order of two chosen axes
and the remaining axis. Sign changes in a and c select the minus contact. -/
def face (x y a b c : ℝ) : ℝ × ℝ :=
  ((x + y) / 2 + a, ((x+a)^2 + (y+a)^2 + (b+c)^2) / 2)

def faces (S : Strain) : Fin 6 → ℝ × ℝ :=
  ![face S.x S.y S.a S.b S.c, face S.x S.y (-S.a) S.b (-S.c),
    face S.x S.z S.b S.a S.c, face S.x S.z (-S.b) S.a (-S.c),
    face S.y S.z S.c S.a S.b, face S.y S.z (-S.c) S.a (-S.b)]

def lin (S : Strain) (i : Fin 6) : ℝ := (S.faces i).1
def mot (S : Strain) (i : Fin 6) : ℝ := (S.faces i).2

/-- Contact strain |(I + S)u| − 1 by the squared-length formula. -/
def d (S : Strain) (i : Fin 6) : ℝ := Real.sqrt (1 + 2 * S.lin i + S.mot i) - 1

theorem sizeSq_nonneg (S : Strain) : 0 ≤ S.sizeSq := by
  unfold sizeSq
  positivity

private theorem face_bounds (x y a b c H : ℝ)
    (h : x^2 + y^2 + 2 * (a^2 + b^2 + c^2) ≤ H) :
    (face x y a b c).1 ^ 2 ≤ (face x y a b c).2 ∧ (face x y a b c).2 ≤ H := by
  simp only [face]
  constructor
  · linarith only [sq_nonneg (x-y), sq_nonneg (b+c)]
  · linarith only [h, sq_nonneg (x-a), sq_nonneg (y-a), sq_nonneg (b-c),
      sq_nonneg b, sq_nonneg c]

theorem contact_bounds (S : Strain) (i : Fin 6) :
    (S.lin i) ^ 2 ≤ S.mot i ∧ S.mot i ≤ S.sizeSq := by
  fin_cases i
  · exact face_bounds S.x S.y S.a S.b S.c S.sizeSq
      (by unfold sizeSq; linarith only [sq_nonneg S.z])
  · exact face_bounds S.x S.y (-S.a) S.b (-S.c) S.sizeSq
      (by unfold sizeSq; linarith only [sq_nonneg S.z])
  · exact face_bounds S.x S.z S.b S.a S.c S.sizeSq
      (by unfold sizeSq; linarith only [sq_nonneg S.y])
  · exact face_bounds S.x S.z (-S.b) S.a (-S.c) S.sizeSq
      (by unfold sizeSq; linarith only [sq_nonneg S.y])
  · exact face_bounds S.y S.z S.c S.a S.b S.sizeSq
      (by unfold sizeSq; linarith only [sq_nonneg S.x])
  · exact face_bounds S.y S.z (-S.c) S.a (-S.b) S.sizeSq
      (by unfold sizeSq; linarith only [sq_nonneg S.x])

theorem first_moment (S : Strain) : (∑ i, S.lin i) = 2 * S.tr := by
  simp [Fin.sum_univ_succ, lin, faces, face, tr]
  ring

theorem motion_sum (S : Strain) : (∑ i, S.mot i) = 2 * S.sizeSq := by
  simp [Fin.sum_univ_succ, mot, faces, face, sizeSq]
  ring

theorem second_moment (S : Strain) :
    (∑ i, (S.lin i) ^ 2) = S.tr ^ 2 / 2 + S.sizeSq / 2 + (S.a^2 + S.b^2 + S.c^2) := by
  simp [Fin.sum_univ_succ, lin, faces, face, sizeSq, tr]
  ring

/-- A one-contact inequality retaining the transverse error q − p².
Summing it gives the stated 12/25 constant without a norm triangle estimate. -/
theorem distortion (S : Strain) (hS : S.sizeSq ≤ (1 / 100) ^ 2) (i : Fin 6) :
    |S.d i| ≤ 1 / 100 ∧ S.d i ^ 2 ≤ S.mot i ∧
    S.d i ≤ S.lin i + 50 / 99 * S.mot i ∧
    100 / 99 * S.lin i ^ 2 - 1 / 99 * S.mot i ≤ S.d i ^ 2 := by
  obtain ⟨h₁,h₂⟩ := S.contact_bounds i
  have b : |S.lin i| ≤ 1 / 100 :=
    (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/100)).mp
      (by rw [sq_abs]; exact h₁.trans (h₂.trans hS))
  have p := (abs_le.mp b).1
  have hp : (1 + S.lin i)^2 ≤ 1 + 2 * S.lin i + S.mot i := by linarith only [h₁]
  have hr := Real.sq_sqrt ((sq_nonneg _).trans hp)
  have lo : S.lin i ≤ S.d i := by
    have h := (sq_le_sq₀ (by linarith : 0 ≤ 1 + S.lin i) (Real.sqrt_nonneg _)).mp
      (hp.trans_eq hr.symm)
    unfold d
    linarith only [h]
  have heq : S.d i ^ 2 + 2 * S.d i = 2 * S.lin i + S.mot i := by
    unfold d
    linarith only [hr]
  have hi : S.d i ^ 2 ≤ S.mot i := by linarith only [heq,lo]
  have ab : |S.d i| ≤ 1 / 100 :=
    (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1 / 100)).mp
      (by rw [sq_abs]; exact hi.trans (h₂.trans hS))
  have q := mul_nonneg (sub_nonneg.mpr lo)
    (show 0 ≤ S.d i + S.lin i + 2 / 100 by linarith only [p,lo])
  refine ⟨ab, hi, ?_, ?_⟩
  · linarith only [heq,q,sq_nonneg (S.lin i)]
  · linarith only [heq,q]

/-- The affine proposition, step 1, equation p3-affine-d and linear error.
The only input is the Frobenius-size hypothesis on a symmetric strain. -/
theorem strain_bounds (S : Strain) (hS : S.sizeSq ≤ (1 / 100) ^ 2) :
    12 / 25 * S.sizeSq ≤ (∑ i, S.d i ^ 2) ∧
    (∑ i, S.d i ^ 2) ≤ 2 * S.sizeSq ∧
    (∑ i, S.d i) ≤ 2 * S.tr + 100 / 99 * S.sizeSq := by
  have lb := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (S.distortion hS i).2.2.2)
  have ub := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (S.distortion hS i).2.1)
  have linb := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (S.distortion hS i).2.2.1)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    S.second_moment, S.motion_sum] at lb
  rw [S.motion_sum] at ub
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, S.first_moment, S.motion_sum] at linb
  refine ⟨?_,ub,?_⟩
  · linarith only [lb, S.sizeSq_nonneg, sq_nonneg S.tr,
      sq_nonneg S.a, sq_nonneg S.b, sq_nonneg S.c]
  · linarith only [linb]

/-- Coordinate determinant of S. -/
def det (S : Strain) : ℝ :=
  S.x * (S.y * S.z - S.c * S.c) + S.a * (S.c * S.b - S.a * S.z) +
    S.b * (S.a * S.c - S.y * S.b)

/-- Coordinate determinant of I + S. -/
def volume (S : Strain) : ℝ :=
  (1 + S.x) * ((1 + S.y) * (1 + S.z) - S.c ^ 2) +
    S.a * (S.c * S.b - S.a * (1 + S.z)) + S.b * (S.a * S.c - (1 + S.y) * S.b)

theorem volume_identity (S : Strain) :
    S.volume - 1 - S.tr = (S.tr ^ 2 - S.sizeSq) / 2 + S.det := by
  unfold volume tr det sizeSq
  ring

/-- Lagrange's identity gives Hadamard's inequality in three coordinates. -/
private theorem triple_bound (x y z a b c p q r : ℝ) :
    (x * (b*r - c*q) + y * (c*p - a*r) + z * (a*q - b*p))^2 ≤
      (x^2 + y^2 + z^2) * ((a^2 + b^2 + c^2) * (p^2 + q^2 + r^2)) := by
  have hdot (u v w : ℝ) :
      (x * u + y * v + z * w)^2 ≤ (x^2 + y^2 + z^2) * (u^2 + v^2 + w^2) := by
    linarith only [sq_nonneg (x*v-y*u), sq_nonneg (y*w-z*v), sq_nonneg (z*u-x*w)]
  refine (hdot _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith only [sq_nonneg (a*p + b*q + c*r)]

/-- Step 3. The determinant estimate is proved via the three row norms,
without using a spectral decomposition. -/
theorem det_bound (S : Strain) (hS : S.sizeSq ≤ (1 / 100) ^ 2) :
    |S.det| ≤ S.sizeSq / 200 := by
  have h₁ : S.x^2 + S.a^2 + S.b^2 ≤ (1 / 100 : ℝ)^2 := by
    unfold sizeSq at hS
    linarith only [hS, sq_nonneg S.a, sq_nonneg S.b, sq_nonneg S.c,
      sq_nonneg S.y, sq_nonneg S.z]
  let v := S.a^2 + S.y^2 + S.c^2
  let w := S.b^2 + S.c^2 + S.z^2
  have h₂ : v * w ≤ (S.sizeSq / 2)^2 := by
    calc
      _ ≤ ((v + w) / 2)^2 := by linarith only [sq_nonneg (v - w)]
      _ ≤ _ := by
        apply (sq_le_sq₀ (by unfold v w; positivity) (div_nonneg S.sizeSq_nonneg (by norm_num : (0:ℝ) ≤ 2))).mpr
        unfold v w sizeSq
        linarith only [sq_nonneg S.x, sq_nonneg S.a, sq_nonneg S.b]
  apply (sq_le_sq₀ (abs_nonneg _) (div_nonneg S.sizeSq_nonneg (by norm_num : (0:ℝ) ≤ 200))).mp
  rw [sq_abs]
  calc
    S.det ^ 2 ≤ (S.x^2 + S.a^2 + S.b^2) * (v * w) :=
      triple_bound S.x S.a S.b S.a S.y S.c S.b S.c S.z
    _ ≤ (1 / 100 : ℝ)^2 * (S.sizeSq / 2)^2 :=
      mul_le_mul h₁ h₂ (by unfold v w; positivity) (by norm_num)
    _ = (S.sizeSq / 200)^2 := by ring

/-- Step 3 lower and step 5 upper pressure estimates. -/
theorem pressure_bounds (S : Strain) (hS : S.sizeSq ≤ (1 / 100) ^ 2)
    {s e : ℝ} (hs : 0 ≤ s) (he : 0 ≤ e) (he' : e ≤ 37 / 6) :
    s / 3 * e * S.tr - 37 / 36 * (101 / 100) * s * S.sizeSq ≤
      s / 3 * e * (S.volume - 1) ∧
    s / 3 * e * (S.volume - 1) ≤
      s / 3 * e * S.tr + s / 3 * e * (101 / 100) * S.sizeSq := by
  have ht : S.tr ^ 2 ≤ 3 * S.sizeSq := by
    unfold tr sizeSq
    linarith only [sq_nonneg (S.x - S.y), sq_nonneg (S.y - S.z), sq_nonneg (S.z - S.x),
      sq_nonneg S.a, sq_nonneg S.b, sq_nonneg S.c]
  obtain ⟨dl,du⟩ := abs_le.mp (S.det_bound hS)
  have ml : -(101 / 200) * S.sizeSq ≤ S.volume - 1 - S.tr := by
    linarith only [dl, S.volume_identity, sq_nonneg S.tr]
  have mu : S.volume - 1 - S.tr ≤ 101 / 100 * S.sizeSq := by
    linarith only [du, ht, S.volume_identity, S.sizeSq_nonneg]
  have mp : 0 ≤ s / 3 * e := by positivity
  constructor
  · linarith only [mul_le_mul_of_nonneg_left ml mp,
      mul_le_mul_of_nonneg_left he' (mul_nonneg hs S.sizeSq_nonneg)]
  · linarith only [mul_le_mul_of_nonneg_left mu mp]

/-- The affine excess in coordinates. Y is the half-row increment away
from the contacts. The pressure multiplier already includes cell volume. -/
def excess (S : Strain) (s e Y : ℝ) :=
  (∑ i, ((1 + S.d i) ^ (-s) - 1)) + Y + s / 3 * e * (S.volume - 1)

/-- The two-sided affine estimate conditional on the lattice-sum estimate
e ≤ 37/6 and the two row estimates. In particular, the non-contact tail,
its Hessian bounds, its first variation, and the upper Taylor estimate
for all sites remain external. No assumption on the size of the contact
strains, the volume correction or the final excess is made. -/
theorem coercivity (S : Strain) (hS : S.sizeSq ≤ (1 / 100) ^ 2)
    {s e Y : ℝ} (hs : 12 ≤ s) (he : 0 ≤ e) (he' : e ≤ 37 / 6)
    (other : -(s / 3 * e * S.tr) + s * (2 * S.tr) - 7 / 72 * s * S.sizeSq ≤ Y)
    (row : (∑ i, ((1 + S.d i) ^ (-s) - 1)) + Y ≤ -(s / 3 * e * S.tr)
      + (1 / 2) * s * (s + 1) * (100 / 99 : ℝ) ^ (s+2) * e * S.sizeSq) :
    s / 5 * (∑ i, S.d i ^ 2) ≤ S.excess s e Y ∧
    S.excess s e Y ≤ 25 / 12 * e * (s * (s+1) * (100 / 99 : ℝ) ^ (s+2) + s) *
      (∑ i, S.d i ^ 2) := by
  obtain ⟨lower, _, linear⟩ := S.strain_bounds hS
  obtain ⟨p₁,p₂⟩ := S.pressure_bounds hS (by linarith : 0 ≤ s) he he'
  exact ⟨affine_lower Finset.univ S.d hs S.sizeSq_nonneg
    (fun i _ => (S.distortion hS i).1) linear lower other p₁,
    affine_upper hs S.sizeSq_nonneg he lower row p₂⟩

end
end Strain
/-! ## Real-exponent lattice tail, step 2

The geometric input is the dyadic shell count in part6n.tex. Its first
two terms account for squared lengths 2 and 3. The series starts at radius
2 and uses ratio 2^(3−s). No enumeration or packing bound is assumed silently.
-/

noncomputable def packingTail (s : ℝ) : ℝ :=
   3 * (2 : ℝ) ^ (-s / 2) + 12 * (3 : ℝ) ^ (-s / 2)
    + 729 / 2 * (2 : ℝ) ^ (-s) * ∑' n : ℕ, ((2 : ℝ) ^ (3 - s)) ^ n

theorem dyadic_tail {s : ℝ} (hs : 12 ≤ s) :
    packingTail s ≤ 3 * (2 : ℝ) ^ (-s / 2) + 12 * (3 : ℝ) ^ (-s / 2)
      + 366 * (4 : ℝ) ^ (-s / 2) := by
  have hq : (2 : ℝ) ^ (3 - s) ≤ 1 / 512 := by
    calc
      _ ≤ (2 : ℝ) ^ (-(↑(9 : ℕ) : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast
        linarith
      _ = _ := by rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]; norm_num
  have hq₀ : 0 ≤ (2 : ℝ) ^ (3 - s) := by positivity
  have hq₁ : (2 : ℝ) ^ (3 - s) < 1 := by linarith
  have hb : (729 / 2 : ℝ) * (1 - (2 : ℝ) ^ (3 - s))⁻¹ ≤ 366 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (sub_pos.mpr hq₁)]
    linarith only [hq]
  have hfour : (4 : ℝ) ^ (-s / 2) = (2 : ℝ) ^ (-s) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by rw [Real.rpow_two]; norm_num,
      ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      show (2:ℝ) * (-s / 2) = -s by ring]
  unfold packingTail
  rw [tsum_geometric_of_lt_one hq₀ hq₁, hfour]
  linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ (2 : ℝ) ^ (-s) by positivity)]

private theorem weighted_term {a b s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a ^ 2 ≤ b) (hs : 12 ≤ s) :
    a ^ (s + 2) * b ^ (-s / 2) ≤ a ^ 2 * (a ^ 2 / b) ^ 6 := by
  have hmon := Real.rpow_le_rpow_of_exponent_ge
    (show 0 < a^2 / b by positivity) ((div_le_one hb).mpr h)
    (show (↑(6 : ℕ) : ℝ) ≤ s / 2 by push_cast; linarith)
  rw [Real.rpow_natCast] at hmon
  calc
    _ = a ^ 2 * (a ^ 2 / b) ^ (s / 2) := by
      have hx : (a ^ 2) ^ (s / 2) = a ^ s := by
        rw [← Real.rpow_two a, ← Real.rpow_mul ha.le, show (2:ℝ) * (s/2) = s by ring]
      rw [Real.div_rpow (sq_nonneg a) hb.le, hx, Real.rpow_add ha, Real.rpow_two,
        show -s/2 = -(s/2) by ring, Real.rpow_neg hb.le, div_eq_mul_inv (a ^ s)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmon (sq_nonneg a)

theorem weighted_tail {a s : ℝ} (ha : 0 < a) (h : a ^ 2 ≤ 2) (hs : 12 ≤ s) :
    a ^ (s + 2) * packingTail s ≤
      3 * (a ^ 2 * (a ^ 2 / 2) ^ 6) + 12 * (a ^ 2 * (a ^ 2 / 3) ^ 6)
      + 366 * (a ^ 2 * (a ^ 2 / 4) ^ 6) := by
  have h₀ := mul_le_mul_of_nonneg_left (dyadic_tail hs) (Real.rpow_pos_of_pos ha (s+2)).le
  have h₂ := weighted_term ha (by norm_num : (0:ℝ) < 2) h hs
  have h₃ := weighted_term ha (by norm_num : (0:ℝ) < 3) (by linarith) hs
  have h₄ := weighted_term ha (by norm_num : (0:ℝ) < 4) (by linarith) hs
  linarith only [h₀,h₂,h₃,h₄]

/-- Equation p3-affine-e, conditional only on the dyadic shell majorant. -/
theorem tail_estimate {s e : ℝ} (hs : 12 ≤ s) (count : e - 6 ≤ packingTail s) :
    e < 37 / 6 ∧ (100 / 99 : ℝ) ^ (s + 2) * (e - 6) < 7 / 36 := by
  have ub := weighted_tail (a := 1) (by norm_num) (by norm_num) hs
  have wb := weighted_tail (a := 100 / 99) (by norm_num) (by norm_num) hs
  rw [Real.one_rpow, one_mul] at ub
  constructor
  · linarith only [count, ub]
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left count (by positivity)) ?_
    exact lt_of_le_of_lt wb (by norm_num)

/-- Two-sided affine pressure inequality. The inputs are the half-row
dyadic counting estimate, the Taylor estimate for the non-contact vectors
and the Taylor estimate from above for the entire lattice. This statement
does not assert convergence of the lattice series or construct the polar
factor of a general deformation. -/
theorem Strain.affine_estimate (S : Strain) (hS : S.sizeSq ≤ (1 / 100) ^ 2)
    {s e Y : ℝ} (hs : 12 ≤ s) (he : 0 ≤ e) (count : e - 6 ≤ packingTail s)
    (other : -(s / 3 * e * S.tr) + s * (2 * S.tr)
      - s / 2 * (100 / 99 : ℝ) ^ (s+2) * (e - 6) * S.sizeSq ≤ Y)
    (row : (∑ i, ((1 + S.d i) ^ (-s) - 1)) + Y ≤ -(s / 3 * e * S.tr)
      + (1 / 2) * s * (s + 1) * (100 / 99 : ℝ) ^ (s+2) * e * S.sizeSq) :
    s / 5 * (∑ i, S.d i ^ 2) ≤ S.excess s e Y ∧
    S.excess s e Y ≤ 25 / 12 * e * (s * (s+1) * (100 / 99 : ℝ) ^ (s+2) + s) *
      (∑ i, S.d i ^ 2) := by
  obtain ⟨h₁,h₂⟩ := tail_estimate hs count
  refine S.coercivity hS hs he h₁.le ?_ row
  have hh := mul_nonneg (show 0 ≤ s by linarith) S.sizeSq_nonneg
  linarith only [mul_le_mul_of_nonneg_left h₂.le hh, other]

end CrystalLean.Pressure
