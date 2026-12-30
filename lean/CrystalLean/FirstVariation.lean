module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The finite cubic shell case of Lemma 22.2

Every vector in a finite shell is counted. A shell may be any finite
collection of nonzero triples closed under two coordinate reflections and
one cyclic permutation. Radii may differ, so unions of full shells are
included. This proves the trace formula and stationarity for finite
truncations. The interchange of differentiation and an infinite lattice
sum, and the triangular lattice case, remain separate obligations.
-/
namespace CrystalLean.FirstVariation

structure Vec where
  x : ℝ
  y : ℝ
  z : ℝ

/-- Arbitrary real matrix, stored row by row. -/
structure Mat where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  g : ℝ
  h : ℝ
  i : ℝ

noncomputable section

def Vec.sq (v : Vec) := v.x ^ 2 + v.y ^ 2 + v.z ^ 2
def X (v : Vec) : Vec := ⟨-v.x, v.y, v.z⟩
def Y (v : Vec) : Vec := ⟨v.x, -v.y, v.z⟩
def R (v : Vec) : Vec := ⟨v.y, v.z, v.x⟩

def Mat.tr (B : Mat) : ℝ := B.a + B.e + B.i
def Mat.act (B : Mat) (v : Vec) : Vec :=
  ⟨B.a * v.x + B.b * v.y + B.c * v.z,
   B.d * v.x + B.e * v.y + B.f * v.z,
   B.g * v.x + B.h * v.y + B.i * v.z⟩

def Mat.quad (B : Mat) (v : Vec) : ℝ :=
  v.x * (B.act v).x + v.y * (B.act v).y + v.z * (B.act v).z

structure Cubic (C : Finset Vec) : Prop where
  pos : ∀ v ∈ C, 0 < v.sq
  x : ∀ v ∈ C, X v ∈ C
  y : ∀ v ∈ C, Y v ∈ C
  rot : ∀ v ∈ C, R v ∈ C

variable {C : Finset Vec}

private theorem sum_X (H : Cubic C) (f : Vec → ℝ) :
    (∑ v ∈ C, f (X v)) = ∑ v ∈ C, f v :=
  Finset.sum_bij' (fun v _ => X v) (fun v _ => X v) H.x H.x
    (by intros; simp [X]) (by intros; simp [X]) (fun _ _ => rfl)

private theorem sum_Y (H : Cubic C) (f : Vec → ℝ) :
    (∑ v ∈ C, f (Y v)) = ∑ v ∈ C, f v :=
  Finset.sum_bij' (fun v _ => Y v) (fun v _ => Y v) H.y H.y
    (by intros; simp [Y]) (by intros; simp [Y]) (fun _ _ => rfl)

private theorem sum_R (H : Cubic C) (f : Vec → ℝ) :
    (∑ v ∈ C, f (R v)) = ∑ v ∈ C, f v :=
  Finset.sum_bij' (fun v _ => R v) (fun v _ => R (R v)) H.rot
    (fun v hv => H.rot _ (H.rot v hv)) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

private theorem sq_X (v : Vec) : (X v).sq = v.sq := by simp [X, Vec.sq]
private theorem sq_Y (v : Vec) : (Y v).sq = v.sq := by simp [Y, Vec.sq]
private theorem sq_R (v : Vec) : (R v).sq = v.sq := by unfold Vec.sq R; dsimp; ring

def Mat.diagQuad (B : Mat) (v : Vec) : ℝ :=
  B.a * v.x^2 + B.e * v.y^2 + B.i * v.z^2

private theorem diag_sum (H : Cubic C) (B : Mat) (w : ℝ → ℝ) :
    (∑ v ∈ C, w v.sq * B.quad v) = ∑ v ∈ C, w v.sq * B.diagQuad v := by
  let f (v : Vec) := w v.sq * B.quad v
  have eq : ∀ v, f v + f (X v) + f (Y v) + f (X (Y v)) = 4 * (w v.sq * B.diagQuad v) := by
    intro v
    simp only [f, sq_X, sq_Y]
    simp only [Mat.quad, Mat.act, Mat.diagQuad, X, Y]
    ring
  have hs := Finset.sum_congr (rfl : C = C) (fun v _ => eq v)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have hxy : (∑ v ∈ C, f (X (Y v))) = ∑ v ∈ C, f v :=
    (sum_Y H (fun v => f (X v))).trans (sum_X H f)
  rw [hxy, sum_X H f, sum_Y H f] at hs
  change (∑ v ∈ C, f v) = _
  linarith only [hs]

/-- Exact isotropy of the weighted second moment for arbitrary radial weights. -/
theorem shell_trace (H : Cubic C) (B : Mat) (w : ℝ → ℝ) :
    (∑ v ∈ C, w v.sq * B.quad v) = B.tr / 3 * ∑ v ∈ C, w v.sq * v.sq := by
  rw [diag_sum H B w]
  let f (v : Vec) := w v.sq * B.diagQuad v
  have eq : ∀ v, f v + f (R v) + f (R (R v)) = B.tr * (w v.sq * v.sq) := by
    intro v
    simp only [f, sq_R]
    simp only [Mat.diagQuad, R, Mat.tr, Vec.sq]
    ring
  have hs := Finset.sum_congr (rfl : C = C) (fun v _ => eq v)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have hrr : (∑ v ∈ C, f (R (R v))) = ∑ v ∈ C, f v :=
    (sum_R H (fun v => f (R v))).trans (sum_R H f)
  rw [hrr, sum_R H f] at hs
  change (∑ v ∈ C, f v) = _
  linarith only [hs]

/-- The vector (I+tB)v. -/
def move (B : Mat) (v : Vec) (t : ℝ) : Vec :=
  ⟨v.x + t * (B.act v).x, v.y + t * (B.act v).y, v.z + t * (B.act v).z⟩

def energy (C : Finset Vec) (s : ℝ) (B : Mat) (t : ℝ) : ℝ :=
  ∑ v ∈ C, (move B v t).sq ^ (-s / 2)

private theorem single_square (x y : ℝ) :
    HasDerivAt (fun t : ℝ => (x + t * y)^2) (2 * x * y) 0 := by
  have h : HasDerivAt (fun t : ℝ => x + t * y) y 0 := by
    simpa only [zero_add, one_mul] using! (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id' (0:ℝ)).mul_const y)
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_mul, add_zero] using! h.pow 2

theorem single_variation (s : ℝ) (B : Mat) (v : Vec) (hv : 0 < v.sq) :
    HasDerivAt (fun t => (move B v t).sq ^ (-s / 2))
      ((-s * v.sq ^ (-s / 2 - 1)) * B.quad v) 0 := by
  have h : HasDerivAt (fun t => (move B v t).sq) (2 * B.quad v) 0 := by
    have hh := ((single_square v.x (B.act v).x).add
      (single_square v.y (B.act v).y)).add (single_square v.z (B.act v).z)
    convert hh using 1
    · rfl
    unfold Mat.quad
    ring
  have h0 : move B v 0 = v := by simp [move]
  have h' := h.rpow_const (p := -s / 2) (Or.inl (by rw [h0]; exact hv.ne'))
  rw [h0] at h'
  convert h' using 1
  ring

theorem pressure (H : Cubic C) (s : ℝ) (B : Mat) :
    HasDerivAt (energy C s B) (-(s * energy C s B 0 / 3) * B.tr) 0 := by
  have h := HasDerivAt.fun_sum (u := C) (fun v hv => single_variation s B v (H.pos v hv))
  have h' := shell_trace H B (fun x => -s * x ^ (-s / 2 - 1))
  have eq : (∑ v ∈ C, -s * v.sq ^ (-s / 2 - 1) * v.sq) =
      -s * energy C s B 0 := by
    unfold energy
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro v hv
    have h0 : move B v 0 = v := by simp [move]
    rw [h0, mul_assoc, Real.rpow_sub_one (H.pos v hv).ne', div_mul_cancel₀ _ (H.pos v hv).ne']
  change HasDerivAt (energy C s B)
    (∑ v ∈ C, -s * v.sq ^ (-s / 2 - 1) * B.quad v) 0 at h
  rw [h', eq] at h
  convert h using 1
  ring

/-- Direct coordinate determinant of I+tB. -/
def detPath (B : Mat) (t : ℝ) : ℝ :=
  (1+t*B.a) * ((1+t*B.e)*(1+t*B.i) - (t*B.f)*(t*B.h)) -
  t*B.b * ((t*B.d)*(1+t*B.i) - (t*B.f)*(t*B.g)) +
  t*B.c * ((t*B.d)*(t*B.h) - (1+t*B.e)*(t*B.g))

theorem detPath_zero (B : Mat) : detPath B 0 = 1 := by simp [detPath]

theorem det_variation (B : Mat) : HasDerivAt (detPath B) B.tr 0 := by
  let m := B.a*B.e + B.a*B.i + B.e*B.i - B.b*B.d - B.c*B.g - B.f*B.h
  let q := B.a * (B.e * B.i - B.f * B.h) - B.b * (B.d * B.i - B.f * B.g) +
    B.c * (B.d * B.h - B.e * B.g)
  have h := hasDerivAt_id' (0 : ℝ)
  have ht := (((hasDerivAt_const (0:ℝ) (1:ℝ)).add (h.mul_const B.tr)).add
    ((h.pow 2).mul_const m)).add ((h.pow 3).mul_const q)
  convert ht using 1
  · ext t
    simp only [Pi.add_apply, Pi.pow_apply, detPath, Mat.tr, m, q]
    ring
  · norm_num

/-- Second assertion of Lemma 22.2 on any finite cubic shell or union. -/
theorem stationary (H : Cubic C) (s : ℝ) (B : Mat) :
    HasDerivAt (fun t => detPath B t ^ (s / 3) * energy C s B t) 0 0 := by
  have hd := (det_variation B).rpow_const (p := s / 3)
    (Or.inl (by rw [detPath_zero]; norm_num))
  have h := hd.mul (pressure H s B)
  rw [detPath_zero, Real.one_rpow, Real.one_rpow] at h
  convert h using 1
  ring

/-- Squared length k in the integer lattice D₃, scaled by any a > 0.
This permits the contact and the covolume-one normalizations. -/
def FCCShell (a : ℝ) (k : ℤ) (v : Vec) : Prop :=
  ∃ x y z : ℤ, Even (x + y + z) ∧ x^2 + y^2 + z^2 = k ∧
    v = ⟨a * x, a * y, a * z⟩

/-- When a finite set lists precisely the given FCC shell, it satisfies
all symmetry conditions needed for the derivative calculation. -/
theorem fcc_cubic {a : ℝ} {k : ℤ} (ha : 0 < a) (hk : 0 < k)
    (shell : ∀ v, v ∈ C ↔ FCCShell a k v) : Cubic C := by
  constructor
  · intro v hv
    obtain ⟨x,y,z,_,h,rfl⟩ := (shell v).mp hv
    have hh : 0 < (x:ℝ)^2 + (y:ℝ)^2 + (z:ℝ)^2 := by
      exact_mod_cast (show 0 < x^2 + y^2 + z^2 by omega)
    simp only [Vec.sq]
    linarith only [mul_pos (sq_pos_of_pos ha) hh]
  · intro v hv
    obtain ⟨x,y,z,⟨n,hn⟩,h,rfl⟩ := (shell v).mp hv
    refine (shell _).mpr ⟨-x,y,z,⟨n-x,by omega⟩,by simpa using h,?_⟩
    simp [X]
  · intro v hv
    obtain ⟨x,y,z,⟨n,hn⟩,h,rfl⟩ := (shell v).mp hv
    refine (shell _).mpr ⟨x,-y,z,⟨n-y,by omega⟩,by simpa using h,?_⟩
    simp [Y]
  · intro v hv
    obtain ⟨x,y,z,⟨n,hn⟩,h,rfl⟩ := (shell v).mp hv
    exact (shell _).mpr ⟨y,z,x,⟨n,by omega⟩,by linarith only [h],rfl⟩

private theorem integer_shell_bound {x k : ℤ} (hb : x^2 ≤ k) :
    x ∈ Finset.Icc (-k) k := by
  rw [Finset.mem_Icc]
  rcases lt_trichotomy x 0 with h | h | h
  · have hh : 0 ≤ x * (x+1) := mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    constructor <;> nlinarith
  · subst x
    constructor <;> nlinarith
  · have hh : 0 ≤ x * (x-1) := mul_nonneg (by omega) (by omega)
    constructor <;> nlinarith

/-- Construct a finite list without repetition of all points in an FCC shell. -/
theorem finite_shell (a : ℝ) (k : ℤ) :
    ∃ C : Finset Vec, ∀ v, v ∈ C ↔ FCCShell a k v := by
  classical
  let I := Finset.Icc (-k) k
  let box := I.product (I.product I)
  let embed (r : ℤ × ℤ × ℤ) : Vec := ⟨a * r.1, a * r.2.1, a * r.2.2⟩
  refine ⟨(box.image embed).filter (FCCShell a k), ?_⟩
  intro v
  rw [Finset.mem_filter]
  refine ⟨And.right, fun hv => ⟨?_,hv⟩⟩
  obtain ⟨x,y,z,_,h,rfl⟩ := hv
  refine Finset.mem_image.mpr ⟨(x,y,z),?_,rfl⟩
  exact Finset.mem_product.mpr ⟨
    integer_shell_bound (x := x) (k := k) (by nlinarith [sq_nonneg y, sq_nonneg z]),
    Finset.mem_product.mpr ⟨
      integer_shell_bound (x := y) (k := k) (by nlinarith [sq_nonneg x, sq_nonneg z]),
      integer_shell_bound (x := z) (k := k) (by nlinarith [sq_nonneg x, sq_nonneg y])⟩⟩

/-- Lemma 22.2 on every single positive shell of scaled D₃. -/
theorem fcc_variation {a : ℝ} {k : ℤ} (ha : 0 < a) (hk : 0 < k) :
    ∃ C : Finset Vec, (∀ v, v ∈ C ↔ FCCShell a k v) ∧ ∀ (s : ℝ) (B : Mat),
      HasDerivAt (energy C s B) (-(s * energy C s B 0 / 3) * B.tr) 0 ∧
      HasDerivAt (fun t => detPath B t ^ (s / 3) * energy C s B t) 0 0 := by
  obtain ⟨C,hC⟩ := finite_shell a k
  have H := fcc_cubic ha hk hC
  exact ⟨C,hC,fun s B => ⟨pressure H s B, stationary H s B⟩⟩

end
end CrystalLean.FirstVariation
