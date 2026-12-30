module

public import CrystalLean.FirstVariation
public import CrystalLean.Lattices
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

@[expose] public section

/-! # Absolute convergence in the FCC pressure calculation

Use nonzero integer triples of even sum, scaled as in §22.1. The
majorant below is the product of three convergent integer p-series.
-/
noncomputable section
namespace CrystalLean.Series
open CrystalLean.FirstVariation CrystalLean.Lattices

abbrev Site := {v : Triple // D3 v ∧ 0 < fccQ v}

def pos (w : Site) : Vec :=
  ⟨a3 * w.val.1, a3 * w.val.2.1, a3 * w.val.2.2⟩

theorem pos_sq (w : Site) : (pos w).sq = a3^2 * (fccQ w.val : ℝ) :=
  L3_length w.val

theorem positive (w : Site) : 0 < (pos w).sq := by
  rw [pos_sq]
  exact mul_pos (sq_pos_of_pos a3_pos) (by exact_mod_cast w.property.2)

def factor (p : ℝ) (i : ℤ) : ℝ := |(i:ℝ)| ^ (-p) + if i = 0 then 1 else 0

theorem factor_nn (p : ℝ) : 0 ≤ factor p := by
  intro i
  change 0 ≤ factor p i
  unfold factor
  split <;> positivity

theorem factor_sum {p : ℝ} (hp : 1 < p) : Summable (factor p) := by
  have h : Summable fun i : ℤ => if i = 0 then (1:ℝ) else 0 := by
    apply summable_of_ne_finset_zero (s := {0})
    simp
  exact (Real.summable_abs_int_rpow hp).add h

theorem bound_factor {r p : ℝ} (hr : 1 ≤ r) (hp : 0 < p) {i : ℤ}
    (hi : (i:ℝ)^2 ≤ r) : r ^ (-p/2) ≤ factor p i := by
  unfold factor
  by_cases he : i = 0
  · rw [ite_eq_left he]
    have h := Real.rpow_le_one_of_one_le_of_nonpos hr (show -p/2 ≤ 0 by linarith)
    exact h.trans (le_add_of_nonneg_left (by positivity))
  · rw [ite_eq_right he, add_zero]
    have hx : 0 < |(i:ℝ)| := abs_pos.mpr (by exact_mod_cast he)
    calc
      _ ≤ (|(i:ℝ)| ^ 2) ^ (-p/2) :=
        Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hx)
          (by rw [sq_abs]; exact hi) (by linarith)
      _ = _ := by
        rw [← Real.rpow_two, ← Real.rpow_mul hx.le, show 2 * (-p/2) = -p by ring]

theorem integer_majorant (p : ℝ) (hp : 0 < p) (v : Triple) (hv : 0 < fccQ v) :
    (fccQ v : ℝ) ^ (-(3*p)/2) ≤ factor p v.1 * (factor p v.2.1 * factor p v.2.2) := by
  have hr : 1 ≤ (fccQ v : ℝ) := by exact_mod_cast (show 1 ≤ fccQ v by omega)
  have he : (fccQ v : ℝ) = (v.1:ℝ)^2 + (v.2.1:ℝ)^2 + (v.2.2:ℝ)^2 := by
    unfold fccQ
    push_cast
    rfl
  have h₁ := bound_factor hr hp (i := v.1) (by nlinarith)
  have h₂ := bound_factor hr hp (i := v.2.1) (by nlinarith)
  have h₃ := bound_factor hr hp (i := v.2.2) (by nlinarith)
  have hp' : 0 < (fccQ v : ℝ) := by linarith
  rw [show -(3*p)/2 = -p/2 + (-p/2 + -p/2) by ring, Real.rpow_add hp', Real.rpow_add hp']
  exact mul_le_mul h₁ (mul_le_mul h₂ h₃ (by positivity) (factor_nn _ _))
    (by positivity) (factor_nn _ _)

theorem summable_FCC {s : ℝ} (hs : 3 < s) :
    Summable (fun w : Site => (pos w).sq ^ (-s/2)) := by
  have hp : 1 < s/3 := by linarith
  have h := factor_sum hp
  have hh := h.mul_of_nonneg h (factor_nn _) (factor_nn _)
  have h3 := h.mul_of_nonneg hh (factor_nn _) (fun t =>
    mul_nonneg (factor_nn _ t.1) (factor_nn _ t.2))
  have h4 := (h3.comp_injective (Subtype.val_injective (p := fun v => D3 v ∧ 0 < fccQ v))).mul_left
    ((a3 ^ 2) ^ (-s/2))
  refine Summable.of_nonneg_of_le (fun w => (Real.rpow_pos_of_pos (positive w) _).le) ?_ h4
  intro w
  rw [pos_sq, Real.mul_rpow (sq_nonneg _) (by exact_mod_cast w.property.2.le)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have ht := integer_majorant (s/3) (by linarith) w.val w.property.2
  rw [show 3 * (s/3) = s by ring] at ht
  exact ht


/-! The next bounds apply to arbitrary nonzero vectors. In particular no
lattice symmetry, spectral or small-deformation hypothesis on B is used. -/

/-- One plus the squared Frobenius norm. -/
def control (B : Mat) : ℝ :=
  1 + (B.a^2 + B.b^2 + B.c^2) + (B.d^2 + B.e^2 + B.f^2) + (B.g^2 + B.h^2 + B.i^2)

theorem control_one (B : Mat) : 1 ≤ control B := by
  unfold control
  linarith only [sq_nonneg B.a, sq_nonneg B.b, sq_nonneg B.c, sq_nonneg B.d,
    sq_nonneg B.e, sq_nonneg B.f, sq_nonneg B.g, sq_nonneg B.h, sq_nonneg B.i]

theorem control_pos (B : Mat) : 0 < control B := zero_lt_one.trans_le (control_one B)

private theorem row_bound (a b c : ℝ) (v : Vec) :
    (a*v.x + b*v.y + c*v.z)^2 ≤ (a^2+b^2+c^2) * v.sq := by
  unfold Vec.sq
  linarith only [sq_nonneg (a*v.y-b*v.x),sq_nonneg (b*v.z-c*v.y),sq_nonneg (c*v.x-a*v.z)]

theorem sq_nn (v : Vec) : 0 ≤ v.sq := by unfold Vec.sq; positivity

theorem act_bound (B : Mat) (v : Vec) :
    v.sq + (B.act v).sq ≤ control B * v.sq := by
  change v.sq + ((B.a*v.x+B.b*v.y+B.c*v.z)^2 + (B.d*v.x+B.e*v.y+B.f*v.z)^2 +
    (B.g*v.x+B.h*v.y+B.i*v.z)^2) ≤ _
  unfold control
  linarith only [row_bound B.a B.b B.c v, row_bound B.d B.e B.f v,
    row_bound B.g B.h B.i v]

theorem quad_bound (B : Mat) (v : Vec) : |B.quad v| ≤ control B * v.sq := by
  have h := act_bound B v
  have hn := mul_nonneg (control_pos B).le (sq_nn v)
  unfold Vec.sq at h hn
  unfold Mat.quad Vec.sq
  apply abs_le.mpr
  constructor
  · linarith only [h,hn,sq_nonneg (v.x + (B.act v).x),sq_nonneg (v.y + (B.act v).y),
      sq_nonneg (v.z + (B.act v).z)]
  · linarith only [h,hn,sq_nonneg (v.x - (B.act v).x),sq_nonneg (v.y - (B.act v).y),
      sq_nonneg (v.z - (B.act v).z)]

def radius (B : Mat) := 1 / (4 * control B)
def window (B : Mat) := Set.Ioo (-(radius B)) (radius B)

theorem in_window (B : Mat) : 0 ∈ window B := by
  have hk := control_pos B
  have h : 0 < radius B := by unfold radius; positivity
  exact ⟨neg_lt_zero.mpr h,h⟩

theorem squared_formula (B : Mat) (v : Vec) (t : ℝ) :
    (move B v t).sq = v.sq + t * (2 * B.quad v) + t ^ 2 * (B.act v).sq := by
  simp only [move,Vec.sq, Mat.quad]
  ring

theorem window_bound {B : Mat} {t : ℝ} (ht : t ∈ window B) : |t| * control B ≤ 1/4 := by
  have h : |t| < radius B := abs_lt.mpr ht
  unfold radius at h
  have hk := control_pos B
  rw [lt_div_iff₀ (by positivity : 0 < 4 * control B)] at h
  linarith only [h]

theorem moved_lower (B : Mat) (v : Vec) {t : ℝ} (ht : t ∈ window B) :
    (1/2) * v.sq ≤ (move B v t).sq := by
  have h : |t * B.quad v| ≤ 1/4 * v.sq := by
    rw [abs_mul]
    calc
      _ ≤ |t| * (control B * v.sq) := mul_le_mul_of_nonneg_left (quad_bound B v) (abs_nonneg _)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (window_bound ht) (sq_nn v)
  rw [squared_formula]
  linarith only [(abs_le.mp h).1, mul_nonneg (sq_nonneg t) (sq_nn (B.act v))]

def changeSq (B : Mat) (v : Vec) (t : ℝ) : ℝ := 2 * B.quad v + 2 * t * (B.act v).sq

theorem change_bound (B : Mat) (v : Vec) {t : ℝ} (ht : t ∈ window B) :
    |changeSq B v t| ≤ 4 * control B * v.sq := by
  have he := mul_le_mul_of_nonneg_right (window_bound ht) (sq_nn v)
  have ha : (B.act v).sq ≤ control B * v.sq := by
    linarith only [act_bound B v, sq_nn v]
  have h : |t * (B.act v).sq| ≤ control B * v.sq := by
    rw [abs_mul,abs_of_nonneg (sq_nn _)]
    linarith only [mul_le_mul_of_nonneg_left ha (abs_nonneg t),he,
      mul_le_mul_of_nonneg_right (control_one B) (sq_nn v), sq_nn v]
  unfold changeSq
  obtain ⟨hl,hu⟩ := abs_le.mp h
  obtain ⟨h₁,h₂⟩ := abs_le.mp (quad_bound B v)
  exact abs_le.mpr ⟨by linarith only [hl,h₁],by linarith only [hu,h₂]⟩

def slope (s : ℝ) (B : Mat) (v : Vec) (t : ℝ) :=
  changeSq B v t * (-s/2) * (move B v t).sq ^ (-s/2 - 1)

def major (s : ℝ) (B : Mat) := (4 * control B) * |-s / 2| * (1/2 : ℝ) ^ (-s/2-1)

theorem slope_bound {s : ℝ} (hs : 0 < s) (B : Mat) (v : Vec) (hv : 0 < v.sq)
    {t : ℝ} (ht : t ∈ window B) :
    ‖slope s B v t‖ ≤ major s B * v.sq ^ (-s/2) := by
  have h := moved_lower B v ht
  have hl : 0 < (1/2) * v.sq := by positivity
  have hr := hl.trans_le h
  have hp := Real.rpow_le_rpow_of_nonpos hl h (show -s/2 - 1 ≤ 0 by linarith)
  unfold slope major
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hr _)]
  calc
    _ ≤ (4 * control B * v.sq) * |-s/2| * ((1/2) * v.sq) ^ (-s/2 - 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (change_bound B v ht) (abs_nonneg _))
        hp (Real.rpow_pos_of_pos hr _).le
        (mul_nonneg (le_trans (abs_nonneg _) (change_bound B v ht)) (abs_nonneg _))
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) hv.le, Real.rpow_sub_one hv.ne']
      calc
        _ = (4 * control B) * |-s / 2| * (1/2 : ℝ) ^ (-s/2-1) *
            (v.sq ^ (-s/2) / v.sq * v.sq) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hv.ne']

theorem varies {s : ℝ} (B : Mat) (v : Vec) (hv : 0 < v.sq)
    {t : ℝ} (ht : t ∈ window B) :
    HasDerivAt (fun u => (move B v u).sq ^ (-s/2)) (slope s B v t) t := by
  have hp : 0 < (move B v t).sq :=
    lt_of_lt_of_le (by positivity) (moved_lower B v ht)
  have h : HasDerivAt (fun u => (move B v u).sq) (changeSq B v t) t := by
    have idt := hasDerivAt_id' t
    have hd := ((hasDerivAt_const t v.sq).add (idt.mul_const (2 * B.quad v))).add
      ((idt.pow 2).mul_const (B.act v).sq)
    convert hd using 1
    · funext u
      exact squared_formula B v u
    · unfold changeSq
      norm_num
  exact h.rpow_const (Or.inl hp.ne')

theorem summable_slopes {s : ℝ} (hs : 3 < s) (B : Mat) {t : ℝ} (ht : t ∈ window B) :
    Summable (fun w : Site => slope s B (pos w) t) :=
  (Summable.of_norm_bounded ((summable_FCC hs).mul_left (major s B))
    fun w => slope_bound (by linarith : 0 < s) B (pos w) (positive w) ht)

def energy (s : ℝ) (B : Mat) (t : ℝ) := ∑' w : Site, (move B (pos w) t).sq ^ (-s/2)

theorem differentiate {s : ℝ} (hs : 3 < s) (B : Mat) {t : ℝ} (ht : t ∈ window B) :
    HasDerivAt (energy s B) (∑' w : Site, slope s B (pos w) t) t := by
  have base : Summable (fun w : Site => (move B (pos w) 0).sq ^ (-s/2)) := by
    simpa [move] using summable_FCC hs
  exact hasDerivAt_tsum_of_isPreconnected (g := fun w u => (move B (pos w) u).sq ^ (-s/2))
    (g' := fun w u => slope s B (pos w) u) ((summable_FCC hs).mul_left (major s B))
    isOpen_Ioo isPreconnected_Ioo
    (fun w _ hu => varies B (pos w) (positive w) hu)
    (fun w _ hu => slope_bound (by linarith : 0 < s) B (pos w) (positive w) hu)
    (in_window B) base ht

end CrystalLean.Series
