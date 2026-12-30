module

public import CrystalLean.TriangularPressure
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Abs

@[expose] public section

/-! # First variation of radial profiles in contact units (Lemma 48.1)

The index set consists of all nonzero integer coefficient pairs. Here the
generators are (1,0) and (1/2,√3/2), with no covolume normalisation. A
locally uniform summable majorant justifies termwise differentiation.
The isotropy calculation uses only absolute convergence of the relevant
sums. It is independent of the differentiability assumptions on profiles.
-/
noncomputable section
namespace CrystalLean.ProfileVariation
open CrystalLean.Lattices CrystalLean.FirstVariation CrystalLean.Series CrystalLean.Series.Planar

def contact (w : Site2) : Vec :=
  ⟨(direction w.val).1, (direction w.val).2, 0⟩

def length (w : Site2) := Real.sqrt (contact w).sq

def radiusAt (B : Mat2) (w : Site2) (t : ℝ) :=
  Real.sqrt (move B.lift (contact w) t).sq

def energy (Φ : ℝ → ℝ) (B : Mat2) (t : ℝ) := ∑' w, Φ (radiusAt B w t)
def Z (Φ : ℝ → ℝ) := ∑' w, Φ (length w)
def moment (dΦ : ℝ → ℝ) := ∑' w, length w * dΦ (length w)
def pressure (dΦ : ℝ → ℝ) := -(1 / (2 * height)) * moment dΦ
def area (B : Mat2) (t : ℝ) := height * |detPath B.lift t|

def Decay (p : ℝ) (Φ dΦ : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1/2 ≤ t →
    |Φ t| ≤ C * t ^ (-p) ∧ t * |dΦ t| ≤ C * t ^ (-p)

theorem contact_sq (w : Site2) : (contact w).sq = (triQ w.val : ℝ) := by
  simpa [contact,Vec.sq,sq2] using direction_length w.val

theorem contact_one (w : Site2) : 1 ≤ (contact w).sq := by
  rw [contact_sq]
  exact_mod_cast (show 1 ≤ triQ w.val from w.property)

theorem length_sq (w : Site2) : length w ^ 2 = (contact w).sq :=
  Real.sq_sqrt (sq_nn _)

theorem length_one (w : Site2) : 1 ≤ length w :=
  Real.le_sqrt_of_sq_le (by rw [one_pow]; exact contact_one w)

theorem length_pos (w : Site2) : 0 < length w := zero_lt_one.trans_le (length_one w)

theorem radius_zero (B : Mat2) (w : Site2) : radiusAt B w 0 = length w := by
  simp [radiusAt,move,length]

theorem energy_zero (Φ : ℝ → ℝ) (B : Mat2) : energy Φ B 0 = Z Φ := by
  simp [energy,Z,radius_zero]

theorem kernel_contact (p : ℝ) (w : Site2) :
    length w ^ (-p) = (contact w).sq ^ (-p/2) := kernel_sq p (contact w)

theorem summable_length {p : ℝ} (hp : 3 < p) :
    Summable (fun w : Site2 => length w ^ (-p)) := by
  have h := (summable_tri (by linarith : 2 < p)).mul_left (((a2^2) ^ (-p/2))⁻¹)
  refine h.congr (fun w => ?_)
  have ha := Real.rpow_pos_of_pos (sq_pos_of_pos a2_pos) (-p/2)
  rw [kernel_contact,point_sq,← contact_sq,
    Real.mul_rpow (sq_nonneg _) (sq_nn _),inv_mul_cancel_left₀ ha.ne']

variable {p : ℝ} {Φ dΦ : ℝ → ℝ}

theorem summable_profile (hp : 3 < p) (bound : Decay p Φ dΦ) :
    Summable (fun w => Φ (length w)) := by
  obtain ⟨C,_,hC⟩ := bound
  refine Summable.of_norm_bounded ((summable_length hp).mul_left C) (fun w => ?_)
  rw [Real.norm_eq_abs]
  exact (hC _ (by linarith only [length_one w] : 1/2 ≤ length w)).1

theorem summable_moment (hp : 3 < p) (bound : Decay p Φ dΦ) :
    Summable (fun w => length w * dΦ (length w)) := by
  obtain ⟨C,_,hC⟩ := bound
  refine Summable.of_norm_bounded ((summable_length hp).mul_left C) (fun w => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (length_pos w)]
  exact (hC _ (by linarith only [length_one w] : 1/2 ≤ length w)).2

theorem pressure_pos (hp : 3 < p) (bound : Decay p Φ dΦ)
    (hneg : ∀ t : ℝ, 0 < t → dΦ t < 0) : 0 < pressure dΦ := by
  have h (w : Site2) : 0 < -(length w * dΦ (length w)) :=
    neg_pos.mpr (mul_neg_of_pos_of_neg (length_pos w) (hneg _ (length_pos w)))
  let w : Site2 := ⟨(1,0),by decide⟩
  have hm := (summable_moment hp bound).neg.tsum_pos (fun i => (h i).le) w (h w)
  rw [tsum_neg] at hm
  rw [pressure,neg_mul,← mul_neg]
  exact mul_pos (one_div_pos.mpr (mul_pos (by norm_num) height_pos)) hm

theorem radius_sq (B : Mat2) (w : Site2) (t : ℝ) :
    radiusAt B w t ^ 2 = (move B.lift (contact w) t).sq := Real.sq_sqrt (sq_nn _)

theorem radius_lower (B : Mat2) (w : Site2) {t : ℝ} (ht : t ∈ window B.lift) :
    (1/2) * length w ≤ radiusAt B w t := by
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,length_sq]
  exact le_trans (mul_le_mul_of_nonneg_right (by norm_num : (1/2:ℝ)^2 ≤ 1/2) (sq_nn _))
    (moved_lower B.lift (contact w) ht)

theorem radius_half (B : Mat2) (w : Site2) {t : ℝ} (ht : t ∈ window B.lift) :
    1/2 ≤ radiusAt B w t := by
  linarith only [radius_lower B w ht,length_one w]

def speed (B : Mat2) (w : Site2) (t : ℝ) :=
  changeSq B.lift (contact w) t / (2 * radiusAt B w t)

theorem speed_bound (B : Mat2) (w : Site2) {t : ℝ} (ht : t ∈ window B.lift) :
    |speed B w t| ≤ 4 * control B.lift * radiusAt B w t := by
  have hr : 0 < radiusAt B w t := by linarith only [radius_half B w ht]
  rw [speed,abs_div,abs_of_pos (by positivity : 0 < 2 * radiusAt B w t),
    div_le_iff₀ (by positivity)]
  refine (change_bound B.lift (contact w) ht).trans ?_
  have h : (contact w).sq ≤ 2 * radiusAt B w t ^ 2 := by
    rw [radius_sq]
    linarith only [moved_lower B.lift (contact w) ht]
  exact le_trans (mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num) (control_pos _).le))
    (by apply le_of_eq; ring)

def rate (dΦ : ℝ → ℝ) (B : Mat2) (w : Site2) (t : ℝ) :=
  dΦ (radiusAt B w t) * speed B w t

theorem rate_bound (hp : 3 < p) {C : ℝ} (hc : 0 < C)
    (hC : ∀ r : ℝ, 1/2 ≤ r → r * |dΦ r| ≤ C * r ^ (-p))
    (B : Mat2) (w : Site2) {t : ℝ} (ht : t ∈ window B.lift) :
    ‖rate dΦ B w t‖ ≤ (4 * control B.lift * C * (1/2:ℝ) ^ (-p)) * length w ^ (-p) := by
  have hl := length_pos w
  have hk := control_pos B.lift
  have hb := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1/2) * length w)
    (radius_lower B w ht) (by linarith : -p ≤ 0)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) hl.le] at hb
  rw [rate,Real.norm_eq_abs,abs_mul]
  calc
    _ ≤ |dΦ (radiusAt B w t)| * (4 * control B.lift * radiusAt B w t) :=
      mul_le_mul_of_nonneg_left (speed_bound B w ht) (abs_nonneg _)
    _ = 4 * control B.lift * (radiusAt B w t * |dΦ (radiusAt B w t)|) := by ring
    _ ≤ 4 * control B.lift * (C * ((1/2:ℝ) ^ (-p) * length w ^ (-p))) :=
      mul_le_mul_of_nonneg_left
        ((hC _ (radius_half B w ht)).trans (mul_le_mul_of_nonneg_left hb hc.le)) (by positivity)
    _ = _ := by ring

theorem radius_varies (B : Mat2) (w : Site2) {t : ℝ} (ht : t ∈ window B.lift) :
    HasDerivAt (radiusAt B w) (speed B w t) t := by
  have hv : 0 < (contact w).sq := zero_lt_one.trans_le (contact_one w)
  have hpos : 0 < (move B.lift (contact w) t).sq :=
    (by positivity : 0 < (1/2) * (contact w).sq).trans_le (moved_lower B.lift (contact w) ht)
  have idt := hasDerivAt_id' t
  have hd := ((hasDerivAt_const t (contact w).sq).add
    (idt.mul_const (2 * B.lift.quad (contact w)))).add
      ((idt.pow 2).mul_const (B.lift.act (contact w)).sq)
  have h : HasDerivAt (fun u => (move B.lift (contact w) u).sq)
      (changeSq B.lift (contact w) t) t := by
    convert hd using 1
    · funext u
      exact squared_formula _ _ _
    · unfold changeSq
      norm_num
  exact h.sqrt hpos.ne'

theorem single_variation (hd : ∀ t : ℝ, 0 < t → HasDerivAt Φ (dΦ t) t)
    (B : Mat2) (w : Site2) {t : ℝ} (ht : t ∈ window B.lift) :
    HasDerivAt (fun u => Φ (radiusAt B w u)) (rate dΦ B w t) t :=
  (hd _ (show 0 < radiusAt B w t by linarith only [radius_half B w ht])).comp t
    (radius_varies B w ht)

theorem summable_rates (hp : 3 < p) (bound : Decay p Φ dΦ) (B : Mat2)
    {t : ℝ} (ht : t ∈ window B.lift) :
    Summable (fun w => rate dΦ B w t) := by
  obtain ⟨C,hc,hC⟩ := bound
  exact Summable.of_norm_bounded
    ((summable_length hp).mul_left (4 * control B.lift * C * (1/2:ℝ)^(-p)))
    (fun w => rate_bound hp hc (fun r hr => (hC r hr).2) B w ht)

theorem summable_deformed (hp : 3 < p) (bound : Decay p Φ dΦ) (B : Mat2)
    {t : ℝ} (ht : t ∈ window B.lift) :
    Summable (fun w => Φ (radiusAt B w t)) := by
  obtain ⟨C,hc,hC⟩ := bound
  refine Summable.of_norm_bounded ((summable_length hp).mul_left (C * (1/2:ℝ)^(-p))) ?_
  intro w
  have hl := length_pos w
  have hb := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1/2) * length w)
    (radius_lower B w ht) (by linarith : -p ≤ 0)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) hl.le] at hb
  rw [Real.norm_eq_abs,mul_assoc]
  exact (hC _ (radius_half B w ht)).1.trans (mul_le_mul_of_nonneg_left hb hc.le)

theorem differentiate (hp : 3 < p) (hd : ∀ t : ℝ, 0 < t → HasDerivAt Φ (dΦ t) t)
    (bound : Decay p Φ dΦ) (B : Mat2) {t : ℝ} (ht : t ∈ window B.lift) :
    HasDerivAt (energy Φ B) (∑' w, rate dΦ B w t) t := by
  have base := summable_deformed hp bound B (in_window B.lift)
  obtain ⟨C,hc,hC⟩ := bound
  exact hasDerivAt_tsum_of_isPreconnected (g := fun w u => Φ (radiusAt B w u))
    (g' := rate dΦ B)
    ((summable_length hp).mul_left (4 * control B.lift * C * (1/2:ℝ)^(-p)))
    isOpen_Ioo isPreconnected_Ioo (fun w _ hu => single_variation hd B w hu)
    (fun w _ hu => rate_bound hp hc (fun r hr => (hC r hr).2) B w hu)
    (in_window B.lift) base ht

/-! ## Isotropy for every summable radial weight -/
private def spin (v : Pair) : Pair := (-v.2,v.1+v.2)
private def unspin (v : Pair) : Pair := (v.1+v.2,-v.1)

private theorem spin_eq (v : Pair) : triQ (spin v) = triQ v := by
  simp only [spin,triQ]
  ring
private theorem unspin_eq (v : Pair) : triQ (unspin v) = triQ v := by
  simp only [unspin,triQ]
  ring

private def ec : Equiv.Perm Site2 :=
  ⟨fun w => ⟨spin w.val,by rw [spin_eq]; exact w.property⟩,
   fun w => ⟨unspin w.val,by rw [unspin_eq]; exact w.property⟩,
   by intro w; apply Subtype.ext; simp [spin,unspin],
   by intro w; apply Subtype.ext; simp [spin,unspin]⟩

private theorem length_turn (w : Site2) : length (ec w) = length w := by
  rw [length,length,contact_sq,contact_sq]
  exact congrArg (fun q : ℤ => Real.sqrt (q:ℝ)) (spin_eq w.val)

set_option maxHeartbeats 1200000 in
private theorem contact_quads (w : Site2) (B : Mat2) :
    B.lift.quad (contact w) + B.lift.quad (contact (ec w)) + B.lift.quad (contact (ec (ec w))) =
      3/2 * (B.a+B.d) * length w ^ 2 := by
  have h : height^2 = 3/4 := by
    unfold height
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  have val (v : Site2) : (ec v).val = spin v.val := rfl
  simp only [length_sq,Mat.quad,Mat.act,Mat2.lift,contact,val,direction,spin,Vec.sq]
  push_cast
  ring_nf
  rw [h]
  ring

/-- Contraction of the tensor identity with an arbitrary real 2×2 matrix. -/
theorem isotropy (g : ℝ → ℝ) (B : Mat2)
    (h : Summable (fun w => g (length w) * B.lift.quad (contact w))) :
    (∑' w, g (length w) * B.lift.quad (contact w)) =
      ((B.a+B.d)/2) * ∑' w, g (length w) * length w ^ 2 := by
  let f (w : Site2) := g (length w) * B.lift.quad (contact w)
  have hf : Summable f := h
  have hc : Summable (fun w => f (ec w)) := hf.comp_injective ec.injective
  have hcc : Summable (fun w => f (ec (ec w))) := hc.comp_injective ec.injective
  have hcc' : (∑' w, f (ec (ec w))) = ∑' w, f w :=
    (ec.tsum_eq (fun v => f (ec v))).trans (ec.tsum_eq f)
  have hthree : (∑' w, (f w + f (ec w) + f (ec (ec w)))) = 3 * ∑' w, f w := by
    rw [(hf.add hc).tsum_add hcc,hf.tsum_add hc,hcc',ec.tsum_eq f]
    ring
  have id (w : Site2) : f w + f (ec w) + f (ec (ec w)) =
      (3/2 * (B.a+B.d)) * (g (length w) * length w ^ 2) := by
    simp only [f,length_turn]
    rw [← mul_add,← mul_add,contact_quads]
    ring
  simp_rw [id] at hthree
  rw [tsum_mul_left] at hthree
  change (∑' w, f w) = _
  linarith only [hthree]

theorem rate_at_zero (dΦ : ℝ → ℝ) (B : Mat2) (w : Site2) :
    rate dΦ B w 0 = (dΦ (length w) / length w) * B.lift.quad (contact w) := by
  rw [rate,speed,radius_zero,changeSq]
  simp only [mul_zero,zero_mul,add_zero]
  have h := (length_pos w).ne'
  field_simp

theorem averaged_rate (hp : 3 < p) (bound : Decay p Φ dΦ) (B : Mat2) :
    (∑' w, rate dΦ B w 0) = ((B.a+B.d)/2) * moment dΦ := by
  let g := fun t => dΦ t / t
  have h := summable_rates hp bound B (in_window B.lift)
  simp_rw [rate_at_zero] at h ⊢
  rw [isotropy g B h]
  have hg (w : Site2) : g (length w) * length w ^ 2 = length w * dΦ (length w) := by
    unfold g
    have hn := (length_pos w).ne'
    field_simp
  simp_rw [hg]
  rfl

theorem pressure_identity (dΦ : ℝ → ℝ) (B : Mat2) :
    ((B.a+B.d)/2) * moment dΦ = -height * pressure dΦ * (B.a+B.d) := by
  have h := height_pos.ne'
  unfold pressure
  field_simp

theorem area_variation (B : Mat2) :
    HasDerivAt (area B) (height * (B.a+B.d)) 0 := by
  have hdet := det_variation B.lift
  have hpos : 0 < detPath B.lift 0 := by rw [detPath_zero]; norm_num
  have h := ((hasDerivAt_abs_pos hpos).comp 0 hdet).const_mul height
  convert h using 1
  · rfl
  · simp [Mat2.lift,Mat.tr]

theorem first_variation_moment (hp : 3 < p) (hd : ∀ t : ℝ, 0 < t → HasDerivAt Φ (dΦ t) t)
    (bound : Decay p Φ dΦ) (B : Mat2) :
    HasDerivAt (energy Φ B) (((B.a+B.d)/2) * moment dΦ) 0 := by
  rw [← averaged_rate hp bound]
  exact differentiate hp hd bound B (in_window B.lift)

/-- Full derivative and cell area claims of Lemma 48.1 under the analytic
bounds established for profiles. The matrix entries are arbitrary. -/
theorem first_variation (hp : 3 < p) (hd : ∀ t : ℝ, 0 < t → HasDerivAt Φ (dΦ t) t)
    (bound : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1/2 ≤ t →
      |Φ t| ≤ C * t ^ (-p) ∧ t * |dΦ t| ≤ C * t ^ (-p)) (B : Mat2) :
    HasDerivAt (energy Φ B) (-height * pressure dΦ * (B.a+B.d)) 0 ∧
      HasDerivAt (area B) (height * (B.a+B.d)) 0 := by
  rw [← pressure_identity]
  exact ⟨first_variation_moment hp hd bound B,area_variation B⟩

end CrystalLean.ProfileVariation
