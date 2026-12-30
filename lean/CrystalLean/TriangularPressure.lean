module

public import CrystalLean.InfinitePressure

@[expose] public section

/-! # Lemma 22.2, triangular lattice

Use the upper left two-by-two block of the three-dimensional formulas.
The embedded perturbation vanishes along the third coordinate, so the
extra factor in the determinant is one. Triangular lattice symmetry is
implemented by a sixty-degree turn on integer coordinates.
-/
noncomputable section
namespace CrystalLean.Series.Planar
open CrystalLean.FirstVariation CrystalLean.Lattices

abbrev Site2 := {v : Pair // 0 < triQ v}

def point (w : Site2) : Vec := ⟨(L2 w.val).1, (L2 w.val).2, 0⟩

theorem point_sq (w : Site2) : (point w).sq = a2^2 * (triQ w.val : ℝ) := by
  simpa [point,Vec.sq,sq2] using L2_length w.val

theorem point_pos (w : Site2) : 0 < (point w).sq := by
  rw [point_sq]
  exact mul_pos (sq_pos_of_pos a2_pos) (by exact_mod_cast w.property)

theorem summable_tri {s : ℝ} (hs : 2 < s) :
    Summable (fun w : Site2 => (point w).sq ^ (-s/2)) := by
  have hp : 1 < s/2 := by linarith
  have h := factor_sum hp
  have hh := h.mul_of_nonneg h (factor_nn _) (factor_nn _)
  have h2 := (hh.comp_injective (Subtype.val_injective (p := fun v => 0 < triQ v))).mul_left
    ((a2 ^ 2 / 2) ^ (-s/2))
  refine Summable.of_nonneg_of_le (fun w => (Real.rpow_pos_of_pos (point_pos w) _).le) ?_ h2
  intro w
  have hr : 1 ≤ (triQ w.val : ℝ) := by
    exact_mod_cast (show 1 ≤ triQ w.val from w.property)
  have hr' : 1 ≤ 2 * (triQ w.val : ℝ) := by linarith
  have hr'' : 0 < 2 * (triQ w.val : ℝ) := by linarith
  have he : 2 * (triQ w.val : ℝ) = (w.val.1:ℝ)^2 + (w.val.2:ℝ)^2 +
      ((w.val.1:ℝ) + w.val.2)^2 := by
    unfold triQ
    push_cast
    ring
  have hp' : 0 < s/2 := by linarith
  have h₁ := bound_factor hr' hp' (i := w.val.1) (by
    rw [he]; exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _))
  have h₂ := bound_factor hr' hp' (i := w.val.2) (by
    rw [he]; exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _))
  rw [point_sq, show a2^2 * (triQ w.val:ℝ) = (a2^2/2) * (2 * (triQ w.val:ℝ)) by ring,
    Real.mul_rpow (by positivity) hr''.le]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [show -s/2 = -(s/2)/2 + -(s/2)/2 by ring, Real.rpow_add hr'']
  exact mul_le_mul h₁ h₂ (by positivity) (factor_nn _ _)

structure Mat2 where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def Mat2.lift (B : Mat2) : Mat := ⟨B.a,B.b,0,B.c,B.d,0,0,0,0⟩

theorem det_lift (B : Mat2) (t : ℝ) :
    detPath B.lift t = (1+t*B.a)*(1+t*B.d) - (t*B.b)*(t*B.c) := by
  simp [detPath,Mat2.lift]

def energy2 (s : ℝ) (B : Mat2) (t : ℝ) :=
  ∑' w : Site2, (move B.lift (point w) t).sq ^ (-s/2)

theorem differentiate_tri {s : ℝ} (hs : 2 < s) (B : Mat2) {t : ℝ} (ht : t ∈ window B.lift) :
    HasDerivAt (energy2 s B) (∑' w : Site2, slope s B.lift (point w) t) t := by
  have base : Summable (fun w : Site2 => (move B.lift (point w) 0).sq ^ (-s/2)) := by
    simpa [move] using summable_tri hs
  exact hasDerivAt_tsum_of_isPreconnected (g := fun w u => (move B.lift (point w) u).sq ^ (-s/2))
    (g' := fun w u => slope s B.lift (point w) u) ((summable_tri hs).mul_left (major s B.lift))
    isOpen_Ioo isPreconnected_Ioo
    (fun w _ hu => varies B.lift (point w) (point_pos w) hu)
    (fun w _ hu => slope_bound (by linarith : 0 < s) B.lift (point w) (point_pos w) hu)
    (in_window B.lift) base ht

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

private theorem point_turn (w : Site2) : (point (ec w)).sq = (point w).sq := by
  rw [point_sq, point_sq]
  exact congrArg (fun q : ℤ => a2^2 * (q:ℝ)) (spin_eq w.val)

set_option maxHeartbeats 1200000 in
private theorem tri_quads (w : Site2) (B : Mat2) :
    B.lift.quad (point w) + B.lift.quad (point (ec w)) + B.lift.quad (point (ec (ec w))) =
      3/2 * (B.a+B.d) * (point w).sq := by
  have h : height^2 = 3/4 := by
    unfold height
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  have val (v : Site2) : (ec v).val = spin v.val := rfl
  simp only [Mat.quad,Mat.act,Mat2.lift,point,val,L2,spin,Vec.sq]
  push_cast
  ring_nf
  rw [h]
  ring

private theorem tri_slopes (w : Site2) (B : Mat2) (s : ℝ) :
    slope s B.lift (point w) 0 + slope s B.lift (point (ec w)) 0 +
      slope s B.lift (point (ec (ec w))) 0 =
      (-(3/2) * s * (B.a+B.d)) * (move B.lift (point w) 0).sq ^ (-s/2) := by
  have moved (v : Vec) : move B.lift v 0 = v := by simp [move]
  simp only [slope_at_zero,point_turn,moved]
  rw [← mul_add, ← mul_add, tri_quads, Real.rpow_sub_one (point_pos w).ne']
  calc
    _ = (-(3/2) * s * (B.a+B.d)) *
        ((point w).sq ^ (-s/2) / (point w).sq * (point w).sq) := by ring
    _ = _ := by rw [div_mul_cancel₀ _ (point_pos w).ne']

theorem averaged_tri {s : ℝ} (hs : 2 < s) (B : Mat2) :
    (∑' w : Site2, slope s B.lift (point w) 0) = -(s * energy2 s B 0 / 2) * (B.a+B.d) := by
  let f (w : Site2) := slope s B.lift (point w) 0
  have hf : Summable f :=
    Summable.of_norm_bounded ((summable_tri hs).mul_left (major s B.lift))
      fun w => slope_bound (by linarith : 0 < s) B.lift (point w) (point_pos w) (in_window B.lift)
  have hc : Summable (fun w => f (ec w)) := hf.comp_injective ec.injective
  have hcc : Summable (fun w => f (ec (ec w))) := hc.comp_injective ec.injective
  have hcc' : (∑' w, f (ec (ec w))) = ∑' w, f w :=
    (ec.tsum_eq (fun v => f (ec v))).trans (ec.tsum_eq f)
  have hthree : (∑' w, (f w + f (ec w) + f (ec (ec w)))) = 3 * ∑' w, f w := by
    rw [(hf.add hc).tsum_add hcc,hf.tsum_add hc,hcc',ec.tsum_eq f]
    ring
  have he : (∑' w, (f w + f (ec w) + f (ec (ec w)))) =
      (-(3/2) * s * (B.a+B.d)) * energy2 s B 0 := by
    unfold f
    simp_rw [tri_slopes]
    rw [tsum_mul_left]
    rfl
  rw [hthree] at he
  change (∑' w, f w) = _
  linarith only [he]

/-- Full first variation formula along every two-by-two perturbation. -/
theorem pressure_tri {s : ℝ} (hs : 2 < s) (B : Mat2) :
    HasDerivAt (energy2 s B) (-(s * energy2 s B 0 / 2) * (B.a+B.d)) 0 := by
  rw [← averaged_tri hs]
  exact differentiate_tri hs B (in_window B.lift)

/-- The determinant-normalised triangular lattice sum is stationary. -/
theorem stationary_tri {s : ℝ} (hs : 2 < s) (B : Mat2) :
    HasDerivAt (fun t => ((1+t*B.a)*(1+t*B.d)-(t*B.b)*(t*B.c)) ^ (s/2) * energy2 s B t) 0 0 := by
  have hd := (det_variation B.lift).rpow_const (p := s / 2)
    (Or.inl (by rw [detPath_zero]; norm_num))
  have h := hd.mul (pressure_tri hs B)
  rw [detPath_zero,Real.one_rpow,Real.one_rpow] at h
  simp_rw [← det_lift]
  convert h using 1
  simp only [Mat.tr,Mat2.lift]
  ring

end CrystalLean.Series.Planar

/-! ## Euclidean formulation and summability under invertible deformations

The inverse may be supplied on the lattice vectors alone, allowing a
planar inverse to be extended by zero in the third direction.
-/
namespace CrystalLean.Series
open CrystalLean.FirstVariation CrystalLean.Lattices Planar

theorem fcc_site (v : Triple) :
    (D3 v ∧ 0 < fccQ v) ↔ (D3 v ∧ v ≠ (0,0,0)) := by
  refine and_congr_right fun hd => ?_
  constructor
  · rintro h rfl
    norm_num [fccQ] at h
  · intro h
    by_contra! hq
    rcases cubic_classification v hd (by omega) with h₀ | h₁ | h₂
    · contradiction
    · omega
    · omega

theorem triangle_site (v : Pair) : 0 < triQ v ↔ v ≠ (0,0) := by
  constructor
  · rintro h rfl
    norm_num [triQ] at h
  · intro h
    by_contra! hq
    rcases triangular_classification v (by omega) with h₀ | h₁ | h₂
    · contradiction
    · omega
    · omega

def kernel (s : ℝ) (v : Vec) : ℝ := Real.sqrt v.sq ^ (-s)

theorem kernel_sq (s : ℝ) (v : Vec) : kernel s v = v.sq ^ (-s/2) := by
  rw [kernel,Real.sqrt_eq_rpow,← Real.rpow_mul (sq_nn v)]
  congr 1
  ring

theorem summable_compare {ι : Type} (v u : ι → Vec) {s : ℝ} (hs : 0 < s)
    (hv : ∀ w, 0 < (v w).sq) (h : Summable fun w => (v w).sq ^ (-s/2))
    {c : ℝ} (hc : 0 < c) (hbound : ∀ w, c * (v w).sq ≤ (u w).sq) :
    Summable (fun w => kernel s (u w)) := by
  simp_rw [kernel_sq]
  refine Summable.of_nonneg_of_le (fun w => Real.rpow_nonneg (sq_nn _) _) ?_
    (h.mul_left (c ^ (-s/2)))
  intro w
  rw [← Real.mul_rpow hc.le (hv w).le]
  exact Real.rpow_le_rpow_of_nonpos (mul_pos hc (hv w)) (hbound w) (by linarith)

theorem summable_image {ι : Type} (v : ι → Vec) {s : ℝ} (hs : 0 < s)
    (hv : ∀ w, 0 < (v w).sq) (h : Summable fun w => (v w).sq ^ (-s/2))
    (S T : Mat) (hinv : ∀ w, T.act (S.act (v w)) = v w) :
    Summable (fun w => kernel s (S.act (v w))) := by
  refine summable_compare v (fun w => S.act (v w)) hs hv h (inv_pos.mpr (control_pos T)) ?_
  intro w
  rw [inv_mul_le_iff₀ (control_pos T)]
  have hh := act_bound T (S.act (v w))
  rw [hinv] at hh
  exact (le_add_of_nonneg_left (sq_nn _)).trans hh

theorem summable_FCC_image {s : ℝ} (hs : 3 < s)
    (S T : Mat) (hinv : ∀ v, T.act (S.act v) = v) :
    Summable (fun w => kernel s (S.act (pos w))) :=
  summable_image pos (by linarith) positive (summable_FCC hs) S T (fun w => hinv (pos w))

theorem summable_tri_image {s : ℝ} (hs : 2 < s)
    (S T : Mat2) (hinv : ∀ v : Vec, v.z = 0 → T.lift.act (S.lift.act v) = v) :
    Summable (fun w => kernel s (S.lift.act (point w))) :=
  summable_image point (by linarith) point_pos (summable_tri hs) S.lift T.lift
    (fun w => hinv (point w) rfl)

theorem summable_FCC_path {s : ℝ} (hs : 3 < s)
    (B : Mat) {t : ℝ} (ht : t ∈ window B) :
    Summable (fun w => kernel s (move B (pos w) t)) :=
  summable_compare pos (fun w => move B (pos w) t) (by linarith) positive (summable_FCC hs)
    (by norm_num : (0:ℝ) < 1/2) (fun w => moved_lower B (pos w) ht)

theorem summable_tri_path {s : ℝ} (hs : 2 < s)
    (B : Mat2) {t : ℝ} (ht : t ∈ window B.lift) :
    Summable (fun w => kernel s (move B.lift (point w) t)) :=
  summable_compare point (fun w => move B.lift (point w) t) (by linarith) point_pos (summable_tri hs)
    (by norm_num : (0:ℝ) < 1/2) (fun w => moved_lower B.lift (point w) ht)

def Z₃ (s : ℝ) := ∑' w, kernel s (pos w)
def Z₂ (s : ℝ) := ∑' w, kernel s (point w)

theorem base_FCC (s : ℝ) (B : Mat) : energy s B 0 = Z₃ s := by
  simp [energy,Z₃,kernel_sq,move]

theorem base_tri (s : ℝ) (B : Mat2) : energy2 s B 0 = Z₂ s := by
  simp [energy2,Z₂,kernel_sq,move]

/-- Lemma 22.2 for FCC, in the length convention of the manuscript. -/
theorem pressure_three {s : ℝ} (hs : 3 < s) (B : Mat) :
    HasDerivAt (fun t => ∑' w, kernel s (move B (pos w) t)) (-(s * Z₃ s / 3) * B.tr) 0 := by
  simp_rw [kernel_sq, ← base_FCC s B]
  exact pressure_FCC hs B

/-- Lemma 22.2 for the triangular lattice, in the length convention of the manuscript. -/
theorem pressure_two {s : ℝ} (hs : 2 < s) (B : Mat2) :
    HasDerivAt (fun t => ∑' w, kernel s (move B.lift (point w) t))
      (-(s * Z₂ s / 2) * (B.a + B.d)) 0 := by
  simp_rw [kernel_sq, ← base_tri s B]
  exact pressure_tri hs B

end CrystalLean.Series
