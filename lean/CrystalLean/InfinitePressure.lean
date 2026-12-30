module

public import CrystalLean.Series

@[expose] public section

/-! # Lemma 22.2, FCC lattice

The half-row convention in §42 differs by a factor of two. Here each nonzero
lattice vector occurs once, as in §22. The sign and cyclic symmetries act by
bijections of the actual infinite index set. No ordering of a conditionally
convergent sum is used.
-/
noncomputable section
namespace CrystalLean.Series
open CrystalLean.FirstVariation CrystalLean.Lattices

private def changeSite (w : Site) (v : Triple) (h : fccQ v = fccQ w.val) : Site :=
  ⟨v,by rw [parity_iff,h,← parity_iff]; exact w.property⟩

private def reflX (w : Site) := changeSite w (-w.val.1,w.val.2.1,w.val.2.2)
  (by simp [fccQ])
private def reflY (w : Site) := changeSite w (w.val.1,-w.val.2.1,w.val.2.2)
  (by simp [fccQ])
private def cycle (w : Site) := changeSite w (w.val.2.1,w.val.2.2,w.val.1)
  (by simp only [fccQ]; ring)

private def ex : Equiv.Perm Site :=
  ⟨reflX,reflX,by intro w; apply Subtype.ext; simp [reflX,changeSite],
    by intro w; apply Subtype.ext; simp [reflX,changeSite]⟩
private def ey : Equiv.Perm Site :=
  ⟨reflY,reflY,by intro w; apply Subtype.ext; simp [reflY,changeSite],
    by intro w; apply Subtype.ext; simp [reflY,changeSite]⟩
private def ec : Equiv.Perm Site :=
  ⟨cycle,fun w => cycle (cycle w),fun _ => rfl,fun _ => rfl⟩

private theorem pos_ex (w : Site) : pos (ex w) = X (pos w) := by
  change pos (reflX w) = _
  simp [pos,reflX,X,changeSite]
private theorem pos_ey (w : Site) : pos (ey w) = Y (pos w) := by
  change pos (reflY w) = _
  simp [pos,reflY,Y,changeSite]
private theorem pos_ec (w : Site) : pos (ec w) = R (pos w) := rfl

theorem slope_at_zero (B : Mat) (s : ℝ) (v : Vec) :
    slope s B v 0 = (-s * v.sq ^ (-s/2 - 1)) * B.quad v := by
  simp only [slope,changeSq,move,zero_mul,add_zero,mul_zero]
  ring

private def diagSlope (s : ℝ) (B : Mat) (v : Vec) :=
  (-s * v.sq ^ (-s/2 - 1)) * B.diagQuad v

private theorem reflection (s : ℝ) (B : Mat) (w : Site) :
    slope s B (pos w) 0 + slope s B (pos (ex w)) 0 +
    slope s B (pos (ey w)) 0 + slope s B (pos (ex (ey w))) 0 =
      4 * diagSlope s B (pos w) := by
  have sqX (v : Vec) : (X v).sq = v.sq := by simp [X,Vec.sq]
  have sqY (v : Vec) : (Y v).sq = v.sq := by simp [Y,Vec.sq]
  simp only [slope_at_zero,pos_ex,pos_ey,sqX,sqY,diagSlope]
  simp only [Mat.quad,Mat.diagQuad,Mat.act,X,Y]
  ring

private theorem cyclic (s : ℝ) (B : Mat) (w : Site) :
    diagSlope s B (pos w) + diagSlope s B (pos (ec w)) +
    diagSlope s B (pos (ec (ec w))) = (-s * B.tr) * (pos w).sq ^ (-s/2) := by
  have sqR (v : Vec) : (R v).sq = v.sq := by simp only [R,Vec.sq]; ring
  have tr (v : Vec) : B.diagQuad v + B.diagQuad (R v) + B.diagQuad (R (R v)) =
      B.tr * v.sq := by
    simp only [Mat.diagQuad,R,Mat.tr,Vec.sq]
    ring
  simp only [diagSlope,pos_ec,sqR]
  rw [← mul_add, ← mul_add, tr, Real.rpow_sub_one (positive w).ne']
  calc
    _ = (-s * B.tr) * ((pos w).sq ^ (-s/2) / (pos w).sq * (pos w).sq) := by ring
    _ = _ := by rw [div_mul_cancel₀ _ (positive w).ne']

/-- The cubic averaging argument for the infinite derivative series. -/
theorem averaged_slope {s : ℝ} (hs : 3 < s) (B : Mat) :
    (∑' w : Site, slope s B (pos w) 0) = -(s * energy s B 0 / 3) * B.tr := by
  let f (w : Site) := slope s B (pos w) 0
  let g (w : Site) := f w + f (ex w) + f (ey w) + f (ex (ey w))
  have hf : Summable f := summable_slopes hs B (in_window B)
  have hx : Summable (fun w => f (ex w)) := hf.comp_injective ex.injective
  have hy : Summable (fun w => f (ey w)) := hf.comp_injective ey.injective
  have hxy : Summable (fun w => f (ex (ey w))) := hx.comp_injective ey.injective
  have hg : Summable g := ((hf.add hx).add hy).add hxy
  have hfour : (∑' w, g w) = 4 * ∑' w, f w := by
    unfold g
    rw [((hf.add hx).add hy).tsum_add hxy,(hf.add hx).tsum_add hy,hf.tsum_add hx]
    have hxy' : (∑' w, f (ex (ey w))) = ∑' w, f w :=
      (ey.tsum_eq (fun v => f (ex v))).trans (ex.tsum_eq f)
    simp only [hxy',ex.tsum_eq f,ey.tsum_eq f]
    ring
  have hgc : Summable (fun w => g (ec w)) := hg.comp_injective ec.injective
  have hgcc : Summable (fun w => g (ec (ec w))) := hgc.comp_injective ec.injective
  have hcc : (∑' w, g (ec (ec w))) = ∑' w, g w :=
    (ec.tsum_eq (fun v => g (ec v))).trans (ec.tsum_eq g)
  have hthree : (∑' w, (g w + g (ec w) + g (ec (ec w)))) = 3 * ∑' w, g w := by
    rw [(hg.add hgc).tsum_add hgcc,hg.tsum_add hgc]
    simp only [hcc,ec.tsum_eq g]
    ring
  have eq (w : Site) : g w + g (ec w) + g (ec (ec w)) =
      (4 * (-s * B.tr)) * (move B (pos w) 0).sq ^ (-s/2) := by
    have hg' (v : Site) : g v = 4 * diagSlope s B (pos v) := reflection s B v
    rw [hg',hg',hg', ← mul_add, ← mul_add, cyclic]
    simp only [move,zero_mul,add_zero]
    ring
  have he : (∑' w, (g w + g (ec w) + g (ec (ec w)))) =
      (4 * (-s * B.tr)) * energy s B 0 := by
    simp_rw [eq]
    rw [tsum_mul_left]
    rfl
  rw [hthree,hfour] at he
  change (∑' w, f w) = _
  linarith only [he]

/-- First assertion of Lemma 22.2 for the complete FCC lattice. -/
theorem pressure_FCC {s : ℝ} (hs : 3 < s) (B : Mat) :
    HasDerivAt (energy s B) (-(s * energy s B 0 / 3) * B.tr) 0 := by
  rw [← averaged_slope hs]
  exact differentiate hs B (in_window B)

/-- The normalized energy is stationary at the reference configuration. -/
theorem stationary_FCC {s : ℝ} (hs : 3 < s) (B : Mat) :
    HasDerivAt (fun t => detPath B t ^ (s / 3) * energy s B t) 0 0 := by
  have hd := (det_variation B).rpow_const (p := s / 3)
    (Or.inl (by rw [detPath_zero]; norm_num))
  have h := hd.mul (pressure_FCC hs B)
  rw [detPath_zero, Real.one_rpow, Real.one_rpow] at h
  convert h using 1
  ring

end CrystalLean.Series
