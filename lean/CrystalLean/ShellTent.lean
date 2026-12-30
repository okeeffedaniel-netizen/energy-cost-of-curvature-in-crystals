module

public import CrystalLean.ShellModel
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-! # Section estimates in the diameter bound (Lemma 22.3)

Coordinates along the length-D segment are written as ℝ × ℝ³. Instead of
Brunn–Minkowski, each side of the tent is obtained by scaling one section
towards a point in the appropriate endpoint section. Either side is allowed
to have zero length, including when a largest section is an end face.
-/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell.Tent
open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal

abbrev W := EuclideanSpace ℝ (Fin 3)
abbrev Region := Set (ℝ × W)

def sectionAt (K : Region) (t : ℝ) : Set W := {x | (t,x) ∈ K}
def b (K : Region) (t : ℝ) := volume.real (sectionAt K t)

def ramp (a t : ℝ) := if a = 0 then 1 else t/a
def tent (D s t : ℝ) := min (ramp s t) (ramp (D-s) (D-t))

variable {K : Region} {D s t : ℝ}

theorem continuous_ramp (a : ℝ) : Continuous (ramp a) := by
  unfold ramp
  by_cases ha : a = 0
  · simp only [ha,ite_true]
    exact continuous_const
  · simp only [ha,ite_false]
    fun_prop

theorem continuous_tent (D s : ℝ) : Continuous (tent D s) :=
  (continuous_ramp s).min ((continuous_ramp (D-s)).comp (continuous_const.sub continuous_id))

theorem ramp_unit {a t : ℝ} (ht : t ∈ Icc 0 a) : ramp a t ∈ Icc (0:ℝ) 1 := by
  by_cases ha : a = 0
  · simp [ramp,ha]
  · have hp := lt_of_le_of_ne (ht.1.trans ht.2) (Ne.symm ha)
    rw [ramp,ite_eq_right ha]
    exact ⟨div_nonneg ht.1 hp.le,(div_le_one hp).mpr ht.2⟩

theorem ramp_large {a t : ℝ} (ha : 0 ≤ a) (ht : a ≤ t) : 1 ≤ ramp a t := by
  by_cases h : a = 0
  · simp [ramp,h]
  rw [ramp,ite_eq_right h]
  exact (one_le_div (lt_of_le_of_ne ha (Ne.symm h))).mpr ht

theorem ramp_mul {a t : ℝ} (ht : t ∈ Icc 0 a) : ramp a t * a = t := by
  by_cases h : a = 0
  · subst a
    rw [le_antisymm ht.2 ht.1,mul_zero]
  rw [ramp,ite_eq_right h,div_mul_cancel₀ _ h]

theorem tent_left (hs : s ∈ Icc 0 D) (ht : t ∈ Icc 0 s) :
    tent D s t = ramp s t :=
  min_eq_left ((ramp_unit ht).2.trans
    (ramp_large (sub_nonneg.mpr hs.2) (sub_le_sub_left ht.2 D)))

theorem tent_right (hs : s ∈ Icc 0 D) (ht : t ∈ Icc s D) :
    tent D s t = ramp (D-s) (D-t) :=
  min_eq_right ((ramp_unit ⟨sub_nonneg.mpr ht.2,sub_le_sub_left ht.1 D⟩).2.trans
    (ramp_large hs.1 ht.1))

theorem tent_unit (hs : s ∈ Icc 0 D) (ht : t ∈ Icc 0 D) : tent D s t ∈ Icc (0:ℝ) 1 := by
  rcases le_total t s with h | h
  · rw [tent_left hs ⟨ht.1,h⟩]
    exact ramp_unit ⟨ht.1,h⟩
  · rw [tent_right hs ⟨h,ht.2⟩]
    exact ramp_unit ⟨sub_nonneg.mpr ht.2,sub_le_sub_left h D⟩

theorem ramp_integral (a : ℝ) : (∫ t in (0:ℝ)..a, ramp a t ^ 2) = a/3 := by
  by_cases ha : a = 0
  · simp [ha]
  simp only [ramp,ha,ite_false,div_pow]
  rw [intervalIntegral.integral_div,integral_pow]
  norm_num
  field_simp

theorem tent_integral (hs : s ∈ Icc 0 D) :
    (∫ t in (0:ℝ)..D, tent D s t ^ 2) = D/3 := by
  have hi : Continuous (fun x => tent D s x ^ 2) := (continuous_tent D s).pow 2
  have hl : (∫ t in (0:ℝ)..s, tent D s t ^ 2) = s/3 := by
    rw [← ramp_integral s]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hs.1]
    intro x hx
    dsimp only
    rw [tent_left hs hx]
  have hr : (∫ t in s..D, tent D s t ^ 2) = (D-s)/3 := by
    have he : (∫ t in s..D, tent D s t ^ 2) = ∫ t in s..D, ramp (D-s) (D-t) ^ 2 := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hs.2]
      intro x hx
      dsimp only
      rw [tent_right hs hx]
    rw [he,intervalIntegral.integral_comp_sub_left (fun x => ramp (D-s) x ^ 2) D,
      sub_self,ramp_integral]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable 0 s) (hi.intervalIntegrable s D),hl,hr]
  ring

theorem compact_section (hk : IsCompact K) (t : ℝ) : IsCompact (sectionAt K t) := by
  have hc : IsClosed (sectionAt K t) :=
    hk.isClosed.preimage (continuous_const.prodMk continuous_id)
  exact (hk.image continuous_snd).of_isClosed_subset hc (fun x hx => ⟨(t,x),hx,rfl⟩)

theorem b_nonneg (K : Region) (t : ℝ) : 0 ≤ b K t := ENNReal.toReal_nonneg

theorem homothety_subset (hc : Convex ℝ K) {u : ℝ} {z : W} (hz : z ∈ sectionAt K u)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (he : t = r*s + (1-r)*u) :
    AffineMap.homothety z r '' sectionAt K s ⊆ sectionAt K t := by
  rintro _ ⟨x,hx,rfl⟩
  have heq : (t,AffineMap.homothety z r x) = r • (s,x) + (1-r) • (u,z) := by
    apply Prod.ext
    · exact he
    · change AffineMap.homothety z r x = r • x + (1-r) • z
      rw [AffineMap.homothety_apply,vsub_eq_sub,vadd_eq_add,smul_sub,sub_smul,one_smul]
      abel
  change (t,AffineMap.homothety z r x) ∈ K
  rw [heq]
  exact hc hx hz hr.1 (sub_nonneg.mpr hr.2) (by ring)

theorem homothety_volume (hk : IsCompact K) (hc : Convex ℝ K)
    {u : ℝ} {z : W} (hz : z ∈ sectionAt K u)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (he : t = r*s + (1-r)*u) :
    r^3 * b K s ≤ b K t := by
  have h := measureReal_mono (μ := volume) (homothety_subset hc hz hr he)
    (compact_section hk t).measure_lt_top.ne
  rw [Measure.real,addHaar_image_homothety,ENNReal.toReal_mul,
    show Module.finrank ℝ W = 3 by simp [W],ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_nonneg (pow_nonneg hr.1 _)] at h
  exact h

theorem b_lower (hk : IsCompact K) (hc : Convex ℝ K)
    (h₀ : (sectionAt K 0).Nonempty) (hD : (sectionAt K D).Nonempty)
    (hs : s ∈ Icc 0 D) (ht : t ∈ Icc 0 D) :
    tent D s t ^ 3 * b K s ≤ b K t := by
  rcases le_total t s with h | h
  · obtain ⟨z,hz⟩ := h₀
    apply homothety_volume hk hc hz (tent_unit hs ht)
    rw [tent_left hs ⟨ht.1,h⟩,mul_zero,add_zero,ramp_mul ⟨ht.1,h⟩]
  · obtain ⟨z,hz⟩ := hD
    apply homothety_volume hk hc hz (tent_unit hs ht)
    rw [tent_right hs ⟨h,ht.2⟩]
    have h' : D-t ∈ Icc 0 (D-s) := ⟨sub_nonneg.mpr ht.2,sub_le_sub_left h D⟩
    linarith only [ramp_mul h']

/-! ## Existence of a largest section and the Fubini bound -/

theorem upper_b (hk : IsCompact K) : UpperSemicontinuous (b K) := by
  apply upperSemicontinuous_iff_isOpen_preimage.mpr
  intro r
  rw [isOpen_iff_mem_nhds]
  intro t ht
  have hv : volume (sectionAt K t) < ENNReal.ofReal r :=
    (ENNReal.lt_ofReal_iff_toReal_lt (compact_section hk t).measure_lt_top.ne).mpr ht
  obtain ⟨U,hU,ho,hu⟩ := (sectionAt K t).exists_isOpen_lt_of_lt _ hv
  have hc : IsClosed (Prod.fst '' (K ∩ Prod.snd ⁻¹' Uᶜ)) :=
    ((hk.inter_right (ho.isClosed_compl.preimage continuous_snd)).image continuous_fst).isClosed
  have ht' : t ∈ (Prod.fst '' (K ∩ Prod.snd ⁻¹' Uᶜ))ᶜ := by
    rintro ⟨⟨s,z⟩,⟨hz,hn⟩,he⟩
    change s = t at he
    subst s
    exact hn (hU hz)
  refine Filter.mem_of_superset (hc.isOpen_compl.mem_nhds ht') (fun x hx => ?_)
  have hsub : sectionAt K x ⊆ U := by
    intro z hz
    by_contra hn
    exact hx ⟨(x,z),⟨hz,hn⟩,rfl⟩
  exact ENNReal.toReal_lt_of_lt_ofReal ((measure_mono hsub).trans_lt hu)

theorem maximum_b (hk : IsCompact K) (hD : 0 ≤ D) :
    ∃ s ∈ Icc 0 D, IsMaxOn (b K) (Icc 0 D) s :=
  UpperSemicontinuousOn.exists_isMaxOn (nonempty_Icc.mpr hD) isCompact_Icc
    ((upper_b hk).upperSemicontinuousOn _)

theorem integrable_b (hk : IsCompact K) : Integrable (b K) :=
  integrable_measure_prodMk_left hk.measurableSet hk.measure_lt_top.ne

theorem fubini_b (hk : IsCompact K) : (∫ t, b K t) = volume.real K := by
  have hm : Measurable (fun t => volume (sectionAt K t)) :=
    measurable_measure_prodMk_left hk.measurableSet
  have hi := integral_toReal (μ := volume) hm.aemeasurable
    (Filter.Eventually.of_forall (fun t => (compact_section hk t).measure_lt_top))
  rw [Measure.real,Measure.volume_eq_prod,Measure.prod_apply hk.measurableSet]
  exact hi

theorem volume_interval (hk : IsCompact K) (hD : 0 ≤ D)
    (hslab : ∀ x ∈ K, x.1 ∈ Icc 0 D) :
    (∫ t in (0:ℝ)..D, b K t) = volume.real K := by
  rw [intervalIntegral.integral_of_le hD,← integral_Icc_eq_integral_Ioc,← fubini_b hk]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  have he : sectionAt K t = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    (fun z hz => ht (hslab (t,z) hz))
  simp [b,he]

theorem volume_bound (hk : IsCompact K) (hD : 0 ≤ D)
    (hslab : ∀ x ∈ K, x.1 ∈ Icc 0 D) (hm : IsMaxOn (b K) (Icc 0 D) s) :
    volume.real K ≤ D * b K s := by
  rw [← volume_interval hk hD hslab]
  have h := intervalIntegral.integral_mono_on hD (integrable_b hk).intervalIntegrable
    (intervalIntegrable_const (c := b K s)) (fun _ ht => hm ht)
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] using h

theorem integrable_area (hk : IsCompact K) (hD : 0 ≤ D) :
    IntervalIntegrable (fun t => b K t ^ ((2:ℝ)/3)) volume 0 D := by
  obtain ⟨s,_,hm⟩ := maximum_b hk hD
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hD]
  have hmeas : Measurable (fun t => b K t ^ ((2:ℝ)/3)) :=
    (upper_b hk).measurable.pow_const _
  apply IntegrableOn.of_bound isCompact_Icc.measure_lt_top hmeas.aestronglyMeasurable
    (b K s ^ ((2:ℝ)/3))
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (b_nonneg _ _) _)]
  exact Real.rpow_le_rpow (b_nonneg _ _) (hm ht) (by norm_num)

/-! ## The integral inequality and exact constant -/

theorem root_lower (hk : IsCompact K) (hc : Convex ℝ K)
    (h₀ : (sectionAt K 0).Nonempty) (hD : (sectionAt K D).Nonempty)
    (hs : s ∈ Icc 0 D) (ht : t ∈ Icc 0 D) :
    tent D s t * b K s ^ ((1:ℝ)/3) ≤ b K t ^ ((1:ℝ)/3) := by
  have hn := (tent_unit hs ht).1
  have h := Real.rpow_le_rpow
    (mul_nonneg (pow_nonneg hn _) (b_nonneg K s)) (b_lower hk hc h₀ hD hs ht)
    (by norm_num : (0:ℝ) ≤ 1/3)
  rw [Real.mul_rpow (pow_nonneg hn _) (b_nonneg K s),← Real.rpow_natCast_mul hn,
    show (↑(3:ℕ):ℝ) * (1/3) = 1 by norm_num,Real.rpow_one] at h
  exact h

theorem section_lower (hk : IsCompact K) (hc : Convex ℝ K)
    (h₀ : (sectionAt K 0).Nonempty) (hD : (sectionAt K D).Nonempty)
    (hs : s ∈ Icc 0 D) (ht : t ∈ Icc 0 D) :
    tent D s t ^ 2 * b K s ^ ((2:ℝ)/3) ≤ b K t ^ ((2:ℝ)/3) := by
  have hn := (tent_unit hs ht).1
  have h := Real.rpow_le_rpow
    (mul_nonneg (pow_nonneg hn _) (b_nonneg K s)) (b_lower hk hc h₀ hD hs ht)
    (by norm_num : (0:ℝ) ≤ 2/3)
  rw [Real.mul_rpow (pow_nonneg hn _) (b_nonneg K s),← Real.rpow_natCast_mul hn,
    show (↑(3:ℕ):ℝ) * (2/3) = 2 by norm_num,Real.rpow_two] at h
  exact h

theorem area_lower (hk : IsCompact K) (hc : Convex ℝ K)
    (h₀ : (sectionAt K 0).Nonempty) (hD : (sectionAt K D).Nonempty)
    (hs : s ∈ Icc 0 D) :
    D/3 * b K s ^ ((2:ℝ)/3) ≤ ∫ t in (0:ℝ)..D, b K t ^ ((2:ℝ)/3) := by
  have hi : Continuous (fun x => tent D s x ^ 2 * b K s ^ ((2:ℝ)/3)) :=
    ((continuous_tent D s).pow 2).mul continuous_const
  have hd := hs.1.trans hs.2
  have h := intervalIntegral.integral_mono_on hd (hi.intervalIntegrable 0 D)
    (integrable_area hk hd) (fun _ ht => section_lower hk hc h₀ hD hs ht)
  rw [intervalIntegral.integral_mul_const,tent_integral hs] at h
  exact h

def isoConstant := (36 * Real.pi) ^ ((1:ℝ)/3)

theorem isoConstant_pos : 0 < isoConstant := by unfold isoConstant; positivity

theorem coefficient {v A M : ℝ} (hd : 0 ≤ D) (hm : 0 ≤ M)
    (hv : 0 < v) (hvol : v ≤ D*M) (hA : isoConstant * (D/3 * M^((2:ℝ)/3)) ≤ A) :
    D ≤ 3*A^3 / (4*Real.pi*v^2) := by
  have hpos := isoConstant_pos
  have hcube := pow_le_pow_left₀ (by positivity) hA 3
  have he : isoConstant ^ 3 = 36 * Real.pi := by
    unfold isoConstant
    rw [← Real.rpow_mul_natCast (by positivity),show (1/3:ℝ) * ↑(3:ℕ) = 1 by norm_num,
      Real.rpow_one]
  have hm' : (M ^ ((2:ℝ)/3))^3 = M^2 := by
    rw [← Real.rpow_mul_natCast hm,show (2/3:ℝ) * ↑(3:ℕ) = 2 by norm_num,Real.rpow_two]
  rw [mul_pow,he,mul_pow,hm'] at hcube
  rw [le_div_iff₀ (by positivity)]
  have hsq := pow_le_pow_left₀ hv.le hvol 2
  linarith only [hcube,mul_le_mul_of_nonneg_left hsq
    (show 0 ≤ 4*Real.pi*D by positivity)]

/-- Lemma 22.3 in coordinates along a diameter, given the single inequality
from coarea and three-dimensional isoperimetry. No maximizer, measurability,
Brunn–Minkowski or nondegeneracy assumptions on the slices are needed. -/
theorem diameter_of_integral_bound {A v : ℝ} (hk : IsCompact K) (hc : Convex ℝ K)
    (h₀ : (sectionAt K 0).Nonempty) (hD : (sectionAt K D).Nonempty)
    (hslab : ∀ x ∈ K, x.1 ∈ Icc 0 D) (hv : 0 < v) (hvol : v ≤ volume.real K)
    (harea : isoConstant * (∫ t in (0:ℝ)..D, b K t ^ ((2:ℝ)/3)) ≤ A) :
    D ≤ 3*A^3 / (4*Real.pi*v^2) := by
  obtain ⟨z,hz⟩ := h₀
  have hd : 0 ≤ D := (hslab (0,z) hz).2
  obtain ⟨s,hs,hm⟩ := maximum_b hk hd
  exact coefficient hd (b_nonneg K s) hv ((hvol.trans (volume_bound hk hd hslab hm)))
    ((mul_le_mul_of_nonneg_left (area_lower hk hc ⟨z,hz⟩ hD hs) isoConstant_pos.le).trans harea)

end CrystalLean.Shell.Tent
