module

public import CrystalLean.ShellTent
public import CrystalLean.ShellSelection
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

@[expose] public section

/-! # Coordinates along an attained diameter (Lemma 22.3)

The intermediate space E has the Euclidean product norm. Passage to ordinary
product coordinates ℝ × ℝ³ for Fubini preserves volume. Hausdorff surface
measure and the metric estimates use E with its Euclidean norm throughout.
-/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell.Tent
open Set MeasureTheory
open scoped RealInnerProductSpace ENNReal

abbrev E := WithLp 2 (ℝ × W)

private theorem attained {X : Type} [MetricSpace X] {S : Set X}
    (hc : IsCompact S) (hne : S.Nonempty) :
    ∃ p ∈ S, ∃ q ∈ S, dist q p = Metric.diam S := by
  have h : Continuous (fun u : X × X => dist u.1 u.2) := continuous_fst.dist continuous_snd
  obtain ⟨⟨q,p⟩,⟨hq,hp⟩,hm⟩ := (hc.prod hc).exists_isMaxOn
    (hne.prod hne) h.continuousOn
  refine ⟨p,hp,q,hq,le_antisymm (Metric.dist_le_diam_of_mem hc.isBounded hq hp) ?_⟩
  apply Metric.diam_le_of_forall_dist_le dist_nonneg
  exact fun x hx y hy => hm (show (x,y) ∈ S ×ˢ S from ⟨hx,hy⟩)

theorem diameter_attained (K : Body) :
    ∃ p ∈ (K : Set V), ∃ q ∈ (K : Set V), dist q p = Metric.diam (K : Set V) :=
  attained K.isCompact K.nonempty

def basicAxes : V ≃ₗᵢ[ℝ] E := by
  have hd : Module.finrank ℝ E = 4 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × W)).finrank_eq,Module.finrank_prod]
    simp [W]
  exact ((stdOrthonormalBasis ℝ E).reindex (finCongr hd)).repr.symm

def pole (D : ℝ) : E := WithLp.toLp 2 (D,0)

theorem pole_norm {D : ℝ} (hD : 0 ≤ D) : ‖pole D‖ = D := by
  rw [pole,WithLp.norm_toLp_fst,Real.norm_eq_abs,abs_of_nonneg hD]

/-- Orthogonal alignment, obtained by a hyperplane reflection. -/
theorem align (x : V) {D : ℝ} (hx : ‖x‖ = D) :
    ∃ e : V ≃ₗᵢ[ℝ] E, e x = pole D := by
  have hD := (norm_nonneg x).trans_eq hx
  have h : ‖basicAxes x‖ = ‖pole D‖ := by rw [basicAxes.norm_map,hx,pole_norm hD]
  exact ⟨basicAxes.trans (ℝ ∙ (basicAxes x - pole D))ᗮ.reflection,Submodule.reflection_sub h⟩

structure Frame (K : Body) where
  start : V
  finish : V
  hstart : start ∈ (K : Set V)
  hfinish : finish ∈ (K : Set V)
  axes : V ≃ₗᵢ[ℝ] E
  aligned : axes (finish-start) = pole (Metric.diam (K : Set V))

theorem frame_exists (K : Body) : Nonempty (Frame K) := by
  obtain ⟨p,hp,q,hq,he⟩ := diameter_attained K
  rw [dist_eq_norm] at he
  obtain ⟨e,he'⟩ := align (q-p) he
  exact ⟨⟨p,q,hp,hq,e,he'⟩⟩

namespace Frame
variable {K : Body} (F : Frame K)

def shift : V ≃ᵢ E := (IsometryEquiv.addLeft (-F.start)).trans F.axes.toIsometryEquiv

theorem shift_apply (x : V) : F.shift x = F.axes (x-F.start) := by
  change F.axes (-F.start + x) = _
  rw [sub_eq_add_neg,add_comm]

theorem shift_start : F.shift F.start = 0 := by rw [shift_apply,sub_self,map_zero]

theorem shift_finish : F.shift F.finish = pole (Metric.diam (K : Set V)) := by
  rw [shift_apply,F.aligned]

def euclidean : Set E := F.shift '' (K : Set V)
def coords (x : V) : ℝ × W := WithLp.ofLp (F.shift x)
def region : Region := F.coords '' (K : Set V)

theorem coords_start : F.coords F.start = (0,0) := by rw [coords,shift_start]; rfl
theorem coords_finish : F.coords F.finish = (Metric.diam (K : Set V),0) := by
  rw [coords,shift_finish]; rfl

theorem endpoint_zero : (sectionAt F.region 0).Nonempty :=
  ⟨0,F.start,F.hstart,F.coords_start⟩

theorem endpoint_diam : (sectionAt F.region (Metric.diam (K : Set V))).Nonempty :=
  ⟨0,F.finish,F.hfinish,F.coords_finish⟩

theorem coords_continuous : Continuous F.coords :=
  (WithLp.prod_continuous_ofLp 2 ℝ W).comp F.shift.continuous

theorem region_compact : IsCompact F.region := K.isCompact.image F.coords_continuous

theorem region_convex (hc : Convex ℝ (K : Set V)) : Convex ℝ F.region := by
  have h := ((hc.translate (-F.start)).linear_image F.axes.toLinearEquiv.toLinearMap).linear_image
    (WithLp.linearEquiv 2 ℝ (ℝ × W)).toLinearMap
  rw [image_image,image_image] at h
  exact h

theorem coords_preserving : MeasurePreserving F.coords volume volume :=
  (WithLp.volume_preserving_ofLp ℝ W).comp
    (F.axes.measurePreserving.comp (measurePreserving_add_left volume (-F.start)))

theorem region_volume : volume F.region = volume (K : Set V) := by
  have hi : Function.Injective F.coords :=
    (WithLp.linearEquiv 2 ℝ (ℝ × W)).injective.comp F.shift.injective
  have h := F.coords_preserving.measure_preimage F.region_compact.measurableSet.nullMeasurableSet
  rw [region,preimage_image_eq _ hi] at h
  exact h.symm

theorem region_volume_real : volume.real F.region = volume.real (K : Set V) :=
  congrArg ENNReal.toReal F.region_volume

theorem region_surface :
    ENNReal.ofReal (Real.pi/6) * (μH[3] : Measure E) (frontier F.euclidean) =
      surface (K : Set V) := by
  have he : F.shift '' frontier (K : Set V) = frontier F.euclidean :=
    F.shift.toHomeomorph.image_frontier _
  rw [← he,F.shift.hausdorffMeasure_image,surface]

theorem fst_dist (x y : V) : dist (F.coords x).1 (F.coords y).1 ≤ dist x y := by
  rw [← F.shift.dist_eq x y,dist_eq_norm,dist_eq_norm]
  exact WithLp.norm_fst_le ℝ (F.shift x - F.shift y)

theorem slab : ∀ x ∈ F.region, x.1 ∈ Icc 0 (Metric.diam (K : Set V)) := by
  rintro _ ⟨x,hx,rfl⟩
  have hp := (F.fst_dist x F.start).trans
    (Metric.dist_le_diam_of_mem K.isCompact.isBounded hx F.hstart)
  have hq := (F.fst_dist x F.finish).trans
    (Metric.dist_le_diam_of_mem K.isCompact.isBounded hx F.hfinish)
  rw [coords_start,Real.dist_eq] at hp
  rw [coords_finish,Real.dist_eq] at hq
  simp only [sub_zero] at hp hq
  exact ⟨by linarith only [(abs_le.mp hq).1],(abs_le.mp hp).2⟩

end Frame

/-! ## Geometry of the sections -/

theorem convex_section {K : Region} (hc : Convex ℝ K) (t : ℝ) :
    Convex ℝ (sectionAt K t) := by
  intro x hx y hy a b ha hb hs
  have h := hc (show (t,x) ∈ K from hx) (show (t,y) ∈ K from hy) ha hb hs
  have he : a • (t,x) + b • (t,y) = (t,a • x + b • y) := by
    apply Prod.ext
    · change a*t + b*t = t
      rw [← add_mul,hs,one_mul]
    · rfl
  rw [he] at h
  exact h

theorem interior_section {K : Region} {t : ℝ} {x : W} (h : (t,x) ∈ interior K) :
    x ∈ interior (sectionAt K t) :=
  mem_interior_iff_mem_nhds.mpr
    ((continuous_const.prodMk continuous_id : Continuous (fun u : W => (t,u))).continuousAt
      (mem_interior_iff_mem_nhds.mp h))

theorem frontier_section {K : Region} (hk : IsCompact K) (t : ℝ) :
    frontier (sectionAt K t) ⊆ sectionAt (frontier K) t := by
  intro x hx
  rw [frontier,(compact_section hk t).isClosed.closure_eq] at hx
  exact ⟨subset_closure hx.1,fun h => hx.2 (interior_section h)⟩

private theorem interior_ray {K : Region} (hc : Convex ℝ K) {s u t : ℝ}
    {x z : W} (hx : (s,x) ∈ interior K) (hz : (u,z) ∈ K) {r : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (he : t = r*s+(1-r)*u) :
    (interior (sectionAt K t)).Nonempty := by
  have h := hc.combo_interior_self_mem_interior hx hz hr (sub_nonneg.mpr hr') (by ring)
  refine ⟨r • x + (1-r) • z,interior_section ?_⟩
  have hh : (t,r • x + (1-r) • z) = r • (s,x) + (1-r) • (u,z) := Prod.ext he rfl
  rw [hh]
  exact h

theorem interior_nonempty_section {K : Region} (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) {D : ℝ} (h₀ : (sectionAt K 0).Nonempty)
    (hD : (sectionAt K D).Nonempty) {t : ℝ} (ht : t ∈ Ioo 0 D) :
    (interior (sectionAt K t)).Nonempty := by
  obtain ⟨⟨s,x⟩,hx⟩ := hi
  rcases le_total t s with h | h
  · obtain ⟨z,hz⟩ := h₀
    have hs := ht.1.trans_le h
    exact interior_ray hc hx hz (div_pos ht.1 hs) ((div_le_one hs).mpr h)
      (by rw [mul_zero,add_zero,div_mul_cancel₀ _ hs.ne'])
  · obtain ⟨z,hz⟩ := hD
    have hd := sub_pos.mpr (h.trans_lt ht.2)
    apply interior_ray hc hx hz (div_pos (sub_pos.mpr ht.2) hd)
      ((div_le_one hd).mpr (sub_le_sub_left h D))
    linarith only [div_mul_cancel₀ (D-t) hd.ne']

namespace Frame
variable {K : Body} (F : Frame K)

def chart : V ≃ₜ ℝ × W :=
  F.shift.toHomeomorph.trans (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ W).toHomeomorph

theorem region_interior (hi : (interior (K : Set V)).Nonempty) :
    (interior F.region).Nonempty := by
  change (interior (F.chart '' (K : Set V))).Nonempty
  rw [← F.chart.image_interior]
  exact hi.image _

theorem region_frontier :
    frontier F.region = F.chart '' frontier (K : Set V) :=
  (F.chart.image_frontier _).symm

theorem boundary_section (t : ℝ) :
    frontier (sectionAt F.region t) ⊆ sectionAt (F.chart '' frontier (K : Set V)) t := by
  rw [← F.region_frontier]
  exact frontier_section F.region_compact t

theorem sections (hc : Convex ℝ (K : Set V)) (hi : (interior (K : Set V)).Nonempty)
    {t : ℝ} (ht : t ∈ Ioo 0 (Metric.diam (K : Set V))) :
    IsCompact (sectionAt F.region t) ∧ Convex ℝ (sectionAt F.region t) ∧
      (interior (sectionAt F.region t)).Nonempty :=
  ⟨compact_section F.region_compact t,convex_section (F.region_convex hc) t,
    interior_nonempty_section (F.region_convex hc) (F.region_interior hi) F.endpoint_zero
      F.endpoint_diam ht⟩

/-- The first coordinate along the diameter is 1-Lipschitz. -/
theorem coordinate_lipschitz : LipschitzWith 1 (fun x => (F.coords x).1) :=
  LipschitzWith.of_dist_le_mul (by intro x y; simpa using F.fst_dist x y)

/-- The only remaining geometric input in this reduction is the combined
coarea and three-dimensional isoperimetric bound on the chosen frame. -/
theorem diameter_bound {A v : ℝ} (hc : Convex ℝ (K : Set V))
    (hv : 0 < v) (hvol : v ≤ volume.real (K : Set V))
    (harea : isoConstant *
      (∫ t in (0:ℝ)..Metric.diam (K : Set V), b F.region t ^ ((2:ℝ)/3)) ≤ A) :
    Metric.diam (K : Set V) ≤ 3*A^3 / (4*Real.pi*v^2) :=
  diameter_of_integral_bound F.region_compact (F.region_convex hc) F.endpoint_zero
    F.endpoint_diam F.slab hv (hvol.trans_eq F.region_volume_real.symm) harea

end Frame

theorem diameter_of_admissible {K : Body} {A v : ℝ} (h : admissible A v K) (hv : 0 < v)
    (harea : ∀ F : Frame K, isoConstant *
      (∫ t in (0:ℝ)..Metric.diam (K : Set V), b F.region t ^ ((2:ℝ)/3)) ≤ A) :
    Metric.diam (K : Set V) ≤ 3*A^3 / (4*Real.pi*v^2) := by
  obtain ⟨F⟩ := frame_exists K
  have hv' : v ≤ volume.real (K : Set V) := by
    have hh := ENNReal.toReal_mono K.isCompact.measure_lt_top.ne h.2.1
    rwa [ENNReal.toReal_ofReal hv.le] at hh
  exact F.diameter_bound h.1 hv hv' (harea F)

/-! ## Separate geometric inputs

The reduction below keeps the two geometric inequalities explicit. The
three-dimensional isoperimetric inequality and the coarea estimate are
hypotheses here. No measurability of the Hausdorff areas of individual
slices is added as an assumption.
-/

def area₂ {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (S : Set X) :=
  ENNReal.ofReal (Real.pi/4) * (μH[2] : Measure X) S

def IsoperimetricThree : Prop :=
  ∀ S : Set W, IsCompact S → Convex ℝ S → (interior S).Nonempty →
    ENNReal.ofReal (isoConstant * (volume.real S)^((2:ℝ)/3)) ≤ area₂ (frontier S)

namespace Frame
variable {K : Body} (F : Frame K)

def insertAt (t : ℝ) (z : W) : E := WithLp.toLp 2 (t,z)

theorem insert_isometry (t : ℝ) : Isometry (insertAt t) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  have he : insertAt t x - insertAt t y = WithLp.toLp 2 ((0:ℝ),x-y) := by
    change WithLp.toLp 2 (t-t,x-y) = _
    rw [sub_self]
  rw [he,WithLp.norm_toLp_snd]

def fiber (t : ℝ) : Set V :=
  frontier (K : Set V) ∩ {x | (F.coords x).1 = t}

theorem boundary_in_fiber (t : ℝ) :
    (F.shift.symm ∘ insertAt t) '' frontier (sectionAt F.region t) ⊆ F.fiber t := by
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨x,hx,hx'⟩ := F.boundary_section t hz
  have he : F.shift x = insertAt t z := congrArg (WithLp.toLp 2) hx'
  rw [Function.comp_apply,← he,IsometryEquiv.symm_apply_apply]
  exact ⟨hx,congrArg Prod.fst hx'⟩

theorem boundary_area_le (t : ℝ) :
    area₂ (frontier (sectionAt F.region t)) ≤ area₂ (F.fiber t) := by
  have hi := F.shift.symm.isometry.comp (insert_isometry t)
  unfold area₂
  apply mul_le_mul_right
  rw [← hi.hausdorffMeasure_image (Or.inl (by norm_num : (0:ℝ) ≤ 2))]
  exact measure_mono (F.boundary_in_fiber t)

def Coarea : Prop :=
  (∫⁻ t in Ioc 0 (Metric.diam (K : Set V)), area₂ (F.fiber t)) ≤ surface (K : Set V)

theorem section_isoperimetry (hiso : IsoperimetricThree)
    (hc : Convex ℝ (K : Set V)) (hi : (interior (K : Set V)).Nonempty)
    {t : ℝ} (ht : t ∈ Ioo 0 (Metric.diam (K : Set V))) :
    ENNReal.ofReal (isoConstant * (b F.region t)^((2:ℝ)/3)) ≤ area₂ (F.fiber t) := by
  obtain ⟨hk,hc',hi'⟩ := F.sections hc hi ht
  exact (hiso _ hk hc' hi').trans (F.boundary_area_le t)

theorem area_bound (hiso : IsoperimetricThree) (hco : F.Coarea)
    (hc : Convex ℝ (K : Set V)) (hi : (interior (K : Set V)).Nonempty) :
    ENNReal.ofReal (isoConstant *
      (∫ t in (0:ℝ)..Metric.diam (K : Set V), b F.region t ^ ((2:ℝ)/3))) ≤ surface (K : Set V) := by
  let D := Metric.diam (K : Set V)
  have hd : 0 ≤ D := Metric.diam_nonneg
  have hint : IntegrableOn (fun t => isoConstant * (b F.region t)^((2:ℝ)/3)) (Ioc 0 D) :=
    (integrable_area F.region_compact hd).1.const_mul _
  have hn : ∀ᵐ t ∂(volume.restrict (Ioc 0 D)),
      0 ≤ isoConstant * (b F.region t)^((2:ℝ)/3) :=
    Filter.Eventually.of_forall (fun t =>
      mul_nonneg isoConstant_pos.le (Real.rpow_nonneg (b_nonneg _ _) _))
  rw [intervalIntegral.integral_of_le hd,← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal hint hn]
  refine le_trans ?_ hco
  apply lintegral_mono_ae
  have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ D := by simp [ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hne] with t ht ht'
  exact F.section_isoperimetry hiso hc hi ⟨ht.1,lt_of_le_of_ne ht.2 ht'⟩

end Frame

/-- Exact conclusion of Lemma 22.3 reduced to the two stated geometric
inputs, in the original four-dimensional Euclidean space. -/
theorem diameter_from_geometry {K : Body} {A v : ℝ}
    (hK : admissible A v K) (hA : 0 ≤ A) (hv : 0 < v)
    (hiso : IsoperimetricThree) (hco : ∀ F : Frame K, F.Coarea) :
    Metric.diam (K : Set V) ≤ 3*A^3 / (4*Real.pi*v^2) := by
  apply diameter_of_admissible hK hv
  intro F
  have h := F.area_bound hiso (hco F) hK.1 (admissible_interior hv hK)
  rw [hK.2.2] at h
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal hA] at hh
  rw [ENNReal.toReal_ofReal'] at hh
  exact (le_max_left _ _).trans hh

end CrystalLean.Shell.Tent
