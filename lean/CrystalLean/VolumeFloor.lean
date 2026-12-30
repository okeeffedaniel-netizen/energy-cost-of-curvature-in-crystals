module
public import CrystalLean.VolumeRatios
public import CrystalLean.CubeCongruence
public import CrystalLean.SimilarAdmissible
public import CrystalLean.NoncubeBox
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope
open MeasureTheory Set Shell
open scoped ENNReal RealInnerProductSpace

/-! # §11, selection by a volume floor at given area. -/

variable {P : Set E} {A v : ℝ} {K : Body}

theorem model_surface (h : Model P) : 0 < surface P ∧ surface P < ⊤ := by
  cases h with
  | box l hl =>
    have h₀ := hl 0
    have h₁ := hl 1
    have h₂ := hl 2
    have h₃ := hl 3
    rw [surface_brick hl]
    exact ⟨ENNReal.ofReal_pos.mpr (by unfold Ratios.boxArea; positivity),ENNReal.ofReal_lt_top⟩
  | simplex =>
    rw [SimplexModelHull.surface_region]
    exact ⟨one_pos,ENNReal.one_lt_top⟩
  | prism L hL =>
    rw [PrismModelHull.surface_region hL]
    exact ⟨ENNReal.ofReal_pos.mpr (by positivity),ENNReal.ofReal_lt_top⟩

theorem listed_surface (h : Listed P) : 0 < surface P ∧ surface P < ⊤ := by
  obtain ⟨M,o,Q,s,hm,hs,rfl⟩ := h
  rw [surface_similarity _ _ _ hs]
  obtain ⟨hp,hf⟩ := model_surface hm
  exact ⟨pos_iff_ne_zero.mpr
    (mul_ne_zero (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hs).ne') hp.ne'),
    ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hf⟩

theorem model_admissible_iff (h : Model P) (hA : 0 < A) :
    (∃ K : Body, SimilarTo P (K : Set V) ∧ admissible A v K) ↔
      v / A ^ (4/3 : ℝ) ≤ volumeRatio P := by
  obtain ⟨hc,hi⟩ := model_hull h
  obtain ⟨hp,hf⟩ := model_surface h
  let B : Body := ⟨⟨P,hc.compact⟩,hi.mono interior_subset⟩
  have e := similar_admissible_iff (v := v) B hc.convex hp hf hA
  refine Iff.trans ?_ e
  constructor
  · rintro ⟨K,⟨o,Q,s,hs,he⟩,hk⟩
    exact ⟨o,Q,s,K,hs,he,hk⟩
  · rintro ⟨o,Q,s,K,hs,he,hk⟩
    exact ⟨K,⟨o,Q,s,hs,he⟩,hk⟩

theorem simplex_admissible_iff (hA : 0 < A) :
    (∃ K : Body, SimilarTo SimplexModelHull.region (K : Set V) ∧ admissible A v K) ↔
      v / A ^ (4/3 : ℝ) ≤ 1/24 := by
  rw [model_admissible_iff .simplex hA,simplex_ratio (.refl _)]

theorem prism_admissible_iff (hA : 0 < A) :
    (∃ K : Body, IsPrism (K : Set V) ∧ admissible A v K) ↔
      v / A ^ (4/3 : ℝ) ≤ Ratios.prismMax := by
  constructor
  · rintro ⟨K,⟨L,hL,h⟩,_,hv,ha⟩
    exact ((volume_bound_iff K hA ha).mp hv).trans (prism_extremum hL h).1
  · intro hr
    have hL : 0 < Ratios.bestLength := by unfold Ratios.bestLength; positivity
    rw [← (prism_extremum hL (.refl _)).2.mpr rfl] at hr
    obtain ⟨K,h,ha⟩ := (model_admissible_iff (.prism _ hL) hA).mpr hr
    exact ⟨K,⟨_,hL,h⟩,ha⟩

def Selected (A v : ℝ) (K : Body) : Prop :=
  admissible A v K ∧ CompatiblePolytope (K : Set V)

theorem IsRegularCube.compatible (hc : IsRegularCube P) : CompatiblePolytope P :=
  compatiblePolytope_iff.mpr (SimilarTo.listed hc (.box (fun _ => 1) (fun _ => one_pos)))

theorem Selected.bounds (h : Selected A v K) (hA : 0 < A) :
    v / A ^ (4/3 : ℝ) ≤ volumeRatio (K : Set V) ∧ volumeRatio (K : Set V) ≤ 1/16 :=
  ⟨(volume_bound_iff K hA h.1.2.2).mp h.1.2.1,
    (listed_ratio (compatiblePolytope_iff.mp h.2)).1⟩

theorem Selected.box (h : Selected A v K) (hA : 0 < A)
    (hr : Ratios.prismMax < v / A ^ (4/3 : ℝ)) : IsBox (K : Set V) :=
  above_prism_box (compatiblePolytope_iff.mp h.2) (hr.trans_le (h.bounds hA).1)

theorem floor_le (hA : 0 < A) : v / A ^ (4/3 : ℝ) ≤ 1/16 ↔ v ≤ A ^ (4/3 : ℝ) / 16 := by
  rw [div_le_iff₀ (by positivity)]
  ring_nf

theorem fixed_cube (hA : 0 < A) : IsRegularCube (regularCube A : Set V) := by
  exact (cube_congruence_iff hA |>.mp
    ⟨0,LinearIsometryEquiv.refl ℝ E,by simp⟩).2

theorem selected_iff (hA : 0 < A) :
    (∃ K, Selected A v K) ↔ v / A ^ (4/3 : ℝ) ≤ 1/16 := by
  constructor
  · rintro ⟨K,h⟩
    exact (h.bounds hA).1.trans (h.bounds hA).2
  · intro h
    exact ⟨regularCube A,(regularCube_admissible hA).mpr ((floor_le hA).mp h),
      (fixed_cube hA).compatible⟩

theorem critical_iff (hA : 0 < A) (hr : v / A ^ (4/3 : ℝ) = 1/16) :
    Selected A v K ↔
      ∃ (o : E) (Q : E ≃ₗᵢ[ℝ] E), (fun x => o + Q x) '' (regularCube A : Set V) = (K : Set V) := by
  rw [cube_congruence_iff hA]
  constructor
  · intro h
    have ⟨hl,hu⟩ := h.bounds hA
    rw [hr] at hl
    exact ⟨h.1.2.2,(listed_ratio (compatiblePolytope_iff.mp h.2)).2.mp (le_antisymm hu hl)⟩
  · rintro ⟨ha,hc⟩
    refine ⟨⟨hc.compatible.1.convex,?_,ha⟩,hc.compatible⟩
    rw [volume_bound_iff K hA ha,hr,hc.ratio]

/-- At any lower floor a second box is feasible and has a different ratio. -/
theorem subcritical_box (hA : 0 < A) (hr : v / A ^ (4/3 : ℝ) < 1/16) :
    ∃ K, Selected A v K ∧ IsBox (K : Set V) ∧ volumeRatio (K : Set V) < 1/16 := by
  obtain ⟨l,hl,hlo,hhi⟩ := noncube_box hr
  obtain ⟨K,h,ha⟩ := (model_admissible_iff (.box _ hl) hA).mpr hlo.le
  exact ⟨K,⟨ha,compatiblePolytope_iff.mpr (h.listed (.box _ hl))⟩,
    ⟨l,hl,h⟩,h.ratio.trans_lt hhi⟩

/-- The last assertion of §11 includes existence, to exclude vacuous uniqueness. -/
theorem unique_shape_iff (hA : 0 < A) :
    (∃ B, Selected A v B ∧ ∀ K, Selected A v K → SimilarTo (B : Set V) (K : Set V)) ↔
      v / A ^ (4/3 : ℝ) = 1/16 := by
  constructor
  · rintro ⟨B,hb,hu⟩
    have h := (selected_iff hA).mp ⟨B,hb⟩
    refine h.eq_or_lt.resolve_right (fun hh => ?_)
    obtain ⟨K,hK,_,hlt⟩ := subcritical_box hA hh
    have hc : Selected A v (regularCube A) :=
      ⟨(regularCube_admissible hA).mpr ((floor_le hA).mp h),(fixed_cube hA).compatible⟩
    exact hlt.ne ((hu K hK).ratio.trans ((hu _ hc).ratio.symm.trans (fixed_cube hA).ratio))
  · intro he
    refine ⟨regularCube A,⟨(regularCube_admissible hA).mpr ((floor_le hA).mp he.le),
      (fixed_cube hA).compatible⟩,fun K hK => ?_⟩
    obtain ⟨o,Q,h⟩ := (critical_iff hA he).mp hK
    exact ⟨o,Q,1,one_pos,by simpa using h⟩

end CrystalLean.Classification.Polytope
end
