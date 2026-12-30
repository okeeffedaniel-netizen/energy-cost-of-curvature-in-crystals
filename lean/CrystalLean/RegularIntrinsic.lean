module
public import CrystalLean.RegularOpen
public import CrystalLean.RegularBoundary
public import Mathlib.Analysis.Normed.Affine.AddTorsor

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.ModelUnfolding
open scoped unitInterval ENNReal
open Set Polytope Metric

/-! # The intrinsic metric on the full boundary in unfolding charts

The infimum runs over continuous paths in the entire frontier, including
paths through the one-skeleton. Short straight segments in a tangent
plane lift to paths of exactly the same length. Competitors remaining
in a chart unfold isometrically in length. Competitors that leave a
larger neighbourhood already pay more than the local straight distance. -/

def frontierDistance (P : Set E) (x y : E) : ℝ≥0∞ :=
  ⨅ p : Path x y, ⨅ (_ : ∀ t, p t ∈ frontier P), p.length

variable {P : Set E} {x y z : E}

theorem frontierDistance_le (p : Path x y) (hp : ∀ t, p t ∈ frontier P) :
    frontierDistance P x y ≤ p.length :=
  iInf_le_of_le p (iInf_le_of_le hp le_rfl)

theorem edist_le_frontierDistance (P : Set E) (x y : E) :
    edist x y ≤ frontierDistance P x y :=
  le_iInf fun p => le_iInf fun _ => p.edist_le_length

private theorem segment_length (x y : E) : (Path.segment x y).length = edist x y := by
  refine le_antisymm ?_ (Path.segment x y).edist_le_length
  rw [Path.length_eq_eVariationOn,edist_dist]
  apply iSup_le
  rintro ⟨n,t,hm,_⟩
  let d (i : ℕ) := (t i : ℝ) * dist x y
  have hd : Monotone d := by
    intro i j hij
    exact mul_le_mul_of_nonneg_right (hm hij) dist_nonneg
  calc
    _ = ∑ i ∈ Finset.range n, ENNReal.ofReal (d (i+1) - d i) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      change edist (Path.segment x y (t (i+1))) (Path.segment x y (t i)) = _
      have hr : (t i : ℝ) ≤ t (i+1) := hm (Nat.le_succ i)
      rw [edist_dist,Path.segment_apply,Path.segment_apply,dist_lineMap_lineMap,Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr hr),sub_mul]
    _ = ENNReal.ofReal (d n - d 0) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.mpr (hd (Nat.le_succ i))),
        Finset.sum_range_sub]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      unfold d
      have h₀ := mul_nonneg (unitInterval.nonneg (t 0)) (dist_nonneg (x := x) (y := y))
      have hn := mul_le_mul_of_nonneg_right (unitInterval.le_one (t n))
        (dist_nonneg (x := x) (y := y))
      linarith

namespace FoldChart
variable (C : FoldChart P)

theorem source_frontier (h : FiniteHull P) (hi : (interior P).Nonempty) :
    C.source ⊆ frontier P := fun _ hx => ((h.regular_iff hi).mp hx.2).1

/-- Each chart source contains an open neighbourhood relative to the
whole frontier. -/
theorem source_ball (h : FiniteHull P) (hi : (interior P).Nonempty) (hx : x ∈ C.source) :
    ∃ ε > 0, ∀ y ∈ frontier P, dist y x < ε → y ∈ C.source := by
  have hr : RegularAt P x := hx.2
  obtain ⟨ε,hε,hs⟩ := h.local_constraints hi hr.1
  refine ⟨ε,hε,?_⟩
  intro y hy hd
  have hsub := (hs y hd).2
  exact ⟨fun f hf => hx.1 f (hsub f hf),
    hr.of_subset (h.compact.isClosed.frontier_subset hy) (h.boundary_facet hi hy) hsub⟩

/-- The straight segment in the tangent plane lifts by the inverse chart. -/
theorem lift_segment (h : FiniteHull P) (hi : (interior P).Nonempty)
    (hy : y ∈ C.source) (hz : z ∈ C.source)
    (hs : segment ℝ (C.unfoldPoint y) (C.unfoldPoint z) ⊆ C.target) :
    ∃ p : Path y z, (∀ t, p t ∈ C.source) ∧
      p.length = edist (C.unfoldPoint y) (C.unfoldPoint z) := by
  let q := Path.segment (C.unfoldPoint y) (C.unfoldPoint z)
  have hq (t : I) : q t ∈ C.target := by
    apply hs
    rw [segment_eq_image_lineMap]
    exact ⟨t,t.property,(Path.segment_apply _ _ t).symm⟩
  let p : Path y z :=
    { toFun := C.refold ∘ q
      continuous_toFun := (C.refold_continuous h hi).comp_continuous q.continuous hq
      source' := by rw [Function.comp_apply,q.source,C.refold_unfold hy]
      target' := by rw [Function.comp_apply,q.target,C.refold_unfold hz] }
  have hp (t : I) : p t ∈ C.source := C.refold_mem (hq t)
  refine ⟨p,hp,?_⟩
  have he := C.arcLength_eq (a := 0) (b := 1) p.continuous
    (fun t _ => (hp t).2) (fun t _ => (hp t).1)
  have hmap : C.unfoldPoint ∘ p = q := funext fun t => C.unfold_refold (hq t)
  rw [hmap] at he
  exact he.symm.trans (segment_length _ _)

/-- A pointwise estimate for a path possibly leaving this chart. -/
theorem competitor_bound (h : FiniteHull P) (hi : (interior P).Nonempty)
    {r : ℝ} (hr : ∀ u ∈ frontier P, dist u x < r → u ∈ C.source)
    (hshort : dist y x + dist (C.unfoldPoint y) (C.unfoldPoint z) ≤ r)
    (p : Path y z) (hp : ∀ t, p t ∈ frontier P) :
    edist (C.unfoldPoint y) (C.unfoldPoint z) ≤ p.length := by
  by_cases hstay : ∀ t, p t ∈ C.source
  · let q := C.unfoldPath (h.facets_finite hi) p
      (fun t => (hstay t).2) (fun t => (hstay t).1)
    exact q.edist_le_length.trans_eq (C.unfoldPath_length _ _ _ _)
  push Not at hstay
  obtain ⟨t,ht⟩ := hstay
  have hfar : r ≤ dist (p t) x := le_of_not_gt (fun e => ht (hr _ (hp t) e))
  have hle : dist (C.unfoldPoint y) (C.unfoldPoint z) ≤ dist (p t) y := by
    linarith only [hshort,hfar,dist_triangle (p t) y x]
  rw [Path.length_eq_eVariationOn]
  have he := eVariationOn.edist_le p (mem_univ t) (mem_univ 0)
  rw [p.source,edist_dist] at he
  rw [edist_dist]
  exact (ENNReal.ofReal_le_ofReal hle).trans he

/-- Small frontier balls lie in the source, and their images lie
inside the specified tangent ball. -/
private theorem shrink (h : FiniteHull P) (hi : (interior P).Nonempty) (hx : x ∈ C.source)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ε ≤ η ∧ ∀ y ∈ frontier P, dist y x < ε →
      y ∈ C.source ∧ dist (C.unfoldPoint y) (C.unfoldPoint x) < η := by
  obtain ⟨r,hr,hb⟩ := C.source_ball h hi hx
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp
    (C.unfold_continuous (h.facets_finite hi) x hx) η hη
  refine ⟨min η (min r δ),lt_min hη (lt_min hr hδ),min_le_left _ _,?_⟩
  intro y hy hdist
  obtain ⟨hr',hδ'⟩ := lt_min_iff.mp (lt_min_iff.mp hdist).2
  exact ⟨hb _ hy hr',hd (hb _ hy hr') hδ'⟩

theorem intrinsic_local (h : FiniteHull P) (hi : (interior P).Nonempty) (hx : x ∈ C.source) :
    ∃ ε > 0, ∀ y ∈ frontier P, dist y x < ε → ∀ z ∈ frontier P, dist z x < ε →
      frontierDistance P y z = edist (C.unfoldPoint y) (C.unfoldPoint z) := by
  obtain ⟨r,hr,hb⟩ := C.source_ball h hi hx
  have hx' : C.unfoldPoint x ∈ C.target := ⟨x,hx,rfl⟩
  obtain ⟨δ,hδ,hd⟩ := C.target_ball h hi hx'
  let η := min (r/3) δ
  have hη : 0 < η := lt_min (by positivity) hδ
  obtain ⟨ε,hε,hle,hs⟩ := C.shrink h hi hx hη
  refine ⟨ε,hε,?_⟩
  intro y hy hy' z hz hz'
  obtain ⟨hys,hᵧ⟩ := hs y hy hy'
  obtain ⟨hzs,h_z⟩ := hs z hz hz'
  have hshort : dist y x + dist (C.unfoldPoint y) (C.unfoldPoint z) ≤ r := by
    have hu : η ≤ r/3 := min_le_left _ _
    linarith only [hy',hle,hᵧ,h_z,hu,
      dist_triangle_right (C.unfoldPoint y) (C.unfoldPoint z) (C.unfoldPoint x)]
  have hseg : segment ℝ (C.unfoldPoint y) (C.unfoldPoint z) ⊆ C.target := by
    have ht : segment ℝ (C.unfoldPoint y) (C.unfoldPoint z) ⊆ (C.tangent : Set E) :=
      C.tangent.convex.segment_subset (C.unfold_tangent hys.2 hys.1) (C.unfold_tangent hzs.2 hzs.1)
    have hm := (convex_ball (C.unfoldPoint x) η).segment_subset
      (mem_ball.mpr hᵧ) (mem_ball.mpr h_z)
    intro u hu
    exact hd _ (ht hu) ((mem_ball.mp (hm hu)).trans_le (min_le_right _ _))
  obtain ⟨p,hp,he⟩ := C.lift_segment h hi hys hzs hseg
  refine le_antisymm ((frontierDistance_le p (fun t => C.source_frontier h hi (hp t))).trans_eq he)
    (le_iInf fun q => le_iInf fun hq => C.competitor_bound h hi hb hshort q hq)

end FoldChart

def frontierBall (P : Set E) (x : E) (r : ℝ) : Set E :=
  {y ∈ frontier P | frontierDistance P x y < ENNReal.ofReal r}

/-- Every regular point has an intrinsic ball isometric under unfolding
to a full open ball in the three-dimensional tangent plane. -/
theorem FoldChart.intrinsic_ball (C : FoldChart P) (h : FiniteHull P)
    (hi : (interior P).Nonempty) (hx : x ∈ C.source) :
    ∃ r > 0, frontierBall P x r ⊆ C.source ∧
      BijOn C.unfoldPoint (frontierBall P x r)
        ((C.tangent : Set E) ∩ ball (C.unfoldPoint x) r) ∧
      ∀ y ∈ frontierBall P x r, ∀ z ∈ frontierBall P x r,
        frontierDistance P y z = edist (C.unfoldPoint y) (C.unfoldPoint z) := by
  obtain ⟨ε,hε,he⟩ := C.intrinsic_local h hi hx
  obtain ⟨δ,hδ,hd⟩ := C.source_ball h hi hx
  obtain ⟨η,hη,hb⟩ := C.lift_ball h hi hx
  let r := min ε (min δ η)
  have hr : 0 < r := lt_min hε (lt_min hδ hη)
  have h₁ : r ≤ ε := min_le_left _ _
  have h₂ : r ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : r ≤ η := (min_le_right _ _).trans (min_le_right _ _)
  have hnear (y : E) (hy : y ∈ frontierBall P x r) : dist y x < r := by
    have hh := (edist_le_frontierDistance P x y).trans_lt hy.2
    rw [edist_dist,dist_comm] at hh
    exact lt_of_not_ge (fun hn => hh.not_ge (ENNReal.ofReal_le_ofReal hn))
  have hsub : frontierBall P x r ⊆ C.source := fun y hy =>
    hd _ hy.1 ((hnear y hy).trans_le h₂)
  have hx' := C.source_frontier h hi hx
  have hx0 : dist x x < ε := by rwa [dist_self]
  refine ⟨r,hr,hsub,⟨?_,C.unfold_injective.mono hsub,?_⟩,?_⟩
  · intro y hy
    have hs := hsub hy
    refine ⟨C.unfold_tangent hs.2 hs.1,mem_ball.mpr ?_⟩
    have hh := hy.2
    rw [he x hx' hx0 y hy.1 ((hnear y hy).trans_le h₁),edist_dist,dist_comm] at hh
    exact lt_of_not_ge (fun hn => hh.not_ge (ENNReal.ofReal_le_ofReal hn))
  · rintro z ⟨hz,hm⟩
    have hz' := mem_ball.mp hm
    obtain ⟨y,hy,hz'',hy'⟩ := hb z hz (hz'.trans_le h₃)
    have hf := C.source_frontier h hi hy
    refine ⟨y,⟨hf,?_⟩,hz''⟩
    rw [he x hx' hx0 y hf (hy'.trans_lt (hz'.trans_le h₁)),edist_dist,hz'',dist_comm]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hz'
  · exact fun y hy z hz => he y hy.1 ((hnear y hy).trans_le h₁)
      z hz.1 ((hnear z hz).trans_le h₁)

end CrystalLean.Classification.ModelUnfolding
end
