module
public import CrystalLean.BoxHull
public import CrystalLean.CubeExact
public import CrystalLean.CubeFaces
public import CrystalLean.Ratios

@[expose] public section
/-! Proposition 11.1. Actual volume and normalized Hausdorff surface
measure for rectangular boxes in four dimensions. The open faces are
pairwise disjoint. The closed faces give a cover with the same areas. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell
open MeasureTheory Metric Set Classification
open scoped ENNReal

namespace Brick
variable {l : Fin 4 → ℝ}

def solid {n : ℕ} (a : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ Icc (0:ℝ) (a i)}

theorem solid_eq {n : ℕ} (a : Fin n → ℝ) :
    solid a = WithLp.ofLp ⁻¹' Icc (fun _ => 0) a := by
  ext x
  exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩,
    fun h i => ⟨h.1 i, h.2 i⟩⟩

theorem solid_volume {n : ℕ} (a : Fin n → ℝ) :
    volume (solid a) = ∏ i, ENNReal.ofReal (a i) := by
  rw [solid_eq, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp

theorem compact (l : Fin 4 → ℝ) : IsCompact (BoxGraph.brick l) := by
  change IsCompact (solid l)
  rw [solid_eq]
  exact (PiLp.homeomorph 2 (fun _ : Fin 4 => ℝ)).isCompact_preimage.mpr isCompact_Icc

abbrev Side := Fin 4 × Bool
def height (l : Fin 4 → ℝ) (p : Side) := if p.2 then l p.1 else 0
def lengths (l : Fin 4 → ℝ) (p : Side) (i : Fin 3) := l (p.1.succAbove i)
def area (l : Fin 4 → ℝ) (p : Side) := ∏ i, ENNReal.ofReal (lengths l p i)

def closedFace (l : Fin 4 → ℝ) (p : Side) : Set V :=
  faceMap p.1 (height l p) '' solid (lengths l p)

def param (a : Fin 3 → ℝ) : Set W3 :=
  WithLp.ofLp ⁻¹' Set.pi univ (fun i => Ioo (0:ℝ) (a i))

theorem param_pi_measurable (a : Fin 3 → ℝ) :
    MeasurableSet (Set.pi univ (fun i => Ioo (0:ℝ) (a i))) :=
  (measurableSet_pi countable_univ).mpr (.inl (fun _ _ => measurableSet_Ioo))

theorem param_volume (a : Fin 3 → ℝ) :
    volume (param a) = ∏ i, ENNReal.ofReal (a i) := by
  rw [param, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (param_pi_measurable a).nullMeasurableSet,
    Real.volume_pi_Ioo (a := fun _ => 0) (b := a)]
  simp

def patch (l : Fin 4 → ℝ) (p : Side) : Set V :=
  faceMap p.1 (height l p) '' param (lengths l p)

theorem patch_measurable (l : Fin 4 → ℝ) (p : Side) : MeasurableSet (patch l p) :=
  (faceMap_isometry _ _).isClosedEmbedding.measurableEmbedding.measurableSet_image'
    ((param_pi_measurable _).preimage (PiLp.volume_preserving_ofLp (Fin 3)).measurable)

theorem patch_area (l : Fin 4 → ℝ) (p : Side) :
    ENNReal.ofReal (Real.pi/6) * (μH[3] : Measure V) (patch l p) = area l p := by
  rw [patch,(faceMap_isometry _ _).hausdorffMeasure_image (Or.inl (by norm_num)),
    hausdorff3_eq_volume,param_volume,area]

theorem closed_area (l : Fin 4 → ℝ) (p : Side) :
    ENNReal.ofReal (Real.pi/6) * (μH[3] : Measure V) (closedFace l p) = area l p := by
  rw [closedFace,(faceMap_isometry _ _).hausdorffMeasure_image (Or.inl (by norm_num)),
    hausdorff3_eq_volume,solid_volume,area]

theorem patch_coord {p : Side} {x : V} (hx : x ∈ patch l p) :
    x p.1 = height l p ∧ ∀ i ≠ p.1, x i ∈ Ioo (0:ℝ) (l i) := by
  obtain ⟨y,hy,rfl⟩ := hx
  refine ⟨by simp [faceMap],fun i hi => ?_⟩
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
  simpa [faceMap] using (show y j ∈ Ioo (0:ℝ) (l (p.1.succAbove j)) from hy j (mem_univ j))

theorem patch_disjoint (hl : ∀ i, 0 < l i) :
    Pairwise (fun p q => Disjoint (patch l p) (patch l q)) := by
  intro p q hne
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨hi,hu⟩ := patch_coord hx
  obtain ⟨hj,_⟩ := patch_coord hy
  have hij : q.1 = p.1 := by
    by_contra h
    have h' := hu q.1 h
    rw [hj,height] at h'
    split at h' <;> simp at h'
  have he : height l p = height l q := hi.symm.trans ((congrArg x hij.symm).trans hj)
  apply hne
  apply Prod.ext hij.symm
  unfold height at he
  rw [hij] at he
  have hp := (hl p.1).ne'
  cases hp' : p.2 <;> cases hq' : q.2 <;> simp_all

theorem interior_coord {x : V} (hx : x ∈ interior (BoxGraph.brick l)) (i : Fin 4) :
    x i ∈ Ioo (0:ℝ) (l i) := by
  let d : V := WithLp.toLp 2 (fun _ => 1)
  let f := fun t : ℝ => x + (t - x i) • d
  have hf : Continuous f := by unfold f; fun_prop
  have hm : f (x i) ∈ interior (BoxGraph.brick l) := by simpa [f] using hx
  have hs : f ⁻¹' BoxGraph.brick l ⊆ Icc (0:ℝ) (l i) := by
    intro t ht
    have ht' : f t i ∈ Icc (0:ℝ) (l i) := ht i
    simpa [f,d] using ht'
  rw [← interior_Icc]
  exact interior_mono hs (preimage_interior_subset_interior_preimage hf hm)

theorem patch_frontier (hl : ∀ i, 0 < l i) (p : Side) :
    patch l p ⊆ frontier (BoxGraph.brick l) := by
  intro x hx
  obtain ⟨hi,hu⟩ := patch_coord hx
  refine ⟨subset_closure (show x ∈ BoxGraph.brick l from ?_),fun h => ?_⟩
  · intro i
    by_cases he : i = p.1
    · rw [he,hi,height]
      split
      · exact ⟨(hl _).le,le_rfl⟩
      · exact ⟨le_rfl,(hl _).le⟩
    · exact Ioo_subset_Icc_self (hu i he)
  · have hh := interior_coord h p.1
    rw [hi,height] at hh
    split at hh <;> simp at hh

theorem frontier_subset (l : Fin 4 → ℝ) :
    frontier (BoxGraph.brick l) ⊆ ⋃ p : Side, closedFace l p := by
  intro x hx
  have hc := (compact l).isClosed.frontier_subset hx
  have cover (p : Side) (he : x p.1 = height l p) : x ∈ closedFace l p := by
    refine ⟨WithLp.toLp 2 (p.1.removeNth x.ofLp), fun j => hc (p.1.succAbove j), ?_⟩
    rw [← he]
    simp only [faceMap,Fin.insertNth_self_removeNth,WithLp.toLp_ofLp]
  by_contra h
  apply hx.2
  let U (i : Fin 4) := (fun y : V => y i) ⁻¹' Ioo (0:ℝ) (l i)
  have hopen (i : Fin 4) : IsOpen (U i) :=
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i)
  refine mem_interior.mpr ⟨⋂ i, U i, ?_,isOpen_iInter_of_finite hopen,?_⟩
  · intro y hy i
    exact Ioo_subset_Icc_self (mem_iInter.mp hy i)
  · apply mem_iInter.mpr
    intro i
    change 0 < x i ∧ x i < l i
    refine ⟨lt_of_le_of_ne (hc i).1 ?_,lt_of_le_of_ne (hc i).2 ?_⟩
    · intro he
      exact h (mem_iUnion.mpr ⟨(i,false),cover (i,false) he.symm⟩)
    · intro he
      exact h (mem_iUnion.mpr ⟨(i,true),cover (i,true) he⟩)

theorem surface_sum (hl : ∀ i, 0 < l i) : surface (BoxGraph.brick l) = ∑ p, area l p := by
  unfold surface
  apply le_antisymm
  · have hu := (measure_mono (frontier_subset l)).trans
      (measure_iUnion_fintype_le (μH[3] : Measure V) (closedFace l))
    apply (mul_le_mul_of_nonneg_left hu bot_le).trans
    rw [Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl (fun p _ => closed_area l p))
  · have h := measure_mono (μ := (μH[3] : Measure V)) (iUnion_subset (patch_frontier hl))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h bot_le)
    rw [measure_iUnion (patch_disjoint hl) (patch_measurable l),tsum_fintype,Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl (fun p _ => (patch_area l p).symm))

end Brick
open Brick
variable {l : Fin 4 → ℝ}

/-- Four-dimensional Lebesgue measure of a brick. -/
theorem volume_brick (hl : ∀ i, 0 < l i) :
    volume (BoxGraph.brick l) = ENNReal.ofReal (l 0 * l 1 * l 2 * l 3) := by
  have h₀ := hl 0
  have h₁ := hl 1
  have h₂ := hl 2
  change volume (solid l) = _
  rw [solid_volume, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul h₀.le]
  simp [Fin.prod_univ_succ,mul_assoc]

/-- The eight facet areas give exactly the normalized boundary measure. -/
theorem surface_brick (hl : ∀ i, 0 < l i) :
    surface (BoxGraph.brick l) = ENNReal.ofReal (Ratios.boxArea (l 0) (l 1) (l 2) (l 3)) := by
  have h₀ := hl 0
  have h₁ := hl 1
  have h₂ := hl 2
  have h₃ := hl 3
  rw [surface_sum hl, Ratios.boxArea, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  norm_num [area,lengths,Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_succ,
    Fin.prod_univ_succ,Fin.succAbove,ENNReal.ofReal_mul (show 0 ≤ l 0*l 1 by positivity),
    ENNReal.ofReal_mul (show 0 ≤ l 0*l 2 by positivity),
    ENNReal.ofReal_mul (show 0 ≤ l 1*l 2 by positivity),
    ENNReal.ofReal_mul h₀.le,ENNReal.ofReal_mul h₁.le]
  ring

theorem volume_brick_ne_top (hl : ∀ i, 0 < l i) :
    volume (BoxGraph.brick l) ≠ ∞ := by
  rw [volume_brick hl]
  exact ENNReal.ofReal_ne_top

theorem surface_brick_ne_top (hl : ∀ i, 0 < l i) :
    surface (BoxGraph.brick l) ≠ ∞ := by
  rw [surface_brick hl]
  exact ENNReal.ofReal_ne_top

theorem volume_brick_real (hl : ∀ i, 0 < l i) :
    (volume (BoxGraph.brick l)).toReal = l 0 * l 1 * l 2 * l 3 := by
  have h₀ := hl 0
  have h₁ := hl 1
  have h₂ := hl 2
  have h₃ := hl 3
  rw [volume_brick hl,ENNReal.toReal_ofReal (by positivity)]

theorem surface_brick_real (hl : ∀ i, 0 < l i) :
    (surface (BoxGraph.brick l)).toReal = Ratios.boxArea (l 0) (l 1) (l 2) (l 3) := by
  have h₀ := hl 0
  have h₁ := hl 1
  have h₂ := hl 2
  have h₃ := hl 3
  rw [surface_brick hl,ENNReal.toReal_ofReal (by unfold Ratios.boxArea; positivity)]

end CrystalLean.Shell
end
