module

public import CrystalLean.CubeHausdorff

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

/-!
The four-dimensional unit cube used in the shell feasibility argument.
Each of the eight faces is the isometric image of a three-dimensional cube.
A bound from above on their combined surface area suffices for rescaling.
-/

/-- The solid Euclidean cube, including its boundary. -/
def solidCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ Icc (0:ℝ) 1}

theorem solidCube_eq (n : ℕ) :
    solidCube n = WithLp.ofLp ⁻¹' Icc (fun _ => 0) (fun _ => 1) := by
  ext x
  exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩,
    fun h i => ⟨h.1 i, h.2 i⟩⟩

theorem zero_mem_solidCube (n : ℕ) : 0 ∈ solidCube n :=
  fun _ => ⟨le_rfl, zero_le_one⟩

theorem compact_solidCube (n : ℕ) : IsCompact (solidCube n) := by
  rw [solidCube_eq]
  exact (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).isCompact_preimage.mpr isCompact_Icc

theorem convex_solidCube (n : ℕ) : Convex ℝ (solidCube n) := by
  rw [solidCube_eq]
  exact (convex_Icc _ _).linear_preimage (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap

theorem volume_solidCube (n : ℕ) : volume (solidCube n) = 1 := by
  rw [solidCube_eq, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp

/-- The hyperplane with coordinate i fixed to u. -/
def faceMap (i : Fin 4) (u : ℝ) (x : W3) : V :=
  WithLp.toLp 2 (i.insertNth (α := fun _ => ℝ) u x.ofLp)

theorem faceMap_isometry (i : Fin 4) (u : ℝ) : Isometry (faceMap i u) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_succAbove _ i]
  simp [faceMap]

theorem mem_face {x : V} (hx : x ∈ solidCube 4) (i : Fin 4) :
    x ∈ faceMap i (x i) '' solidCube 3 := by
  refine ⟨WithLp.toLp 2 (i.removeNth x.ofLp), fun j => hx (i.succAbove j), ?_⟩
  simp only [faceMap, Fin.insertNth_self_removeNth, WithLp.toLp_ofLp]

theorem frontier_solidCube_subset :
    frontier (solidCube 4) ⊆
      ⋃ i : Fin 4, (faceMap i 0 '' solidCube 3) ∪ (faceMap i 1 '' solidCube 3) := by
  intro x hx
  have hc := (compact_solidCube 4).isClosed.frontier_subset hx
  by_contra h
  apply hx.2
  let U (i : Fin 4) := (fun y : V => y i) ⁻¹' Ioo (0:ℝ) 1
  have hopen (i : Fin 4) : IsOpen (U i) :=
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i)
  refine mem_interior.mpr ⟨⋂ i, U i, ?_, isOpen_iInter_of_finite hopen, ?_⟩
  · intro y hy i
    exact Ioo_subset_Icc_self (mem_iInter.mp hy i)
  · apply mem_iInter.mpr
    intro i
    change 0 < x i ∧ x i < 1
    have hf := mem_face hc i
    refine ⟨lt_of_le_of_ne (hc i).1 ?_, lt_of_le_of_ne (hc i).2 ?_⟩
    · intro hi
      rw [← hi] at hf
      exact h (mem_iUnion.mpr ⟨i, Or.inl hf⟩)
    · intro hi
      rw [hi] at hf
      exact h (mem_iUnion.mpr ⟨i, Or.inr hf⟩)

theorem face_area_le (i : Fin 4) (u : ℝ) :
    ENNReal.ofReal (Real.pi/6) * (μH[3] : Measure V) (faceMap i u '' solidCube 3) ≤ 1 := by
  rw [(faceMap_isometry i u).hausdorffMeasure_image (Or.inl (by norm_num))]
  exact (hausdorff3_le_volume _).trans_eq (volume_solidCube 3)

theorem surface_solidCube_le : surface (solidCube 4) ≤ 8 := by
  let B (i : Fin 4) := faceMap i 0 '' solidCube 3 ∪ faceMap i 1 '' solidCube 3
  let μ := (μH[3] : Measure V)
  let c := ENNReal.ofReal (Real.pi/6)
  have hb (i : Fin 4) : c * μ (B i) ≤ 1 + 1 := by
    apply (mul_le_mul_of_nonneg_left (measure_union_le _ _) (show 0 ≤ c from bot_le)).trans
    rw [mul_add]
    exact add_le_add (face_area_le i 0) (face_area_le i 1)
  have hm := (measure_mono frontier_solidCube_subset).trans (measure_iUnion_fintype_le μ B)
  apply (mul_le_mul_of_nonneg_left hm (show 0 ≤ c from bot_le)).trans
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum (fun i _ => hb i)).trans_eq (by norm_num)

def cubeBody : Body := ⟨⟨solidCube 4, compact_solidCube 4⟩, 0, zero_mem_solidCube 4⟩

theorem unit_cube : ∃ K : Body, Convex ℝ (K : Set V) ∧ (0:V) ∈ (K : Set V) ∧
    volume (K : Set V) = 1 ∧ surface (K : Set V) ≤ 8 :=
  ⟨cubeBody, convex_solidCube 4, zero_mem_solidCube 4, volume_solidCube 4, surface_solidCube_le⟩

end CrystalLean.Shell
end
