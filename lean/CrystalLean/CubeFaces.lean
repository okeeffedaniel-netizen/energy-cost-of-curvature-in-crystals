module
public import CrystalLean.CubeShell

@[expose] public section

/-!
# The eight open faces of the four-dimensional cube

Removing the edges leaves disjoint measurable patches on the frontier.
Each patch has a parameter domain of volume one.
-/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

def openCube3 : Set W3 :=
  WithLp.ofLp ⁻¹' Set.pi univ (fun _ => Ioo (0:ℝ) 1)

private theorem parameter_measurable :
    MeasurableSet (Set.pi (univ : Set (Fin 3)) (fun _ => Ioo (0:ℝ) 1)) :=
  (measurableSet_pi (countable_univ)).mpr (.inl (fun _ _ => measurableSet_Ioo))

theorem openCube3_measurable : MeasurableSet openCube3 :=
  parameter_measurable.preimage (PiLp.volume_preserving_ofLp (Fin 3)).measurable

theorem openCube3_volume : volume openCube3 = 1 := by
  rw [openCube3, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    parameter_measurable.nullMeasurableSet, Real.volume_pi_Ioo]
  simp

def openFace (p : Fin 4 × Bool) : Set V :=
  faceMap p.1 (if p.2 then 1 else 0) '' openCube3

theorem openFace_measurable (p : Fin 4 × Bool) : MeasurableSet (openFace p) :=
  (faceMap_isometry p.1 (if p.2 then 1 else 0)).isClosedEmbedding.measurableEmbedding.measurableSet_image'
    openCube3_measurable

theorem openFace_coordinate {p : Fin 4 × Bool} {x : V} (hx : x ∈ openFace p) :
    x p.1 = (if p.2 then 1 else 0) ∧ ∀ i ≠ p.1, x i ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨y,hy,rfl⟩ := hx
  refine ⟨by simp [faceMap],fun i hi => ?_⟩
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
  simpa [faceMap] using (show y j ∈ Ioo (0:ℝ) 1 from hy j (mem_univ j))

theorem openFace_disjoint : Pairwise (fun p q => Disjoint (openFace p) (openFace q)) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ hne
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨hi,hu⟩ := openFace_coordinate hx
  obtain ⟨hj,_⟩ := openFace_coordinate hy
  have hij : j = i := by
    by_contra h
    have h' := hu j h
    cases c <;> simp_all
  subst j
  cases b <;> cases c <;> simp_all

/-- A point in the interior cannot have an endpoint coordinate. Move
along the diagonal to vary that coordinate through a neighborhood. -/
theorem interior_solidCube_coordinate {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ interior (solidCube n)) (i : Fin n) : x i ∈ Ioo (0:ℝ) 1 := by
  let d : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ => 1)
  let f := fun t : ℝ => x + (t - x i) • d
  have hf : Continuous f := by unfold f; fun_prop
  have hm : f (x i) ∈ interior (solidCube n) := by simpa [f] using hx
  have hs : f ⁻¹' solidCube n ⊆ Icc (0:ℝ) 1 := by
    intro t ht
    have ht' : f t i ∈ Icc (0:ℝ) 1 := ht i
    simpa [f,d] using ht'
  rw [← interior_Icc]
  exact interior_mono hs (preimage_interior_subset_interior_preimage hf hm)

theorem openFace_frontier (p : Fin 4 × Bool) : openFace p ⊆ frontier (solidCube 4) := by
  intro x hx
  obtain ⟨hi,hu⟩ := openFace_coordinate hx
  refine ⟨subset_closure (show x ∈ solidCube 4 from ?_),fun h => ?_⟩
  · intro i
    by_cases he : i = p.1
    · rw [he,hi]
      split <;> simp
    · exact Ioo_subset_Icc_self (hu i he)
  · have hh := interior_solidCube_coordinate h p.1
    rw [hi] at hh
    split at hh <;> simp at hh

end CrystalLean.Shell
end
