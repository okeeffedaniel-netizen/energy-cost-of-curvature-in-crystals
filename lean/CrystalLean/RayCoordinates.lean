module
public import CrystalLean.GramRecognition
public import CrystalLean.FanSymm
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
@[expose] public section

/-! §10.3. Pass from actual facet coordinates of the scaled rays to a
single integer Gram matrix. Each facet may have its own coordinate map. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.SimpleVertex
open scoped RealInnerProductSpace
open CrystalLean.Census Real

abbrev FacetSpace := EuclideanSpace ℝ (Fin 3)

/-- The actual vector of a signed cubic axis in the facet's coordinate space. -/
def axisVec (a : Axis) : FacetSpace := WithLp.toLp 2 ![(a.1:ℝ), (a.2.1:ℝ), (a.2.2:ℝ)]

theorem axisVec_inner (a b : Axis) : ⟪axisVec a, axisVec b⟫ = (dot a b : ℝ) := by
  simp [axisVec, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_succ, dot]
  ring

/-- Independence of the three images forces the determinant of the
integer coordinate rows to be nonzero. -/
theorem axis_det_ne_zero {u v w : Axis} (φ : FacetSpace →ₗᵢ[ℝ] E)
    (hi : LinearIndependent ℝ ![φ (axisVec u),φ (axisVec v),φ (axisVec w)]) :
    det u v w ≠ 0 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    !![u.1,u.2.1,u.2.2; v.1,v.2.1,v.2.2; w.1,w.2.1,w.2.2]
  let f := φ.toLinearMap.comp (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
  have hl : LinearIndependent ℝ A.row := by
    apply LinearIndependent.of_comp f
    rw [show f ∘ A.row = ![φ (axisVec u),φ (axisVec v),φ (axisVec w)] by
      funext i; fin_cases i <;> rfl]
    exact hi
  have hn := A.isUnit_iff_isUnit_det.mp (Matrix.linearIndependent_row_iff_isUnit.mp hl)
  have he : A.det = (det u v w : ℝ) := by
    simp [A, Matrix.det_fin_three, det]
    ring
  rw [he, isUnit_iff_ne_zero] at hn
  exact_mod_cast hn

def InChart (x y z : E) : Prop :=
  ∃ u ∈ axes, ∃ v ∈ axes, ∃ w ∈ axes, ∃ φ : FacetSpace →ₗᵢ[ℝ] E,
    φ (axisVec u) = x ∧ φ (axisVec v) = y ∧ φ (axisVec w) = z

def FacetCharts (r : Fin 4 → E) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → InChart (r i) (r j) (r k)

theorem InChart.triple_of_entries {x y z : E} (h : InChart x y z)
    (hi : LinearIndependent ℝ ![x,y,z]) {a b c d e f : ℤ}
    (haa : ⟪x,x⟫ = (a:ℝ)) (hbb : ⟪y,y⟫ = (b:ℝ)) (hcc : ⟪z,z⟫ = (c:ℝ))
    (hab : ⟪x,y⟫ = (d:ℝ)) (hac : ⟪x,z⟫ = (e:ℝ)) (hbc : ⟪y,z⟫ = (f:ℝ)) :
    triple a b c d e f := by
  obtain ⟨u,hu,v,hv,w,hw,φ,rfl,rfl,rfl⟩ := h
  simp only [φ.inner_map_map, axisVec_inner, Int.cast_inj] at haa hbb hcc hab hac hbc
  exact ⟨u,hu,v,hv,w,hw,axis_det_ne_zero φ hi,haa,hbb,hcc,hab,hac,hbc⟩

variable {r : Fin 4 → E}

/-- Each pair belongs to a chart. Hence taking integer parts preserves
the products exactly, including those of axes with opposite signs. -/
theorem FacetCharts.integral (h : FacetCharts r) (i j : Fin 4) :
    ⟪r i,r j⟫ = (⌊⟪r i,r j⟫⌋ : ℝ) := by
  by_cases hij : i = j
  · subst j
    have pick : ∀ i : Fin 4, ∃ j k : Fin 4, i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide
    obtain ⟨j,k,hij,hik,hjk⟩ := pick i
    obtain ⟨u,_,_,_,_,_,φ,hu,_,_⟩ := h i j k hij hik hjk
    rw [← hu, φ.inner_map_map, axisVec_inner, Int.floor_intCast]
  · have pick : ∀ i j : Fin 4, ∃ k : Fin 4, i ≠ k ∧ j ≠ k := by decide
    obtain ⟨k,hik,hjk⟩ := pick i j
    obtain ⟨u,_,v,_,_,_,φ,hu,hv,_⟩ := h i j k hij hik hjk
    rw [← hu, ← hv, φ.inner_map_map, axisVec_inner, Int.floor_intCast]

def coordinateGram (r : Fin 4 → E) : Gram :=
  let z (i j : Fin 4) := ⌊⟪r i,r j⟫⌋
  ⟨z 0 0, z 1 1, z 2 2, z 3 3, z 0 1, z 0 2, z 0 3, z 1 2, z 1 3, z 2 3⟩

theorem FacetCharts.realizes (h : FacetCharts r) : Realizes (coordinateGram r) r := by
  intro i j
  have e : entries (coordinateGram r) i j = ⌊⟪r i,r j⟫⌋ := by
    fin_cases i <;> fin_cases j <;> first | rfl | rw [real_inner_comm]; rfl
  rw [e]
  exact h.integral i j

theorem FacetCharts.axisData (h : FacetCharts r) (hi : LinearIndependent ℝ r)
    (hs : Monotone fun i => ‖r i‖^2) : AxisData (coordinateGram r) := by
  let M := coordinateGram r
  have hr : Realizes M r := h.realizes
  have mono (i j : Fin 4) (hij : i ≤ j) : entries M i i ≤ entries M j j := by
    have hh := hs hij
    change ‖r i‖^2 ≤ ‖r j‖^2 at hh
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hr, hr] at hh
    exact_mod_cast hh
  have tri (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      triple (entries M i i) (entries M j j) (entries M k k)
        (entries M i j) (entries M i k) (entries M j k) := by
    have inj : Function.Injective ![i,j,k] := by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp at h ⊢ <;> grind
    have hl := hi.comp ![i,j,k] inj
    rw [show r ∘ ![i,j,k] = ![r i,r j,r k] by funext a; fin_cases a <;> rfl] at hl
    exact (h i j k hij hik hjk).triple_of_entries hl
      (hr i i) (hr j j) (hr k k) (hr i j) (hr i k) (hr j k)
  exact ⟨⟨mono 0 1 (by decide), mono 1 2 (by decide), mono 2 3 (by decide)⟩,
    tri 0 1 2 (by decide) (by decide) (by decide),
    tri 0 1 3 (by decide) (by decide) (by decide),
    tri 0 2 3 (by decide) (by decide) (by decide),
    tri 1 2 3 (by decide) (by decide) (by decide)⟩

/-- Build a common integral Gram matrix and its four (N1) certificates from
independence and coordinate maps on the facets. -/
theorem gram_of_charts (hi : LinearIndependent ℝ r) (hs : Monotone fun i => ‖r i‖^2)
    (h : FacetCharts r) : ∃ M : Gram, Realizes M r ∧ AxisData M :=
  ⟨_, h.realizes, h.axisData hi hs⟩

/-- Recognition stated directly in terms of the coordinate maps and
measured deficits, without a prescribed integer Gram matrix. -/
theorem recognize_charts (hi : LinearIndependent ℝ r) (hs : Monotone fun i => ‖r i‖^2)
    (h : FacetCharts r)
    (hd : ∀ i, ∃ d : ℤ, ‖r i‖^2 = (d:ℝ) ∧ Allowed d (defects r i)) :
    ∃ M : Gram, Realizes M r ∧ Form M ∧
      ∀ i, (ticks M i : ℝ) * (π/6) = defects r i := by
  obtain ⟨M,hr,ha⟩ := gram_of_charts hi hs h
  refine ⟨M,hr,recognize hr hi ha ?_⟩
  intro i
  obtain ⟨d,he,had⟩ := hd i
  rw [← real_inner_self_eq_norm_sq, hr, Int.cast_inj] at he
  rw [he]
  exact had

/-- The actual angle deficit at one of the four rays is independent of
the order of the other three. -/
theorem rayDeficit_eq_defects (r : Fin 4 → E) {i j k l : Fin 4}
    (h : [i,j,k,l].Nodup) : rayDeficit (r i) (r j) (r k) (r l) = defects r i := by
  let others : Fin 4 → List (Fin 4) := ![[1,2,3],[0,2,3],[0,1,3],[0,1,2]]
  have perm : ∀ i j k l : Fin 4, [i,j,k,l].Nodup → [j,k,l].Perm (others i) := by
    unfold others
    decide
  have hr := (perm i j k l h).map r
  fin_cases i <;> exact rayDeficit_perm hr

theorem defects_perm (r : Fin 4 → E) (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    defects (r ∘ σ) i = defects r (σ i) := by
  fin_cases i <;> simp only [defects, Function.comp_apply] <;>
    apply rayDeficit_eq_defects <;> simp [σ.injective.eq_iff]

theorem FacetCharts.perm (h : FacetCharts r) (σ : Equiv.Perm (Fin 4)) :
    FacetCharts (r ∘ σ) := by
  intro i j k hij hik hjk
  exact h _ _ _ (σ.injective.ne hij) (σ.injective.ne hik) (σ.injective.ne hjk)

/-- The census applies to arbitrary ray labels. Sort the squared lengths,
transport the measured angles and recover both the matrix and the deficits
in that order. -/
theorem recognize_up_to_perm (hi : LinearIndependent ℝ r) (h : FacetCharts r)
    (hd : ∀ i, ∃ d : ℤ, ‖r i‖^2 = (d:ℝ) ∧ Allowed d (defects r i)) :
    ∃ (σ : Equiv.Perm (Fin 4)) (M : Gram), Realizes M (r ∘ σ) ∧ Form M ∧
      ∀ i, (ticks M i : ℝ) * (π/6) = defects r (σ i) := by
  let σ := Tuple.sort fun i => ‖r i‖^2
  have hs : Monotone fun i => ‖(r ∘ σ) i‖^2 := Tuple.monotone_sort fun i => ‖r i‖^2
  have hd' : ∀ i, ∃ d : ℤ, ‖(r ∘ σ) i‖^2 = (d:ℝ) ∧ Allowed d (defects (r ∘ σ) i) := by
    intro i
    rw [defects_perm]
    exact hd (σ i)
  obtain ⟨M,hr,hf,ht⟩ := recognize_charts (hi.comp σ σ.injective) hs (h.perm σ) hd'
  exact ⟨σ,M,hr,hf,fun i => (ht i).trans (defects_perm r σ i)⟩

end CrystalLean.Classification.SimpleVertex
end
