module
public import CrystalLean.FiniteHalfspaces
public import CrystalLean.BoxHull

@[expose] public section
/-! # Proposition 9.1. Triads on all supporting facets of an orthogonal box

For each of four indices, the lower and upper supporting normals have
opposite signs. Nonempty contact of two distinct facets forces unequal
indices, so a coordinate quarter-turn relates the two triads.
-/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.BoxTriads
open scoped RealInnerProductSpace
open ModelUnfolding

abbrev Face := Fin 4 × Bool
def normal (i : Face) := if i.2 then e i.1 else -e i.1
def bound (l : Fin 4 → ℝ) (i : Face) := if i.2 then l i.1 else 0
def axes (i : Face) := coord i.1

theorem normal_sign (i : Face) : normal i = e i.1 ∨ normal i = -e i.1 := by
  unfold normal
  split <;> simp

theorem normal_unit (i : Face) : ‖normal i‖ = 1 := by
  rcases normal_sign i with h|h <;> simp [h,e_norm]

theorem triad (i : Face) : Triad (normal i) (axes i) :=
  coord_triad i.1 (normal_sign i)

theorem lower (i : Fin 4) (x : E) : ⟪normal (i,false),x⟫ = - x i := by
  simp [normal,e,inner_neg_left,EuclideanSpace.inner_single_left]

theorem upper (i : Fin 4) (x : E) : ⟪normal (i,true),x⟫ = x i := by
  simp [normal,e,EuclideanSpace.inner_single_left]

theorem region_halfspaces (l : Fin 4 → ℝ) :
    BoxGraph.brick l = {x | ∀ i, ⟪normal i,x⟫ ≤ bound l i} := by
  ext x
  constructor
  · rintro hx ⟨i,b⟩
    cases b
    · rw [lower]
      exact neg_nonpos.mpr (hx i).1
    · rw [upper]
      exact (hx i).2
  · intro hx i
    have h := hx (i,false)
    have h' := hx (i,true)
    rw [lower] at h
    rw [upper] at h'
    exact ⟨neg_nonpos.mp h,h'⟩

variable {l : Fin 4 → ℝ} (hl : ∀ i, 0 < l i)
include hl

theorem strict_point : ∃ x, ∀ i, ⟪normal i,x⟫ < bound l i := by
  refine ⟨WithLp.toLp 2 (fun i => l i / 2),?_⟩
  rintro ⟨i,b⟩
  cases b
  · rw [lower]
    change -(l i / 2) < 0
    linarith [hl i]
  · rw [upper]
    exact half_lt_self (hl i)

theorem facet_index {n : E} {b : ℝ} (hf : Facet (BoxGraph.brick l) n b) :
    ∃ i, n = normal i ∧ b = bound l i :=
  facet_listed (region_halfspaces l) normal_unit (strict_point hl) hf

theorem facet (i : Face) : Facet (BoxGraph.brick l) (normal i) (bound l i) := by
  rcases i with ⟨i,b⟩
  let y : E := WithLp.toLp 2 (fun k => if i = k then bound l (i,b) else l k / 2)
  apply listed_facet (region_halfspaces l) normal_unit (i,b) y
  · cases b
    · rw [lower]
      simp [y,bound]
    · rw [upper]
      simp [y,bound]
  · rintro ⟨j,c⟩ h
    by_cases eij : i = j
    · subst j
      cases b <;> cases c
      · exact (h rfl).elim
      · rw [upper]
        simpa [y,bound] using hl i
      · rw [lower]
        simpa [y,bound] using hl i
      · exact (h rfl).elim
    · have hy : y j = l j / 2 := by simp [y,eij]
      cases c
      · rw [lower,hy]
        change -(l j / 2) < 0
        linarith [hl j]
      · rw [upper,hy]
        exact half_lt_self (hl j)

theorem meeting {i j : Face} (hne : normal i ≠ normal j)
    (hx : ∃ x ∈ BoxGraph.brick l, ⟪normal i,x⟫ = bound l i ∧ ⟪normal j,x⟫ = bound l j) :
    i.1 ≠ j.1 := by
  obtain ⟨x,_,ha,hb⟩ := hx
  rcases i with ⟨i,b⟩
  rcases j with ⟨j,c⟩
  change i ≠ j
  intro he
  subst j
  cases b <;> cases c
  · exact hne rfl
  · rw [lower] at ha
    rw [upper] at hb
    simp [bound] at ha hb
    linarith [hl i]
  · rw [upper] at ha
    rw [lower] at hb
    simp [bound] at ha hb
    linarith [hl i]
  · exact hne rfl

theorem hasTriads : HasTriads (BoxGraph.brick l) :=
  hasTriads_of_listed (facet_index hl) triad fun i j h hx =>
    coord_quarter (meeting hl h hx) (normal_sign i) (normal_sign j)

end CrystalLean.Classification.BoxTriads
end
