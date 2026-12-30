module
public import CrystalLean.FiniteHalfspaces
public import CrystalLean.SimplexModelHull

@[expose] public section
/-! # Proposition 9.1. Triads on the five facets of the right simplex

The coordinate facets are indexed by `some i`, and `none` is the slanted
facet. All transitions use the actual orientation-preserving normal-plane
rotation. The three lines on the slanted facet correspond to partitions
01|23, 02|13 and 03|12 of the coordinates. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.SimplexTriads
open scoped RealInnerProductSpace
open ModelUnfolding

abbrev Face := Option (Fin 4)
def m : E := WithLp.toLp 2 (fun _ => 1 / 2)
def normal : Face → E
  | none => m
  | some i => -e i

def bound : Face → ℝ
  | none => 1 / 2
  | some _ => 0

def diagonal (k : Fin 3) : E := e 0 + e k.succ - m

def axes : Face → Fin 3 → E
  | none => diagonal
  | some i => coord i

theorem m_inner : ⟪m,m⟫ = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  norm_num [m]

theorem em (i : Fin 4) : ⟪e i,m⟫ = 1 / 2 := by
  simp [e,m,EuclideanSpace.inner_single_left]

theorem me (i : Fin 4) : ⟪m,e i⟫ = 1 / 2 := by rw [real_inner_comm,em]

theorem normal_unit (v : Face) : ‖normal v‖ = 1 := by
  cases v with
  | none =>
    have h := m_inner
    rw [real_inner_self_eq_norm_sq] at h
    change ‖m‖ = 1
    nlinarith [norm_nonneg m]
  | some i => simp [normal,e_norm]

theorem triad (v : Face) : Triad (normal v) (axes v) := by
  cases v with
  | some i => exact coord_triad i (.inr rfl)
  | none =>
    constructor
    · rw [orthonormal_iff_ite]
      intro j k
      simp only [axes,diagonal,inner_add_left,inner_add_right,inner_sub_left,
        inner_sub_right,em,me,e_inner,m_inner]
      have h₀ (i : Fin 3) : (0 : Fin 4) ≠ i.succ := Ne.symm (Fin.succ_ne_zero i)
      by_cases h : j = k <;> norm_num [h,h₀]
    · intro j
      simp only [normal,axes,diagonal,inner_sub_right,inner_add_right,me,m_inner]
      norm_num

def partition (i j : Fin 4) : Fin 3 :=
  ![![0,0,1,2],![0,0,2,1],![1,2,0,0],![2,1,0,0]] i j

set_option maxHeartbeats 1000000 in
theorem partition_sign {i j : Fin 4} (h : i ≠ j) :
    e i + e j - m =
      if i = 0 ∨ j = 0 then diagonal (partition i j) else - diagonal (partition i j) := by
  ext k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    (first | exact False.elim (h rfl) | norm_num [partition,diagonal,e,m])

theorem inclined {i j : Fin 4} (h : i ≠ j) :
    turn (-e i) m (e j) = e i + e j - m := by
  have ht : ⟪-e i,e j⟫ = 0 := by rw [inner_neg_left,e_inner,ite_eq_right h,neg_zero]
  rw [turn_tangent ht]
  simp only [inner_add_left,inner_add_right,inner_neg_left,inner_neg_right,e_inner,
    em,me,m_inner]
  norm_num
  abel

theorem to_slant (i : Fin 4) : Carries (normal (some i)) (normal none)
    (axes (some i)) (axes none) := by
  intro k
  refine ⟨partition i (i.succAbove k),?_⟩
  have h := i.ne_succAbove k
  rw [axes,axes,coord,normal,normal,inclined h,partition_sign h]
  split <;> simp

theorem carries {v w : Face} (h : v ≠ w) :
    Carries (normal v) (normal w) (axes v) (axes w) := by
  cases v with
  | none =>
    cases w with
    | none => exact (h rfl).elim
    | some j => exact (to_slant j).symm (triad _) (triad _) (by rw [normal_unit,normal_unit])
  | some i =>
    cases w with
    | none => exact to_slant i
    | some j => exact coord_quarter (show i ≠ j from fun e => h (congrArg some e)) (.inr rfl) (.inr rfl)

theorem lines_image {v w : Face} (h : v ≠ w) :
    turn (normal v) (normal w) '' lines (axes v) = lines (axes w) :=
  (carries h).lines_image (triad _) (triad _)

theorem sum_inner (x : E) : ⟪normal none,x⟫ = (∑ i, x i) / 2 := by
  rw [PiLp.inner_apply]
  simp [normal,m,Fin.sum_univ_four]
  ring

theorem coord_inner (x : E) (i : Fin 4) : ⟪normal (some i),x⟫ = -x i := by
  simp [normal,e,inner_neg_left,EuclideanSpace.inner_single_left]

theorem region_halfspaces : SimplexModelHull.region = {x | ∀ i, ⟪normal i,x⟫ ≤ bound i} := by
  ext x
  constructor
  · rintro ⟨hx,hy⟩ (_|i)
    · rw [sum_inner,bound]
      linarith
    · rw [coord_inner,bound]
      exact neg_nonpos.mpr (hx i)
  · intro hx
    constructor
    · intro i
      have h := hx (some i)
      rw [coord_inner,bound] at h
      exact neg_nonpos.mp h
    · have h := hx none
      rw [sum_inner,bound] at h
      linarith

theorem strict_point : ∃ x, ∀ i, ⟪normal i,x⟫ < bound i := by
  refine ⟨WithLp.toLp 2 (fun _ => 1 / 8),?_⟩
  rintro (_|i)
  · rw [sum_inner,bound]
    norm_num
  · rw [coord_inner,bound]
    norm_num

theorem facet_index {n : E} {b : ℝ} (hf : Facet SimplexModelHull.region n b) :
    ∃ i, n = normal i ∧ b = bound i :=
  facet_listed region_halfspaces normal_unit strict_point hf

theorem facet (i : Face) : Facet SimplexModelHull.region (normal i) (bound i) := by
  cases i with
  | none =>
    apply listed_facet region_halfspaces normal_unit none (WithLp.toLp 2 (fun _ => 1/4))
    · rw [sum_inner,bound]
      norm_num
    · rintro (_|j) h
      · exact (h rfl).elim
      · rw [coord_inner,bound]
        norm_num
  | some i =>
    let y : E := WithLp.toLp 2 (fun j => if i = j then 0 else 1/8)
    apply listed_facet region_halfspaces normal_unit (some i) y
    · rw [coord_inner,bound]
      simp [y]
    · rintro (_|j) h
      · rw [sum_inner,bound]
        fin_cases i <;> norm_num [y,Fin.sum_univ_four]
      · have hij : i ≠ j := fun e => h (congrArg some e.symm)
        rw [coord_inner,bound]
        norm_num [y,hij]

theorem hasTriads : HasTriads SimplexModelHull.region :=
  hasTriads_of_listed facet_index triad fun _ _ h _ => carries (fun e => h (congrArg normal e))

end CrystalLean.Classification.SimplexTriads
end
