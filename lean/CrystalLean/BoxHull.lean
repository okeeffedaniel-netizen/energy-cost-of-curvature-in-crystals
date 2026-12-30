module
public import CrystalLean.BoxGraph
public import CrystalLean.SimilarityTools
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Choose
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace
open Set

namespace BoxGraph
def brick (l : I → ℝ) : Set E := {x | ∀ i, x i ∈ Icc (0 : ℝ) (l i)}

def ends (l : I → ℝ) (s : Finset I) : I → ℝ :=
  fun i => if i ∈ s then l i else 0

theorem ends_eq_pi (l : I → ℝ) :
    Set.range (ends l) = Set.pi univ (fun i => ({0,l i} : Set ℝ)) := by
  classical
  ext x
  constructor
  · rintro ⟨s,rfl⟩ i _
    by_cases hi : i ∈ s <;> simp [ends,hi]
  · intro h
    refine ⟨Finset.univ.filter (fun i => x i = l i), ?_⟩
    funext i
    have hi : x i = 0 ∨ x i = l i := h i (mem_univ _)
    by_cases he : x i = l i
    · simp [ends,he]
    · simpa only [ends,Finset.mem_filter,Finset.mem_univ,true_and,ite_eq_right he] using
        (hi.resolve_right he).symm

theorem brick_eq_hull (l : I → ℝ) (hl : ∀ i, 0 < l i) :
    brick l = convexHull ℝ (range (fun s : Finset I => WithLp.toLp 2 (ends l s))) := by
  let f : (I → ℝ) →ₗ[ℝ] E := (WithLp.linearEquiv 2 ℝ (I → ℝ)).symm.toLinearMap
  change brick l = convexHull ℝ (range (f ∘ ends l))
  rw [range_comp, ← f.image_convexHull, ends_eq_pi, convexHull_pi]
  simp_rw [convexHull_pair,segment_eq_Icc (hl _).le]
  ext x
  constructor
  · intro h
    exact ⟨x.ofLp,fun i _ => h i, rfl⟩
  · rintro ⟨u,hu,rfl⟩ i
    exact hu i (mem_univ _)

theorem coordinate_corner (o : E) (d : I → E)
    (hn : ∀ i, d i ≠ 0) (ho : ∀ i j, i ≠ j → ⟪d i,d j⟫ = 0) :
    ∃ Q : E ≃ₗᵢ[ℝ] E, ∀ s : Finset I,
      o + Q (WithLp.toLp 2 (ends (fun i => ‖d i‖) s)) = corner o d s := by
  let f := fun i => ‖d i‖⁻¹ • d i
  have hf : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases h : i = j
    · subst j
      have hp := norm_pos_iff.mpr (hn i)
      unfold f
      rw [ite_eq_left rfl,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
      field_simp
    · simp [f,real_inner_smul_left,real_inner_smul_right,ho i j h,h]
  obtain ⟨Q,hQ⟩ := frame_coordinates hf
  refine ⟨Q,fun s => ?_⟩
  rw [hQ,corner]
  congr 1
  have he (i : I) : (ends (fun j => ‖d j‖) s i) • f i = if i ∈ s then d i else 0 := by
    have hi := norm_ne_zero_iff.mpr (hn i)
    by_cases h : i ∈ s <;> simp [ends,h,f,smul_smul,hi]
  change ∑ i, ends (fun j => ‖d j‖) s i • f i = _
  simp_rw [he]
  rw [← Finset.sum_filter]
  simp

theorem box_classification {X : Type*} (N : Net X) (v : X) (d : I → E)
    (hbase : ∀ i, ∃ y, N.adj v y ∧ N.p y - N.p v = d i)
    (hn : ∀ i, d i ≠ 0) (ho : ∀ i j, i ≠ j → ⟪d i,d j⟫ = 0) :
    ∃ (l : I → ℝ) (Q : E ≃ₗᵢ[ℝ] E), (∀ i, 0 < l i) ∧
      (fun a : E => N.p v + Q a) '' brick l = convexHull ℝ (range N.p) := by
  obtain ⟨Q,hQ⟩ := coordinate_corner (N.p v) d hn ho
  let l := fun i => ‖d i‖
  have hl : ∀ i, 0 < l i := fun i => norm_pos_iff.mpr (hn i)
  refine ⟨l,Q,hl,?_⟩
  rw [brick_eq_hull l hl,box_vertices N (N.p v) d rfl hbase (orthogonal_separates d hn ho)]
  simpa only [one_smul] using
    similarity_hull (fun s => WithLp.toLp 2 (ends l s)) (corner (N.p v) d) (N.p v) Q 1
      (fun i => by rw [one_smul]; exact hQ i)

end BoxGraph

end CrystalLean.Classification
end

