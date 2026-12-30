module
public import CrystalLean.FiveExclusion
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

theorem frame_coordinates {f : Fin 4 → E} (hf : Orthonormal ℝ f) :
    ∃ Q : E ≃ₗᵢ[ℝ] E, ∀ y : E, Q y = ∑ i, y i • f i := by
  have ht : ⊤ ≤ Submodule.span ℝ (Set.range f) :=
    (hf.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [E])).ge
  let B := OrthonormalBasis.mk hf ht
  refine ⟨B.repr.symm, fun y => ?_⟩
  have he : ⇑B = f := OrthonormalBasis.coe_mk hf ht
  rw [← B.sum_repr_symm, he]

theorem similarity_hull {ι : Type*} (y z : ι → E) (v : E)
    (Q : E ≃ₗᵢ[ℝ] E) (s : ℝ)
    (h : ∀ i, v + Q (s • y i) = z i) :
    (fun a : E => v + Q (s • a)) '' convexHull ℝ (Set.range y) =
      convexHull ℝ (Set.range z) := by
  let f : E →ᵃ[ℝ] E := AffineMap.const ℝ E v +
    (Q.toLinearEquiv.toLinearMap.comp (s • (LinearMap.id : E →ₗ[ℝ] E))).toAffineMap
  have e : f ∘ y = z := funext h
  change f '' convexHull ℝ (Set.range y) = _
  rw [f.image_convexHull, ← Set.range_comp, e]

end CrystalLean.Classification
end

