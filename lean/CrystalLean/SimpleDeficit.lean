module
public import CrystalLean.SimpleOpening
public import CrystalLean.IndexedSectors
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace
open Set

open CornerCases FamilyGraph
namespace Polytope
variable {P : Set E}

open CrystalLean.Census SimpleVertex

theorem transverse_swap (v w : Vertex P) (n : E) (b : ℝ) :
    transverse v w n b = transverse w v n b := by
  have h (x : E) : projRay ((v:E)-w) (x-w) = projRay ((w:E)-v) (x-v) := by
    rw [show (v:E)-w = -((w:E)-v) by abel]
    have hneg (a z : E) : projRay (-a) z = projRay a z := by
      simp [projRay,inner_neg_left,neg_div,sub_eq_add_neg]
    rw [hneg,projRay_orthogonal,projRay_orthogonal,
      show x-w = (x-v)-((w:E)-v) by abel,map_sub,
      Submodule.starProjection_orthogonalComplement_singleton_eq_zero,sub_zero]
  simp only [transverse,h]

theorem opening_swap (v w : Vertex P) (n : E) (b : ℝ) :
    opening v w n b = opening w v n b := by
  unfold opening
  rw [transverse_swap v w]

theorem edgeDeficit_symm (v w : Vertex P) : edgeDeficit v w = edgeDeficit w v := by
  let e : {q : E × ℝ // Incident v w q.1 q.2} ≃ {q : E × ℝ // Incident w v q.1 q.2} :=
    { toFun := fun q => ⟨q.val,q.property.1,q.property.2.2,q.property.2.1⟩
      invFun := fun q => ⟨q.val,q.property.1,q.property.2.2,q.property.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold edgeDeficit
  rw [← finsum_comp_equiv e]
  simp only [opening_swap v w, e, Equiv.coe_fn_mk]

namespace Ordered
variable {t : Turns P} {v : Vertex P} {g : Fin 4 → Vertex P}

theorem actual_deficit (s : Ordered t v g) (h : FiniteHull P) (hi : (interior P).Nonempty)
    (i : Fin 4) : defects (scaled t v ∘ g) i = edgeDeficit v (g i) := by
  have ex : ∀ i : Fin 4, ∃ j k l, [i,j,k,l].Nodup := by decide +kernel
  obtain ⟨j,k,l,hd⟩ := ex i
  obtain ⟨q,hq,he⟩ := s.deficit_sum h hi hd
  have hd₁ : [i,j,l,k].Nodup := by simpa [List.nodup_cons, and_assoc, ne_comm,
    and_left_comm,and_comm] using hd
  have hd₂ : [i,k,l,j].Nodup := by simpa [List.nodup_cons, and_assoc, ne_comm,
    and_left_comm,and_comm] using hd
  rw [← rayDeficit_eq_defects _ hd,he,
    s.opening_eq h hd (hq l).1 (hq l).2.1 (hq l).2.2,
    s.opening_eq h hd₁ (hq k).1 (hq k).2.1 (hq k).2.2,
    s.opening_eq h hd₂ (hq j).1 (hq j).2.1 (hq j).2.2]
  rfl

end Ordered

end Polytope

end CrystalLean.Classification
end

