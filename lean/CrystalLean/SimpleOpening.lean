module
public import CrystalLean.SectorOpening
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace
open Set

open CornerCases FamilyGraph
namespace Polytope
variable {P : Set E}

open CrystalLean.Census ModelUnfolding
open scoped InnerProductSpace

theorem Edge.proj_ne_zero {v w z : Vertex P} (e : Edge P v w) (ez : Edge P v z) (hz : z ≠ w) :
    projRay ((w:E)-v) ((z:E)-v) ≠ 0 := by
  obtain ⟨f,hf,hp⟩ := e.exposing_form
  intro he
  unfold projRay at he
  specialize hp z ez.1.symm hz
  rw [sub_eq_zero.mp he,map_smul,hf,smul_zero] at hp
  exact lt_irrefl _ hp

theorem project_three (a b c : E) (r s t : ℝ) :
    projRay a (r • a + s • b + t • c) = s • projRay a b + t • projRay a c := by
  simp only [projRay_orthogonal, map_add, map_smul,
    Submodule.starProjection_orthogonalComplement_singleton_eq_zero,smul_zero,zero_add]

namespace Ordered

variable {t : Turns P} {v : Vertex P} {g : Fin 4 → Vertex P}
  (s : Ordered t v g) (h : FiniteHull P)

theorem zero_coeff {n : E} {b : ℝ} (hn : Facet P n b) (hv : ⟪n,(v:E)⟫ = b)
    {l : Fin 4} (hl : ⟪n,(g l:E)⟫ ≠ b)
    {x : E} (hx : ⟪n,x⟫ = b) {c : Fin 4 → ℝ}
    (hc : ∀ i, 0 ≤ c i) (he : x-v = ∑ i, c i • ((g i:E)-v)) : c l = 0 := by
  have hz : ⟪n,x-v⟫ = 0 := by rw [inner_sub_right,hx,hv,sub_self]
  rw [he,inner_sum] at hz
  simp only [real_inner_smul_right] at hz
  have hle (i : Fin 4) : c i * ⟪n,(g i:E)-v⟫ ≤ 0 := by
    rw [inner_sub_right,hv]
    exact mul_nonpos_of_nonneg_of_nonpos (hc i) (sub_nonpos.mpr (hn.2.1 _ (g i).property.1))
  have he' := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hle i)).mp hz l (Finset.mem_univ _)
  rw [inner_sub_right,hv] at he'
  exact (mul_eq_zero.mp he').resolve_right (sub_ne_zero.mpr hl)

theorem sum_three (f : Fin 4 → E) {i j k l : Fin 4} (hd : [i,j,k,l].Nodup) (hl : f l = 0) :
    ∑ a, f a = f i + f j + f k := by
  have hall : ({i,j,k,l} : Finset (Fin 4)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hd
    simp [hd.1.1,hd.1.2.1,hd.1.2.2,hd.2.1.1,hd.2.1.2,hd.2.2]
  rw [← hall]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd
  simp [hd.1.1,hd.1.2.1,hd.1.2.2,hd.2.1.1,hd.2.1.2,hd.2.2,hl,add_assoc]

include h s in
theorem opening_eq {n : E} {b : ℝ} {i j k l : Fin 4} (hd : [i,j,k,l].Nodup)
    (hn : Facet P n b) (hv : ⟪n,(v:E)⟫ = b)
    (hit : ∀ a, ⟪n,(g a:E)⟫ = b ↔ a ≠ l) :
    opening v (g i) n b =
      rayAngle (scaled t v (g i)) (scaled t v (g j)) (scaled t v (g k)) := by
  have hd' := hd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd'
  unfold scaled
  rw [rayAngle_smul _ _ _ (scale_pos t (s.edge i)) (scale_pos t (s.edge j))
    (scale_pos t (s.edge k))]
  apply opening_of_wedge
  · exact ⟨(s.edge i).proj_ne_zero (s.edge j) (s.inj.ne (Ne.symm hd'.1.1)),
      _,(g j).property.1,(hit j).mpr hd'.2.1.2,rfl⟩
  · exact ⟨(s.edge i).proj_ne_zero (s.edge k) (s.inj.ne (Ne.symm hd'.1.2.1)),
      _,(g k).property.1,(hit k).mpr hd'.2.2.1,rfl⟩
  rintro _ ⟨_,x,hx,ex,rfl⟩
  obtain ⟨c,hc,he⟩ := h.conic v g s.cover hx
  have hz := zero_coeff hn hv (fun e => (hit l).mp e rfl) ex hc he
  refine ⟨_,_,hc j,hc k,?_⟩
  rw [he,sum_three _ hd (by rw [hz,zero_smul]),project_three]

end Ordered

end Polytope

end CrystalLean.Classification
end

