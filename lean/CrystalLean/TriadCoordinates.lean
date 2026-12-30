module
public import CrystalLean.RidgeWalk
public import CrystalLean.RayCoordinates

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.ModelUnfolding
open scoped RealInnerProductSpace
open SimpleVertex CrystalLean.Census

/-! # Coordinates and symmetries of a facet triad

The axes of a triad give a single isometric coordinate chart on a
facet. Unit-normal orthogonality recovers every tangent vector from its
three coordinates. Preservation of the unoriented axes acts by a signed
permutation on this chart. -/

namespace Triad
variable {n : E} {a : Fin 3 → E}

theorem chart (ha : Triad n a) :
    ∃ φ : FacetSpace →ₗᵢ[ℝ] E, ∀ i, φ (EuclideanSpace.single i 1) = a i := by
  let V := Submodule.span ℝ (Set.range a)
  let B := Module.Basis.span ha.1.linearIndependent
  have hB : Orthonormal ℝ B := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [B,Module.Basis.span_apply]
    exact orthonormal_iff_ite.mp ha.1 i j
  let b := B.toOrthonormalBasis hB
  refine ⟨V.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry,fun i => ?_⟩
  change (b.repr.symm (EuclideanSpace.single i 1) : E) = a i
  rw [b.repr_symm_single,show ⇑b = ⇑B from Module.Basis.coe_toOrthonormalBasis _ _]
  simp [B,Module.Basis.span_apply]

theorem expand (ha : Triad n a) (hn : ‖n‖ = 1) {x : E} (hx : ⟪n,x⟫ = 0) :
    ∑ i, ⟪a i,x⟫ • a i = x := by
  let v : Fin 4 → E := Fin.cons n a
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp [v,hn]
    · simp [v,ha.2,eq_comm (a := (0:Fin 4))]
    · simp [v]
      rw [real_inner_comm]
      exact ha.2 _
    · simp [v,orthonormal_iff_ite.mp ha.1]
  have hs := hv.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [E])
  let b := OrthonormalBasis.mk hv hs.ge
  have he : ⇑b = v := OrthonormalBasis.coe_mk _ _
  have hb := b.sum_repr' x
  rw [he, Fin.sum_univ_succ] at hb
  simpa only [v, Fin.cons_zero, Fin.cons_succ, hx, zero_smul, zero_add] using hb

theorem norm_sq (ha : Triad n a) (hn : ‖n‖ = 1) {x : E} (hx : ⟪n,x⟫ = 0) :
    ‖x‖^2 = ∑ i, ⟪a i,x⟫^2 := by
  have h := congrArg (fun y : E => ⟪y,x⟫) (ha.expand hn hx)
  simpa only [sum_inner,real_inner_smul_left,real_inner_self_eq_norm_sq,pow_two] using h.symm

private theorem ternary {r : ℝ} (h : r^2 = 0 ∨ r^2 = 1) :
    ∃ k ∈ ([-1,0,1] : List ℤ), (k:ℝ) = r := by
  rcases h with hz|hu
  · exact ⟨0,by decide,by rw [sq_eq_zero_iff.mp hz]; norm_num⟩
  rcases sq_eq_one_iff.mp hu with hp|hm
  · exact ⟨1,by decide,by rw [hp]; norm_num⟩
  · exact ⟨-1,by decide,by rw [hm]; norm_num⟩

private theorem vec_eq (u : Axis) :
    axisVec u = ∑ i : Fin 3, axisVec u i • EuclideanSpace.single i (1:ℝ) := by
  ext i
  fin_cases i <;> simp [axisVec,Fin.sum_univ_succ]

theorem coordinates (ha : Triad n a) (hn : ‖n‖ = 1) {x : E} (hx : ⟪n,x⟫ = 0)
    (φ : FacetSpace →ₗᵢ[ℝ] E) (hc : ∀ i, φ (EuclideanSpace.single i 1) = a i)
    (hne : x ≠ 0) (ht : ∀ i, ⟪a i,x⟫^2 = 0 ∨ ⟪a i,x⟫^2 = 1) :
    ∃ u ∈ axes, φ (axisVec u) = x := by
  obtain ⟨i,hi,ei⟩ := ternary (ht 0)
  obtain ⟨j,hj,ej⟩ := ternary (ht 1)
  obtain ⟨k,hk,ek⟩ := ternary (ht 2)
  let u : Axis := (i,j,k)
  have he (l : Fin 3) : axisVec u l = ⟪a l,x⟫ := by
    fin_cases l
    · exact ei
    · exact ej
    · exact ek
  have hv : φ (axisVec u) = x := by
    rw [vec_eq, map_sum]
    simp only [map_smul,hc,he]
    exact ha.expand hn hx
  refine ⟨u,?_,hv⟩
  apply List.mem_flatMap.mpr
  refine ⟨i,hi,List.mem_flatMap.mpr ⟨j,hj,List.mem_flatMap.mpr ⟨k,hk,?_⟩⟩⟩
  have h0 : ¬ (i = 0 ∧ j = 0 ∧ k = 0) := by
    rintro ⟨rfl,rfl,rfl⟩
    apply hne
    rw [← hv]
    have hu : axisVec u = 0 := by ext l; fin_cases l <;> simp [axisVec,u]
    rw [hu,map_zero]
  simp [h0,u]

/-- A line-preserving ambient isometry restricts to a signed permutation. -/
theorem signed_perm (ha : Triad n a) (T : E ≃ₗᵢ[ℝ] E) (h : T '' lines a = lines a) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i, T (a i) = a (σ i) ∨ T (a i) = -a (σ i) := by
  have haxis (i : Fin 3) : ∃ j, T (a i) = a j ∨ T (a i) = -a j := by
    have hi : T (a i) ∈ lines a := by
      rw [← h]
      exact ⟨a i,⟨i,1,(one_smul ℝ (a i)).symm⟩,rfl⟩
    obtain ⟨j,c,hc⟩ := hi
    have hc' := congrArg norm hc
    rw [T.norm_map,ha.1.1 i,norm_smul,ha.1.1 j,mul_one,Real.norm_eq_abs] at hc'
    refine ⟨j,?_⟩
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hc'.symm with h1|h1
    · left; rw [hc,h1,one_smul]
    · right; rw [hc,h1,neg_one_smul]
  choose f hf using haxis
  have hinj : Function.Injective f := by
    intro i j he
    by_contra hij
    have ht : ⟪T (a i),T (a j)⟫ = 0 := by rw [T.inner_map_map,ha.1.2 hij]
    rcases hf i with hi|hi <;> rcases hf j with hj|hj <;>
      simp [hi,hj,he,inner_neg_left,inner_neg_right,ha.1.1] at ht
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj),hf⟩

private theorem diagonal_form (ha : Triad n a) (T : E ≃ₗᵢ[ℝ] E) (h : T '' lines a = lines a) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i,
      (σ i = i ∧ (⟪a i,T (a i)⟫ = -1 ∨ ⟪a i,T (a i)⟫ = 1)) ∨
      (σ i ≠ i ∧ ⟪a i,T (a i)⟫ = 0) := by
  obtain ⟨σ,hσ⟩ := ha.signed_perm T h
  refine ⟨σ,fun i => ?_⟩
  by_cases hf : σ i = i
  · refine Or.inl ⟨hf,?_⟩
    rcases hσ i with hi|hi <;> simp [hi,hf,inner_neg_right,ha.1.1]
  · refine Or.inr ⟨hf,?_⟩
    rcases hσ i with hi|hi <;> simp [hi,inner_neg_right,ha.1.2 (Ne.symm hf)]

theorem diagonal (ha : Triad n a) (T : E ≃ₗᵢ[ℝ] E) (h : T '' lines a = lines a)
    (i : Fin 3) : ⟪a i,T (a i)⟫ = -1 ∨ ⟪a i,T (a i)⟫ = 0 ∨ ⟪a i,T (a i)⟫ = 1 := by
  obtain ⟨σ,hσ⟩ := ha.diagonal_form T h
  rcases hσ i with ⟨_,hi|hi⟩|⟨_,hi⟩
  · exact .inl hi
  · exact .inr (.inr hi)
  · exact .inr (.inl hi)

theorem trace_ne_two (ha : Triad n a) (T : E ≃ₗᵢ[ℝ] E) (h : T '' lines a = lines a) :
    ∑ i, ⟪a i,T (a i)⟫ ≠ 2 := by
  obtain ⟨σ,hσ⟩ := ha.diagonal_form T h
  have h01 := σ.injective.ne (by decide : (0:Fin 3) ≠ 1)
  have h02 := σ.injective.ne (by decide : (0:Fin 3) ≠ 2)
  have h12 := σ.injective.ne (by decide : (1:Fin 3) ≠ 2)
  rw [Fin.sum_univ_three]
  rcases hσ 0 with ⟨h0,e0|e0⟩|⟨h0,e0⟩ <;>
    rcases hσ 1 with ⟨h1,e1|e1⟩|⟨h1,e1⟩ <;>
    rcases hσ 2 with ⟨h2,e2|e2⟩|⟨h2,e2⟩ <;>
    norm_num [e0,e1,e2] <;> omega

end Triad
end CrystalLean.Classification.ModelUnfolding
end
