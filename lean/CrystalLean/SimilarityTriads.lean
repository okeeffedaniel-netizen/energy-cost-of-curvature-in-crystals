module
public import CrystalLean.FiniteHalfspaces
public import CrystalLean.ThreeFamilies
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace
open Set


namespace ModelUnfolding
/-! Pulling back supporting planes under similarities and conjugating
unfolding. The orthogonal map is allowed to reverse orientation. -/

variable (o : E) (Q : E ≃ₗᵢ[ℝ] E) (s : ℝ)
def simil (x : E) := o + Q (s • x)
def pullBound (n : E) (b : ℝ) := (b - ⟪n,o⟫) / s

theorem simil_inner (n x : E) :
    ⟪n,simil o Q s x⟫ = ⟪n,o⟫ + s * ⟪Q.symm n,x⟫ := by
  rw [simil,inner_add_right,map_smul,real_inner_smul_right]
  have he : ⟪Q.symm n,x⟫ = ⟪n,Q x⟫ := by
    simpa only [Q.apply_symm_apply] using (Q.inner_map_map (Q.symm n) x).symm
  rw [he]

theorem simil_dist (hs : 0 < s) (x y : E) :
    dist (simil o Q s x) (simil o Q s y) = s * dist x y := by
  rw [simil,simil,dist_eq_norm,add_sub_add_left_eq_sub,← map_sub,Q.norm_map,
    ← smul_sub,norm_smul,Real.norm_of_nonneg hs.le,dist_eq_norm]

theorem simil_contact (hs : 0 < s) (n : E) (b : ℝ) (x : E) :
    ⟪Q.symm n,x⟫ = pullBound o s n b ↔ ⟪n,simil o Q s x⟫ = b := by
  rw [simil_inner,pullBound,eq_div_iff hs.ne']
  constructor <;> intro h <;> linarith

theorem pull_facet {P : Set E} (hs : 0 < s) {n : E} {b : ℝ}
    (h : Facet (simil o Q s '' P) n b) : Facet P (Q.symm n) (pullBound o s n b) := by
  obtain ⟨hn,hb,_,⟨x,hx,rfl⟩,he,ε,hε,hball⟩ := h
  refine ⟨by simpa using hn,?_,x,hx,(simil_contact o Q s hs n b x).mpr he,
    ε/s,div_pos hε hs,?_⟩
  · intro y hy
    have h := hb _ (mem_image_of_mem _ hy)
    rw [simil_inner] at h
    rw [pullBound,le_div_iff₀ hs]
    linarith
  · intro y hy hc
    have hd : dist (simil o Q s y) (simil o Q s x) < ε := by
      rw [simil_dist o Q s hs,mul_comm]
      exact (lt_div_iff₀ hs).mp hy
    obtain ⟨z,hz,hzy⟩ := hball _ hd ((simil_contact o Q s hs n b y).mp hc)
    have h' := Q.injective (add_left_cancel hzy : Q (s • z) = Q (s • y))
    have hz' : z = y := smul_right_injective E hs.ne' h'
    exact hz' ▸ hz

theorem turn_map {m n x : E} (h : ⟪n,x⟫ = 0) :
    turn (Q n) (Q m) (Q x) = Q (turn n m x) := by
  have hp : ⟪Q n,Q x⟫ = 0 := by rw [Q.inner_map_map,h]
  rw [turn_tangent hp,turn_tangent h,← map_add,Q.inner_map_map,Q.inner_map_map,map_sub,map_smul]

theorem Triad.map {n : E} {a : Fin 3 → E} (ha : Triad n a) : Triad (Q n) (Q ∘ a) := by
  constructor
  · rw [orthonormal_iff_ite]
    intro i j
    simp only [Function.comp_apply,Q.inner_map_map,orthonormal_iff_ite.mp ha.1]
  · intro i
    simp only [Function.comp_apply,Q.inner_map_map,ha.2]

theorem Carries.map {n m : E} {a b : Fin 3 → E} (ha : Triad n a)
    (h : Carries n m a b) : Carries (Q n) (Q m) (Q ∘ a) (Q ∘ b) := by
  intro i
  obtain ⟨j,hj⟩ := h i
  refine ⟨j,?_⟩
  simp only [Function.comp_apply,turn_map Q (ha.2 i)]
  rcases hj with hj|hj
  · exact Or.inl (congrArg Q hj)
  · exact Or.inr (by rw [hj,map_neg])

theorem HasTriads.similarity {P : Set E} (h : HasTriads P) (hs : 0 < s) :
    HasTriads (simil o Q s '' P) := by
  obtain ⟨A,ha,hc⟩ := h
  refine ⟨fun n b => Q ∘ A (Q.symm n) (pullBound o s n b),?_,?_⟩
  · intro n b hf
    simpa only [Q.apply_symm_apply] using Triad.map Q (ha _ _ (pull_facet o Q s hs hf))
  · rintro n b m c hf hg hne ⟨_,⟨x,hx,rfl⟩,hn,hm⟩
    have hf' := pull_facet o Q s hs hf
    have hg' := pull_facet o Q s hs hg
    have ctr := hc _ _ _ _ hf' hg' (Q.symm.injective.ne hne)
      ⟨x,hx,(simil_contact o Q s hs n b x).mpr hn,(simil_contact o Q s hs m c x).mpr hm⟩
    simpa only [Q.apply_symm_apply] using Carries.map Q (ha _ _ hf') ctr

end ModelUnfolding

end CrystalLean.Classification
end

