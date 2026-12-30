module
public import CrystalLean.FiveExclusion
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Tactic.Module

@[expose] public section
/-! # Facet unfolding in four dimensions

Two reflections give the normal-plane rotation. The triad is represented
by its three mutually orthogonal unit vectors, with signs and order ignored.
-/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.ModelUnfolding
open scoped RealInnerProductSpace
open Submodule

def turn (n m : E) : E ≃ₗᵢ[ℝ] E :=
  (reflection (ℝ ∙ n)ᗮ).trans (reflection (ℝ ∙ (n+m))ᗮ)

def Triad (n : E) (a : Fin 3 → E) : Prop :=
  Orthonormal ℝ a ∧ ∀ i, ⟪n,a i⟫ = 0

def Carries (n m : E) (a b : Fin 3 → E) : Prop :=
  ∀ i, ∃ j, turn n m (a i) = b j ∨ turn n m (a i) = - b j

theorem turn_tangent {n m x : E} (h : ⟪n,x⟫ = 0) :
    turn n m x = x - (2 * ⟪m,x⟫ / ⟪n+m,n+m⟫) • (n+m) := by
  have e : (reflection (ℝ ∙ n)ᗮ) x = x := by
    apply reflection_mem_subspace_eq_self
    simpa [mem_orthogonal_singleton_iff_inner_left, real_inner_comm x n] using h
  rw [turn,LinearIsometryEquiv.trans_apply,e,reflection_orthogonal_apply,
    reflection_singleton_apply,neg_sub,inner_add_left,h,zero_add,
    real_inner_self_eq_norm_sq,two_smul ℕ,← two_smul ℝ,smul_smul]
  simp [mul_div_assoc]

theorem turn_normal {n m : E} (h : ‖n‖ = ‖m‖) : turn n m n = m := by
  rw [turn,LinearIsometryEquiv.trans_apply,reflection_orthogonalComplement_singleton_eq_neg]
  have ht := reflection_sub (show ‖n‖ = ‖-m‖ by simpa using h)
  rw [sub_neg_eq_add] at ht
  rw [map_neg,ht,neg_neg]

theorem turn_common {n m x : E} (h : ⟪n,x⟫ = 0) (k : ⟪m,x⟫ = 0) :
    turn n m x = x := by simp [turn_tangent h,k]

private theorem det_mirror (n : E) (h : n ≠ 0) :
    LinearMap.det (reflection (ℝ ∙ n)ᗮ).toLinearMap = -1 := by
  rw [det_reflection,orthogonal_orthogonal,finrank_span_singleton h,pow_one]

theorem turn_det {n m : E} (h : n ≠ 0) (h' : n + m ≠ 0) :
    LinearMap.det (turn n m).toLinearMap = 1 := by
  change LinearMap.det ((reflection (ℝ ∙ (n+m))ᗮ).toLinearMap.comp
    (reflection (ℝ ∙ n)ᗮ).toLinearMap) = 1
  rw [LinearMap.det_comp,det_mirror _ h',det_mirror _ h]
  norm_num

theorem turn_tangent_inner {n m x : E} (h : ‖n‖ = ‖m‖) :
    ⟪m,turn n m x⟫ = ⟪n,x⟫ := by
  simpa only [turn_normal h] using (turn n m).inner_map_map n x

theorem turn_reverse {n m x : E} (h : ‖n‖ = ‖m‖) (hx : ⟪n,x⟫ = 0) :
    turn m n (turn n m x) = x := by
  have e : (reflection (ℝ ∙ n)ᗮ) x = x := by
    apply reflection_mem_subspace_eq_self
    simpa [mem_orthogonal_singleton_iff_inner_left, real_inner_comm x n] using hx
  have e' : (reflection (ℝ ∙ m)ᗮ) (turn n m x) = turn n m x := by
    apply reflection_mem_subspace_eq_self
    rw [mem_orthogonal_singleton_iff_inner_left]
    rw [real_inner_comm,turn_tangent_inner h,hx]
  rw [show turn m n (turn n m x) =
    (reflection (ℝ ∙ (m + n))ᗮ) ((reflection (ℝ ∙ m)ᗮ) (turn n m x)) from rfl,
    e',turn,LinearIsometryEquiv.trans_apply,e,add_comm m n,reflection_reflection]

variable {n m : E} {a b : Fin 3 → E}

theorem Carries.perm (h : Carries n m a b) (ha : Triad n a) (hb : Triad m b) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i, turn n m (a i) = b (σ i) ∨ turn n m (a i) = -b (σ i) := by
  choose f hf using h
  have hinj : Function.Injective f := by
    intro i j e
    by_contra hij
    have ht : ⟪turn n m (a i),turn n m (a j)⟫ = 0 := by
      rw [LinearIsometryEquiv.inner_map_map,ha.1.2 hij]
    rcases hf i with h₁ | h₁ <;> rcases hf j with h₂ | h₂ <;>
      simp [h₁,h₂,e,inner_neg_left,inner_neg_right,hb.1.1] at ht
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), hf⟩

theorem Carries.symm (h : Carries n m a b) (ha : Triad n a) (hb : Triad m b)
    (hn : ‖n‖ = ‖m‖) : Carries m n b a := by
  obtain ⟨σ,hσ⟩ := h.perm ha hb
  intro j
  obtain ⟨i,rfl⟩ := σ.surjective j
  have e := turn_reverse (m := m) hn (ha.2 i)
  refine ⟨i,?_⟩
  rcases hσ i with h' | h'
  · rw [h'] at e
    exact Or.inl e
  · rw [h',map_neg] at e
    exact Or.inr (neg_eq_iff_eq_neg.mp e)

/-- The union of the three unoriented linear axes. -/
def lines (v : Fin 3 → E) : Set E := {x | ∃ i, ∃ c : ℝ, x = c • v i}

theorem Carries.lines_image (h : Carries n m a b) (ha : Triad n a) (hb : Triad m b) :
    turn n m '' lines a = lines b := by
  obtain ⟨σ,hσ⟩ := h.perm ha hb
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨i,c,rfl⟩,rfl⟩
    rcases hσ i with h' | h'
    · exact ⟨σ i,c,by rw [map_smul,h']⟩
    · exact ⟨σ i,-c,by rw [map_smul,h',neg_smul,smul_neg]⟩
  · rintro _ ⟨j,c,rfl⟩
    obtain ⟨i,rfl⟩ := σ.surjective j
    rcases hσ i with h' | h'
    · exact ⟨c • a i,⟨i,c,rfl⟩,by rw [map_smul,h']⟩
    · exact ⟨(-c) • a i,⟨i,-c,rfl⟩,by rw [map_smul,h',neg_smul,smul_neg,neg_neg]⟩

/-- Standard basis and the three coordinate lines on a coordinate facet. -/
def e (i : Fin 4) : E := EuclideanSpace.single i 1
def coord (i : Fin 4) (k : Fin 3) : E := e (i.succAbove k)

theorem e_inner (i j : Fin 4) : ⟪e i,e j⟫ = if i = j then 1 else 0 := by
  simp [e, EuclideanSpace.inner_single_left, PiLp.single_apply]

theorem e_norm (i : Fin 4) : ‖e i‖ = 1 := by simp [e]

theorem coord_triad (i : Fin 4) {n : E} (h : n = e i ∨ n = -e i) : Triad n (coord i) := by
  constructor
  · rw [orthonormal_iff_ite]
    intro j k
    simp [coord,e_inner]
  · intro j
    rcases h with rfl|rfl <;> simp [coord,inner_neg_left,e_inner,Fin.ne_succAbove]

theorem coord_quarter {i j : Fin 4} (h : i ≠ j) {n m : E}
    (hn : n = e i ∨ n = -e i) (hm : m = e j ∨ m = -e j) :
    Carries n m (coord i) (coord j) := by
  intro k
  by_cases hk : i.succAbove k = j
  · obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq h
    refine ⟨l,?_⟩
    rw [coord,hk,coord,hl]
    have he : ⟪n,e j⟫ = 0 := by
      rcases hn with rfl|rfl <;> simp [e_inner,h,inner_neg_left]
    rw [turn_tangent he]
    rcases hn with rfl|rfl <;> rcases hm with rfl|rfl <;>
      simp only [inner_add_left,inner_add_right,inner_neg_left,inner_neg_right,e_inner,
        ite_eq_right h,ite_eq_right h.symm] <;> norm_num
  · obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq hk
    refine ⟨l,Or.inl ?_⟩
    rw [coord,coord,hl]
    apply turn_common
    · exact (coord_triad _ hn).2 k
    · rcases hm with rfl|rfl <;> simp [e_inner,Ne.symm hk,inner_neg_left]

end CrystalLean.Classification.ModelUnfolding
end
