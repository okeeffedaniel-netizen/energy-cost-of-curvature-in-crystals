module
public import CrystalLean.ModelUnfolding

@[expose] public section
/-! # Unit normals of facets of an intersection of finitely many half-spaces

The support condition and a relatively open ball in the contact set
certify codimension one. A listed inequality must be tight at its centre.
The relative ball forces parallel normals, and a strict interior point
fixes the sign. Redundant inequalities are allowed. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.ModelUnfolding
open scoped RealInnerProductSpace
open Set Metric

def Facet (P : Set E) (n : E) (b : ℝ) : Prop :=
  ‖n‖ = 1 ∧ (∀ x ∈ P, ⟪n,x⟫ ≤ b) ∧
  ∃ x ∈ P, ⟪n,x⟫ = b ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ y : E, dist y x < ε → ⟪n,y⟫ = b → y ∈ P

private theorem advance (x v : E) {ε : ℝ} (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ dist (x + t • v) x < ε := by
  refine ⟨ε / (‖v‖ + 1), by positivity, ?_⟩
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by positivity)]
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  linarith

private theorem support_active {ι : Type*} [Finite ι] {N : ι → E} {B : ι → ℝ}
    {n x : E} {b : ℝ} (hn : ‖n‖ = 1) (hx : ∀ i, ⟪N i,x⟫ ≤ B i) (he : ⟪n,x⟫ = b)
    (hs : ∀ y, (∀ i, ⟪N i,y⟫ ≤ B i) → ⟪n,y⟫ ≤ b) :
    ∃ i, ⟪N i,x⟫ = B i := by
  by_contra! h
  let U (i : ι) := {y : E | ⟪N i,y⟫ < B i}
  have hu (i : ι) : IsOpen (U i) := isOpen_lt (by fun_prop) continuous_const
  have hx' : x ∈ ⋂ i, U i := mem_iInter.mpr (fun i => lt_of_le_of_ne (hx i) (h i))
  obtain ⟨ε,heps,hsu⟩ := isOpen_iff.mp (isOpen_iInter_of_finite hu) x hx'
  obtain ⟨t,ht,ht'⟩ := advance x n heps
  have hn' := hs (x + t • n) fun i => le_of_lt (mem_iInter.mp (hsu ht') i)
  rw [inner_add_right,real_inner_smul_right,he,real_inner_self_eq_norm_sq,hn] at hn'
  linarith

theorem facet_listed {ι : Type*} [Finite ι] {P : Set E} {N : ι → E} {B : ι → ℝ}
    (hP : P = {x | ∀ i, ⟪N i,x⟫ ≤ B i}) (hu : ∀ i, ‖N i‖ = 1)
    (hi : ∃ y, ∀ i, ⟪N i,y⟫ < B i) {n : E} {b : ℝ} (hf : Facet P n b) :
    ∃ i, n = N i ∧ b = B i := by
  subst P
  obtain ⟨hn,hs,x,hx,he,ε,heps,hball⟩ := hf
  obtain ⟨i,hx'⟩ := support_active (N := N) (B := B) hn hx he hs
  let c := ⟪n,N i⟫
  let v := N i - c • n
  have hv : ⟪n,v⟫ = 0 := by
    unfold v c
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn]
    ring
  obtain ⟨t,ht,ht'⟩ := advance x v heps
  have htv := hball _ ht' (by rw [inner_add_right,real_inner_smul_right,hv,mul_zero,add_zero,he])
  have hle : ⟪N i,v⟫ ≤ 0 := by
    have h := htv i
    rw [inner_add_right,real_inner_smul_right,hx'] at h
    exact nonpos_of_mul_nonpos_right (by linarith) ht
  have hz : v = 0 := by
    have hsq : ⟪v,v⟫ ≤ 0 := by
      calc
        _ = ⟪N i,v⟫ - c * ⟪n,v⟫ := by
          change ⟪N i - c • n,v⟫ = _
          rw [inner_sub_left,real_inner_smul_left]
        _ ≤ 0 := by rw [hv,mul_zero,sub_zero]; exact hle
    exact inner_self_eq_zero.mp (le_antisymm hsq real_inner_self_nonneg)
  have hm : N i = c • n := sub_eq_zero.mp hz
  have habs : |c| = 1 := by
    have h := hu i
    rw [hm,norm_smul,Real.norm_eq_abs,hn,mul_one] at h
    exact h
  have h1 : c = 1 := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp habs with h|h
    · exact h
    obtain ⟨y,hy⟩ := hi
    have hy' := hs y (fun j => (hy j).le)
    have hiy := hy i
    rw [hm,h,neg_one_smul,inner_neg_left,he] at hx'
    rw [hm,h,neg_one_smul,inner_neg_left] at hiy
    linarith
  rw [h1,one_smul] at hm
  rw [hm,he] at hx'
  exact ⟨i,hm.symm,hx'⟩

/-- A witness strictly inside all the other halfspaces certifies a facet. -/
theorem listed_facet {ι : Type*} [Finite ι] {P : Set E} {N : ι → E} {B : ι → ℝ}
    (hP : P = {x | ∀ i, ⟪N i,x⟫ ≤ B i}) (hu : ∀ i, ‖N i‖ = 1)
    (i : ι) (x : E) (he : ⟪N i,x⟫ = B i) (hs : ∀ j, j ≠ i → ⟪N j,x⟫ < B j) :
    Facet P (N i) (B i) := by
  subst P
  let U (j : {j // j ≠ i}) := {z : E | ⟪N j,z⟫ < B j}
  have hu' (j : {j // j ≠ i}) : IsOpen (U j) := isOpen_lt (by fun_prop) continuous_const
  have hx : x ∈ ⋂ j, U j := mem_iInter.mpr (fun j => hs j j.property)
  obtain ⟨ε,hε,hsub⟩ := isOpen_iff.mp (isOpen_iInter_of_finite hu') x hx
  have ball_mem (y : E) (hy : dist y x < ε) (he' : ⟪N i,y⟫ = B i) (j : ι) :
      ⟪N j,y⟫ ≤ B j := by
    by_cases h : j = i
    · subst j
      exact he'.le
    · exact le_of_lt (mem_iInter.mp (hsub hy) ⟨j,h⟩)
  exact ⟨hu i,fun _ h => h i,x,ball_mem x (by simpa using hε) he,he,ε,hε,ball_mem⟩

/-- An assignment of triads to all supporting facets such that distinct
meeting facets transport their triads under the normal-plane rotation. -/
def HasTriads (P : Set E) : Prop :=
  ∃ A : E → ℝ → Fin 3 → E, (∀ n b, Facet P n b → Triad n (A n b)) ∧
    ∀ n b m c, Facet P n b → Facet P m c → n ≠ m →
      (∃ x ∈ P, ⟪n,x⟫ = b ∧ ⟪m,x⟫ = c) → Carries n m (A n b) (A m c)

theorem hasTriads_of_listed {ι : Type*} {P : Set E} {N : ι → E} {B : ι → ℝ}
    {A : ι → Fin 3 → E}
    (hf : ∀ {n b}, Facet P n b → ∃ i, n = N i ∧ b = B i) (ht : ∀ i, Triad (N i) (A i))
    (hc : ∀ i j, N i ≠ N j → (∃ x ∈ P, ⟪N i,x⟫ = B i ∧ ⟪N j,x⟫ = B j) →
      Carries (N i) (N j) (A i) (A j)) : HasTriads P := by
  classical
  let F := fun n b => if h : Facet P n b then A (hf h).choose else 0
  have witness (n b) (h : Facet P n b) : ∃ i, n = N i ∧ b = B i ∧ F n b = A i :=
    ⟨_, (hf h).choose_spec.1, (hf h).choose_spec.2, dite_eq_left h⟩
  refine ⟨F,?_,?_⟩
  · intro n b h
    obtain ⟨i,hn,_,he⟩ := witness n b h
    rw [he,hn]
    exact ht i
  · intro n b m c h g hne hx
    obtain ⟨i,hn,hb,he⟩ := witness n b h
    obtain ⟨j,hm,hc',he'⟩ := witness m c g
    rw [he,he',hn,hm]
    rw [hn,hm] at hne
    rw [hn,hm,hb,hc'] at hx
    exact hc i j hne hx

end CrystalLean.Classification.ModelUnfolding
end
