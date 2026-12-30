module
public import CrystalLean.SimilarityTools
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

/-! # Theorem 10.1, Step 2.
BB and AB corners force a five-vertex component. Its four edges
at the remaining vertex give a similarity with the right simplex. -/

namespace SimplexGraph

structure Net (X : Type*) where
  p : X → E
  adj : X → X → Prop
  A : X → X → Prop
  B : X → X → Prop
  b : X → Prop
  edge : ∀ {i j}, adj i j → p i ≠ p j
  sym : ∀ {i j}, adj i j → adj j i
  edgeA : ∀ {i j}, A i j → adj i j
  edgeB : ∀ {i j}, B i j → adj i j
  symB : ∀ {i j}, B i j → B j i
  star : ∀ {v}, b v → ∃ a x y z, A v a ∧ B v x ∧ B v y ∧ B v z ∧
    x ≠ y ∧ x ≠ z ∧ y ≠ z
  bb : ∀ {v i j}, b v → B v i → B v j → i ≠ j → B i j ∧ b i ∧ b j
  ab : ∀ {v a i}, b v → A v a → B v i → b i →
    A i a ∧ ‖p i - p a‖ = ‖p v - p a‖ ∧ ⟪p i - p a,p v - p a⟫ = 0
  degree : ∀ (x : X) (g : Fin 4 → X), Function.Injective g → (∀ i, adj x (g i)) →
    ∀ y, adj x y → ∃ i, g i = y
  connected : ∀ (S : X → Prop), (∃ x, S x) →
    (∀ x y, S x → adj x y → S y) → ∀ y, S y

variable {X : Type*} (N : Net X)

def model : Option (Fin 4) → E
  | none => 0
  | some i => EuclideanSpace.single i 1

theorem clique_exhausts (a : X) (q : Fin 4 → X)
    (ha : ∀ i, N.A (q i) a) (hb : ∀ i j, i ≠ j → N.B (q i) (q j)) :
    range N.p = range (fun k : Option (Fin 4) => N.p (k.elim a q)) := by
  have qne : Function.Injective q := by
    intro i j e
    by_contra hij
    exact N.edge (N.edgeB (hb i j hij)) (congrArg N.p e)
  have na (i : Fin 4) : q i ≠ a := fun h =>
    N.edge (N.edgeA (ha i)) (congrArg N.p h)
  let S := fun x => x = a ∨ ∃ i, q i = x
  have hall : ∀ x, S x := by
    refine N.connected S ⟨a,Or.inl rfl⟩ ?_
    rintro x y (rfl|⟨i,rfl⟩) h
    · exact .inr (N.degree x q qne (fun j => N.sym (N.edgeA (ha j))) y h)
    · let g := fun j => if j = i then a else q j
      have hg : Function.Injective g := by
        intro j k e
        unfold g at e
        split_ifs at e with hj hk hk₂
        · exact hj.trans hk.symm
        · exact False.elim (na k e.symm)
        · exact False.elim (na j e)
        · exact qne e
      have he (j : Fin 4) : N.adj (q i) (g j) := by
        by_cases hj : j = i
        · simpa [g,hj] using N.edgeA (ha i)
        · simpa [g,hj] using N.edgeB (hb i j (Ne.symm hj))
      obtain ⟨j,rfl⟩ := N.degree (q i) g hg he y h
      by_cases hj : j = i
      · exact .inl (ite_eq_left hj)
      · exact .inr ⟨j,(ite_eq_right hj).symm⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    rcases hall x with rfl|⟨i,rfl⟩
    · exact ⟨none,rfl⟩
    · exact ⟨some i,rfl⟩
  · rintro _ ⟨k,rfl⟩
    exact ⟨k.elim a q,rfl⟩


theorem simplex_from_clique (a : X) (q : Fin 4 → X)
    (ha : ∀ i, N.A (q i) a) (hb : ∀ i j, i ≠ j → N.B (q i) (q j))
    (ht : ∀ i, N.b (q i)) :
    ∃ (s : ℝ) (Q : E ≃ₗᵢ[ℝ] E), 0 < s ∧
      (fun x : E => N.p a + Q (s • x)) '' convexHull ℝ (range model) =
      convexHull ℝ (range N.p) := by
  let d := fun i => N.p (q i) - N.p a
  let s := ‖d 0‖
  have hs : 0 < s := norm_pos_iff.mpr (sub_ne_zero.mpr (N.edge (N.edgeA (ha 0))))
  have hn (i : Fin 4) : ‖d i‖ = s := by
    by_cases hi : 0 = i
    · subst i
      rfl
    · exact (N.ab (ht 0) (ha 0) (hb 0 i hi) (ht i)).2.1
  have ho (i j : Fin 4) (h : i ≠ j) : ⟪d i,d j⟫ = 0 :=
    (N.ab (ht j) (ha j) (hb j i h.symm) (ht i)).2.2
  have hf : Orthonormal ℝ (fun i => s⁻¹ • d i) := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst j
      rw [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,hn,ite_eq_left rfl]
      field_simp
    · rw [real_inner_smul_left,real_inner_smul_right,ho i j hij,ite_eq_right hij,mul_zero,mul_zero]
  obtain ⟨Q,hQ⟩ := frame_coordinates hf
  refine ⟨s,Q,hs,?_⟩
  rw [clique_exhausts N a q ha hb]
  apply similarity_hull
  intro k
  cases k with
  | none => simp [model]
  | some i =>
    have e : Q (EuclideanSpace.single i 1) = s⁻¹ • d i := by
      rw [hQ]
      simp [PiLp.single_apply,ite_smul]
    change N.p a + Q (s • EuclideanSpace.single i 1) = N.p (q i)
    rw [map_smul,e,smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
    unfold d
    abel

theorem simplex_classification {v : X} (hv : N.b v) :
    ∃ (a : X) (s : ℝ) (Q : E ≃ₗᵢ[ℝ] E), 0 < s ∧
      (fun t : E => N.p a + Q (s • t)) '' convexHull ℝ (range model) =
        convexHull ℝ (range N.p) := by
  obtain ⟨a,x,y,z,va,vx,vy,vz,nxy,nxz,nyz⟩ := N.star hv
  obtain ⟨xy,hx,hy⟩ := N.bb hv vx vy nxy
  obtain ⟨xz,_,hz⟩ := N.bb hv vx vz nxz
  have yz := (N.bb hv vy vz nyz).1
  have xa := (N.ab hv va vx hx).1
  have ya := (N.ab hv va vy hy).1
  have za := (N.ab hv va vz hz).1
  refine ⟨a,simplex_from_clique N a ![v,x,y,z] ?_ ?_ ?_⟩
  · intro i
    fin_cases i <;> simp [va,xa,ya,za]
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [vx,vy,vz,xy,xz,yz,N.symB vx,N.symB vy,N.symB vz,N.symB xy,N.symB xz,N.symB yz] at h ⊢
  · intro i
    fin_cases i <;> simp [hv,hx,hy,hz]

end SimplexGraph

end CrystalLean.Classification
end

