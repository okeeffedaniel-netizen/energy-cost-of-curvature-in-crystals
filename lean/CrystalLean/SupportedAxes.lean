module
public import CrystalLean.RayCoordinates
public import CrystalLean.FiveRays
@[expose] public section

/-! §§10.3–10.4. Coordinate maps on supporting hyperplanes supply the
four-ray certificate and the discrete angle alternatives of a five-ray link. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.SimpleVertex
open scoped RealInnerProductSpace
open CrystalLean.Census CrystalLean.Bridges Real

/-- The scaled rays on each proper support have a common cubic coordinate frame. -/
def SupportedAxes {n : ℕ} (r : Fin n → E) : Prop :=
  ∀ f : E →ₗ[ℝ] ℝ, (∀ i, 0 ≤ f (r i)) → (∃ i, 0 < f (r i)) →
    ∃ φ : FacetSpace →ₗᵢ[ℝ] E, ∀ i, f (r i) = 0 → ∃ u ∈ axes, φ (axisVec u) = r i

/-- A coordinate functional for the omitted basis vector exposes any
three of the four rays. -/
theorem SupportedAxes.four {r : Fin 4 → E} (h : SupportedAxes r)
    (hi : LinearIndependent ℝ r) : FacetCharts r := by
  intro i j k _ _ _
  have pick : ∀ i j k : Fin 4, ∃ l : Fin 4, i ≠ l ∧ j ≠ l ∧ k ≠ l := by decide
  obtain ⟨l,hil,hjl,hkl⟩ := pick i j k
  let b := basisOfLinearIndependentOfCardEqFinrank' r hi (by simp [E])
  let f := b.constr ℝ (fun a => if a = l then (1:ℝ) else 0)
  have hf (a : Fin 4) : f (r a) = if a = l then 1 else 0 := by
    have he : b a = r a := by simp [b]
    rw [← he]
    simp [f]
  obtain ⟨φ,hφ⟩ := h f (by intro a; rw [hf]; split <;> norm_num)
    ⟨l,by simp [hf]⟩
  obtain ⟨u,hu,eu⟩ := hφ i (by simp [hf,hil])
  obtain ⟨v,hv,ev⟩ := hφ j (by simp [hf,hjl])
  obtain ⟨w,hw,ew⟩ := hφ k (by simp [hf,hkl])
  exact ⟨u,hu,v,hv,w,hw,φ,eu,ev,ew⟩

/-- Only the metric upper bounds from the spherical link. -/
structure Short (r : Fin 5 → E) : Prop where
  ac (i j : Fin 5) : i < 2 → 2 ≤ j → FiveRays.Co r i j → FiveRays.angle r i j ≤ angleA
  cc (i j : Fin 5) : 2 ≤ i → 2 ≤ j → i ≠ j → FiveRays.Co r i j →
    FiveRays.angle r i j ≤ angleG

theorem axisVec_neg (u : Axis) : axisVec (-u) = -axisVec u := by
  ext i
  fin_cases i <;> simp [axisVec]

/-- Exact product restrictions for the signed coordinate axes of lengths
one and √3, after removing identical and opposite directions. -/
theorem axis_pair_products {u v : Axis} (hu : u ∈ axes) (hv : v ∈ axes)
    (hne : v ≠ u) (hneg : v ≠ -u) :
    (dot u u = 1 → dot v v = 1 → dot u v = 0) ∧
    ((dot u u = 1 ∨ dot u u = 3) → dot v v = 3 → dot u v = 1 ∨ dot u v = -1) := by
  have all : (axes.all fun a => axes.all fun b => decide
      (b ≠ a → b ≠ -a →
        (dot a a = 1 → dot b b = 1 → dot a b = 0) ∧
        ((dot a a = 1 ∨ dot a a = 3) → dot b b = 3 → dot a b = 1 ∨ dot a b = -1))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp all u hu) v hv) hne hneg

/-- Exposure rules out both equal and opposite coordinate vectors for
different rays on a common supporting hyperplane. -/
theorem SupportedAxes.products {r : Fin 5 → E} (h : SupportedAxes r)
    (he : FiveRays.Exposed r) {i j : Fin 5} (hij : i ≠ j) (hco : FiveRays.Co r i j) :
    (⟪r i,r i⟫ = 1 → ⟪r j,r j⟫ = 1 → ⟪r i,r j⟫ = 0) ∧
    ((⟪r i,r i⟫ = 1 ∨ ⟪r i,r i⟫ = 3) → ⟪r j,r j⟫ = 3 →
      ⟪r i,r j⟫ = 1 ∨ ⟪r i,r j⟫ = -1) := by
  obtain ⟨f,fi,fj,fn,fp⟩ := hco
  obtain ⟨φ,hφ⟩ := h f fn fp
  obtain ⟨u,hu,eu⟩ := hφ i fi
  obtain ⟨v,hv,ev⟩ := hφ j fj
  obtain ⟨g,gi,gp⟩ := he i
  have hne : v ≠ u := by
    intro eq
    exact (gp j hij.symm).ne' (by rw [← ev,eq,eu,gi])
  have hneg : v ≠ -u := by
    intro eq
    exact (gp j hij.symm).ne' (by rw [← ev,eq,axisVec_neg,map_neg,eu,map_neg,gi,neg_zero])
  rw [← eu, ← ev]
  simp only [φ.inner_map_map, axisVec_inner]
  exact_mod_cast axis_pair_products hu hv hne hneg

/-- Recover the cofacial angle alternatives from the cubic coordinates
and the measured lengths, retaining only the link upper bounds as input. -/
theorem SupportedAxes.five {r : Fin 5 → E} (h : SupportedAxes r)
    (he : FiveRays.Exposed r)
    (ha : ∀ i : Fin 5, i < 2 → ‖r i‖ = 1)
    (hc : ∀ i : Fin 5, 2 ≤ i → ‖r i‖ = √3)
    (hs : Short r) : FiveRays.Link r := by
  have a (i : Fin 5) (hi : i < 2) : ⟪r i,r i⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, ha i hi, one_pow]
  have c (i : Fin 5) (hi : 2 ≤ i) : ⟪r i,r i⟫ = 3 := by
    rw [real_inner_self_eq_norm_sq, hc i hi, sq_sqrt (by norm_num)]
  refine ⟨ha,hc,?_,?_,?_⟩
  · intro hco
    have d := (h.products he (by decide : (0:Fin 5) ≠ 1) hco).1
      (a 0 (by decide)) (a 1 (by decide))
    rw [FiveRays.angle, d, zero_div, arccos_zero]
  · intro i j hi hj hco
    refine ⟨?_, hs.ac i j hi hj hco⟩
    have d := (h.products he (by omega : i ≠ j) hco).2 (.inl (a i hi)) (c j hj)
    rw [FiveRays.angle, ha i hi, hc j hj, one_mul]
    rcases d with d | d
    · exact .inl (by rw [d, angleA])
    · exact .inr (by rw [d, neg_div, arccos_neg, angleA])
  · intro i j hi hj hij hco
    refine ⟨?_, hs.cc i j hi hj hij hco⟩
    have d := (h.products he hij hco).2 (.inr (c i hi)) (c j hj)
    rw [FiveRays.angle, hc i hi, hc j hj, ← sq, sq_sqrt (by norm_num)]
    rcases d with d | d
    · exact .inl (by rw [d, angleG])
    · exact .inr (by rw [d, neg_div, arccos_neg, angleG])

end CrystalLean.Classification.SimpleVertex
end
