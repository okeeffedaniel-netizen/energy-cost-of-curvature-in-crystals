module
public import CrystalLean.OrderedRays

@[expose] public section
/-! Lemma 8.6 to Proposition 10.2. Convert the area and local cone-angle
equalities of a link covering to integer counts. This does not construct
the branched covering or prove the geometric area formula. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope
open Real

/-- Cone order of the image of a ray in the spherical quotient.
The squared axis lengths 1, 2 and 3 correspond to orders 4, 2 and 3. -/
def coneOrder (a : Turn) : ℕ := if sq a = 1 then 4 else if sq a = 2 then 2 else 3

/-- Each ray of the specified type marks a distinct point of the fibre.
Additional points have positive local degree and need not be marked. -/
def DegreeFibre {n : ℕ} (t : Fin n → Turn) (d m : ℕ) : Prop :=
  ∃ (k : ℕ) (mult : Fin k → ℕ), (∀ p, 0 < mult p) ∧ (∑ p, mult p) = d ∧
    ∃ mark : {i // coneOrder (t i) = m} ↪ Fin k,
      ∀ i, 2*π - beta (t i.val) = (mult (mark i) : ℝ) * (2*π / (m:ℝ))

/-- The common degree, area identity and three fibres of Lemma 8.6. -/
structure LinkFibres {n : ℕ} (t : Fin n → Turn) : Prop where
  data : ∃ d : ℕ, 0 < d ∧ (d:ℝ) * (π/6) = 4*π - ∑ i, beta (t i) ∧
    DegreeFibre t d 2 ∧ DegreeFibre t d 3 ∧ DegreeFibre t d 4

/-- Local degree of a ray, as the ratio of the two cone angles. -/
def rayDegree (a : Turn) : ℕ := (12 - units a) * coneOrder a / 12

theorem rayDegree_angle (a : Turn) :
    2*π - beta a = (rayDegree a : ℝ) * (2*π / (coneOrder a : ℝ)) := by
  fin_cases a <;> norm_num [beta, rayDegree, coneOrder, sq, units] <;> ring

theorem rayDegree_unique {a : Turn} {m k : ℕ} (hm : coneOrder a = m)
    (h : 2*π - beta a = (k:ℝ) * (2*π / (m:ℝ))) : rayDegree a = k := by
  have hpos : 0 < m := hm ▸ (show ∀ b, 0 < coneOrder b by decide) a
  rw [rayDegree_angle,hm] at h
  exact_mod_cast mul_right_cancel₀ (by positivity : 2*π / (m:ℝ) ≠ 0) h

variable {n : ℕ} {t : Fin n → Turn} {d m : ℕ}

/-- In any fibre the ray contribution is the sum over the marked points,
which is at most the sum over the entire fibre. -/
theorem DegreeFibre.bound (h : DegreeFibre t d m) :
    (∑ i, if coneOrder (t i) = m then rayDegree (t i) else 0) ≤ d := by
  obtain ⟨k,mult,_,total,mark,angle⟩ := h
  rw [← Finset.sum_filter, Finset.sum_subtype
    (p := fun i => coneOrder (t i) = m) _ (by simp)]
  calc
    _ = ∑ i, mult (mark i) := Finset.sum_congr rfl fun i _ =>
      rayDegree_unique i.property (angle i)
    _ = ∑ p ∈ Finset.univ.map mark, mult p := (Finset.sum_map _ mark mult).symm
    _ ≤ ∑ p, mult p := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = d := total

theorem units_of_area (h : (d:ℝ) * (π/6) = 4*π - ∑ i, beta (t i)) :
    d + ∑ i, units (t i) = 24 := by
  simp only [beta, ← Finset.sum_mul] at h
  have e : (d:ℝ) + ∑ i, (units (t i) : ℝ) = 24 := by
    apply mul_right_cancel₀ (by positivity : π/6 ≠ 0)
    rw [add_mul,h]
    ring
  exact_mod_cast e

theorem LinkFibres.count (h : LinkFibres t) : LinkCount t := by
  obtain ⟨d,hp,area,h₂,h₃,h₄⟩ := h.data
  have c₄ : ∀ a, fourfold a = if coneOrder a = 4 then rayDegree a else 0 := by decide
  have c₂ : ∀ a, twofold a = if coneOrder a = 2 then rayDegree a else 0 := by decide
  have c₃ : ∀ a, threefold a = if coneOrder a = 3 then rayDegree a else 0 := by decide
  refine ⟨⟨d,hp,units_of_area area,?_,?_,?_⟩⟩
  · simpa only [c₄] using h₄.bound
  · simpa only [c₂] using h₂.bound
  · simpa only [c₃] using h₃.bound

end CrystalLean.Classification.Polytope
end
