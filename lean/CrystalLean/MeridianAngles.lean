module
public import CrystalLean.OrderedRays
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace
open Set

open CornerCases FamilyGraph
namespace Polytope
variable {P : Set E}

open Real

/-! §8.5. The diagonal of a rotation in the facet triad determines
the possible meridian angles and the primitive length of the axis. -/

private theorem fold_cos {x y : ℝ} (hx : 0 < x) (hx' : x < 2*π)
    (hy : 0 ≤ y) (hy' : y ≤ π) (e : cos x = cos y) :
    x = y ∨ x = 2*π-y := by
  by_cases h : x ≤ π
  · exact .inl (injOn_cos ⟨hx.le,h⟩ ⟨hy,hy'⟩ e)
  have hs : 2*π-x = y := injOn_cos ⟨by linarith,by linarith⟩ ⟨hy,hy'⟩
    ((cos_two_pi_sub x).trans e)
  right
  linarith

def ThreeValues (x : ℝ) : Prop := x = -1 ∨ x = 0 ∨ x = 1

theorem trace_values (d : Fin 3 → ℝ) (hd : ∀ i, ThreeValues (d i))
    (ht : (∑ i, d i) ≠ 2) :
    ∃ q : ℤ, -3 ≤ q ∧ q ≤ 3 ∧ q ≠ 2 ∧ (∑ i, d i) = (q : ℝ) := by
  have step (i : Fin 3) : ∃ k : ℤ, -1 ≤ k ∧ k ≤ 1 ∧ d i = (k : ℝ) := by
    rcases hd i with h|h|h
    · exact ⟨-1,by decide,by decide,by simpa using h⟩
    · exact ⟨0,by decide,by decide,by simpa using h⟩
    · exact ⟨1,by decide,by decide,by simpa using h⟩
  obtain ⟨a,ha,ha',e⟩ := step 0
  obtain ⟨b,hb,hb',f⟩ := step 1
  obtain ⟨c,hc,hc',g⟩ := step 2
  have eq : (∑ i, d i) = ((a+b+c:ℤ) : ℝ) := by
    rw [Fin.sum_univ_three,e,f,g]; push_cast; rfl
  refine ⟨a+b+c,by omega,by omega,?_,eq⟩
  intro he
  apply ht
  rw [eq,he]
  norm_num

theorem angle_values {b : ℝ} (hb : 0 < b) (hb' : b < 2*π)
    (d : Fin 3 → ℝ) (hd : ∀ i, ThreeValues (d i))
    (ht : (∑ i, d i) ≠ 2) (tr : (∑ i, d i) = 1 + 2*cos b) :
    cos b = -1 ∨ cos b = 0 ∨ cos b = -1/2 := by
  obtain ⟨q,_,_,hne,e⟩ := trace_values d hd ht
  have hlo : -1 ≤ q := by
    have : (-1:ℝ) ≤ q := by linarith [neg_one_le_cos b]
    exact_mod_cast this
  have hhi : q < 3 := by
    have hlt : cos b < 1 := by
      refine lt_of_le_of_ne (cos_le_one b) ?_
      intro h
      rcases fold_cos hb hb' le_rfl pi_pos.le (h.trans cos_zero.symm) with h|h <;> linarith
    have : (q:ℝ) < 3 := by linarith
    exact_mod_cast this
  have hj : q = -1 ∨ q = 1 ∨ q = 0 := by omega
  rcases hj with rfl|rfl|rfl <;> norm_num at e
  · left; linarith
  · right; left; linarith
  · right; right; linarith

private theorem others_zero (p : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) {i : Fin 3} (he : p i = 1) (j : Fin 3) :
    p j = 0 ∨ p j = 1 := by
  by_cases h : j = i
  · exact Or.inr (h.symm ▸ he)
  left
  apply le_antisymm _ (hp j)
  have hle : p i + p j ≤ ∑ i, p i := by
    rw [← Finset.sum_pair (Ne.symm h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hp k)
  linarith

def BinarySquares (p : Fin 3 → ℝ) (k : Turn) : Prop :=
  ∀ i, (sq k : ℝ) * p i = 0 ∨ (sq k : ℝ) * p i = 1

/-- The six turns in primitive coordinates, deduced from a rotation
and its action on the triad. The two distinct cases of β = π survive. -/
theorem turn_of_diagonal {b : ℝ} (hb : 0 < b) (hb' : b < 2*π)
    (p d : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hd : ∀ i, ThreeValues (d i)) (ht : (∑ i, d i) ≠ 2)
    (hr : ∀ i, d i = cos b + (1-cos b)*p i) :
    ∃ k, beta k = b ∧ BinarySquares p k := by
  have tr : ∑ i, d i = 1 + 2*cos b := by
    simp_rw [hr, Finset.sum_add_distrib, ← Finset.mul_sum, hs]
    simp [Finset.sum_const]
    ring
  rcases angle_values hb hb' d hd ht tr with h|h|h
  · have he : b = π := by
      rcases fold_cos hb hb' pi_pos.le le_rfl (h.trans cos_pi.symm) with e|e <;> linarith
    simp only [h] at hr
    by_cases hx : ∃ i, p i = 1
    · obtain ⟨i,hi⟩ := hx
      exact ⟨1,by rw [he]; norm_num [beta,units]; ring, fun j => by
        simpa [sq] using others_zero p hp hs hi j⟩
    · push Not at hx
      refine ⟨3,by rw [he]; norm_num [beta,units]; ring,fun i => ?_⟩
      norm_num [sq]
      rcases hd i with e|e|e
      · left; linarith [hr i]
      · right; linarith [hr i]
      · exact False.elim (hx i (by linarith [hr i]))
  · have hc (i : Fin 3) : p i = 0 ∨ p i = 1 := by
      have e := hr i
      rw [h] at e
      rcases hd i with hd|hd|hd
      · exfalso; linarith [hp i]
      · left; linarith
      · right; linarith
    rcases fold_cos hb hb' (by positivity) (by linarith [pi_pos])
        (h.trans cos_pi_div_two.symm) with e|e
    · exact ⟨0,by rw [e]; norm_num [beta,units]; ring,fun i => by simpa [sq] using hc i⟩
    · exact ⟨2,by rw [e]; norm_num [beta,units]; ring,fun i => by simpa [sq] using hc i⟩
  · rw [h] at tr
    simp only [h] at hr
    have h0 (i : Fin 3) : 0 ≤ d i := by
      rcases hd i with e|e|e <;> linarith [hp i,hr i]
    have hc (i : Fin 3) : 3*p i = 1 := by
      have hle := Finset.single_le_sum (f := d) (fun j _ => h0 j) (Finset.mem_univ i)
      linarith [hr i,h0 i]
    have hcos : cos b = cos (2*π/3) := by
      rw [show 2*π/3 = π-π/3 by ring,cos_pi_sub,cos_pi_div_three,h]
      ring
    rcases fold_cos hb hb' (by positivity) (by linarith [pi_pos]) hcos with e|e
    · exact ⟨4,by rw [e]; norm_num [beta,units]; ring,fun i => Or.inr (by simpa [sq] using hc i)⟩
    · exact ⟨5,by rw [e]; norm_num [beta,units]; ring,fun i => Or.inr (by simpa [sq] using hc i)⟩

end Polytope

end CrystalLean.Classification
end

