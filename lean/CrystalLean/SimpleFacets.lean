module
public import CrystalLean.OrderedRays
public import CrystalLean.ContainingFacet
public import CrystalLean.PolyPairs
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope
open ModelUnfolding
open scoped RealInnerProductSpace

/-! # Facets through a simple vertex
Four incident displacements in full dimension form a basis. A dual basis
functional constructs a supporting face containing the three prescribed
edges. A containing facet must omit the remaining edge. Conversely, the
cone decomposition implies that inclusion of incident edge sets gives
inclusion of contact faces. The relative patch then forces equal facets.
-/

variable {P : Set E} {n m : E} {b c : ℝ}

/-- The relatively open patch rules out strict inclusion of one facet in
another. Unit normalization and an interior point determine the sign. -/
theorem facet_eq_of_contact_subset (hi : (interior P).Nonempty)
    (hn : Facet P n b) (hm : Facet P m c)
    (sub : ∀ z ∈ P, ⟪n,z⟫ = b → ⟪m,z⟫ = c) : n = m ∧ b = c := by
  obtain ⟨x, hx, hnx, ε, hε, patch⟩ := hn.2.2
  have hmx := sub x hx hnx
  let a := ⟪n,m⟫
  let u := m - a • n
  have hnu : ⟪n,u⟫ = 0 := by
    unfold u a
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn.1]
    ring
  let t := ε / (‖u‖ + 1)
  have ht : 0 < t := by unfold t; positivity
  have hd : dist (x + t • u) x < ε := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    unfold t
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  have hny : ⟪n,x + t • u⟫ = b := by
    rw [inner_add_right, real_inner_smul_right, hnu, mul_zero, add_zero, hnx]
  have hmy := sub _ (patch _ hd hny) hny
  rw [inner_add_right, real_inner_smul_right, hmx] at hmy
  have hmu := (mul_eq_zero.mp (show t * ⟪m,u⟫ = 0 by linarith)).resolve_left ht.ne'
  have hu : u = 0 := by
    rw [← @inner_self_eq_zero ℝ]
    change ⟪m - a • n,u⟫ = 0
    rw [inner_sub_left, real_inner_smul_left, hmu, hnu, mul_zero, sub_zero]
  have he : m = a • n := sub_eq_zero.mp hu
  have ha : |a| = 1 := by
    have h := hm.1
    rwa [he, norm_smul, Real.norm_eq_abs, hn.1, mul_one] at h
  have hnorm : n = m := by
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp ha with e | e
    · rw [he, e, one_smul]
    · exfalso
      apply contact_not_opposite hi hn hm ⟨x, hx, hnx, hmx⟩
      rw [he, e, neg_one_smul, add_neg_cancel]
  exact ⟨hnorm, hnx.symm.trans (by rw [hnorm]; exact hmx)⟩

/-- Inclusion of facet incidences at a common vertex already characterizes
equality of the geometric facets. -/
theorem FiniteHull.facet_eq_of_edges (h : FiniteHull P) (hi : (interior P).Nonempty)
    (v : Vertex P) {k : ℕ} (g : Fin k → Vertex P)
    (cover : ∀ w, Edge P v w → ∃ i, g i = w)
    (hn : Facet P n b) (hm : Facet P m c) (hv : ⟪n,(v : E)⟫ = b) (hv' : ⟪m,(v : E)⟫ = c)
    (sub : ∀ i, ⟪n,(g i : E)⟫ = b → ⟪m,(g i : E)⟫ = c) : n = m ∧ b = c := by
  apply facet_eq_of_contact_subset hi hn hm
  intro z hz he
  obtain ⟨a, ha, hs⟩ := h.conic v g cover hz
  have nonpos (i : Fin k) : a i * ⟪n,(g i : E) - v⟫ ≤ 0 := by
    rw [inner_sub_right, hv]
    exact mul_nonpos_of_nonneg_of_nonpos (ha i) (sub_nonpos.mpr (hn.2.1 _ (g i).property.1))
  have hsum : ∑ i, a i * ⟪n,(g i : E) - v⟫ = 0 := by
    have ht : ⟪n,z - v⟫ = 0 := by rw [inner_sub_right, he, hv, sub_self]
    rw [hs, inner_sum] at ht
    simpa only [real_inner_smul_right] using ht
  have ht : ⟪m,z - v⟫ = 0 := by
    rw [hs, inner_sum]
    apply Finset.sum_eq_zero
    intro i hi'
    have heq := (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => nonpos j)).mp hsum i hi'
    rw [real_inner_smul_right]
    rcases mul_eq_zero.mp heq with e | e
    · rw [e, zero_mul]
    rw [inner_sub_right, hv, sub_eq_zero] at e
    rw [inner_sub_right, sub i e, hv', sub_self, mul_zero]
  rwa [inner_sub_right, hv', sub_eq_zero] at ht

namespace Ordered

variable {t : Turns P} {v : Vertex P} {g : Fin 4 → Vertex P}

/-- At least one incident edge leaves each supporting facet. -/
theorem missed (s : Ordered t v g) (h : FiniteHull P) (hi : (interior P).Nonempty)
    (hn : Facet P n b) (hv : ⟪n,(v : E)⟫ = b) :
    ∃ j : Fin 4, ⟪n,(g j : E)⟫ ≠ b := by
  by_contra! hall
  have hker := h.span_eq_top hi v (LinearMap.ker (innerSL ℝ n).toLinearMap) (by
    intro w hw
    obtain ⟨i, rfl⟩ := s.cover w hw
    change ⟪n,(g i : E) - v⟫ = 0
    rw [inner_sub_right, hall i, hv, sub_self])
  have hzero : ⟪n,n⟫ = 0 :=
    LinearMap.mem_ker.mp (show n ∈ LinearMap.ker (innerSL ℝ n).toLinearMap by
      rw [hker]; exact Submodule.mem_top)
  rw [real_inner_self_eq_norm_sq, hn.1] at hzero
  norm_num at hzero

/-- A dual basis objective vanishes precisely at the three selected edges.
Extending its face gives an actual facet with exactly these incidences. -/
theorem facet_of_index (s : Ordered t v g) (h : FiniteHull P) (hi : (interior P).Nonempty)
    (j : Fin 4) :
    ∃ n b, Facet P n b ∧ ⟪n,(v : E)⟫ = b ∧ ∀ i, ⟪n,(g i : E)⟫ = b ↔ i ≠ j := by
  let d := fun i => (g i : E) - v
  have hl := h.four_independent hi v g d s.cover
    (fun _ => ⟨1, one_pos, (one_smul ℝ _).symm⟩)
  let B := basisOfLinearIndependentOfCardEqFinrank' d hl (by simp [E])
  let f := B.constr ℝ (fun i => if i = j then (1 : ℝ) else 0)
  have hf (i : Fin 4) : f ((g i : E) - v) = if i = j then (1 : ℝ) else 0 := by
    have e : B i = d i := by simp [B]
    change f (d i) = _
    rw [← e]
    simp [f]
  have hn (w : Vertex P) (hw : Edge P v w) : 0 ≤ f ((w : E) - v) := by
    obtain ⟨i, rfl⟩ := s.cover w hw
    rw [hf]
    split <;> norm_num
  obtain ⟨n, b, hF, he⟩ := h.containing_facet hi v f
    (fun w => h.linear_nonneg v f hn w.property.1) ⟨g j, by simp [hf]⟩
  have hv := he v (by rw [sub_self, map_zero])
  have hother (i : Fin 4) (hi' : i ≠ j) : ⟪n,(g i : E)⟫ = b :=
    he (g i) (by rw [hf, ite_eq_right hi'])
  obtain ⟨k, hk⟩ := s.missed h hi hF hv
  have hkj : k = j := by_contra fun hne => hk (hother k hne)
  subst k
  refine ⟨n, b, hF, hv, fun i => ⟨?_, hother i⟩⟩
  rintro hhit rfl
  exact hk hhit

/-- Every facet containing the simple vertex misses exactly one edge. -/
theorem index_of_facet (s : Ordered t v g) (h : FiniteHull P) (hi : (interior P).Nonempty)
    (n : E) (b : ℝ) (hn : Facet P n b) (hv : ⟪n,(v : E)⟫ = b) :
    ∃ j : Fin 4, ∀ i, ⟪n,(g i : E)⟫ = b ↔ i ≠ j := by
  obtain ⟨j, hj⟩ := s.missed h hi hn hv
  obtain ⟨m, c, hm, hv', hc⟩ := s.facet_of_index h hi j
  have sub (i : Fin 4) (he : ⟪n,(g i : E)⟫ = b) : ⟪m,(g i : E)⟫ = c :=
    (hc i).mpr (by rintro rfl; exact hj he)
  obtain ⟨rfl, rfl⟩ := h.facet_eq_of_edges hi v g s.cover hn hm hv hv' sub
  exact ⟨j, hc⟩

/-- Each index specifies a unique unit normal and supporting offset. -/
theorem facet_unique (s : Ordered t v g) (h : FiniteHull P) (hi : (interior P).Nonempty)
    (j : Fin 4) (hn : Facet P n b) (hv : ⟪n,(v : E)⟫ = b)
    (h₁ : ∀ i, ⟪n,(g i : E)⟫ = b ↔ i ≠ j)
    (hm : Facet P m c) (hv' : ⟪m,(v : E)⟫ = c)
    (h₂ : ∀ i, ⟪m,(g i : E)⟫ = c ↔ i ≠ j) :
    n = m ∧ b = c :=
  h.facet_eq_of_edges hi v g s.cover hn hm hv hv'
    (fun i he => (h₂ i).mpr ((h₁ i).mp he))

end Ordered
end CrystalLean.Classification.Polytope
end
