module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Data.Finset.Prod

@[expose] public section

/-!
# Lemma 22.4, minimisation after compactness

The points lie in any metric space. For the paper, use the ambient
Euclidean metric for chords. All pairs are ordered. Including collisions in
the compact domain requires assigning an infinite value there. Ordinary
real powers alone would assign zero to an inverse power at zero in Lean.

The compactness of the family of normalized convex bodies and the closedness
of its boundary-incidence relation are geometric inputs left to be supplied.
-/
noncomputable section
namespace CrystalLean.Existence
open scoped ENNReal
open Set

variable {E : Type*} [MetricSpace E] {N : ℕ}
variable {P : Type*} [TopologicalSpace P]

def pairs (N : ℕ) := (Finset.univ : Finset (Fin N)).offDiag

def energy (s : ℝ) (x : Fin N → E) : ℝ :=
  ∑ p ∈ pairs N, dist (x p.1) (x p.2) ^ (-s)

def extended (s : ℝ) (x : Fin N → E) : ℝ≥0∞ :=
  ∑ p ∈ pairs N, edist (x p.1) (x p.2) ^ (-s)

/-- Joint continuity, including blow-up at the collision diagonal. -/
theorem continuous_extended (s : ℝ) :
    Continuous (extended (N := N) (E := E) s) := by
  unfold extended
  apply continuous_finsetSum
  intro p _
  exact ENNReal.continuous_rpow_const.comp ((continuous_apply p.1).edist (continuous_apply p.2))

theorem finite_iff {s : ℝ} (hs : 0 < s) (x : Fin N → E) :
    extended s x ≠ ⊤ ↔ Function.Injective x := by
  rw [extended, ENNReal.sum_ne_top]
  constructor
  · intro h i j hij
    by_contra hne
    have hm : (i,j) ∈ pairs N := by simp [pairs, hne]
    have he := h (i,j) hm
    apply he
    simp only [hij,edist_self,ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hs)]
  · intro hx p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    exact ENNReal.rpow_ne_top_of_ne_zero (fun h => hne (hx (edist_eq_zero.mp h))) (edist_ne_top _ _)

theorem collision {s : ℝ} (hs : 0 < s) {x : Fin N → E} (hx : ¬ Function.Injective x) :
    extended s x = ⊤ := by
  by_contra h
  exact hx ((finite_iff hs x).mp h)

/-- In the extended real topology every convergent family approaching
a collision has energy tending to infinity. -/
theorem tends_to_top {s : ℝ} (hs : 0 < s) {x : Fin N → E} (hx : ¬ Function.Injective x)
    {ι : Type*} {l : Filter ι} {f : ι → Fin N → E} (hf : Filter.Tendsto f l (nhds x)) :
    Filter.Tendsto (fun i => extended s (f i)) l (nhds ⊤) := by
  have h := ((continuous_extended s).tendsto x).comp hf
  rwa [collision hs hx] at h

/-- On distinct sites the extended sum agrees with the ordinary Riesz sum. -/
theorem exact_energy {s : ℝ} (hs : 0 < s) {x : Fin N → E} (hx : Function.Injective x) :
    (extended s x).toReal = energy s x := by
  have h := (finite_iff hs x).mpr hx
  rw [extended, ENNReal.sum_ne_top] at h
  rw [extended, ENNReal.toReal_sum h]
  simp only [energy, ← ENNReal.toReal_rpow, ← dist_edist]

/-- Existence for every compact family of allowed ordered configurations,
assuming a single configuration of distinct sites is available. -/
theorem compact_minimum {s : ℝ} (hs : 0 < s) {C : Set (Fin N → E)} (hc : IsCompact C)
    (feasible : ∃ x ∈ C, Function.Injective x) :
    ∃ x ∈ C, Function.Injective x ∧
      ∀ y ∈ C, Function.Injective y → energy s x ≤ energy s y := by
  obtain ⟨z,hz,hin⟩ := feasible
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn ⟨z,hz⟩ (continuous_extended s).continuousOn
  have hfin : extended s x ≠ ⊤ :=
    ne_top_of_le_ne_top ((finite_iff hs z).mpr hin) (hmin hz)
  have hx' := (finite_iff hs x).mp hfin
  refine ⟨x,hx,hx',?_⟩
  intro y hy hy'
  rw [← exact_energy hs hx', ← exact_energy hs hy']
  exact ENNReal.toReal_mono ((finite_iff hs y).mpr hy') (hmin hy)

/-- The actual joint minimum for a compact set of shell/configuration
pairs. Projecting the compact set retains exactly the admissible arrays. -/
theorem joint_minimum {s : ℝ} (hs : 0 < s) {C : Set (P × (Fin N → E))} (hc : IsCompact C)
    (feasible : ∃ p x, (p,x) ∈ C ∧ Function.Injective x) :
    ∃ p x, (p,x) ∈ C ∧ Function.Injective x ∧
      ∀ q y, (q,y) ∈ C → Function.Injective y → energy s x ≤ energy s y := by
  obtain ⟨p,x,hx,hin⟩ := feasible
  obtain ⟨y,⟨⟨q,y'⟩,hq,rfl⟩,hy,hm⟩ :=
    compact_minimum hs (hc.image continuous_snd) ⟨x,⟨(p,x),hx,rfl⟩,hin⟩
  exact ⟨q,y',hq,hy,fun q' z hz => hm z ⟨(q',z),hz,rfl⟩⟩

/-- Compactness of the parameter/array pairs follows from compactness
of the parameter family, a common compact container for the points,
and closed incidence (for example, the relation x ∈ ∂K). -/
theorem compact_configurations (N : ℕ) {A : Set P} {B : Set E} {inc : P → E → Prop}
    (hc : IsCompact A) (hb : IsCompact B) (bounded : ∀ p ∈ A, ∀ x, inc p x → x ∈ B)
    (closed : IsClosed {z : P × E | inc z.1 z.2}) :
    IsCompact {z : P × (Fin N → E) | z.1 ∈ A ∧ ∀ i, inc z.1 (z.2 i)} := by
  have allpoints : IsCompact {x : Fin N → E | ∀ i, x i ∈ B} :=
    isCompact_pi_infinite (s := fun _ => B) (fun _ => hb)
  have good : IsClosed {z : P × (Fin N → E) | ∀ i, inc z.1 (z.2 i)} := by
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    have c : Continuous (fun z : P × (Fin N → E) => (z.1,z.2 i)) :=
      continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)
    exact closed.preimage c
  have K := (hc.prod allpoints).inter_right good
  have eq : {z : P × (Fin N → E) | z.1 ∈ A ∧ ∀ i, inc z.1 (z.2 i)} =
      A ×ˢ {x : Fin N → E | ∀ i, x i ∈ B} ∩ {z | ∀ i, inc z.1 (z.2 i)} := by
    ext z
    constructor
    · rintro ⟨h,hall⟩
      exact ⟨⟨h,fun i => bounded _ h _ (hall i)⟩,hall⟩
    · rintro ⟨⟨h,_⟩,hall⟩
      exact ⟨h,hall⟩
  rw [eq]
  exact K

/-- Lemma 22.4 after normalization and the geometric compactness lemmas.
Here A is the parameter set, inc p the point constraint for shell p, and
B a common compact container. Distinctness is *not* part of closed incidence. -/
theorem minimum_on_shells {s : ℝ} (hs : 0 < s) {A : Set P} {B : Set E} {inc : P → E → Prop}
    (hc : IsCompact A) (hb : IsCompact B) (bounded : ∀ p ∈ A, ∀ x, inc p x → x ∈ B)
    (closed : IsClosed {z : P × E | inc z.1 z.2})
    (feasible : ∃ p ∈ A, ∃ x : Fin N → E, (∀ i, inc p (x i)) ∧ Function.Injective x) :
    ∃ p ∈ A, ∃ x : Fin N → E, (∀ i, inc p (x i)) ∧ Function.Injective x ∧
      ∀ q ∈ A, ∀ y : Fin N → E, (∀ i, inc q (y i)) → Function.Injective y →
        energy s x ≤ energy s y := by
  obtain ⟨p,hp,x,hin,hx⟩ := feasible
  obtain ⟨q,y,⟨hq,hmem⟩,hy,hmin⟩ := joint_minimum hs
    (compact_configurations N hc hb bounded closed) ⟨p,x,⟨hp,hin⟩,hx⟩
  exact ⟨q,hq,y,hmem,hy,fun r hr z hz => hmin r z ⟨hr,hz⟩⟩

/-- Fixed compact set specialization, also used at the start of §22. -/
theorem fixed_minimum {s : ℝ} (hs : 0 < s) {K : Set E} (hK : IsCompact K)
    (feasible : ∃ x : Fin N → E, (∀ i, x i ∈ K) ∧ Function.Injective x) :
    ∃ x : Fin N → E, (∀ i, x i ∈ K) ∧ Function.Injective x ∧
      ∀ y : Fin N → E, (∀ i, y i ∈ K) → Function.Injective y → energy s x ≤ energy s y := by
  exact compact_minimum hs (isCompact_pi_infinite (s := fun _ => K) (fun _ => hK)) feasible


omit [MetricSpace E] in
/-- Any infinite boundary supplies ordered, distinct competitors at each N. -/
theorem feasible_of_infinite (N : ℕ) {K : Set E} (hK : K.Infinite) :
    ∃ x : Fin N → E, (∀ i, x i ∈ K) ∧ Function.Injective x := by
  let f : ℕ ↪ K := Set.Infinite.natEmbedding K hK
  refine ⟨fun i => (f i.val).val, fun i => (f i.val).property, ?_⟩
  intro i j he
  exact Fin.ext (f.injective (Subtype.ext he))

/-- If all admissible pairs (body, boundary point) form a compact set
and one body has infinitely many eligible points, joint minimizers exist
for every N ≥ 1. The ambient space of body parameters need not be compact. -/
theorem minimum_of_compact_incidence [T2Space P] {s : ℝ} (hs : 0 < s)
    (hN : 0 < N) {G : Set (P × E)} (hg : IsCompact G)
    (hInf : ∃ p : P, {x : E | (p,x) ∈ G}.Infinite) :
    ∃ (p : P) (x : Fin N → E), (∀ i, (p,x i) ∈ G) ∧ Function.Injective x ∧
      ∀ (q : P) (y : Fin N → E), (∀ i, (q,y i) ∈ G) → Function.Injective y →
        energy s x ≤ energy s y := by
  obtain ⟨p,hp⟩ := hInf
  obtain ⟨x,hmem,hx⟩ := feasible_of_infinite N hp
  let i : Fin N := ⟨0,hN⟩
  have hpar : p ∈ Prod.fst '' G := ⟨(p,x i),hmem i,rfl⟩
  obtain ⟨r,_,z,hz,hzinj,hm⟩ := minimum_on_shells (inc := fun p x => (p,x) ∈ G) (N := N)
    hs (hg.image continuous_fst) (hg.image continuous_snd)
    (fun p _ u hu => ⟨(p,u),hu,rfl⟩) hg.isClosed ⟨p,hpar,x,hmem,hx⟩
  exact ⟨r,z,hz,hzinj,fun q y hy => hm q ⟨(q,y i),hy i,rfl⟩ y hy⟩

end CrystalLean.Existence
