module
public import CrystalLean.ShellCompact
@[expose] public section
/-! Lemma 22.4. The volume and surface restrictions, compactness, feasibility,
boundary incidence and invariance under translations are all internal. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

open CrystalLean.Existence
variable {A v s : ℝ} {N : ℕ}

theorem compact_boundary_arrays (hA : 0 < A) (hv : 0 < v) (N : ℕ) :
    IsCompact {z : Body × (Fin N → V) |
      z.1 ∈ normalized A v ∧ ∀ i, z.2 i ∈ frontier (z.1 : Set V)} := by
  have hg := compact_configurations (P := Body) (E := V) N (compact_normalized hA hv)
    (isCompact_closedBall (0:V) (coarseRadius A v))
    (inc := fun (K : Body) x => Convex ℝ (K : Set V) ∧ x ∈ frontier (K : Set V))
    (fun K hK _ hx => bounded_normalized hA hv hK (K.isCompact.isClosed.frontier_subset hx.2))
    closed_boundary
  convert hg using 1
  ext z
  exact ⟨fun h => ⟨h.1,fun i => ⟨h.1.1.1,h.2 i⟩⟩,fun h => ⟨h.1,fun i => (h.2 i).2⟩⟩

theorem joint_attainment (hA : 0 < A) (hv : 0 < v) (hs : 0 < s) (N : ℕ)
    (hn : ∃ K : Body, admissible A v K) :
    ∃ K ∈ normalized A v, ∃ x : Fin N → V,
      (∀ i, x i ∈ frontier (K : Set V)) ∧ Function.Injective x ∧
      ∀ L : Body, admissible A v L → ∀ y : Fin N → V,
        (∀ i, y i ∈ frontier (L : Set V)) → Function.Injective y →
        energy s x ≤ energy s y := by
  obtain ⟨K,hK,x,hx,hi⟩ := normalized_feasible N hv hn
  obtain ⟨L,y,⟨hL,hy⟩,hinj,hmin⟩ :=
    joint_minimum hs (compact_boundary_arrays hA hv N) ⟨K,x,⟨hK,hx⟩,hi⟩
  exact ⟨L,hL,y,hy,hinj,
    minimum_of_normalized fun B hb z hz => hmin B z ⟨hb,hz⟩⟩

/-- Exactly the paper's ordered sum on a finite set. -/
def setEnergy (s : ℝ) (X : Finset V) : ℝ :=
  ∑ p ∈ X.offDiag, dist p.1 p.2 ^ (-s)

theorem energy_eq_set {x : Fin N → V} {X : Finset V} (s : ℝ)
    (hx : Function.Injective x) (hr : Set.range x = (X : Set V)) :
    energy s x = setEnergy s X := by
  have mem (i : Fin N) : x i ∈ X := by
    change x i ∈ (X : Set V)
    rw [← hr]
    exact ⟨i,rfl⟩
  apply Finset.sum_bij (fun p _ => (x p.1, x p.2))
  · intro p hp
    exact Finset.mem_offDiag.mpr ⟨mem _,mem _,hx.ne (Finset.mem_offDiag.mp hp).2.2⟩
  · intro p _ q _ h
    exact Prod.ext (hx (congrArg Prod.fst h)) (hx (congrArg Prod.snd h))
  · rintro ⟨u,w⟩ hp
    obtain ⟨hu,hw,huw⟩ := Finset.mem_offDiag.mp hp
    obtain ⟨i,rfl⟩ := (show u ∈ Set.range x by rw [hr]; exact hu)
    obtain ⟨j,rfl⟩ := (show w ∈ Set.range x by rw [hr]; exact hw)
    have hne : i ≠ j := fun h => huw (congrArg x h)
    exact ⟨(i,j),by simp [pairs,hne],rfl⟩
  · exact fun _ _ => rfl

def costs (A v s : ℝ) (N : ℕ) : Set ℝ :=
  {q | ∃ K : Body, admissible A v K ∧ ∃ X : Finset V, X.card = N ∧
    (X : Set V) ⊆ frontier (K : Set V) ∧ setEnergy s X = q}

/-- Lemma 22.4 for actual N-element subsets of boundaries in Euclidean
four-space. Even the minimising body may be chosen to contain the origin. -/
theorem lemma22_4 (hA : 0 < A) (hv : 0 < v) (hs : 0 < s) (_hN : 2 ≤ N)
    (hn : ∃ K : Body, admissible A v K) :
    ∃ K ∈ normalized A v, ∃ X : Finset V, X.card = N ∧
      (X : Set V) ⊆ frontier (K : Set V) ∧ setEnergy s X = sInf (costs A v s N) := by
  classical
  obtain ⟨K,hK,x,hx,hi,hm⟩ := joint_attainment hA hv hs N hn
  let X := Finset.univ.image x
  have hr : Set.range x = (X : Set V) := by simp [X]
  have hc : X.card = N := by simp [X,Finset.card_image_of_injective _ hi]
  have hmX : (X : Set V) ⊆ frontier (K : Set V) := by
    rw [← hr]
    exact Set.range_subset_iff.mpr hx
  refine ⟨K,hK,X,hc,hmX,IsLeast.csInf_eq ?_ |>.symm⟩
  refine ⟨⟨K,hK.1,X,hc,hmX,rfl⟩,?_⟩
  rintro _ ⟨L,hL,Y,hcY,hY,rfl⟩
  let e := (Finset.equivFinOfCardEq hcY).symm
  let y := fun i => (e i).val
  have hy : Function.Injective y := Subtype.val_injective.comp e.injective
  have hrY : Set.range y = (Y : Set V) := by
    ext z
    refine ⟨?_,fun hz => ⟨e.symm ⟨z,hz⟩,?_⟩⟩
    · rintro ⟨i,rfl⟩
      exact (e i).property
    · simp [y]
  rw [← energy_eq_set s hi hr,← energy_eq_set s hy hrY]
  exact hm L hL y (fun i => hY (e i).property) hy

end CrystalLean.Shell
end
