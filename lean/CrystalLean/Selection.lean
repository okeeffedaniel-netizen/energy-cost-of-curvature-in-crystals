module
public import CrystalLean.Relaxation
public import Mathlib.Topology.Sequences
@[expose] public section

/-!
§23, B4. The argument for a sequence of joint minimisers.
Compactness is formulated up to translation. It only requires representatives
with the same energy and the same observable on the selected indices.
For the threshold case the intended observable is distance to the orbit of Q.
-/
set_option autoImplicit false
namespace CrystalLean.Relaxation
open Filter Topology
noncomputable section
variable {X : Type*} [MetricSpace X] {A B : Set X} {D : ℕ → X → EReal}
    {m : ℕ → X} {Compatible : X → Prop} {obs : X → ℝ}

def CompactModulo (A : Set X) (D : ℕ → X → EReal) (m : ℕ → X) (obs : X → ℝ) : Prop :=
  ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
    ∃ (l : ℕ → ℕ) (v : ℕ → X) (q : X), Tendsto l atTop atTop ∧ q ∈ A ∧
      (∀ i, v i ∈ A) ∧ Tendsto v atTop (𝓝 q) ∧
      (∀ i, D (k (l i)) (v i) = D (k (l i)) (m (k (l i)))) ∧
      (∀ i, obs (v i) = obs (m (k (l i))))

/-- Ordinary compactness of a set of normalised representatives suffices. -/
theorem compactModulo_of_compact (hc : IsCompact A) (hm : ∀ i, m i ∈ A)
    (D : ℕ → X → EReal) (obs : X → ℝ) : CompactModulo A D m obs := by
  intro k _
  obtain ⟨q,hq,l,hl,ht⟩ := hc.tendsto_subseq (x := m ∘ k) (fun i => hm _)
  exact ⟨l,(m ∘ k) ∘ l,q,hl.tendsto_atTop,hq,fun _ => hm _,ht,fun _ => rfl,fun _ => rfl⟩

theorem minimal_excess {p : X} (incl : B ⊆ A) (recovery : upper B p D ≤ 0)
    (minim : ∀ n x, x ∈ A → D n (m n) ≤ D n x)
    (compact : CompactModulo A D m obs)
    (nonneg : ∀ (k : ℕ → ℕ) (v : ℕ → X) (q : X), Tendsto k atTop atTop →
      (∀ i, v i ∈ A) → Tendsto v atTop (𝓝 q) → 0 ≤ liminf (fun i => D (k i) (v i)) atTop) :
    Tendsto (fun i => D i (m i)) atTop (𝓝 0) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · obtain ⟨k,hk,hkt⟩ := exists_seq_tendsto_liminf (u := fun i => D i (m i)) (f := atTop)
    obtain ⟨l,v,q,hl,_,hv,ht,he,_⟩ := compact k hkt
    have h := nonneg (k ∘ l) v q (hkt.comp hl) hv ht
    simp only [Function.comp_apply, he] at h
    exact h.trans_eq (hk.comp hl).liminf_eq
  · refine le_trans ?_ recovery
    apply le_iInf
    intro u
    exact limsup_le_limsup (Eventually.of_forall fun i => minim i _ (incl (u.property.1 i)))

/-- The conclusion applies to all choices of translated minimisers preserving
the excess along the subsequence. -/
theorem compatible_limit (zero : Tendsto (fun i => D i (m i)) atTop (𝓝 0))
    (rigid : ∀ (k : ℕ → ℕ) (v : ℕ → X) (q : X), Tendsto k atTop atTop →
      (∀ i, v i ∈ A) → Tendsto v atTop (𝓝 q) →
      Tendsto (fun i => D (k i) (v i)) atTop (𝓝 0) → Compatible q)
    {k : ℕ → ℕ} {v : ℕ → X} {q : X} (hk : Tendsto k atTop atTop)
    (hv : ∀ i, v i ∈ A) (ht : Tendsto v atTop (𝓝 q))
    (he : ∀ i, D (k i) (v i) = D (k i) (m (k i))) : Compatible q := by
  apply rigid k v q hk hv ht
  simp only [he]
  exact zero.comp hk

theorem threshold_selection (compact : CompactModulo A D m obs)
    (zero : Tendsto (fun i => D i (m i)) atTop (𝓝 0))
    (rigid : ∀ (k : ℕ → ℕ) (v : ℕ → X) (q : X), Tendsto k atTop atTop →
      (∀ i, v i ∈ A) → Tendsto v atTop (𝓝 q) →
      Tendsto (fun i => D (k i) (v i)) atTop (𝓝 0) → Compatible q)
    (cont : Continuous obs) (characterise : ∀ q ∈ A, Compatible q → obs q = 0) :
    Tendsto (fun i => obs (m i)) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro k hk
  obtain ⟨l,v,q,hl,hq,hv,ht,he,ho⟩ := compact k hk
  have c := compatible_limit zero rigid (hk.comp hl) hv ht he
  refine ⟨l,?_⟩
  have h := (cont.tendsto q).comp ht
  rw [characterise q hq c] at h
  exact h.congr ho
end
end CrystalLean.Relaxation
