module
public import CrystalLean.ShellOrbit
@[expose] public section
/-! §23, the sequential form of P3′ and its use in B3 and B4. The
compatibility predicate remains a parameter here. These are reductions,
with P3′ and the geometric recovery statements explicitly visible. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

open CrystalLean.Relaxation

/-- P3′ at a fixed exponent, area and volume floor. Signed extended
limits allow arbitrary divergence, and the second part uses a real limit. -/
structure MovingInput (A v s : ℝ) (Compatible : Body → Prop) : Prop where
  nonneg : ∀ (k : ℕ → ℕ) (B : ℕ → Body) (K : Body), StrictMono k →
    (∀ i, admissible A v (B i)) → Tendsto B atTop (𝓝 K) →
      0 ≤ liminf (fun i => D A s (k i) (B i)) atTop
  rigidity : ∀ (k : ℕ → ℕ) (B : ℕ → Body) (K : Body), StrictMono k →
    (∀ i, admissible A v (B i)) → Tendsto B atTop (𝓝 K) →
      Tendsto (fun i => scaled A s (k i) (B i)) atTop (𝓝 0) → Compatible K

variable {A v s : ℝ} {Compatible : Body → Prop}
variable {M : ℕ → Body} {S : Set Body} {Q : Body}

theorem MovingInput.lower_bound (h : MovingInput A v s Compatible)
    (k : ℕ → ℕ) (B : ℕ → Body) (K : Body)
    (hk : Tendsto k atTop atTop) (hb : ∀ i, admissible A v (B i))
    (ht : Tendsto B atTop (𝓝 K)) :
    0 ≤ liminf (fun i => D A s (k i) (B i)) atTop := by
  obtain ⟨j,hj,hj'⟩ := exists_seq_tendsto_liminf (f := atTop)
    (u := fun i => D A s (k i) (B i))
  obtain ⟨l,hl,hkl⟩ := strictMono_subseq_of_tendsto_atTop (hk.comp hj')
  have hidx := hj'.comp hl.tendsto_atTop
  exact (h.nonneg _ (B ∘ j ∘ l) K hkl (fun _ => hb _) (ht.comp hidx)).trans_eq
    (hj.comp hl.tendsto_atTop).liminf_eq

theorem MovingInput.classify (h : MovingInput A v s Compatible)
    (k : ℕ → ℕ) (B : ℕ → Body) (K : Body)
    (hk : Tendsto k atTop atTop) (hb : ∀ i, admissible A v (B i))
    (ht : Tendsto B atTop (𝓝 K))
    (hz : Tendsto (fun i => D A s (k i) (B i)) atTop (𝓝 0)) : Compatible K := by
  obtain ⟨l,hl,hkl⟩ := strictMono_subseq_of_tendsto_atTop hk
  apply h.rigidity _ (B ∘ l) K hkl (fun _ => hb _) (ht.comp hl.tendsto_atTop)
  rw [← EReal.tendsto_coe,EReal.coe_zero]
  exact hz.comp hl.tendsto_atTop

theorem minimal_scaled_limit (hA : 0 < A) (hv : 0 < v)
    (h : MovingInput A v s Compatible) (hm : ∀ n, Minimizes A v s n (M n))
    (incl : S ⊆ {K | admissible A v K}) (recov : upper S Q (D A s) ≤ 0) :
    Tendsto (fun n => scaled A s n (M n)) atTop (𝓝 0) := by
  rw [← EReal.tendsto_coe,EReal.coe_zero]
  exact minimal_excess (D := D A s) (m := M) incl recov (fun n _ hl => (hm n).le hA hl)
    (compact_modulo hA hv s Q fun n => (hm n).1) h.lower_bound

theorem translated_min_limit (hv : 0 < v) (h : MovingInput A v s Compatible)
    (hm : ∀ n, Minimizes A v s n (M n))
    (hz : Tendsto (fun n => scaled A s n (M n)) atTop (𝓝 0))
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {K : Body} {u : ℕ → V}
    (ht : Tendsto (fun i => translate (u i) (M (k i))) atTop (𝓝 K)) :
    admissible A v K ∧ Compatible K := by
  have hb (i : ℕ) := translate_admissible (hm (k i)).1 (u i)
  refine ⟨admissible_limit hv ht (Eventually.of_forall hb),h.classify k _ K hk hb ht ?_⟩
  simp_rw [D_translate]
  rw [← EReal.tendsto_coe,EReal.coe_zero] at hz
  exact hz.comp hk

theorem orbit_limit (hA : 0 < A) (hv : 0 < v)
    (h : MovingInput A v s Compatible) (hm : ∀ n, Minimizes A v s n (M n))
    (hz : Tendsto (fun n => scaled A s n (M n)) atTop (𝓝 0))
    (unique : ∀ K, admissible A v K → Compatible K → K ∈ orbit Q) :
    Tendsto (fun n => orbitDist Q (M n)) atTop (𝓝 0) := by
  rw [← EReal.tendsto_coe,EReal.coe_zero] at hz
  exact threshold_selection (compact_modulo hA hv s Q (M := M) fun n => (hm n).1)
    hz h.classify (continuous_orbitDist Q)
    (fun K hk hq => infDist_zero_of_mem (unique K hk hq))

/-- The recovery estimate suffices for every choice of joint minimisers.
The orbit characterisation is used only in the last implication. -/
theorem selection_from_recovery (hA : 0 < A) (hv : 0 < v)
    (h : MovingInput A v s Compatible) (hm : ∀ n, Minimizes A v s n (M n))
    (incl : S ⊆ {K | admissible A v K}) (recov : upper S Q (D A s) ≤ 0) :
    Tendsto (fun n => scaled A s n (M n)) atTop (𝓝 0) ∧
    (∀ (k : ℕ → ℕ) (u : ℕ → V) (K : Body), Tendsto k atTop atTop →
      Tendsto (fun i => translate (u i) (M (k i))) atTop (𝓝 K) →
      admissible A v K ∧ Compatible K) ∧
    ((∀ K, admissible A v K → Compatible K → K ∈ orbit Q) →
      Tendsto (fun n => orbitDist Q (M n)) atTop (𝓝 0)) := by
  have hz := minimal_scaled_limit hA hv h hm incl recov
  exact ⟨hz,fun _ _ _ hk ht => translated_min_limit hv h hm hz hk ht,
    orbit_limit hA hv h hm hz⟩

end CrystalLean.Shell
end
