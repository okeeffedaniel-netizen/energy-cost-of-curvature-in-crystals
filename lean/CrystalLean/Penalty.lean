module
public import CrystalLean.Selection
@[expose] public section

/-! §41, Corollaries 41.3–41.4. The penalty proof uses the distance to
every compatible body separately, including when that family is empty.
Moving a body to the compact set of representatives must preserve energy.
The geometric compactness theorem and P3' are inputs. -/
set_option autoImplicit false
namespace CrystalLean.Relaxation
open Filter Topology
noncomputable section

variable {X : Type*} [MetricSpace X] {A : Set X} {D : ℕ → X → EReal}
    {Compatible : X → Prop}

/-- A single recovery sequence suffices for the upper comparison in B4. -/
theorem recovery_upper {p : X} {v : ℕ → X} (hv : ∀ i, v i ∈ A)
    (ht : Tendsto v atTop (𝓝 p)) (hr : limsup (fun i => D i (v i)) atTop ≤ 0) :
    upper A p D ≤ 0 :=
  (iInf_le (fun u : Approaches A p => limsup (fun i => D i (u.val i)) atTop)
    ⟨v,hv,ht⟩).trans hr

/-- A bound on distance to all compatible bodies implies a uniform eventual
positive gap in scaled excess. Representatives can be chosen for each body
individually. This includes the case of the identity normalisation. -/
theorem uniform_penalty {δ : ℝ} (hδ : 0 < δ)
    (translate : X → X → Prop) (B : Set X) (compact : IsCompact B) (incl : B ⊆ A)
    (normalise : ∀ x ∈ A, ∃ y ∈ B, translate x y ∧ ∀ n, D n y = D n x)
    (nonneg : ∀ (k : ℕ → ℕ) (v : ℕ → X) (q : X), Tendsto k atTop atTop →
      (∀ i, v i ∈ A) → Tendsto v atTop (𝓝 q) → 0 ≤ liminf (fun i => D (k i) (v i)) atTop)
    (rigid : ∀ (k : ℕ → ℕ) (v : ℕ → X) (q : X), Tendsto k atTop atTop →
      (∀ i, v i ∈ A) → Tendsto v atTop (𝓝 q) →
      Tendsto (fun i => D (k i) (v i)) atTop (𝓝 0) → Compatible q) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ A,
      (∀ y, translate x y → ∀ q ∈ A, Compatible q → δ ≤ dist y q) → (η : EReal) ≤ D n x := by
  by_contra! bad
  choose k hk u hu hf he using fun i => bad (eps i) (eps_pos i) i
  choose v hv htr eq using fun i => normalise _ (hu i)
  obtain ⟨q,hq,l,hl,ht⟩ := compact.tendsto_subseq hv
  have ht' : Tendsto (k ∘ l) atTop atTop :=
    (tendsto_atTop_mono hk tendsto_id).comp hl.tendsto_atTop
  have hp : ∀ i, (v ∘ l) i ∈ A := fun _ => incl (hv _)
  have hz : Tendsto (fun i => D ((k ∘ l) i) ((v ∘ l) i)) atTop (𝓝 0) := by
    refine tendsto_of_le_liminf_of_limsup_le (nonneg _ _ _ ht' hp ht) ?_
    have e := EReal.tendsto_coe.mpr (eps_lim.comp hl.tendsto_atTop)
    rw [EReal.coe_zero] at e
    refine le_trans ?_ e.limsup_eq.le
    apply limsup_le_limsup (Eventually.of_forall ?_)
    intro i
    simp only [Function.comp_apply,eq]
    exact (he _).le
  have hc := rigid _ _ _ ht' hp ht hz
  obtain ⟨i, hi⟩ := (Metric.tendsto_nhds.mp ht δ hδ).exists
  exact hi.not_ge (hf (l i) _ (htr _) q (incl hq) hc)

end
end CrystalLean.Relaxation
