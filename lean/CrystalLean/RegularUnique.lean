module
public import CrystalLean.RegularTransitions
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.ModelUnfolding
open scoped unitInterval
open Set

/-! # Independence of chart transport from the subdivision
Compare prefixes at a parameter shared by two closed intervals. At the
later left endpoint one prefix can be shortened by a full piece. Changing
the intermediate facet inside the other chart cancels a frame with its
inverse. This works also for repeated partition points and paths that
travel along a ridge. -/

variable {P : Set E} {γ : I → E}

/-- Two charts containing the given endpoints agree on transport between
any incident entry and exit facets. The endpoints can be different. -/
theorem FoldChart.transport_eq {C D : FoldChart P} {x y : E} {f g : FaceKey P}
    (hx : x ∈ C.domain) (hx' : x ∈ D.domain)
    (hy : y ∈ C.domain) (hy' : y ∈ D.domain)
    (hf : f.through x) (hg : g.through y) :
    C.transport f g = D.transport f g := by
  by_cases he : f = g
  · subst g
    simp [FoldChart.transport]
  rw [C.transport_turn (hx _ hf) (hy _ hg) he, D.transport_turn (hx' _ hf) (hy' _ hg) he]

theorem FoldChart.transport_trans (C : FoldChart P) (f g k : FaceKey P) :
    (C.transport f g).trans (C.transport g k) = C.transport f k := by
  apply LinearIsometryEquiv.ext
  intro x
  simp [FoldChart.transport]

namespace ChartTransport

private def partialProduct (C : ℕ → FoldChart P) (F : ℕ → FaceKey P)
    (i : ℕ) (f : FaceKey P) : E ≃ₗᵢ[ℝ] E :=
  (unfoldProduct C F i).trans ((C i).transport (F i) f)

variable {C D : ℕ → FoldChart P} {F G : ℕ → FaceKey P}
    {t s : ℕ → I} {N M : ℕ}

private theorem advance {i j : ℕ} {f : FaceKey P} {x y : E}
    (hp : partialProduct C F i (F (i+1)) = partialProduct D G j (F (i+1)))
    (hx : x ∈ (C (i+1)).domain) (hx' : x ∈ (D j).domain)
    (hy : y ∈ (C (i+1)).domain) (hy' : y ∈ (D j).domain)
    (hf : (F (i+1)).through x) (hg : f.through y) :
    partialProduct C F (i+1) f = partialProduct D G j f := by
  change unfoldProduct C F (i+1) = partialProduct D G j (F (i+1)) at hp
  unfold partialProduct at *
  rw [hp, FoldChart.transport_eq hx hx' hy hy' hf hg,
    ← LinearIsometryEquiv.trans_assoc, FoldChart.transport_trans]

/-- A common parameter suffices for the two partial transports to agree
on the specified exit facet. Each recursive comparison removes one piece. -/
private theorem agree (h : InCharts γ N t C) (h' : InCharts γ M s D)
    (hF : ∀ i ≤ N, (F i).through (γ (t i)))
    (hG : ∀ j ≤ M, (G j).through (γ (s j))) (h₀ : F 0 = G 0)
    (i j : ℕ) (hi : i < N) (hj : j < M) (u : I)
    (hu : u ∈ Icc (t i) (t (i+1))) (hu' : u ∈ Icc (s j) (s (j+1)))
    (f : FaceKey P) (hf : f.through (γ u)) :
    partialProduct C F i f = partialProduct D G j f := by
  have HC := h.2.2.2 i hi u hu
  have HD := h'.2.2.2 j hj u hu'
  by_cases hbase : i = 0 ∧ j = 0
  · obtain ⟨rfl,rfl⟩ := hbase
    have ht : t 0 = s 0 := h.1.trans h'.1.symm
    have h₁ := h.2.2.2 0 hi (t 0) ⟨le_rfl,h.2.1 (Nat.le_succ _)⟩
    have h₂ := h'.2.2.2 0 hj (t 0) (by rw [ht]; exact ⟨le_rfl,h'.2.1 (Nat.le_succ _)⟩)
    have he := FoldChart.transport_eq h₁ h₂ HC HD (hF 0 (Nat.zero_le _)) hf
    rw [h₀] at he
    simp only [partialProduct,unfoldProduct,he,h₀]
  have split : (0 < i ∧ s j ≤ t i) ∨ (0 < j ∧ t i ≤ s j) := by
    by_cases hi₀ : i = 0
    · exact Or.inr ⟨by omega, by rw [hi₀,h.1]; exact unitInterval.nonneg'⟩
    by_cases hj₀ : j = 0
    · exact Or.inl ⟨by omega, by rw [hj₀,h'.1]; exact unitInterval.nonneg'⟩
    exact (le_total (s j) (t i)).imp (fun e => ⟨by omega,e⟩) (fun e => ⟨by omega,e⟩)
  rcases split with ⟨hpos,hle⟩ | ⟨hpos,hle⟩
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hx : t (k+1) ∈ Icc (s j) (s (j+1)) := ⟨hle,hu.1.trans hu'.2⟩
    have hf' := hF (k+1) hi.le
    have hp := agree h h' hF hG h₀ k j (by omega) hj (t (k+1))
      ⟨h.2.1 (Nat.le_succ _),le_rfl⟩ hx _ hf'
    exact advance hp (h.2.2.2 _ hi _ ⟨le_rfl,h.2.1 (Nat.le_succ _)⟩)
      (h'.2.2.2 _ hj _ hx) HC HD hf' hf
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hx : s (k+1) ∈ Icc (t i) (t (i+1)) := ⟨hle,hu'.1.trans hu.2⟩
    have hf' := hG (k+1) hj.le
    have hp := agree h h' hF hG h₀ i k hi (by omega) (s (k+1))
      hx ⟨h'.2.1 (Nat.le_succ _),le_rfl⟩ _ hf'
    exact (advance hp.symm (h'.2.2.2 _ hj _ ⟨le_rfl,h'.2.1 (Nat.le_succ _)⟩)
      (h.2.2.2 _ hi _ hx) HD HC hf' hf).symm
termination_by i+j
decreasing_by all_goals omega

/-- The entire ambient transport is independent of chart subdivision,
chart bases, and intermediate choices of incident facet. -/
theorem unique {f g : FaceKey P} {T U : E ≃ₗᵢ[ℝ] E}
    (h : ChartTransport P γ f g T) (h' : ChartTransport P γ f g U) : T = U := by
  obtain ⟨_,_,N,t,C,F,hc,hf,hg,hF,rfl⟩ := h
  obtain ⟨_,_,M,s,D,G,hd,hf',hg',hG,rfl⟩ := h'
  have hN : N ≠ 0 := fun e => zero_ne_one (hc.1.symm.trans ((congrArg t e.symm).trans hc.2.2.1))
  have hM : M ≠ 0 := fun e => zero_ne_one (hd.1.symm.trans ((congrArg s e.symm).trans hd.2.2.1))
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM
  have hu : (1 : I) ∈ Icc (t i) (t (i+1)) := ⟨unitInterval.le_one',hc.2.2.1.ge⟩
  have hu' : (1 : I) ∈ Icc (s j) (s (j+1)) := ⟨unitInterval.le_one',hd.2.2.1.ge⟩
  have he := hF (i+1) le_rfl
  rw [hc.2.2.1,hg] at he
  have hp := agree hc hd hF hG (hf.trans hf'.symm) i j (Nat.lt_succ_self _)
    (Nat.lt_succ_self _) 1 hu hu' g he
  rw [unfoldProduct,unfoldProduct,hg,hg']
  exact hp

end ChartTransport
end CrystalLean.Classification.ModelUnfolding
end
