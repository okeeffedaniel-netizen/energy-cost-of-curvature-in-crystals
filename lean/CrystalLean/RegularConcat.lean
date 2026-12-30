module
public import CrystalLean.RegularPath
public import Mathlib.Topology.Path

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.ModelUnfolding
open scoped unitInterval
open Set

/-! # Concatenation of chart transports

Use the two halves of the unit interval and concatenate the partitions.
The common facet at the joining point is retained as a single frame. -/
variable {P : Set E}

namespace ChartTransport

private def L (t : I) : I :=
  ⟨(t:ℝ)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
private def R (t : I) : I :=
  ⟨(1+(t:ℝ))/2,by constructor <;> linarith [t.property.1,t.property.2]⟩

private theorem L_surj {a b u : I} (hu : u ∈ Icc (L a) (L b)) :
    ∃ v ∈ Icc a b, L v = u := by
  have h₁ : (a:ℝ)/2 ≤ u := hu.1
  have h₂ : (u:ℝ) ≤ (b:ℝ)/2 := hu.2
  refine ⟨⟨2*u,by constructor <;> linarith [a.property.1,b.property.2]⟩,?_,?_⟩
  · change (a:ℝ) ≤ 2*u ∧ 2*(u:ℝ) ≤ b
    constructor <;> linarith
  · apply Subtype.ext
    change (2*(u:ℝ))/2 = u
    ring

private theorem R_surj {a b u : I} (hu : u ∈ Icc (R a) (R b)) :
    ∃ v ∈ Icc a b, R v = u := by
  have h₁ : (1+(a:ℝ))/2 ≤ u := hu.1
  have h₂ : (u:ℝ) ≤ (1+(b:ℝ))/2 := hu.2
  refine ⟨⟨2*u-1,by constructor <;> linarith [a.property.1,b.property.2]⟩,?_,?_⟩
  · change (a:ℝ) ≤ 2*u-1 ∧ 2*(u:ℝ)-1 ≤ b
    constructor <;> linarith
  · apply Subtype.ext
    change (1+(2*(u:ℝ)-1))/2 = u
    ring

private theorem trans_left {x y z : E} (p : Path x y) (q : Path y z) (t : I) :
    (p.trans q) (L t) = p t := by
  have h : (L t : ℝ) ≤ 1 / 2 := by change (t:ℝ)/2 ≤ _; linarith [t.property.2]
  have he : 2 * (L t : ℝ) = t := by change 2*((t:ℝ)/2) = _; ring
  rw [← Path.extend_apply _ (L t).property,Path.extend_trans_of_le_half p q h,he,
    Path.extend_apply p t.property]

private theorem trans_right {x y z : E} (p : Path x y) (q : Path y z) (t : I) :
    (p.trans q) (R t) = q t := by
  have h : 1 / 2 ≤ (R t : ℝ) := by change _ ≤ (1+(t:ℝ))/2; linarith [t.property.1]
  have he : 2 * (R t : ℝ) - 1 = t := by change 2*((1+(t:ℝ))/2)-1 = _; ring
  rw [← Path.extend_apply _ (R t).property,Path.extend_trans_of_half_le p q h,he,
    Path.extend_apply q t.property]

private def glue {α : Type*} (N : ℕ) (A B : ℕ → α) (i : ℕ) : α :=
  if i < N then A i else B (i-N)

private theorem glue_left {α : Type*} {N : ℕ} {A B : ℕ → α} (h : A N = B 0)
    {i : ℕ} (hi : i ≤ N) : glue N A B i = A i := by
  rcases hi.eq_or_lt with rfl|hi
  · simp [glue,h]
  · simp [glue,hi]

private theorem glue_right {α : Type*} (N : ℕ) (A B : ℕ → α) (j : ℕ) :
    glue N A B (N+j) = B j := by simp [glue]

private theorem product_glue {N : ℕ} (C D : ℕ → FoldChart P) (F G : ℕ → FaceKey P)
    (h : F N = G 0) (M : ℕ) :
    unfoldProduct (glue N C D) (glue N F G) (N+M) =
      (unfoldProduct C F N).trans (unfoldProduct D G M) := by
  have hl (i : ℕ) (hi : i ≤ N) :
      unfoldProduct (glue N C D) (glue N F G) i = unfoldProduct C F i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hi' : i ≤ N := by omega
      have hc : glue N C D i = C i := by simp [glue,show i < N by omega]
      rw [unfoldProduct,unfoldProduct,ih hi',hc,glue_left h hi',glue_left h hi]
  induction M with
  | zero => rw [Nat.add_zero,hl _ le_rfl,unfoldProduct,LinearIsometryEquiv.trans_refl]
  | succ M ih =>
    rw [Nat.add_succ,unfoldProduct,ih,glue_right,glue_right]
    rw [Nat.add_assoc,glue_right,unfoldProduct,LinearIsometryEquiv.trans_assoc]

private theorem charts_glue {x y z : E} (p : Path x y) (q : Path y z)
    {C D : ℕ → FoldChart P} {t s : ℕ → I} {N M : ℕ}
    (h : InCharts p N t C) (k : InCharts q M s D) :
    InCharts (p.trans q) (N+M) (glue N (L ∘ t) (R ∘ s)) (glue N C D) := by
  have e : (L ∘ t) N = (R ∘ s) 0 := by
    simp only [Function.comp_apply,h.2.2.1,k.1]
    apply Subtype.ext
    norm_num [L,R]
  refine ⟨?_,?_,?_,?_⟩
  · rw [glue_left e (Nat.zero_le N),Function.comp_apply,h.1]
    apply Subtype.ext
    norm_num [L]
  · apply monotone_nat_of_le_succ
    intro i
    by_cases hi : i < N
    · rw [glue_left e hi.le,glue_left e hi]
      change (t i : ℝ)/2 ≤ (t (i+1) : ℝ)/2
      exact div_le_div_of_nonneg_right (h.2.1 (Nat.le_succ i)) (by norm_num)
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
      rw [glue_right,Nat.add_assoc,glue_right]
      change (1+(s j : ℝ))/2 ≤ (1+(s (j+1) : ℝ))/2
      have hh : (s j : ℝ) ≤ (s (j+1) : ℝ) := k.2.1 (Nat.le_succ j)
      linarith
  · rw [glue_right,Function.comp_apply,k.2.2.1]
    apply Subtype.ext
    norm_num [R]
  · intro i hi u hu
    by_cases he : i < N
    · rw [glue_left e he.le,glue_left e he] at hu
      obtain ⟨v,hv,rfl⟩ := L_surj hu
      rw [trans_left,show glue N C D i = C i by simp [glue,he]]
      exact h.2.2.2 i he v hv
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt he)
      rw [glue_right,Nat.add_assoc,glue_right] at hu
      obtain ⟨v,hv,rfl⟩ := R_surj hu
      rw [trans_right,glue_right]
      exact k.2.2.2 j (by omega) v hv

theorem paste {γ δ : I → E} {f g m : FaceKey P} {T U : E ≃ₗᵢ[ℝ] E}
    (h : ChartTransport P γ f g T) (k : ChartTransport P δ g m U) (he : γ 1 = δ 0) :
    ∃ ζ : I → E, ζ 0 = γ 0 ∧ ζ 1 = δ 1 ∧ ChartTransport P ζ f m (T.trans U) ∧
      (∀ t u : I, (u:ℝ) = (t:ℝ)/2 → ζ u = γ t) ∧
      (∀ t u : I, (u:ℝ) = (1+(t:ℝ))/2 → ζ u = δ t) := by
  obtain ⟨hc,hr,N,t,C,F,hc',hf,hg,hF,rfl⟩ := h
  obtain ⟨kc,kr,M,s,D,G,kc',kg,km,hG,rfl⟩ := k
  let p : Path (γ 0) (γ 1) := ⟨⟨γ,hc⟩,rfl,rfl⟩
  let q : Path (γ 1) (δ 1) := ⟨⟨δ,kc⟩,he.symm,rfl⟩
  have e : F N = G 0 := hg.trans kg.symm
  have et : (L ∘ t) N = (R ∘ s) 0 := by
    simp only [Function.comp_apply,hc'.2.2.1,kc'.1]
    apply Subtype.ext
    norm_num [L,R]
  refine ⟨p.trans q,(p.trans q).source,(p.trans q).target,⟨(p.trans q).continuous,?_,
    N+M,glue N (L ∘ t) (R ∘ s),glue N C D,glue N F G,
    charts_glue p q hc' kc',?_,?_,?_,product_glue C D F G e M⟩,?_,?_⟩
  · intro u
    rw [Path.trans_apply]
    split
    · exact hr _
    · exact kr _
  · rw [glue_left e (Nat.zero_le N),hf]
  · rw [glue_right,km]
  · intro i hi
    by_cases he : i < N
    · rw [glue_left e he.le,glue_left et he.le,Function.comp_apply,trans_left]
      exact hF i he.le
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt he)
      rw [glue_right,glue_right,Function.comp_apply,trans_right]
      exact hG j (by omega)
  · intro t u ht
    rw [show u = L t from Subtype.ext ht,trans_left]
    rfl
  · intro t u ht
    rw [show u = R t from Subtype.ext ht,trans_right]
    rfl

theorem concat {γ δ : I → E} {f g m : FaceKey P} {T U : E ≃ₗᵢ[ℝ] E}
    (h : ChartTransport P γ f g T) (k : ChartTransport P δ g m U) (he : γ 1 = δ 0) :
    ∃ ζ : I → E, ζ 0 = γ 0 ∧ ζ 1 = δ 1 ∧ ChartTransport P ζ f m (T.trans U) := by
  obtain ⟨ζ,h₀,h₁,ht,_⟩ := h.paste k he
  exact ⟨ζ,h₀,h₁,ht⟩

end ChartTransport
end CrystalLean.Classification.ModelUnfolding
end

