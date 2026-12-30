module
public import CrystalLean.FiveExclusion
public import Mathlib.Tactic.FieldSimp
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace
open Set

/-! The metric part of Lemma 10.5, in terms of the cosines of the three
corners. Neither the equality of the legs nor their ratio to the base
is a hypothesis. -/

def CosAt (a b c : E) (k : ℝ) : Prop :=
  ⟪b-a,c-a⟫ = k * ‖b-a‖ * ‖c-a‖

structure IsoscelesCorners (a b c : E) (k t : ℝ) : Prop where
  apex : CosAt c a b k
  left : CosAt a b c t
  right : CosAt b a c t

private theorem subtract_cos {a b c : E} {k t : ℝ} (ha : a ≠ c)
    (h : CosAt c a b k) (l : CosAt a b c t) :
    ‖a-c‖ - k * ‖b-c‖ = t * ‖b-a‖ := by
  unfold CosAt at h l
  rw [norm_sub_rev c a] at l
  rw [show b-a = (b-c) - (a-c) by abel,show c-a = -(a-c) by abel,
    inner_neg_right, inner_sub_left,real_inner_self_eq_norm_sq,real_inner_comm,h] at l
  rw [sub_sub_sub_cancel_right] at l
  apply mul_right_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ha))
  linarith only [l]

theorem IsoscelesCorners.metric {a b c : E} {k t : ℝ} (h : IsoscelesCorners a b c k t)
    (hac : a ≠ c) (hbc : b ≠ c) (hk : 0 ≤ k) :
    ‖b-c‖ = ‖a-c‖ ∧ ‖a-b‖ ^ 2 = (2-2*k) * ‖a-c‖ ^ 2 := by
  have e₁ := subtract_cos hac h.apex h.left
  have e₂ := subtract_cos hbc (show CosAt c b a k by
    unfold CosAt
    rw [real_inner_comm,h.apex]
    ring) h.right
  rw [norm_sub_rev a b] at e₂
  have eq : ‖b-c‖ = ‖a-c‖ := by
    apply mul_left_cancel₀ (show 1 + k ≠ 0 by linarith)
    linarith only [e₁,e₂]
  refine ⟨eq,?_⟩
  have he := norm_sub_sq_real (a-c) (b-c)
  have ha := h.apex
  unfold CosAt at ha
  rw [sub_sub_sub_cancel_right,ha,eq] at he
  linarith only [he]

abbrev Acute (a b c : E) := IsoscelesCorners a b c (1/3) (1/Real.sqrt 3)

theorem acute_metric {a b c : E} (h : Acute a b c) (ha : a ≠ c) (hb : b ≠ c) :
    dist b c ^ 2 = dist a c ^ 2 ∧ 3 * dist a b ^ 2 = 4 * dist a c ^ 2 := by
  obtain ⟨he,hf⟩ := h.metric ha hb (by norm_num)
  simp only [dist_eq_norm]
  exact ⟨congrArg (fun x : ℝ => x^2) he, by linarith only [hf]⟩

theorem acute_sides {a b c : E} (h : Acute a b c) (ha : a ≠ c) (hb : b ≠ c) :
    dist b c = dist a c ∧ dist a b = 2 * dist a c / Real.sqrt 3 := by
  obtain ⟨he,hf⟩ := acute_metric h ha hb
  constructor
  · exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp he
  · apply (sq_eq_sq₀ dist_nonneg (by positivity : 0 ≤ 2 * dist a c / Real.sqrt 3)).mp
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linarith only [hf]

theorem right_metric {a b c : E}
    (h : IsoscelesCorners a b c 0 (1/Real.sqrt 2)) (ha : a ≠ c) (hb : b ≠ c) :
    ‖b-c‖ = ‖a-c‖ ∧ ⟪b-c,a-c⟫ = 0 := by
  refine ⟨(h.metric ha hb le_rfl).1,?_⟩
  rw [real_inner_comm]
  simpa [CosAt] using h.apex

end CrystalLean.Classification
end

