module
public import CrystalLean.Angular
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.Positivity
@[expose] public section

/-! §2. The exact two-dimensional quotient angle and comparison
with the chord of the sixth-power tensor. -/

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Comparison
open Real Matrix CrystalLean.Faithfulness CrystalLean.Angular
open scoped Matrix

theorem exp_exact {t : ℝ} (ht : |t| ≤ π) : angle2 (Circle.exp t) = |t| := by
  rw [angle2,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,← cos_abs,
    arccos_cos (abs_nonneg t) ht]

theorem exp_le (t : ℝ) : angle2 (Circle.exp t) ≤ |t| := by
  rcases le_total |t| π with h|h
  · exact (exp_exact h).le
  · exact (arccos_le_pi _).trans h

theorem planar_triangle (x y : Circle) : angle2 (x*y) ≤ angle2 x + angle2 y := by
  rw [angle2_eq_abs_arg x, angle2_eq_abs_arg y]
  calc
    _ = angle2 (Circle.exp ((x:ℂ).arg + (y:ℂ).arg)) := by
      rw [Circle.exp_add,Circle.exp_arg,Circle.exp_arg]
    _ ≤ _ := (exp_le _).trans (abs_add_le _ _)

theorem sixth_le (x : Circle) : angle2 (x^6) ≤ 6 * angle2 x := by
  have e : x^6 = Circle.exp (6*(x:ℂ).arg) := by
    simpa using (Circle.exp_natCast_mul (x:ℂ).arg 6).symm
  rw [e,angle2_eq_abs_arg x]
  exact (exp_le _).trans (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 6)])

def d2 (Q P : Circle) := sInf ((fun g : Circle => angle2 (Q⁻¹ * (P*g))) '' {g | G2 g})

theorem d2_min (Q P : Circle) :
    (∃ g, G2 g ∧ d2 Q P = angle2 (Q⁻¹ * (P*g))) ∧
    d2 Q P = angle2 ((Q⁻¹ * P)^6)/6 ∧
    ∀ g, G2 g → d2 Q P ≤ angle2 (Q⁻¹ * (P*g)) := by
  let x := Q⁻¹ * P
  let t := ((x^6 : Circle) : ℂ).arg
  let g := x⁻¹ * Circle.exp (t/6)
  have ht : |t| ≤ π := Complex.abs_arg_le_pi _
  have hg : G2 g := by
    rw [← triangular_stabilizer]
    unfold g
    rw [mul_pow,inv_pow,← Circle.exp_natCast_mul]
    norm_num
    rw [show 6*(t/6) = t by ring,show Circle.exp t = x^6 from Circle.exp_arg _,inv_mul_cancel]
  have eq : angle2 (Q⁻¹ * (P*g)) = angle2 (x^6)/6 := by
    have ha : |t/6| ≤ π := by
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 6)]
      linarith [pi_pos]
    rw [← mul_assoc]
    change angle2 (x * (x⁻¹ * Circle.exp (t/6))) = _
    rw [mul_inv_cancel_left,exp_exact ha,angle2_eq_abs_arg,abs_div,
      abs_of_pos (by norm_num : (0:ℝ) < 6)]
  have lo : ∀ u, G2 u → angle2 (x^6)/6 ≤ angle2 (Q⁻¹ * (P*u)) := by
    intro u hu
    rw [← mul_assoc]
    have e := sixth_le (x*u)
    rw [mul_pow,(triangular_stabilizer _).mpr hu,mul_one] at e
    change _ ≤ angle2 (x*u)
    linarith
  have low : IsLeast ((fun u : Circle => angle2 (Q⁻¹ * (P*u))) '' {u | G2 u})
      (angle2 (x^6)/6) := by
    refine ⟨⟨g,hg,eq⟩,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact lo u hu
  exact ⟨⟨g,hg,low.csInf_eq.trans eq.symm⟩,low.csInf_eq,
    fun u hu => low.csInf_eq.le.trans (lo u hu)⟩

theorem circle_chord (x : Circle) :
    ‖(1:ℂ) - (x:ℂ)‖^2 = 2 - 2 * cos (angle2 x) := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,angle2_eq_abs_arg,cos_abs,
    Complex.cos_arg x.coe_ne_zero,Circle.norm_coe,div_one]
  simp [Complex.normSq_eq_norm_sq]
  ring

theorem planar_dist (Q P : Circle) :
    dist (T2 Q) (T2 P)^2 = 2 - 2 * cos (angle2 ((Q⁻¹*P)^6)) := by
  rw [← circle_chord,dist_eq_norm]
  have e : T2 Q - T2 P = (Q:ℂ)^6 * (1 - (((Q⁻¹ * P)^6 : Circle):ℂ)) := by
    rw [Circle.coe_pow,Circle.coe_mul,Circle.coe_inv,mul_pow,inv_pow,mul_sub,mul_one,
      ← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ Q.coe_ne_zero),one_mul]
    rfl
  rw [e,norm_mul,norm_pow,Circle.norm_coe,one_pow,one_mul]

/-- Sharp constants 12/π and 6 for the triangular orientation model. -/
theorem comparison_two (Q P : Circle) :
    12 / π * d2 Q P ≤ dist (T2 Q) (T2 P) ∧ dist (T2 Q) (T2 P) ≤ 6 * d2 Q P := by
  rw [(d2_min Q P).2.1]
  let a := angle2 ((Q⁻¹*P)^6)
  have h0 : 0 ≤ a := arccos_nonneg _
  have ha : |a| ≤ π := (abs_of_nonneg h0).le.trans (arccos_le_pi _)
  constructor
  · apply le_of_sq_le_sq _ dist_nonneg
    rw [planar_dist]
    have h := cos_le_one_sub_mul_cos_sq ha
    change (12/π * (a/6))^2 ≤ 2-2*cos a
    have hpi := pi_pos
    field_simp at h ⊢
    linarith only [h]
  · refine le_of_sq_le_sq ?_ (show 0 ≤ 6 * (a/6) by positivity)
    rw [planar_dist]
    change 2 - 2 * cos a ≤ (6 * (a/6))^2
    linarith only [one_sub_sq_div_two_le_cos (x := a)]


end CrystalLean.Comparison
end
