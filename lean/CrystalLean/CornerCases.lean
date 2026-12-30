module
public import CrystalLean.Bridges
public import CrystalLean.FaceMetric
public import Mathlib.Geometry.Euclidean.Triangle

@[expose] public section
/-! # Triangle incidences and metric consequences of Lemma 10.5

The two sides incident to a corner determine its angle except in the AB
case. The sum of the three angles separates into an integral multiple of
π/12 and an integral multiple of α. The irrationality result in Bridges
forces the two sums independently, deciding the third side and removing
the AB ambiguity. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.CornerCases
open Real Bridges
open scoped RealInnerProductSpace

inductive Label where
  | A | B | C
  deriving DecidableEq

inductive Kind where
  | quarter | third | right | alpha | gamma
  deriving DecidableEq

def Kind.angle : Kind → ℝ
  | .quarter => π / 4
  | .third => π / 3
  | .right => π / 2
  | .alpha => angleA
  | .gamma => angleG

/-- The complete list of ordered corner possibilities in (corners)
and Proposition 10.4. -/
inductive Fits : Label → Label → Kind → Prop where
  | aa : Fits .A .A .right
  | ab : Fits .A .B .quarter
  | ba : Fits .B .A .quarter
  | abRight : Fits .A .B .right
  | baRight : Fits .B .A .right
  | bb : Fits .B .B .third
  | ac : Fits .A .C .alpha
  | ca : Fits .C .A .alpha
  | bc : Fits .B .C .right
  | cb : Fits .C .B .right
  | cc : Fits .C .C .gamma

theorem Fits.symm {i j : Label} {k : Kind} (h : Fits i j k) : Fits j i k := by
  cases h <;> constructor

def Kind.cosine : Kind → ℝ
  | .quarter => 1 / √2
  | .third => 1 / 2
  | .right => 0
  | .alpha => 1 / √3
  | .gamma => 1 / 3

theorem Kind.cos_angle (k : Kind) : cos k.angle = k.cosine := by
  cases k
  · rw [angle,cos_pi_div_four,cosine]
    apply (eq_div_iff (by positivity : (√2 : ℝ) ≠ 0)).mpr
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  · exact cos_pi_div_three
  · exact cos_pi_div_two
  · apply Real.cos_arccos
    · have : (0:ℝ) ≤ 1 / √3 := by positivity
      linarith
    · rw [div_le_iff₀ (by positivity : (0:ℝ) < √3)]
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
  · exact Real.cos_arccos (by norm_num : (-1:ℝ) ≤ 1/3) (by norm_num)

theorem Kind.arccos_cosine (k : Kind) : arccos k.cosine = k.angle := by
  cases k with
  | alpha | gamma => rfl
  | quarter | third | right =>
    rw [← Kind.cos_angle]
    apply Real.arccos_cos <;> unfold Kind.angle <;> linarith [Real.pi_pos]

theorem cosAt_of_angle {a b c : E} {k : Kind}
    (h : EuclideanGeometry.angle b a c = k.angle) : CosAt a b c k.cosine := by
  unfold CosAt
  rw [mul_assoc,← k.cos_angle,← h]
  exact (InnerProductGeometry.cos_angle_mul_norm_mul_norm (b-a) (c-a)).symm

theorem angle_of_cosAt {a b c : E} {k : Kind} (hab : a ≠ b) (hac : a ≠ c)
    (h : CosAt a b c k.cosine) : EuclideanGeometry.angle b a c = k.angle := by
  change Real.arccos (⟪b-a,c-a⟫ / (‖b-a‖ * ‖c-a‖)) = k.angle
  have hn := mul_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm))
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hac.symm))
  rw [h,mul_assoc,mul_div_cancel_right₀ _ hn,k.arccos_cosine]

private def ticks : Kind → ℤ
  | .quarter => 3
  | .third => 4
  | .right => 6
  | .alpha => 0
  | .gamma => 12

private def irr : Kind → ℤ
  | .alpha => 1
  | .gamma => -2
  | _ => 0

private theorem decompose (k : Kind) :
    k.angle = (ticks k : ℝ) * (π / 12) + (irr k : ℝ) * angleA := by
  cases k <;> norm_num [Kind.angle,ticks,irr,angle_relation] <;> ring

private theorem separate_sum {ka kb kc : Kind} (h : ka.angle + kb.angle + kc.angle = π) :
    irr ka + irr kb + irr kc = 0 ∧ ticks ka + ticks kb + ticks kc = 12 := by
  rw [decompose ka,decompose kb,decompose kc] at h
  have hs := Bridges.separate (a := (irr ka : ℚ) + irr kb + irr kc)
    (b := (12 - ((ticks ka : ℚ) + ticks kb + ticks kc)) / 12) (by push_cast; linarith)
  have hr : (ticks ka : ℚ) + ticks kb + ticks kc = 12 := by linarith only [hs.2]
  exact ⟨by exact_mod_cast hs.1,by exact_mod_cast hr⟩

/-- The three labels refer to the edges ab, ac, bc in that order.
The three corner kinds refer to the vertices a, b, c respectively. -/
structure Triangle (a b c : E) (iab iac ibc : Label) (ka kb kc : Kind) : Prop where
  atA : Fits iab iac ka
  atB : Fits iab ibc kb
  atC : Fits iac ibc kc
  sum : ka.angle + kb.angle + kc.angle = π
  cosA : CosAt a b c ka.cosine
  cosB : CosAt b a c kb.cosine
  cosC : CosAt c a b kc.cosine

private theorem cos_swap {a b c : E} {k : ℝ} (h : CosAt a b c k) : CosAt a c b k := by
  unfold CosAt at *
  rw [real_inner_comm,h]
  ring

namespace Triangle
variable {a b c : E} {i j k : Label} {ka kb kc : Kind}

theorem of_angles (hab : a ≠ b) (fa : Fits i j ka) (fb : Fits i k kb) (fc : Fits j k kc)
    (ha : EuclideanGeometry.angle b a c = ka.angle)
    (hb : EuclideanGeometry.angle a b c = kb.angle)
    (hc : EuclideanGeometry.angle a c b = kc.angle) : Triangle a b c i j k ka kb kc := by
  refine ⟨fa,fb,fc,?_,cosAt_of_angle ha,cosAt_of_angle hb,cosAt_of_angle hc⟩
  have hs := EuclideanGeometry.angle_add_angle_add_angle_eq_pi c hab.symm
  rw [EuclideanGeometry.angle_comm b c a,EuclideanGeometry.angle_comm c a b,ha,hb,hc] at hs
  linarith only [hs]

/-- A triangle in actual Euclidean space needs no separate angle-sum hypothesis. -/
theorem of_cos (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (fa : Fits i j ka) (fb : Fits i k kb) (fc : Fits j k kc)
    (ca : CosAt a b c ka.cosine) (cb : CosAt b a c kb.cosine) (cc : CosAt c a b kc.cosine) :
    Triangle a b c i j k ka kb kc :=
  of_angles hab fa fb fc (angle_of_cosAt hab hac ca) (angle_of_cosAt hab.symm hbc cb)
    (angle_of_cosAt hac.symm hbc.symm cc)

theorem swap (h : Triangle a b c i j k ka kb kc) :
    Triangle a c b j i k ka kc kb :=
  ⟨h.atA.symm,h.atC,h.atB,by linarith only [h.sum],cos_swap h.cosA,h.cosC,h.cosB⟩

theorem rotate (h : Triangle a b c i j k ka kb kc) :
    Triangle b c a k i j kb kc ka :=
  ⟨h.atB.symm,h.atC.symm,h.atA,by linarith only [h.sum],
    cos_swap h.cosB,cos_swap h.cosC,h.cosA⟩

theorem aa (h : Triangle a b c .A .A i ka kb kc) :
    i = .B ∧ ka = .right ∧ kb = .quarter ∧ kc = .quarter ∧ IsoscelesCorners b c a 0 (1/√2) := by
  obtain ⟨ha,hb,hc,hs,ca,cb,cc⟩ := h
  have he := separate_sum hs
  cases ha; cases hb <;> cases hc <;> norm_num [irr,ticks] at he
  exact ⟨rfl,rfl,rfl,rfl,ca,cos_swap cb,cos_swap cc⟩

theorem ab (h : Triangle a b c .A .B i ka kb kc) :
    i = .A ∧ ka = .quarter ∧ kb = .right ∧ kc = .quarter ∧ IsoscelesCorners a c b 0 (1/√2) := by
  obtain ⟨ha,hb,hc,hs,ca,cb,cc⟩ := h
  have he := separate_sum hs
  cases ha <;> cases hb <;> cases hc <;> norm_num [irr,ticks] at he
  exact ⟨rfl,rfl,rfl,rfl,cb,cos_swap ca,cc⟩

theorem bb (h : Triangle a b c .B .B i ka kb kc) :
    i = .B ∧ ka = .third ∧ kb = .third ∧ kc = .third ∧ IsoscelesCorners b c a (1/2) (1/2) := by
  obtain ⟨ha,hb,hc,hs,ca,cb,cc⟩ := h
  have he := separate_sum hs
  cases ha; cases hb <;> cases hc <;> norm_num [irr,ticks] at he
  exact ⟨rfl,rfl,rfl,rfl,ca,cos_swap cb,cos_swap cc⟩

theorem ac (h : Triangle a b c .A .C i ka kb kc) :
    i = .C ∧ ka = .alpha ∧ kb = .alpha ∧ kc = .gamma ∧ Acute a b c := by
  obtain ⟨ha,hb,hc,hs,ca,cb,cc⟩ := h
  have he := separate_sum hs
  cases ha; cases hb <;> cases hc <;> norm_num [irr,ticks] at he
  exact ⟨rfl,rfl,rfl,rfl,cc,ca,cb⟩

theorem cc (h : Triangle a b c .C .C i ka kb kc) :
    i = .A ∧ ka = .gamma ∧ kb = .alpha ∧ kc = .alpha ∧ Acute b c a := by
  obtain ⟨ha,hb,hc,hs,ca,cb,cc⟩ := h
  have he := separate_sum hs
  cases ha; cases hb <;> cases hc <;> norm_num [irr,ticks] at he
  exact ⟨rfl,rfl,rfl,rfl,ca,cos_swap cb,cos_swap cc⟩

theorem bc (h : Triangle a b c .B .C i ka kb kc) : False := by
  obtain ⟨ha,hb,hc,hs,_⟩ := h
  have he := separate_sum hs
  cases ha; cases hb <;> cases hc <;> norm_num [irr,ticks] at he

theorem ba_not_right (h : Triangle a b c .B .A i .right kb kc) : False := by
  cases h.swap.ab.2.1

end Triangle
end CrystalLean.Classification.CornerCases
end

