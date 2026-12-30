module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
@[expose] public section
/-! # Theorem 10.1 Step 1. A dimension obstruction to five-valent vertices.
The diagonal blocks encode two equilateral triangles after translating
one vertex to zero. We use the five remaining displacement vectors.
The parameter r is the squared cross-distance divided by three. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace
abbrev E := EuclideanSpace ℝ (Fin 4)

private def coeff (i j : Fin 5) : ℝ :=
  if i = j then (if i.val < 2 then 4 else 3)
  else if i.val < 2 ∨ j.val < 2 then 2 else 1

private theorem gram_independent {r : ℝ} (hr : r ≠ 0) (d : Fin 5 → E)
    (h : ∀ i j, ⟪d i, d j⟫ = coeff i j * r) : LinearIndependent ℝ d := by
  apply Fintype.linearIndependent_iff.mpr
  intro f hf i
  have prod (j : Fin 5) := congrArg (fun t : E => ⟪t, d j⟫) hf
  have eqn (j : Fin 5) : ∑ k, f k * coeff k j = 0 := by
    apply mul_right_cancel₀ hr
    rw [zero_mul, Finset.sum_mul]
    simpa only [sum_inner, real_inner_smul_left, h, inner_zero_left, mul_assoc] using prod j
  have e₀ := eqn 0
  have e₁ := eqn 1
  have e₂ := eqn 2
  have e₃ := eqn 3
  have e₄ := eqn 4
  norm_num [Fin.sum_univ_succ, coeff] at e₀ e₁ e₂ e₃ e₄
  fin_cases i <;> norm_num <;> linarith only [e₀,e₁,e₂,e₃,e₄]

private theorem dist_dot (o p q : E) :
    2 * ⟪p - o,q - o⟫ = dist p o ^ 2 + dist q o ^ 2 - dist p q ^ 2 := by
  have e := norm_sub_sq_real (p - o) (q - o)
  rw [sub_sub_sub_cancel_right] at e
  simp only [dist_eq_norm]
  linarith

set_option maxHeartbeats 800000 in
/-- The six-point metric at the end of Step 1 does not embed in ℝ⁴. -/
theorem two_triangles_impossible (v u x y z w : E) {r : ℝ} (hr : 0 < r)
    (uv : dist u v ^ 2 = 4*r)
    (xv : dist x v ^ 2 = 4*r)
    (yv : dist y v ^ 2 = 3*r)
    (zv : dist z v ^ 2 = 3*r)
    (wv : dist w v ^ 2 = 3*r)
    (ux : dist u x ^ 2 = 4*r)
    (uy : dist u y ^ 2 = 3*r)
    (uz : dist u z ^ 2 = 3*r)
    (uw : dist u w ^ 2 = 3*r)
    (xy : dist x y ^ 2 = 3*r)
    (xz : dist x z ^ 2 = 3*r)
    (xw : dist x w ^ 2 = 3*r)
    (yz : dist y z ^ 2 = 4*r)
    (yw : dist y w ^ 2 = 4*r)
    (zw : dist z w ^ 2 = 4*r) : False := by
  let p : Fin 5 → E := ![u,x,y,z,w]
  let d := fun i => p i - v
  have h : ∀ i j, ⟪d i,d j⟫ = coeff i j * r := by
    intro i j
    apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
    change 2 * ⟪p i - v,p j - v⟫ = _
    rw [dist_dot]
    fin_cases i <;> fin_cases j <;>
      norm_num [p,coeff,uv,xv,yv,zv,wv,ux,uy,uz,uw,xy,xz,xw,yz,yw,zw,
        dist_comm x u,
        dist_comm y u,
        dist_comm z u,
        dist_comm w u,
        dist_comm y x,
        dist_comm z x,
        dist_comm w x,
        dist_comm z y,
        dist_comm w y,
        dist_comm w z] <;> ring
  have hdim := (gram_independent hr.ne' d h).fintype_card_le_finrank
  simp [E] at hdim


/-- Local consequences of the α and γ two-face rules of §10.
The labels are symmetric, and AC and CC corners close to triangles.
No data on the total number of vertices or on global distances are required. -/
structure TriangleRules (X : Type*) where
  p : X → E
  A : X → X → Prop
  C : X → X → Prop
  symC : ∀ {v y}, C v y → C y v
  nonzeroC : ∀ {v y}, C v y → p v ≠ p y
  ac : ∀ {v u y}, A v u → C v y →
    C u y ∧ dist (p u) (p y) ^ 2 = dist (p v) (p y) ^ 2 ∧
      3 * dist (p u) (p v) ^ 2 = 4 * dist (p v) (p y) ^ 2
  cc : ∀ {v y z}, C v y → C v z → y ≠ z →
    A y z ∧ dist (p v) (p z) ^ 2 = dist (p v) (p y) ^ 2 ∧
      3 * dist (p y) (p z) ^ 2 = 4 * dist (p v) (p y) ^ 2

theorem TriangleRules.no_five {X : Type*} (G : TriangleRules X)
    {v u x y z w : X} (au : G.A v u) (ax : G.A v x) (nux : u ≠ x)
    (cy : G.C v y) (cz : G.C v z) (cw : G.C v w)
    (nyz : y ≠ z) (nyw : y ≠ w) (nzw : z ≠ w) : False := by
  obtain ⟨uy, duy, duv⟩ := G.ac au cy
  obtain ⟨xy, dxy, dxv⟩ := G.ac ax cy
  have duz := (G.ac au cz).2.1
  have duw := (G.ac au cw).2.1
  have dxz := (G.ac ax cz).2.1
  have dxw := (G.ac ax cw).2.1
  obtain ⟨_, dz, dyz⟩ := G.cc cy cz nyz
  obtain ⟨_, dw, dyw⟩ := G.cc cy cw nyw
  have dzw := (G.cc cz cw nzw).2.2
  have dux := (G.cc (G.symC uy) (G.symC xy) nux).2.2
  rw [dist_comm (G.p y) (G.p u)] at dux
  have hr : 0 < dist (G.p v) (G.p y) ^ 2 / 3 :=
    div_pos (pow_pos (dist_pos.mpr (G.nonzeroC cy)) 2) (by norm_num)
  apply two_triangles_impossible (G.p v) (G.p u) (G.p x) (G.p y) (G.p z) (G.p w) hr
  · linarith only [duv]
  · linarith only [dxv]
  · rw [dist_comm]; ring
  · rw [dist_comm]; linarith only [dz]
  · rw [dist_comm]; linarith only [dw]
  · linarith only [dux,duy]
  · linarith only [duy]
  · linarith only [duz,dz]
  · linarith only [duw,dw]
  · linarith only [dxy]
  · linarith only [dxz,dz]
  · linarith only [dxw,dw]
  · linarith only [dyz]
  · linarith only [dyw]
  · linarith only [dzw,dz]

end CrystalLean.Classification
end

