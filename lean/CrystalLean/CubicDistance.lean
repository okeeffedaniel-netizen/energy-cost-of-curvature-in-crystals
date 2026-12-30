module
public import CrystalLean.ColumnMatch
@[expose] public section
/-! §2, Lemma 2.2 in dimension three. We use the actual minimum over
the proper cubic rotations. The constants here are explicit. -/

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Comparison
open Real Matrix CrystalLean.Faithfulness CrystalLean.Angular
open scoped Matrix

theorem cubic_one : G3 1 := by
  exact ⟨Matrix.det_one, Equiv.refl _,fun _ => 1,by simp,fun i j => Matrix.one_apply⟩

theorem cubic_finite : {g : Mat | G3 g}.Finite := by
  let encode := fun p : (Axis → Axis) × (Axis → Bool) =>
    (Matrix.of fun i j => if i = p.1 j then (if p.2 j then (1:ℝ) else -1) else 0 : Mat)
  apply (Set.finite_range encode).subset
  rintro g ⟨_,σ,s,hs,h⟩
  refine ⟨(σ,fun j => decide (s j = 1)),?_⟩
  ext i j
  simp only [encode,Matrix.of_apply,decide_eq_true_eq,h]
  by_cases he : s j = 1
  · simp [he]
  · have hh : (s j - 1)*(s j + 1) = 0 := by linarith [hs j]
    have hx : s j = -1 := by
      linarith only [(mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr he)]
    norm_num [hx]

def d3 (Q P : Mat) := sInf ((fun g : Mat => angle3 (Qᵀ * (P*g))) '' {g | G3 g})

theorem d3_min (Q P : Mat) : ∃ g : Mat, G3 g ∧ d3 Q P = angle3 (Qᵀ*(P*g)) ∧
    ∀ g' : Mat, G3 g' → d3 Q P ≤ angle3 (Qᵀ*(P*g')) := by
  classical
  let f := fun g : Mat => angle3 (Qᵀ * (P*g))
  have he : cubic_finite.toFinset.Nonempty :=
    ⟨1,cubic_finite.mem_toFinset.mpr cubic_one⟩
  obtain ⟨g,hg,hm⟩ := Finset.exists_min_image cubic_finite.toFinset f he
  have hc := cubic_finite.mem_toFinset.mp hg
  have hl : IsLeast (f '' {g | G3 g}) (f g) := by
    refine ⟨⟨g,hc,rfl⟩,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact hm u (cubic_finite.mem_toFinset.mpr hu)
  refine ⟨g,hc,hl.csInf_eq,fun g' hg' => ?_⟩
  exact hl.csInf_eq.le.trans (hm g' (cubic_finite.mem_toFinset.mpr hg'))

theorem angle_trace {R : Mat} (h : SO R) : 4 * angle3 R ^ 2 ≤ π^2 * (3-R.trace) := by
  have ha : |angle3 R| ≤ π := by
    rw [abs_of_nonneg (show 0 ≤ angle3 R from arccos_nonneg _)]
    exact arccos_le_pi _
  have t := cos_le_one_sub_mul_cos_sq ha
  rw [cos_angle h,div_mul_eq_mul_div] at t
  have tl : 2 * angle3 R ^ 2 / π ^ 2 ≤ 1 - (R.trace - 1)/2 := by linarith only [t]
  have e := (div_le_iff₀ (by positivity : 0 < π ^ 2)).mp tl
  linarith only [e]

theorem d3_le {Q P : Mat} (hq : SO Q) (hp : SO P) :
    d3 Q P ≤ π * dist (tensor Q) (tensor P) := by
  obtain ⟨_,_,_,hl⟩ := d3_min Q P
  have e : dist (tensor Q) (tensor P) ^ 2 = 2 * loss (Pᵀ * Q) :=
    (congrArg (fun x : ℝ => x^2) (dist_comm _ _)).trans (tensor_dist_sq hp hq)
  by_cases small : loss (Pᵀ * Q) < 1/2
  · obtain ⟨g,hg,b⟩ := match_columns (SO_rel hp hq) small
    rw [transpose_mul,transpose_transpose,Matrix.mul_assoc] at b
    refine (hl g hg).trans (le_of_sq_le_sq ?_ (mul_nonneg pi_pos.le dist_nonneg))
    have ha := angle_trace (SO_rel hq (SO_mul hp (cubic_is_rotation hg)))
    rw [mul_pow]
    have t := mul_le_mul_of_nonneg_left b (sq_nonneg π)
    have ew := congrArg (fun x : ℝ => π^2 * x) e
    linarith only [t,ha,ew,mul_nonneg (sq_nonneg π)
      (sq_nonneg (dist (tensor Q) (tensor P)))]
  · have t : 1 ≤ dist (tensor Q) (tensor P) := by
      apply le_of_sq_le_sq _ dist_nonneg
      linarith only [e, small]
    refine (hl 1 cubic_one).trans ((arccos_le_pi _).trans ?_)
    exact le_mul_of_one_le_right pi_pos.le t

/-- With the constants c₃ = 1/π and C₃ = 3. -/
theorem comparison_three {Q P : Mat} (hq : SO Q) (hp : SO P) :
    1 / π * d3 Q P ≤ dist (tensor Q) (tensor P) ∧
    dist (tensor Q) (tensor P) ≤ 3 * d3 Q P := by
  constructor
  · rw [one_div,inv_mul_le_iff₀ pi_pos]
    exact d3_le hq hp
  · obtain ⟨g,hg,he,_⟩ := d3_min Q P
    rw [he,← tensor_invariant P hg]
    exact tensor_upper hq (SO_mul hp (cubic_is_rotation hg))


end CrystalLean.Comparison
end
