module

public import CrystalLean.CircleDistance

@[expose] public section

/-!
# Planar rotations in §2

We identify the actual special orthogonal matrix group in dimension two with
the complex unit circle by taking the first column. This identifies the
half-trace angle, the triangular rotations, and the sixth-harmonic tensor.
-/

noncomputable section
namespace CrystalLean.PlanarRotations
open Matrix CrystalLean.Faithfulness CrystalLean.Angular
open scoped Matrix

abbrev M2 := Matrix (Fin 2) (Fin 2) ℝ
abbrev SO2 := Matrix.specialOrthogonalGroup (Fin 2) ℝ

lemma entries (Q : SO2) :
    Q.val 0 0 = Q.val 1 1 ∧ Q.val 0 1 = -Q.val 1 0 ∧
      Q.val 0 0 ^ 2 + Q.val 1 0 ^ 2 = 1 := by
  obtain ⟨h₁, h₂, h₃⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp Q.property
  exact ⟨h₁, h₂, by simpa [h₂] using h₃⟩

def column (Q : SO2) : Circle :=
  ⟨⟨Q.val 0 0, Q.val 1 0⟩, by
    change (⟨Q.val 0 0, Q.val 1 0⟩ : ℂ) ∈ Metric.sphere 0 1
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simpa [pow_two] using (entries Q).2.2⟩

def toMatrix (z : Circle) : SO2 :=
  ⟨!![(z:ℂ).re, -(z:ℂ).im; (z:ℂ).im, (z:ℂ).re], by
    rw [Matrix.of_mem_specialOrthogonalGroup_fin_two_iff]
    exact ⟨rfl, rfl, by simpa [Complex.normSq_apply, pow_two] using Circle.normSq_coe z⟩⟩

theorem toMatrix_column (Q : SO2) : toMatrix (column Q) = Q := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toMatrix, column, (entries Q).1, (entries Q).2.1]

theorem column_toMatrix (z : Circle) : column (toMatrix z) = z := by
  apply Circle.ext
  rfl

def multiplier : SO2 ≃* Circle where
  toFun := column
  invFun := toMatrix
  left_inv := toMatrix_column
  right_inv := column_toMatrix
  map_mul' Q R := by
    apply Circle.ext
    change (⟨(Q.val * R.val) 0 0, (Q.val * R.val) 1 0⟩ : ℂ) =
      (⟨Q.val 0 0, Q.val 1 0⟩ : ℂ) * ⟨R.val 0 0, R.val 1 0⟩
    apply Complex.ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two, (entries Q).1, (entries Q).2.1] <;> ring

theorem multiplier_mul (Q R : SO2) :
    multiplier (Q * R) = multiplier Q * multiplier R := map_mul _ _ _

theorem multiplier_inv (Q : SO2) :
    multiplier Q⁻¹ = (multiplier Q)⁻¹ := map_inv _ _

def rotation (x : ℝ) : SO2 := multiplier.symm (Circle.exp x)

theorem rotation_matrix (x : ℝ) :
    (rotation x).val = !![Real.cos x, -Real.sin x; Real.sin x, Real.cos x] := by
  change (toMatrix (Circle.exp x)).val = _
  simp [toMatrix, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

@[simp] theorem multiplier_rotation (x : ℝ) :
    multiplier (rotation x) = Circle.exp x := multiplier.apply_symm_apply _

theorem rotation_surjective : Function.Surjective rotation := by
  intro Q
  obtain ⟨x, hx⟩ := Circle.exp_surjective (multiplier Q)
  exact ⟨x, multiplier.injective ((multiplier_rotation x).trans hx)⟩

def angle (Q : SO2) := Real.arccos (Q.val.trace / 2)

theorem angle_eq (Q : SO2) : angle Q = angle2 (multiplier Q) := by
  change Real.arccos (Q.val.trace / 2) = Real.arccos (Q.val 0 0)
  congr 1
  simp [Matrix.trace, Fin.sum_univ_two, (entries Q).1]

def triangular (Q : SO2) : Prop := ∃ k : ℤ, Q = rotation (k * (Real.pi / 3))

theorem triangular_iff (Q : SO2) : triangular Q ↔ G2 (multiplier Q) := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, multiplier_rotation _⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, multiplier.injective (hk.trans (multiplier_rotation _).symm)⟩

def tensor (Q : SO2) : ℂ := (⟨Q.val 0 0, Q.val 1 0⟩ : ℂ)^6

theorem tensor_eq (Q : SO2) : tensor Q = T2 (multiplier Q) := rfl

theorem tensor_rotation (x : ℝ) : tensor (rotation x) = Circle.exp (6*x) := by
  rw [tensor_eq, T2, multiplier_rotation, ← Circle.coe_pow, ← Circle.exp_natCast_mul]
  norm_num

theorem stabilizer (Q : SO2) : tensor Q = 1 ↔ triangular Q := by
  rw [triangular_iff, ← triangular_stabilizer, tensor_eq, T2, ← Circle.coe_pow,
    Circle.coe_eq_one]

theorem faithfulness (Q R : SO2) :
    tensor Q = tensor R ↔ ∃ g : SO2, triangular g ∧ R = Q * g := by
  rw [tensor_eq, tensor_eq, faithfulness_two]
  constructor
  · rintro ⟨z,hz,he⟩
    refine ⟨multiplier.symm z, (triangular_iff _).mpr ?_, multiplier.injective ?_⟩
    · simpa using hz
    · rw [map_mul, multiplier.apply_symm_apply, he]
  · rintro ⟨g,hg,rfl⟩
    exact ⟨multiplier g, (triangular_iff _).mp hg, map_mul _ _ _⟩

theorem angular_gap :
    IsLeast {a : ℝ | ∃ Q : SO2, triangular Q ∧ Q ≠ 1 ∧ angle Q = a} (Real.pi / 3) := by
  constructor
  · obtain ⟨z,hz,hn,he⟩ := triangular_least.1
    obtain ⟨Q,rfl⟩ := multiplier.surjective z
    refine ⟨Q, (triangular_iff _).mpr hz, fun h => hn ?_, (angle_eq Q).trans he⟩
    rw [h, map_one]
  · rintro _ ⟨Q,hQ,hn,rfl⟩
    rw [angle_eq]
    exact triangular_gap ((triangular_iff _).mp hQ) fun h =>
      hn (multiplier.injective (h.trans (map_one multiplier).symm))


/-! ## The quotient minimum and the comparison bounds, Lemma 2.2 -/

open CrystalLean.Comparison

def dG (Q P : SO2) : ℝ :=
  sInf ((fun g : SO2 => angle (Q⁻¹ * (P*g))) '' {g | triangular g})

theorem quotient_minimum (Q P : SO2) :
    IsLeast ((fun g : SO2 => angle (Q⁻¹ * (P*g))) '' {g | triangular g})
      (d2 (multiplier Q) (multiplier P)) := by
  obtain ⟨⟨z,hz,he⟩,_,hl⟩ := d2_min (multiplier Q) (multiplier P)
  constructor
  · obtain ⟨g,rfl⟩ := multiplier.surjective z
    refine ⟨g, (triangular_iff _).mpr hz, ?_⟩
    dsimp only
    rw [angle_eq, map_mul, map_mul, map_inv, he]
  · rintro _ ⟨g,hg,rfl⟩
    dsimp only
    rw [angle_eq, map_mul, map_mul, map_inv]
    exact hl _ ((triangular_iff _).mp hg)

theorem dG_eq (Q P : SO2) : dG Q P = d2 (multiplier Q) (multiplier P) :=
  (quotient_minimum Q P).csInf_eq

theorem dG_formula (Q P : SO2) : dG Q P = angle ((Q⁻¹*P)^6) / 6 := by
  rw [dG_eq, (d2_min _ _).2.1, angle_eq, map_pow, map_mul, map_inv]

theorem dG_min (Q P : SO2) :
    (∃ g, triangular g ∧ dG Q P = angle (Q⁻¹ * (P*g))) ∧
    ∀ g, triangular g → dG Q P ≤ angle (Q⁻¹ * (P*g)) := by
  obtain ⟨⟨g,hg,he⟩,hl⟩ := quotient_minimum Q P
  rw [dG_eq]
  exact ⟨⟨g,hg,he.symm⟩,fun h hh => hl ⟨h,hh,rfl⟩⟩

theorem comparison (Q P : SO2) :
    12 / Real.pi * dG Q P ≤ ‖tensor Q - tensor P‖ ∧
    ‖tensor Q - tensor P‖ ≤ 6 * dG Q P := by
  rw [← dist_eq_norm, dG_eq, tensor_eq, tensor_eq]
  exact comparison_two _ _


/-! ## Connecting rotations and the gap for every conjugate, Lemma 2.3 -/

lemma commute (Q P : SO2) : Q * P = P * Q := by
  apply multiplier.injective
  rw [map_mul, map_mul, mul_comm]

lemma angle_inv (Q : SO2) : angle Q⁻¹ = angle Q := by
  rw [angle_eq, angle_eq Q, map_inv, angle2, angle2, Circle.coe_inv_eq_conj,
    Complex.conj_re]

lemma angle_triangle (Q P : SO2) : angle (Q * P) ≤ angle Q + angle P := by
  rw [angle_eq, map_mul, angle_eq Q, angle_eq P]
  exact planar_triangle _ _

/-- The rotation transports the coset of Q to the coset of P. -/
theorem connecting (Q P : SO2) :
    ∃ W : SO2, (∃ g, triangular g ∧ W * Q = P * g) ∧
      tensor (W * Q) = tensor P ∧ angle W = dG Q P := by
  obtain ⟨g,hg,he⟩ := (dG_min Q P).1
  let W := Q⁻¹ * (P*g)
  have hw : W * Q = P * g := by
    unfold W
    rw [commute, mul_inv_cancel_left]
  exact ⟨W, ⟨g,hg,hw⟩, ((faithfulness P (W*Q)).mpr ⟨g,hg,hw⟩).symm, he.symm⟩

def conjugateAngles (R Q : SO2) : Set ℝ :=
  (fun g : SO2 => angle (R⁻¹ * (Q * g * Q⁻¹))) '' {g | triangular g}

def distanceToConjugate (R Q : SO2) : ℝ := sInf (conjugateAngles R Q)

/-- In dimension two conjugation acts trivially. This also proves attainment. -/
theorem conjugate_minimum (R Q : SO2) :
    IsLeast (conjugateAngles R Q) (dG R 1) := by
  have hc (g : SO2) : Q * g * Q⁻¹ = g := by rw [commute Q g, mul_inv_cancel_right]
  obtain ⟨⟨g,hg,he⟩,hl⟩ := dG_min R 1
  constructor
  · refine ⟨g,hg,?_⟩
    simpa only [hc, one_mul] using he.symm
  · rintro _ ⟨h,hh,rfl⟩
    simpa only [hc, one_mul] using hl h hh

theorem conjugate_gap (R Q : SO2) :
    min (angle R) (Real.pi / 3 - angle R) ≤ distanceToConjugate R Q ∧
    (angle R ≤ (Real.pi / 3) / 2 → distanceToConjugate R Q = angle R) := by
  have hdist : distanceToConjugate R Q = dG R 1 := (conjugate_minimum R Q).csInf_eq
  rw [hdist]
  obtain ⟨⟨g,hg,he⟩,hl⟩ := dG_min R 1
  have hu : dG R 1 ≤ angle R := by
    have hid : triangular 1 := (triangular_iff _).mpr (by
      rw [← triangular_stabilizer, map_one, one_pow])
    simpa only [one_mul, mul_one, angle_inv] using hl 1 hid
  have hb : min (angle R) (Real.pi / 3 - angle R) ≤ dG R 1 := by
    rw [he, one_mul]
    by_cases hg1 : g = 1
    · rw [hg1, mul_one, angle_inv]
      exact min_le_left _ _
    have hlow : Real.pi / 3 ≤ angle g := angular_gap.2 ⟨g,hg,hg1,rfl⟩
    have ht := angle_triangle R (R⁻¹*g)
    rw [mul_inv_cancel_left] at ht
    exact (min_le_right _ _).trans (by linarith only [hlow,ht])
  refine ⟨hb,fun hs => le_antisymm hu ?_⟩
  rw [min_eq_left (by linarith only [hs] : angle R ≤ Real.pi / 3 - angle R)] at hb
  exact hb

end CrystalLean.PlanarRotations
end
