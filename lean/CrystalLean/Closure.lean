module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Graph gauges for the closure theorem

Part III §17, sections/part3b.tex, lines 18–103. A slope is a row. The four
ambient coordinates are indexed by the sum of three horizontal coordinates and
one vertical coordinate. The normal is left unnormalised, which preserves both
orthogonality and the sign of the orientation determinant.

The differential identities are proved along arbitrary differentiable curves
of slopes and frames, with derivatives taken componentwise.
-/

noncomputable section
namespace CrystalLean.Closure
open Matrix
open scoped Matrix Topology

abbrev D := Fin 3
abbrev W := D ⊕ Unit
abbrev Slope := Matrix Unit D ℝ
abbrev Frame := Matrix W D ℝ
abbrev Square := Matrix D D ℝ
abbrev Ambient := Matrix W W ℝ
abbrev Column := Matrix W Unit ℝ

def X (q : Slope) : Frame := fromRows 1 q
def normal (q : Slope) : Column := fromRows (-qᵀ) 1
def vertical : Column := fromRows 0 1
def E (J : Frame) (q : Slope) : Square := Jᵀ * X q
def Ω (J dJ : Frame) : Square := Jᵀ * dJ
def Q (J K : Frame) (U : Ambient) : Square := Kᵀ * U * J

/-- A positively oriented orthonormal frame of the graph tangent plane. -/
structure IsFrame (q : Slope) (J : Frame) : Prop where
  orth : Jᵀ * J = 1
  tangent : (normal q)ᵀ * J = 0
  orient : 0 < (fromCols J (normal q)).det

theorem graph_metric (q : Slope) : (X q)ᵀ * X q = 1 + qᵀ * q := by
  simp only [X, transpose_fromRows, fromCols_mul_fromRows, transpose_one, Matrix.one_mul]

theorem graph_tangent (q : Slope) : (normal q)ᵀ * X q = 0 := by
  rw [normal, X, transpose_fromRows, fromCols_mul_fromRows]
  simp

private theorem gram_det (q : Slope) :
    (1 + qᵀ * q).det = 1 + ∑ i, q () i ^ 2 := by
  rw [det_one_add_mul_comm, det_unique]
  simp [Matrix.mul_apply, pow_two]

theorem graph_orientation (q : Slope) :
    (fromCols (X q) (normal q)).det = 1 + ∑ i, q () i ^ 2 := by
  rw [X, normal, fromCols_fromRows_eq_fromBlocks, det_fromBlocks_one₁₁, Matrix.mul_neg,
      sub_neg_eq_add, ← det_one_add_mul_comm, gram_det]

variable {q p : Slope} {J K : Frame}

/-- Orthogonal projection fixes any tangent column matrix. -/
theorem IsFrame.project (h : IsFrame q J) {n : Type} {Y : Matrix W n ℝ}
    (hy : (normal q)ᵀ * Y = 0) : J * (Jᵀ * Y) = Y := by
  let M := (fromCols J (normal q))ᵀ
  have hu : IsUnit M.det := by
    rw [show M = _ from rfl, det_transpose]
    exact isUnit_iff_ne_zero.mpr h.orient.ne'
  have eq : M * (J * (Jᵀ * Y)) = M * Y := by
    unfold M
    rw [transpose_fromCols, fromRows_mul, fromRows_mul, ← Matrix.mul_assoc Jᵀ J,
      h.orth, Matrix.one_mul, ← Matrix.mul_assoc (normal q)ᵀ J, h.tangent,
      Matrix.zero_mul, hy]
  exact (Matrix.nonsing_inv_mul_cancel_left M _ hu).symm.trans
    ((congrArg (fun Z => M⁻¹ * Z) eq).trans (Matrix.nonsing_inv_mul_cancel_left M _ hu))

theorem IsFrame.reconstruct (h : IsFrame q J) : J * E J q = X q :=
  h.project (graph_tangent q)

/-- Lemma 17.3(a), coframe metric. -/
theorem coframe_metric (h : IsFrame q J) : (E J q)ᵀ * E J q = 1 + qᵀ * q := by
  calc
    _ = (J * E J q)ᵀ * (J * E J q) := by
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Jᵀ J, h.orth, Matrix.one_mul]
    _ = _ := by rw [h.reconstruct, graph_metric]

/-- Lemma 17.3(a), coframe determinant with orientation sign fixed. -/
theorem coframe_det (h : IsFrame q J) :
    (E J q).det = Real.sqrt (1 + ∑ i, q () i ^ 2) := by
  have fac : fromCols J (normal q) * fromBlocks (E J q) 0 0 (1 : Matrix Unit Unit ℝ) =
      fromCols (X q) (normal q) := by
    rw [fromCols_mul_fromBlocks, h.reconstruct]
    simp
  have hd := congrArg Matrix.det fac
  rw [det_mul, det_fromBlocks_zero₂₁, det_one, mul_one, graph_orientation] at hd
  have hdpos : 0 < (fromCols J (normal q)).det * (E J q).det := by
    rw [hd]
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hp := pos_of_mul_pos_right hdpos h.orient.le
  have hs := congrArg Matrix.det (coframe_metric h)
  rw [det_mul, det_transpose, ← pow_two, gram_det] at hs
  rw [← hs, Real.sqrt_sq hp.le]

/-- Derivatives of all entries of a matrix curve at a real parameter. -/
def Der {m n : Type} (A : ℝ → Matrix m n ℝ) (B : Matrix m n ℝ) (t : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun u => A u i j) (B i j) t

variable {m n k : Type} {t : ℝ}

theorem Der.transp {A : ℝ → Matrix m n ℝ} {B : Matrix m n ℝ}
    (h : Der A B t) : Der (fun u => (A u)ᵀ) Bᵀ t := fun i j => h j i

theorem Der.prod [Fintype n] {A : ℝ → Matrix m n ℝ} {B : Matrix m n ℝ}
    {C : ℝ → Matrix n k ℝ} {D' : Matrix n k ℝ} (h : Der A B t) (g : Der C D' t) :
    Der (fun u => A u * C u) (B * C t + A t * D') t := by
  intro i j
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun a _ => (h i a).fun_mul (g a j)

theorem Der.unique {A : ℝ → Matrix m n ℝ} {B C : Matrix m n ℝ}
    (h : Der A B t) (g : Der A C t) : B = C := by
  ext i j
  exact (h i j).unique (g i j)

theorem graph_derivative {a : ℝ → Slope} {v : Slope} (h : Der a v t) :
    Der (fun u => X (a u)) (vertical * v) t := by
  rw [vertical, fromRows_mul, Matrix.zero_mul, Matrix.one_mul]
  rintro (i | i) j
  · exact hasDerivAt_const t ((1 : Square) i j)
  · exact h i j

theorem connection_skew {A : ℝ → Frame} {B : Frame} (h : Der A B t)
    (ho : ∀ᶠ u in 𝓝 t, (A u)ᵀ * A u = 1) : Bᵀ * A t + (A t)ᵀ * B = 0 := by
  apply (h.transp.prod h).unique
  intro i j
  apply (hasDerivAt_const t ((1 : Square) i j)).congr_of_eventuallyEq
  exact ho.mono fun u hu => congrArg (fun M => M i j) hu

/-- Lemma 17.3(a), the actual derivative of E along a curve of graph gauges. -/
theorem gauge_derivative {A : ℝ → Frame} {B : Frame} {a : ℝ → Slope} {v : Slope}
    (h : Der A B t) (g : Der a v t) (hf : ∀ᶠ u in 𝓝 t, IsFrame (a u) (A u)) :
    Der (fun u => E (A u) (a u))
      ((A t)ᵀ * vertical * v - Ω (A t) B * E (A t) (a t)) t := by
  have hs := connection_skew h (hf.mono fun _ he => he.orth)
  have hk : Bᵀ * A t = -Ω (A t) B := eq_neg_of_add_eq_zero_left hs
  have hh : Bᵀ * X (a t) = -(Ω (A t) B * E (A t) (a t)) := by
    rw [← hf.self_of_nhds.reconstruct, ← Matrix.mul_assoc, hk, Matrix.neg_mul]
  have d := h.transp.prod (graph_derivative g)
  rw [hh, ← Matrix.mul_assoc (A t)ᵀ vertical v, add_comm, ← sub_eq_add_neg] at d
  exact d

/-- Transport of normal rays by an ambient proper rotation. The scalar c is
written as a 1-by-1 matrix to keep the block formulas dimensionally explicit. -/
structure Carries (q p : Slope) (U : Ambient) : Prop where
  orth : Uᵀ * U = 1
  orient : U.det = 1
  rays : ∃ c : Matrix Unit Unit ℝ, 0 < c.det ∧ normal p = U * normal q * c

variable {U : Ambient}

theorem intertwine (hj : IsFrame q J) (hk : IsFrame p K) (hu : Carries q p U) :
    K * Q J K U = U * J := by
  obtain ⟨c, _, h⟩ := hu.rays
  rw [Q, Matrix.mul_assoc]
  apply hk.project
  rw [h, transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᵀ U, hu.orth, Matrix.one_mul, hj.tangent, Matrix.mul_zero]

/-- Lemma 17.3(b), membership in the special orthogonal group. -/
theorem transport_rotation (hj : IsFrame q J) (hk : IsFrame p K) (hu : Carries q p U) :
    Q J K U ∈ Matrix.specialOrthogonalGroup D ℝ := by
  have h := intertwine hj hk hu
  have horth : (Q J K U)ᵀ * Q J K U = 1 := by
    calc
      _ = (K * Q J K U)ᵀ * (K * Q J K U) := by
        rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Kᵀ K, hk.orth, Matrix.one_mul]
      _ = 1 := by
        rw [h, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U,
          hu.orth, Matrix.one_mul, hj.orth]
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff' D ℝ]
  refine ⟨horth, ?_⟩
  obtain ⟨c, hc, hr⟩ := hu.rays
  have hb : fromCols K (normal p) * fromBlocks (Q J K U) 0 0 (1 : Matrix Unit Unit ℝ) =
      U * fromCols J (normal q) * fromBlocks (1 : Square) 0 0 c := by
    rw [mul_fromCols, fromCols_mul_fromBlocks, fromCols_mul_fromBlocks, h, hr]
    simp
  have hd := congrArg Matrix.det hb
  rw [det_mul, det_mul, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁,
    det_one, det_one, hu.orient, mul_one, one_mul, one_mul] at hd
  have hpos : 0 < (Q J K U).det :=
    pos_of_mul_pos_right (hd.symm ▸ mul_pos hj.orient hc) hk.orient.le
  have he := congrArg Matrix.det horth
  rw [det_mul, det_transpose, det_one] at he
  nlinarith only [he, hpos]

/-- Lemma 17.3(b), unfolding along a direction tangent to both graphs.
The ambient map fixes every vector perpendicular to both normals, as in the
definition of the rotation in their plane. -/
theorem unfold_tangent (hj : IsFrame q J)
    (hfix : ∀ x : Column, (normal q)ᵀ * x = 0 → (normal p)ᵀ * x = 0 → U * x = x)
    (a : Matrix D Unit ℝ) (ha : (p-q) * a = 0) :
    Q J K U * E J q * a = E K p * a := by
  have hsame : X q * a = X p * a := by
    rw [Matrix.sub_mul, sub_eq_zero] at ha
    rw [X, X, fromRows_mul, fromRows_mul, ha]
  have hfix' : U * (X q * a) = X q * a := by
    apply hfix
    · rw [← Matrix.mul_assoc, graph_tangent, Matrix.zero_mul]
    · rw [hsame, ← Matrix.mul_assoc, graph_tangent, Matrix.zero_mul]
  rw [Q, Matrix.mul_assoc (Kᵀ * U) J, hj.reconstruct, E, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.mul_assoc, hfix', hsame]

def O (J K : Frame) : Square := Jᵀ * K

private theorem identity_carries (q : Slope) : Carries q q 1 := by
  refine ⟨by simp, det_one, 1, by simp, by simp⟩

/-- Lemma 17.3(c), two gauges differ by a proper rotation. -/
theorem gauge_change (hj : IsFrame q J) (hk : IsFrame q K) :
    J * O J K = K ∧ O J K ∈ Matrix.specialOrthogonalGroup D ℝ := by
  refine ⟨hj.project hk.tangent, ?_⟩
  simpa only [Q, O, Matrix.mul_one] using transport_rotation hk hj (identity_carries q)

theorem coframe_change (hj : IsFrame q J) (hk : IsFrame q K) :
    E K q = (O J K)ᵀ * E J q := by
  rw [E, E, ← Matrix.mul_assoc, ← transpose_mul, (gauge_change hj hk).1]

theorem same_frame (hj : IsFrame q J) (hk : IsFrame q K) (R : Square) :
    K * (R * O J K)ᵀ = J * Rᵀ := by
  have ho := (Matrix.mem_specialOrthogonalGroup_iff.mp (gauge_change hj hk).2).1
  have hi := (Matrix.mem_orthogonalGroup_iff D ℝ).mp ho
  have he : K * (O J K)ᵀ = J := by
    calc
      _ = (J * O J K) * (O J K)ᵀ := by rw [(gauge_change hj hk).1]
      _ = J := by rw [Matrix.mul_assoc, hi, Matrix.mul_one]
  rw [transpose_mul, ← Matrix.mul_assoc, he]

theorem unfolding_change {J' K' : Frame}
    (hj : IsFrame q J) (hj' : IsFrame q J') (hk : IsFrame p K) (hk' : IsFrame p K') :
    Q J' K' U = (O K K')ᵀ * Q J K U * O J J' := by
  have h₁ := (gauge_change hj hj').1
  have h₂ := (gauge_change hk hk').1
  calc
    _ = Q (J * O J J') (K * O K K') U := by rw [h₁, h₂]
    _ = _ := by simp only [Q, transpose_mul, Matrix.mul_assoc]

/-- Lemma 17.3(c), product rule for the connection under a varying rotation. -/
theorem connection_change {A : ℝ → Frame} {R : ℝ → Square}
    {B : Frame} {S : Square} (h : Der A B t) (g : Der R S t)
    (ho : (A t)ᵀ * A t = 1) :
    ∃ dK : Frame, Der (fun u => A u * R u) dK t ∧
      Ω (A t * R t) dK = (R t)ᵀ * Ω (A t) B * R t + (R t)ᵀ * S := by
  refine ⟨_, h.prod g, ?_⟩
  rw [Ω, Ω, transpose_mul, Matrix.mul_add]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (A t)ᵀ (A t), ho, Matrix.one_mul]

/-! Lemma 17.3(e). A direct global construction by orthonormalisation.
The rank-one correction is the positive inverse square root of the graph metric.
This avoids choosing local great-circle gauges. -/

def gramRoot (q : Slope) : ℝ := Real.sqrt (1 + ∑ i, q () i ^ 2)

def correction (q : Slope) : Square :=
  1 - (1 / (gramRoot q * (gramRoot q + 1))) • (qᵀ * q)

def globalGauge (q : Slope) : Frame := X q * correction q

theorem gramRoot_pos (q : Slope) : 0 < gramRoot q :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private theorem slope_product (q : Slope) :
    q * qᵀ = (gramRoot q ^ 2 - 1) • (1 : Matrix Unit Unit ℝ) := by
  ext i j
  cases i
  cases j
  have he : 0 < 1 + ∑ i, q () i ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [gramRoot, Real.sq_sqrt he.le]; simp [Matrix.mul_apply, pow_two]

private theorem correction_metric (q : Slope) :
    (correction q)ᵀ * (1 + qᵀ * q) * correction q = 1 := by
  have hpp : (qᵀ * q) * (qᵀ * q) = (gramRoot q ^ 2 - 1) • (qᵀ * q) := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc qᵀ q qᵀ, slope_product, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul]
  have hs : (correction q)ᵀ = correction q := by
    simp only [correction, transpose_sub, transpose_smul, transpose_mul,
      transpose_transpose, transpose_one]
  rw [hs]
  simp only [correction, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, hpp]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hp := gramRoot_pos q
  field_simp
  ring

theorem correction_det (q : Slope) : (correction q).det = 1 / gramRoot q := by
  rw [correction, ← Matrix.smul_mul, det_one_sub_mul_comm, Matrix.mul_smul, slope_product,
    det_unique]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
  have hp := gramRoot_pos q
  field_simp
  ring

theorem global_frame (q : Slope) : IsFrame q (globalGauge q) := by
  constructor
  · rw [globalGauge, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (X q)ᵀ,
      graph_metric, ← Matrix.mul_assoc, correction_metric]
  · rw [globalGauge, ← Matrix.mul_assoc, graph_tangent, Matrix.zero_mul]
  · have fac : fromCols (globalGauge q) (normal q) = fromCols (X q) (normal q) *
        fromBlocks (correction q) 0 0 (1 : Matrix Unit Unit ℝ) := by
      rw [globalGauge, fromCols_mul_fromBlocks]
      simp
    rw [fac, det_mul, graph_orientation, det_fromBlocks_zero₂₁, correction_det, det_one, mul_one]
    exact mul_pos (add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (one_div_pos.mpr (gramRoot_pos q))

/-- Coordinate identification of slopes with ordinary triples of real variables. -/
def rowSlope (x : D → ℝ) : Slope := Matrix.of fun _ j => x j

/-- Smoothness to every order on the full slope space, entry by entry. -/
theorem global_smooth (i : W) (j : D) :
    ContDiff ℝ ⊤ (fun x : D → ℝ => globalGauge (rowSlope x) i j) := by
  have hg : ContDiff ℝ ⊤ (fun x : D → ℝ => gramRoot (rowSlope x)) := by
    apply ContDiff.sqrt
    · simp only [rowSlope, Matrix.of_apply]
      fun_prop
    · exact fun x => (add_pos_of_pos_of_nonneg zero_lt_one
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)).ne'
  have hc : ContDiff ℝ ⊤ (fun x : D → ℝ => 1 / (gramRoot (rowSlope x) *
      (gramRoot (rowSlope x) + 1))) := by
    apply ContDiff.div contDiff_const (hg.mul (hg.add contDiff_const))
    intro x
    have h := gramRoot_pos (rowSlope x)
    positivity
  have hB (a b : D) : ContDiff ℝ ⊤ (fun x : D → ℝ => correction (rowSlope x) a b) := by
    simp only [correction, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_unique]
    apply ContDiff.sub contDiff_const
    apply ContDiff.mul hc
    simp only [rowSlope, Matrix.of_apply]
    fun_prop
  have hX (a : W) (b : D) : ContDiff ℝ ⊤ (fun x : D → ℝ => X (rowSlope x) a b) := by
    cases a <;> simp only [X, fromRows_apply_inl, fromRows_apply_inr, rowSlope, Matrix.of_apply]
    · exact contDiff_const
    · fun_prop
  simp only [globalGauge, Matrix.mul_apply]
  exact ContDiff.sum fun k _ => (hX i k).mul (hB k j)

/-! §18.1, Step 2. Pointwise differential and jump identities for a transported
coframe. These do not assert existence of a BV lift or a developing map. -/

/-- Cancellation of the connection term in the derivative of the transported
coframe. The hypotheses specify the transport equation and differentiability. -/
theorem transported_derivative {A : ℝ → Frame} {B : Frame} {a : ℝ → Slope}
    {v : Slope} {R : ℝ → Square} (h : Der A B t) (g : Der a v t)
    (hf : ∀ᶠ u in 𝓝 t, IsFrame (a u) (A u)) (hr : Der R (R t * Ω (A t) B) t) :
    Der (fun u => R u * E (A u) (a u)) ((R t * (A t)ᵀ * vertical) * v) t := by
  have d := hr.prod (gauge_derivative h g hf)
  simp only [Matrix.mul_assoc, Matrix.mul_sub, add_sub_cancel] at d ⊢
  exact d

theorem transported_jump (hj : IsFrame q J)
    (hfix : ∀ x : Column, (normal q)ᵀ * x = 0 → (normal p)ᵀ * x = 0 → U * x = x)
    {R S : Square} (ht : S * Q J K U = R)
    (a : Matrix D Unit ℝ) (ha : (p-q) * a = 0) :
    (S * E K p - R * E J q) * a = 0 := by
  rw [Matrix.sub_mul, sub_eq_zero, ← ht, Matrix.mul_assoc S (Q J K U),
    Matrix.mul_assoc, Matrix.mul_assoc S (_ * _) a, unfold_tangent hj hfix a ha]

theorem transported_metric (hj : IsFrame q J) {R : Square}
    (hr : R ∈ Matrix.specialOrthogonalGroup D ℝ) :
    (R * E J q)ᵀ * (R * E J q) = 1 + qᵀ * q ∧
    (R * E J q).det = Real.sqrt (1 + ∑ i, q () i ^ 2) := by
  obtain ⟨ho, hd⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp hr
  have hh := (Matrix.mem_orthogonalGroup_iff' D ℝ).mp ho
  constructor
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ R,
      hh, Matrix.one_mul, coframe_metric hj]
  · rw [det_mul, hd, one_mul, coframe_det hj]

/-! Proposition 20.8, Steps 3 and 4. Consequences of symmetries and the
comparison of the two curvature integrals. The BV chain rule, the integral
representation and convergence under mollification remain separate obligations. -/

/-- The differentiated metric determines each component by cyclic permutation. -/
theorem metric_polarisation (T : D → D → D → ℝ) (H : D → D → ℝ) (v : D → ℝ)
    (hs : ∀ a b c, T a b c = T b a c) (hh : ∀ a b, H a b = H b a)
    (hd : ∀ a b c, T a b c + T a c b = v c * H a b + v b * H a c)
    (a b c : D) : T a b c = v c * H a b := by
  have e₁ := hd a b c
  have e₂ := hd b a c
  have e₃ := hd c a b
  rw [hs b a c, hh b a] at e₂
  rw [hs c a b, hs c b a, hh c a, hh c b] at e₃
  linarith only [e₁, e₂, e₃]

/-- Jump coefficient bound, with b = 1 + squared tangential slope. -/
theorem jump_coefficient {b s M : ℝ} (hb : 1 ≤ b) (hs : b+s^2 ≤ 1+M^2) :
    1 - 1/b + s^2 / (b*(b+s^2)) ≤ M^2 / (1+M^2) ∧
      M^2 / (1+M^2) < 1 := by
  have h : 0 < b := by linarith
  have e : 1 - 1/b + s^2 / (b*(b+s^2)) = 1 - 1/(b+s^2) := by field_simp; ring
  have e' : M^2 / (1+M^2) = 1 - 1/(1+M^2) := by field_simp; ring
  rw [e, e']
  exact ⟨sub_le_sub_left (one_div_le_one_div_of_le (by positivity) hs) _,
    sub_lt_self _ (by positivity)⟩

/-- If both mollified expressions have the same limit, the strict comparison
factor forces that limit to vanish. -/
theorem flat_limit {ι : Type} {l : Filter ι} [l.NeBot] {f g : ι → ℝ} {v M : ℝ}
    (hf : Filter.Tendsto f l (𝓝 v)) (hg : Filter.Tendsto g l (𝓝 v))
    (hn : ∀ᶠ i in l, 0 ≤ f i) (hc : ∀ᶠ i in l, g i ≤ (M^2/(1+M^2)) * f i) :
    v = 0 := by
  have hv := ge_of_tendsto hf hn
  have hv' := le_of_tendsto_of_tendsto hg (hf.const_mul (M^2/(1+M^2))) hc
  have hlt : M^2/(1+M^2) < 1 := by rw [div_lt_iff₀ (by positivity)]; linarith
  by_contra hne
  exact (not_lt_of_ge hv') (mul_lt_of_lt_one_left (lt_of_le_of_ne hv (Ne.symm hne)) hlt)

end CrystalLean.Closure
