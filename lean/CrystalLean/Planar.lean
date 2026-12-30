module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Part VII, Lemma 48.4. Sharpness and change of scale

Part (a) allows arbitrary index sets for the two lattices. Convergence
and the Poisson identity are inputs. Part (b) uses the actual Fourier
transform with negative sign and 2π convention, and Schwartz functions.
There is no assertion here of the existence of a sharp minorant (GM).
-/

noncomputable section
namespace CrystalLean.Planar

open MeasureTheory Real
open scoped SchwartzMap FourierTransform RealInnerProductSpace

section Sharp
variable {ι κ : Type*} [Zero ι] [Zero κ]

omit [Zero ι] in
private theorem eq_on_support {a b : ι → ℝ} (ha : Summable a) (hb : Summable b)
    (hab : ∀ i, a i ≤ b i) (h : ∑' i, a i = ∑' i, b i) (i : ι) : a i = b i := by
  exact (hab i).eq_of_not_lt fun hlt => h.not_lt (ha.tsum_lt_tsum hab hlt hb)

private theorem impulse_summable (ι : Type*) [Zero ι] [DecidableEq ι] (a : ℝ) :
    Summable (fun i : ι => if i = 0 then a else 0) := by
  apply summable_of_ne_finset_zero (s := {0})
  intro i hi
  simp_all

/-- The primal sequence f and dual sequence F have origin index 0.
The comparison sequence g is the Gaussian restricted to the primal lattice. -/
theorem sharp_iff_contacts (f g : ι → ℝ) (F : κ → ℝ) {b : ℝ} (hb : 0 < b)
    (hf : Summable f) (hg : Summable g) (hF : Summable F)
    (hg0 : g 0 = 1) (hfg : ∀ i, f i ≤ g i) (hpos : ∀ j, 0 ≤ F j)
    (poisson : (∑' j, F j) / b = ∑' i, f i) :
    F 0 / b - f 0 ≤ (∑' i, g i) - 1 ∧
    (F 0 / b - f 0 = (∑' i, g i) - 1 ↔
      (∀ i, i ≠ 0 → f i = g i) ∧ (∀ j, j ≠ 0 → F j = 0)) := by
  classical
  let L : κ → ℝ := fun j => if j = 0 then F 0 else 0
  let U : ι → ℝ := fun i => g i + if i = 0 then f 0 - 1 else 0
  have hL : Summable L := impulse_summable κ _
  have hU : Summable U := hg.add (impulse_summable ι _)
  have hl (j) : L j ≤ F j := by
    by_cases hj : j = 0 <;> simp [L, hj, hpos]
  have hu (i) : f i ≤ U i := by
    by_cases hi : i = 0
    · simp [U, hi, hg0]
    · simpa [U, hi] using hfg i
  have FL := hL.tsum_le_tsum hl hF
  have fU := hf.tsum_le_tsum hu hU
  have hL0 : (∑' j, L j) = F 0 := by simp [L]
  have hU0 : (∑' i, U i) = (∑' i, g i) + (f 0 - 1) := by
    unfold U
    rw [hg.tsum_add (impulse_summable ι _)]
    simp
  have hdual := (div_le_div_iff_of_pos_right hb).mpr FL
  constructor
  · rw [hL0] at hdual
    linarith
  constructor
  · intro he
    have hdual' : (∑' j, L j) / b = (∑' j, F j) / b := by
      rw [hL0] at hdual ⊢
      linarith
    have hprimal : (∑' i, f i) = ∑' i, U i := by
      rw [hL0] at hdual
      linarith
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · simpa [U, hi] using eq_on_support hf hU hu hprimal i
    · simpa [L, hj] using (eq_on_support hL hF hl
        ((div_left_inj₀ hb.ne').mp hdual') j).symm
  · rintro ⟨h1, h2⟩
    have f_eq : f = U := by
      funext i
      by_cases hi : i = 0
      · simp [U, hi, hg0]
      · simpa [U, hi] using h1 i hi
    have F_eq : F = L := by
      funext j
      by_cases hj : j = 0
      · simp [L, hj]
      · simpa [L, hj] using h2 j hj
    rw [F_eq, f_eq, hL0, hU0] at poisson
    linarith
end Sharp

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def scale (a : ℝ) (h : 0 < a) : Plane ≃L[ℝ] Plane where
  toFun x := a⁻¹ • x
  invFun y := a • y
  left_inv x := by simp [smul_smul, h.ne']
  right_inv x := by simp [smul_smul, h.ne']
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def rescale (F : 𝓢(Plane, ℝ)) (a : ℝ) (ha : 0 < a) : 𝓢(Plane, ℝ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (scale a ha) F

theorem rescale_apply (F : 𝓢(Plane, ℝ)) {a : ℝ} (ha : 0 < a) (x : Plane) :
    rescale F a ha x = F (a⁻¹ • x) := rfl

def ft (F : 𝓢(Plane, ℝ)) (w : Plane) : ℂ :=
  𝓕 (fun x => (F x : ℂ)) w

theorem ft_rescale (F : 𝓢(Plane, ℝ)) {a : ℝ} (ha : 0 < a) (w : Plane) :
    ft (rescale F a ha) w = a^2 • ft F (a • w) := by
  unfold ft
  rw [Real.fourier_eq', Real.fourier_eq']
  let integrand := fun x : Plane =>
    Complex.exp ((↑(-2 * π * ⟪x, a • w⟫) * Complex.I)) • (F x : ℂ)
  have eq := Measure.integral_comp_inv_smul_of_nonneg
    (volume : Measure Plane) integrand ha.le
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane]
  rw [hdim] at eq
  refine Eq.trans ?_ eq
  apply integral_congr_ae
  filter_upwards with x
  have hi : ⟪a⁻¹ • x, a • w⟫ = ⟪x, w⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right]
    field_simp
  simp only [integrand, hi, rescale_apply]


/-- Integer-pairing definition, applicable also to sets before choosing a basis. -/
def dual (L : Set Plane) : Set Plane :=
  {w | ∀ x ∈ L, ∃ k : ℤ, ⟪x, w⟫ = (k : ℝ)}

def scaled (L : Set Plane) (a : ℝ) := (fun x => a⁻¹ • x) '' L

theorem dual_rescale (L : Set Plane) {a : ℝ} (ha : 0 < a) (w : Plane) :
    a • w ∈ dual (scaled L a) ↔ w ∈ dual L := by
  have inner (x : Plane) : ⟪a⁻¹ • x, a • w⟫ = ⟪x, w⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right]
    field_simp
  constructor
  · intro h x hx
    rw [← inner]
    exact h _ ⟨x, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    rw [inner]
    exact h x hx

/-- Four properties in GM, including radiality as part of the function class.
Complex-valued Fourier inequalities are expressed via a nonnegative real witness. -/
def Minorant (L : Set Plane) (v : ℝ) (F : 𝓢(Plane, ℝ)) : Prop :=
  (∀ x y : Plane, ‖x‖ = ‖y‖ → F x = F y) ∧
  (∀ x, F x ≤ Real.exp (-v * ‖x‖^2)) ∧
  (∀ w, ∃ r : ℝ, 0 ≤ r ∧ ft F w = (r : ℂ)) ∧
  (∀ x ∈ L, x ≠ 0 → F x = Real.exp (-v * ‖x‖^2)) ∧
  (∀ w ∈ dual L, w ≠ 0 → ft F w = 0)

/-- Lemma 48.4(b) for arbitrary L and any positive squared scale b. -/
theorem change_of_scale (L : Set Plane) (v : ℝ) {b : ℝ} (hb : 0 < b)
    (F : 𝓢(Plane, ℝ))
    (h : Minorant (scaled L (Real.sqrt b)) (π * (b*v/π)) F) :
    Minorant L v (rescale F (Real.sqrt b) (Real.sqrt_pos.mpr hb)) := by
  obtain ⟨hrad, hmin, hpos, hcon, hzero⟩ := h
  let a := Real.sqrt b
  have ha : 0 < a := Real.sqrt_pos.mpr hb
  have ha2 : a^2 = b := Real.sq_sqrt hb.le
  have eq (x : Plane) : -(π * (b*v/π)) * ‖a⁻¹ • x‖^2 = -v * ‖x‖^2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), mul_pow, inv_pow, ha2]
    have hpi := Real.pi_pos
    field_simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    apply hrad
    change ‖a⁻¹ • x‖ = ‖a⁻¹ • y‖
    rw [norm_smul, norm_smul, hxy]
  · intro x
    rw [rescale_apply, ← eq x]
    exact hmin _
  · intro w
    obtain ⟨r, hr, he⟩ := hpos (a • w)
    refine ⟨b*r, mul_nonneg hb.le hr, ?_⟩
    rw [ft_rescale, he, ha2, Complex.real_smul, Complex.ofReal_mul]
  · intro x hx hn
    rw [rescale_apply, ← eq x]
    exact hcon _ ⟨x, hx, rfl⟩ (smul_ne_zero (inv_ne_zero ha.ne') hn)
  · intro w hw hn
    rw [ft_rescale, hzero _ ((dual_rescale L ha w).mpr hw) (smul_ne_zero ha.ne' hn),
      smul_zero]

theorem gm_of_unit_density (L : Set Plane) {b : ℝ} (hb : 0 < b)
    (given : ∀ α : ℝ, 0 < α → ∃ F, Minorant (scaled L (Real.sqrt b)) (π * α) F) :
    ∀ v : ℝ, 0 < v → ∃ f, Minorant L v f := by
  intro v hv
  obtain ⟨F, h⟩ := given (b*v/π) (div_pos (mul_pos hb hv) Real.pi_pos)
  exact ⟨_, change_of_scale L v hb F h⟩

/-- Lemma 48.4(a) with actual Fourier notation and both contacts. The
enumerations X, Y send the zero index to zero and cover the respective
sets. Poisson summation and summability are given explicitly. -/
theorem sharp_fourier {ι κ : Type*} [Zero ι] [Zero κ]
    (X : ι → Plane) (Y : κ → Plane) (L : Set Plane)
    (X0 : ∀ i, X i = 0 ↔ i = 0) (Y0 : ∀ j, Y j = 0 ↔ j = 0)
    (LX : Set.range X = L) (LY : Set.range Y = dual L)
    {b : ℝ} (hb : 0 < b) (v : ℝ) (F : 𝓢(Plane, ℝ))
    (hmin : ∀ x, F x ≤ Real.exp (-v * ‖x‖^2))
    (hpos : ∀ w, ∃ r : ℝ, 0 ≤ r ∧ ft F w = (r : ℂ))
    (hf : Summable (fun i => F (X i)))
    (hg : Summable (fun i => Real.exp (-v * ‖X i‖^2)))
    (hF : Summable (fun j => (ft F (Y j)).re))
    (poisson : (∑' j, (ft F (Y j)).re) / b = ∑' i, F (X i)) :
    let Θ := ∑' i, Real.exp (-v * ‖X i‖^2)
    (ft F 0).re / b - F 0 ≤ Θ - 1 ∧
    ((ft F 0).re / b - F 0 = Θ - 1 ↔
      (∀ x ∈ L, x ≠ 0 → F x = Real.exp (-v * ‖x‖^2)) ∧
      (∀ w ∈ dual L, w ≠ 0 → ft F w = 0)) := by
  have x0 := (X0 0).mpr rfl
  have y0 := (Y0 0).mpr rfl
  have nn (j) : 0 ≤ (ft F (Y j)).re := by
    obtain ⟨r, hr, hw⟩ := hpos (Y j)
    simpa [hw] using hr
  obtain ⟨h, he⟩ := sharp_iff_contacts _ _ _ hb hf hg hF (by simp [x0])
    (fun i => hmin (X i)) nn poisson
  rw [x0, y0] at h he
  refine ⟨h, he.trans ?_⟩
  constructor
  · rintro ⟨h1,h2⟩
    constructor
    · intro x hx hx0
      rw [← LX] at hx
      obtain ⟨i, rfl⟩ := hx
      exact h1 i (mt (X0 i).mpr hx0)
    · intro w hw hw0
      rw [← LY] at hw
      obtain ⟨j, rfl⟩ := hw
      have hr := h2 j (mt (Y0 j).mpr hw0)
      obtain ⟨r, _, e⟩ := hpos (Y j)
      rw [e, Complex.ofReal_re] at hr
      rw [e, hr, Complex.ofReal_zero]
  · rintro ⟨h1,h2⟩
    constructor
    · intro i hi
      exact h1 _ (LX ▸ Set.mem_range_self i) (mt (X0 i).mp hi)
    · intro j hj
      rw [h2 (Y j) (LY ▸ Set.mem_range_self j) (mt (Y0 j).mp hj), Complex.zero_re]

/-! ## Lemma 48.1, the triangular lattice tensor identity

The integer pair (m,n) is sent to (m+n/2, √3 n/2). The origin has zero
contribution to every quadratic sum. We prove the contracted identity for
arbitrary coefficients and convergent unordered sums. Interchange of the
derivative with the full series is outside this argument.
-/
namespace Triangular

abbrev Index := ℤ × ℤ

def x (p : Index) : ℝ := p.1 + (p.2 : ℝ) / 2
def y (p : Index) : ℝ := Real.sqrt 3 * (p.2 : ℝ) / 2
def sq (p : Index) : ℝ := x p ^ 2 + y p ^ 2

def rotate : Equiv Index Index where
  toFun p := (-p.2, p.1+p.2)
  invFun p := (p.1+p.2, -p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

theorem sq_rotate (p : Index) : sq (rotate p) = sq p := by
  change sq (-p.2,p.1+p.2) = sq p
  simp [sq, x, y]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

def term (g : ℝ → ℝ) (a b c : ℝ) (p : Index) : ℝ :=
  g (Real.sqrt (sq p)) * (a * x p ^ 2 + b * x p * y p + c * y p ^ 2)

theorem orbit (g : ℝ → ℝ) (a b c : ℝ) (p : Index) :
    term g a b c p + term g a b c (rotate p) + term g a b c (rotate (rotate p)) =
      (3 * (a+c) / 2) * (g (Real.sqrt (sq p)) * sq p) := by
  unfold term
  simp only [sq_rotate]
  generalize g (Real.sqrt (sq p)) = w
  change w * _ + w * (a * x (-p.2,p.1+p.2) ^ 2 + b * x (-p.2,p.1+p.2) * y (-p.2,p.1+p.2)
    + c * y (-p.2,p.1+p.2) ^ 2) + w * (a * x (-(p.1+p.2),-p.2+(p.1+p.2)) ^ 2
    + b * x (-(p.1+p.2),-p.2+(p.1+p.2)) * y (-(p.1+p.2),-p.2+(p.1+p.2))
    + c * y (-(p.1+p.2),-p.2+(p.1+p.2)) ^ 2) = _
  simp [x, y, sq]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

set_option maxHeartbeats 900000 in
/-- In a 2×2 contraction take a = C₁₁, b = C₁₂+C₂₁ and c = C₂₂.
The free choice of a,b,c gives all entries of the symmetric tensor. -/
theorem isotropy (g : ℝ → ℝ) (a b c : ℝ)
    (hs : Summable (term g a b c)) :
    (∑' p, term g a b c p) = (a+c) / 2 * ∑' p, g (Real.sqrt (sq p)) * sq p := by
  let R := rotate
  let T := term g a b c
  have h1 : Summable (fun p => T (R p)) := (R.summable_iff (f := T)).mpr hs
  have h2 : Summable (fun p => T (R (R p))) := (R.summable_iff (f := fun p => T (R p))).mpr h1
  have eq : (∑' p, (T p + T (R p) + T (R (R p)))) =
      ∑' p, 3 * (a+c) / 2 * (g (Real.sqrt (sq p)) * sq p) := by
    exact tsum_congr (orbit g a b c)
  have ht : Summable T := hs
  have hr : (∑' p, T (R (R p))) = (∑' p, T (R p)) := R.tsum_eq (fun p => T (R p))
  have hz : (∑' p, T (R p)) = (∑' p, T p) := R.tsum_eq T
  have hh : (∑' p, (T p + T (R p) + T (R (R p)))) =
      (∑' p, T p) + (∑' p, T (R p)) + (∑' p, T (R (R p))) :=
    ((ht.add h1).tsum_add h2).trans (congrArg (· + ∑' p, T (R (R p))) (ht.tsum_add h1))
  rw [hh, hr, hz, tsum_mul_left] at eq
  change (∑' p, T p) = _
  linarith only [eq]

end Triangular
end CrystalLean.Planar
end

