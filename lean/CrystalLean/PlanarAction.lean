module

public import CrystalLean.PlanarRotations
public import CrystalLean.Atomic
public import Mathlib.Algebra.Group.TransferInstance

@[expose] public section
/-!
# The planar action for pure jump paths

A rotation is a unit complex number with the angular distance. An orientation
is the sixth power of such a number, with angular distance divided by six.
The complex tensor is the inclusion of the second circle into ℂ.
-/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.PlanarAction
open CrystalLean.Faithfulness CrystalLean.Angular CrystalLean.Comparison
open CrystalLean.PlanarRotations CrystalLean.Jumps
open Filter Topology

@[ext] structure Phase (n : ℕ) where
  z : Circle

def forget (n : ℕ) : Phase n ≃ Circle := ⟨Phase.z, Phase.mk, fun _ => rfl, fun _ => rfl⟩
instance (n : ℕ) : CommGroup (Phase n) := (forget n).commGroup

lemma angle_zero (x : Circle) : angle2 x = 0 ↔ x = 1 := by
  constructor
  · intro h
    rw [angle2_eq_abs_arg, abs_eq_zero] at h
    rw [← Circle.exp_arg x, h, Circle.exp_zero]
  · rintro rfl
    simp [angle2]

lemma angle_inverse (x : Circle) : angle2 x⁻¹ = angle2 x := by
  rw [angle2, angle2, Circle.coe_inv_eq_conj, Complex.conj_re]

variable {n : ℕ} [NeZero n]

instance : MetricSpace (Phase n) where
  dist x y := angle2 (x.z⁻¹ * y.z) / n
  dist_self x := by simp [(angle_zero 1).mpr rfl]
  dist_comm x y := by rw [← angle_inverse, mul_inv_rev, inv_inv]
  dist_triangle x y z := by
    have h := planar_triangle (x.z⁻¹ * y.z) (y.z⁻¹ * z.z)
    rw [mul_assoc, mul_inv_cancel_left] at h
    rw [← add_div]
    exact div_le_div_of_nonneg_right h (Nat.cast_nonneg n)
  eq_of_dist_eq_zero {x y} h := by
    apply Phase.ext
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    exact inv_mul_eq_one.mp ((angle_zero _).mp ((div_eq_zero_iff.mp h).resolve_right hn))

theorem phase_dist (x y : Phase n) :
    dist x y = angle2 (x.z⁻¹ * y.z) / n := rfl

theorem bi : Bi (Phase n) := by
  have h (x y z : Phase n) : dist (x*y) (x*z) = dist y z := by
    change angle2 ((x.z * y.z)⁻¹ * (x.z * z.z)) / n = _
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    rfl
  exact ⟨h,fun x y z => by rw [mul_comm y x, mul_comm z x, h]⟩

theorem continuous_phase : Continuous (Phase.mk (n := n)) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h : Continuous fun y : Circle => angle2 (y⁻¹ * x) / n := by
    have hc : Continuous fun y : Circle => ((y⁻¹ * x : Circle) : ℂ) :=
      continuous_subtypeVal.comp (continuous_inv.mul continuous_const)
    exact (Real.continuous_arccos.comp (Complex.continuous_re.comp hc)).div_const _
  have ht := h.tendsto x
  simpa only [phase_dist,inv_mul_cancel, (angle_zero 1).mpr rfl, zero_div] using ht

instance : CompactSpace (Phase n) :=
  Function.Surjective.compactSpace continuous_phase (fun x => ⟨x.z, rfl⟩)

theorem complete : CompleteSpace (Phase n) := inferInstance

abbrev Spin := Phase 1
abbrev Orbit := Phase 6

def spin : SO2 ≃* Spin := multiplier.trans (forget 1).mulEquiv.symm

def lift6 (x : Circle) : Circle := Circle.exp ((x:ℂ).arg / 6)

theorem lift6_pow (x : Circle) : lift6 x ^ 6 = x := by
  rw [lift6, ← Circle.exp_natCast_mul]
  norm_num
  rw [show 6 * ((x:ℂ).arg/6) = (x:ℂ).arg by ring, Circle.exp_arg]

def project (q : SO2) : Orbit := ⟨(multiplier q)^6⟩
def T (x : Orbit) : ℂ := x.z

theorem project_surjective : Function.Surjective project := by
  intro x
  refine ⟨multiplier.symm (lift6 x.z), Phase.ext ?_⟩
  simp [project, lift6_pow]

theorem T_project (q : SO2) : T (project q) = tensor q := rfl

theorem spin_dist (q r : SO2) : dist (spin q) (spin r) = angle (q⁻¹ * r) := by
  rw [phase_dist, angle_eq, map_mul, map_inv]
  change angle2 ((multiplier q)⁻¹ * multiplier r) / ((1:ℕ):ℝ) = _
  simp

theorem project_dist (q r : SO2) : dist (project q) (project r) = dG q r := by
  rw [phase_dist, dG_formula, angle_eq, map_pow, map_mul, map_inv, mul_pow, inv_pow]
  simp [project]

instance : MulAction Spin Orbit where
  smul g x := ⟨g.z ^ 6 * x.z⟩
  one_smul x := by
    apply Phase.ext
    change (1 : Circle)^6 * x.z = x.z
    simp
  mul_smul g h x := by
    apply Phase.ext
    change (g.z * h.z) ^ 6 * x.z = g.z ^ 6 * (h.z ^ 6 * x.z)
    rw [mul_pow, mul_assoc]

theorem spin_project (q r : SO2) : spin q • project r = project (q*r) := by
  apply Phase.ext
  change multiplier q ^ 6 * multiplier r ^ 6 = multiplier (q*r) ^ 6
  rw [map_mul, mul_pow]

theorem isometric (g : Spin) (u v : Orbit) :
    dist (g • u) (g • v) = dist u v := bi.left ⟨g.z ^ 6⟩ u v


theorem same_class (q r : SO2) :
    project q = project r ↔ ∃ g : SO2, triangular g ∧ r = q * g := by
  rw [← faithfulness, ← T_project, ← T_project]
  exact ⟨fun h => congrArg T h, fun h => Phase.ext (Circle.ext h)⟩

theorem distance_comparison (x y : Orbit) :
    12 / Real.pi * dist x y ≤ ‖T x - T y‖ ∧ ‖T x - T y‖ ≤ 6 * dist x y := by
  obtain ⟨q,rfl⟩ := project_surjective x
  obtain ⟨r,rfl⟩ := project_surjective y
  rw [project_dist, T_project, T_project]
  exact comparison q r

theorem comparison_bound (x y : Orbit) :
    dist x y ≤ Real.pi / 12 * ‖T y - T x‖ := by
  rw [norm_sub_rev]
  have h := (distance_comparison x y).1
  have hp := Real.pi_pos
  field_simp at h ⊢
  linarith only [h]

theorem connect (x y : Orbit) :
    ∃ g : Spin, g • x = y ∧ dist 1 g = dist x y := by
  obtain ⟨q,rfl⟩ := project_surjective x
  obtain ⟨r,rfl⟩ := project_surjective y
  obtain ⟨w,_,hwe,hwa⟩ := PlanarRotations.connecting q r
  refine ⟨spin w, ?_, ?_⟩
  · rw [spin_project]
    exact (same_class _ _).mpr ((faithfulness _ _).mp hwe)
  · rw [← map_one spin, spin_dist, inv_one, one_mul, project_dist, hwa]

theorem contraction (x : Orbit) (g h : Spin) : dist (g • x) (h • x) ≤ dist g h := by
  obtain ⟨r,rfl⟩ := project_surjective x
  obtain ⟨p,rfl⟩ := spin.surjective g
  obtain ⟨q,rfl⟩ := spin.surjective h
  rw [spin_project, spin_project, project_dist]
  have hid : triangular 1 := (triangular_iff _).mpr (by
    rw [← triangular_stabilizer, map_one, one_pow])
  apply ((dG_min _ _).2 _ hid).trans
  rw [mul_one, ← spin_dist, map_mul, map_mul, bi.right]

theorem orbit_bound (x : Orbit) (g : Spin) : dist x (g • x) ≤ dist 1 g := by
  simpa only [one_smul] using contraction x 1 g

theorem continuous_action (x : Orbit) : Continuous fun g : Spin => g • x := by
  have h : LipschitzWith 1 (fun g : Spin => g • x) :=
    LipschitzWith.of_dist_le_mul fun g h => by simpa using contraction x g h
  exact h.continuous

theorem stabilizer_eq (x : Orbit) : {g : Spin | g • x = x} = {g | G2 g.z} := by
  ext g
  change g • x = x ↔ G2 g.z
  rw [← triangular_stabilizer]
  constructor
  · intro h
    have he : g.z ^ 6 * x.z = x.z := congrArg Phase.z h
    exact mul_right_cancel (he.trans (one_mul _).symm)
  · intro h
    apply Phase.ext
    change g.z ^ 6 * x.z = x.z
    rw [h, one_mul]


/-! ## Compact orbit and coset distance -/

def phaseHomeomorph : Circle ≃ₜ Phase n :=
  Continuous.homeoOfEquivCompactToT2 (f := (forget n).symm) continuous_phase

theorem tensor_embedding : IsClosedEmbedding T := by
  have hc : Continuous T := continuous_subtypeVal.comp (phaseHomeomorph (n := 6)).symm.continuous
  exact hc.isClosedEmbedding fun _ _ h => Phase.ext (Circle.ext h)

theorem compact_tensor_orbit : IsCompact (Set.range tensor) := by
  have he : Set.range tensor = Set.range T := by
    ext z
    constructor
    · rintro ⟨q,rfl⟩
      exact ⟨project q, T_project q⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨q,rfl⟩ := project_surjective x
      exact ⟨q,(T_project q).symm⟩
  rw [he]
  exact isCompact_range tensor_embedding.continuous

theorem left_invariant (q r s : SO2) : dG (s*q) (s*r) = dG q r := by
  rw [← project_dist, ← project_dist q r, ← spin_project, ← spin_project, isometric]

/-- This setoid has precisely the coset relation QG₂ = Q'G₂ of §2. -/
def classes : Setoid SO2 := Setoid.ker project

theorem classes_iff (q r : SO2) :
    classes.r q r ↔ ∃ g : SO2, triangular g ∧ r = q * g := same_class q r

def classMap : Quotient classes → Orbit := Quotient.lift project (fun _ _ h => h)

theorem classMap_bijective : Function.Bijective classMap := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | _ q =>
      induction y using Quotient.inductionOn with
      | _ r => exact fun h => Quotient.sound h
  · intro x
    obtain ⟨q, rfl⟩ := project_surjective x
    exact ⟨Quotient.mk classes q, rfl⟩

def cosetEquiv : Quotient classes ≃ Orbit := Equiv.ofBijective classMap classMap_bijective

theorem coset_dist (q r : SO2) :
    dist (cosetEquiv (Quotient.mk classes q)) (cosetEquiv (Quotient.mk classes r)) =
      dG q r := project_dist q r

/-- Joint continuity from the separate distance bounds. -/
private theorem continuous_pair {A B C : Type*} [MetricSpace A] [MetricSpace B] [MetricSpace C]
    (f : A → B → C) (left : ∀ a b x, dist (f a x) (f b x) ≤ dist a b)
    (right : ∀ a x y, dist (f a x) (f a y) ≤ dist x y) :
    Continuous fun p : A × B => f p.1 p.2 := by
  have h : LipschitzWith 2 (fun p : A × B => f p.1 p.2) := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    simp only [Prod.dist_eq, NNReal.coe_ofNat, two_mul]
    exact (dist_triangle _ (f q.1 p.2) _).trans
      (add_le_add ((left _ _ _).trans (le_max_left _ _))
        ((right _ _ _).trans (le_max_right _ _)))
  exact h.continuous

instance : IsTopologicalGroup (Phase n) where
  continuous_mul := continuous_pair (· * ·) (fun _ _ _ => (bi.right _ _ _).le)
    (fun _ _ _ => (bi.left _ _ _).le)
  continuous_inv := by
    have h : LipschitzWith 1 (fun p : Phase n => p⁻¹) := by
      refine LipschitzWith.of_dist_le_mul fun p q => ?_
      have e := bi.left p p⁻¹ q⁻¹
      rw [mul_inv_cancel, ← bi.right q 1 (p*q⁻¹), one_mul, inv_mul_cancel_right,
        dist_comm q p] at e
      simpa using e.ge
    exact h.continuous

instance : ContinuousSMul Spin Orbit where
  continuous_smul := continuous_pair (· • ·) (fun g h x => contraction x g h)
    (fun g x y => (isometric g x y).le)

/-! ## Atomic path and loop law in the parallel chart -/

variable {ι : Type*} [LinearOrder ι]

def diff (pre post : ι → Orbit) (i : ι) : ℂ := T (post i) - T (pre i)
def turn (pre post : ι → Orbit) (i : ι) : Spin := (connect (pre i) (post i)).choose

omit [LinearOrder ι] in
theorem turn_spec (pre post : ι → Orbit) (i : ι) :
    turn pre post i • pre i = post i ∧
    cost (turn pre post) i = dist (pre i) (post i) :=
  (connect (pre i) (post i)).choose_spec

/-- The analytic input consists of the trace expansion up to each open cut
and at the final endpoint, with summable variation. -/
structure Traces (x y : Orbit) (pre post : ι → Orbit) : Prop where
  summable : Summable fun i => ‖diff pre post i‖
  before : ∀ i, T (pre i) = T x + partialSum (diff pre post) (Set.Iio i)
  finish : T y = T x + partialSum (diff pre post) Set.univ

variable {x y : Orbit} {pre post : ι → Orbit}

theorem Traces.after (h : Traces x y pre post) (i : ι) :
    T (post i) = T x + partialSum (diff pre post) (Set.Iic i) := by
  have ht : Summable (diff pre post) := .of_norm_bounded h.summable fun _ => le_rfl
  have hs : partialSum (diff pre post) (Set.Iic i) =
      partialSum (diff pre post) (Set.Iio i) + diff pre post i := by
    rw [← sub_eq_iff_eq_add']
    unfold partialSum
    rw [← (ht.indicator (Set.Iic i)).tsum_sub (ht.indicator (Set.Iio i)), tsum_eq_single i]
    · simp
    · intro j hj
      rcases lt_or_gt_of_ne hj with h' | h'
      · simp [h', h'.le]
      · simp [not_le.mpr h', not_lt.mpr h'.le]
  rw [hs, ← add_assoc, ← h.before, diff]
  abel

/-- Any choice of exact connecting rotations gives the same estimates. -/
theorem Traces.atomic_of (h : Traces x y pre post) (W : ι → Spin)
    (hw : ∀ i, W i • pre i = post i ∧ cost W i = dist (pre i) (post i)) :
    Atomic W T x y (diff pre post) pre (Real.pi / 12) where
  summable := h.summable
  factor := by positivity
  comparison := comparison_bound
  action := isometric
  exactAngle i := by rw [(hw i).1, (hw i).2]
  increments i := by rw [(hw i).1]; rfl
  before := h.before
  after i := by rw [(hw i).1, h.after]
  finish := h.finish

theorem Traces.atomic (h : Traces x y pre post) :
    Atomic (turn pre post) T x y (diff pre post) pre (Real.pi / 12) :=
  h.atomic_of _ (turn_spec pre post)

theorem Traces.path_of (h : Traces x y pre post) (W : ι → Spin)
    (hw : ∀ i, W i • pre i = post i ∧ cost W i = dist (pre i) (post i)) :
    Summable (fun i => dist (pre i) (post i)) ∧
    ∃ p : Spin, Tendsto (net W) atTop (𝓝 p) ∧
      p • x = y ∧ dist 1 p ≤ ∑' i, dist (pre i) (post i) ∧
      dist x y ≤ ∑' i, dist (pre i) (post i) := by
  have e : cost W = fun i => dist (pre i) (post i) := funext fun i => (hw i).2
  rw [← e]
  exact (h.atomic_of W hw).path bi (continuous_action x) (orbit_bound x)

theorem Traces.path (h : Traces x y pre post) :
    Summable (fun i => dist (pre i) (post i)) ∧
    ∃ p : Spin, Tendsto (net (turn pre post)) atTop (𝓝 p) ∧
      p • x = y ∧ dist 1 p ≤ ∑' i, dist (pre i) (post i) ∧
      dist x y ≤ ∑' i, dist (pre i) (post i) := by
  exact h.path_of _ (turn_spec pre post)

theorem Traces.loop_law {H : Spin} (h : Traces x (H⁻¹ • x) pre post) :
    ∃ p : Spin, Tendsto (net (turn pre post)) atTop (𝓝 p) ∧ (H*p) • x = x ∧
      Metric.infDist H {g : Spin | G2 g.z} ≤ dist 1 p ∧
      dist 1 p ≤ ∑' i, dist (pre i) (post i) := by
  have e : cost (turn pre post) = fun i => dist (pre i) (post i) :=
    funext fun i => (turn_spec pre post i).2
  rw [← e, ← stabilizer_eq x]
  exact h.atomic.loop_law bi (continuous_action x)

/-- A connecting rotation attains the distance from any holonomy to
the stabilizer, and this is also the displacement of any orientation. -/
theorem stabilizer_distance (H : Spin) (x : Orbit) :
    Metric.infDist H {g : Spin | G2 g.z} = dist (H • x) x := by
  rw [← stabilizer_eq x]
  obtain ⟨p,hp,he⟩ := connect (H • x) x
  have hfix : p * H ∈ {g : Spin | g • x = x} := by
    change (p * H) • x = x
    rw [mul_smul, hp]
  apply le_antisymm
  · apply (Metric.infDist_le_dist_of_mem hfix).trans
    have hb := bi.right H 1 p
    rw [one_mul] at hb
    exact (hb.trans he).le
  · rw [Metric.le_infDist ⟨_,hfix⟩]
    intro g hg
    have e := contraction x H g
    rw [show g • x = x from hg] at e
    exact e

theorem matrix_distance (H Q : SO2) :
    Metric.infDist (spin H) {g : Spin | G2 g.z} = distanceToConjugate H Q := by
  rw [stabilizer_distance _ (project 1), spin_project, mul_one, project_dist]
  exact (conjugate_minimum H Q).csInf_eq.symm

/-- The holonomy inequality for the original special orthogonal matrices.
The ordered limit is taken in their angular metric. -/
theorem Traces.matrix_loop (H Q : SO2)
    (h : Traces (project Q) ((spin H)⁻¹ • project Q) pre post) :
    ∃ P : SO2, Tendsto (net (turn pre post)) atTop (𝓝 (spin P)) ∧
      triangular (H*P) ∧ distanceToConjugate H Q ≤ angle P ∧
      angle P ≤ ∑' i, dist (pre i) (post i) := by
  obtain ⟨p,hp,hfix,hlo,hup⟩ := h.loop_law
  obtain ⟨P,rfl⟩ := spin.surjective p
  have he : dist 1 (spin P) = angle P := by
    rw [← map_one spin, spin_dist, inv_one, one_mul]
  rw [he,matrix_distance H Q] at hlo
  rw [he] at hup
  refine ⟨P,hp,?_,hlo,hup⟩
  rw [triangular_iff]
  have hm : spin H * spin P ∈ {g : Spin | g • project Q = project Q} := hfix
  rw [stabilizer_eq, ← map_mul] at hm
  exact hm

/-! ## Planar versions of the path and loop conclusions -/
omit [LinearOrder ι] in
theorem connectors (pre post : ι → Orbit) :
    ∃ W : ι → Spin, ∀ i, W i • pre i = post i ∧ dist 1 (W i) = dist (pre i) (post i) :=
  ⟨turn pre post, turn_spec pre post⟩

theorem jump_path (t : Traces x y pre post) (W : ι → Spin)
    (w : ∀ i, W i • pre i = post i ∧ dist 1 (W i) = dist (pre i) (post i)) :
    Summable (fun i => dist (pre i) (post i)) ∧
    ∃ P : Spin, Tendsto (net W) atTop (𝓝 P) ∧ P • x = y ∧
      angle2 P.z ≤ ∑' i, dist (pre i) (post i) ∧
      dist x y ≤ ∑' i, dist (pre i) (post i) := by
  obtain ⟨hs,P,hp,ht,ha,hd⟩ := t.path_of W w
  refine ⟨hs,P,hp,ht,?_,hd⟩
  change angle2 ((1:Circle)⁻¹ * P.z) / ((1:ℕ):ℝ) ≤ _ at ha
  simpa using ha

theorem loop (H Q : SO2) (t : Traces (project Q) ((spin H)⁻¹ • project Q) pre post) :
    ∃ (W : ι → Spin) (P : SO2),
      (∀ i, W i • pre i = post i ∧ dist 1 (W i) = dist (pre i) (post i)) ∧
      Tendsto (net W) atTop (𝓝 (spin P)) ∧
      triangular (H*P) ∧ distanceToConjugate H Q ≤ angle P ∧
      angle P ≤ ∑' i, dist (pre i) (post i) := by
  obtain ⟨P,h⟩ := Traces.matrix_loop H Q t
  exact ⟨turn pre post,P,turn_spec pre post,h⟩

end CrystalLean.PlanarAction
end
