module

public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Order.Filter.ENNReal
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Tactic.Linarith

@[expose] public section
/-!
§23. Variational comparisons and the diagonal argument for Theorem B.
Use extended reals for the signed particle excess and nonnegative
extended reals for interface costs. Empty infima are ∞. The hypotheses are quantified over fields and
sequences, with no uniform rate in the choice of smooth domain.
-/
set_option autoImplicit false
namespace CrystalLean.Relaxation
open MeasureTheory Topology Filter
open scoped ENNReal
noncomputable section

variable {F Y : Type*} [MeasurableSpace Y]

def infEnergy (μ : F → Measure Y) (f : F → Y → ℝ≥0∞) :=
  ⨅ u, ∫⁻ y, f u y ∂(μ u)

/-- §23, comparison after integration and infimisation. Both inequalities
    follow by substituting the lower and upper density bounds separately. -/
theorem inf_lower (μ : F → Measure Y) (f g : F → Y → ℝ≥0∞)
    {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞)
    (h : ∀ u, ∀ᵐ y ∂(μ u), c * f u y ≤ g u y) :
    c * infEnergy μ f ≤ infEnergy μ g := by
  unfold infEnergy
  rw [ENNReal.mul_iInf_of_ne hc hc']
  apply iInf_mono
  intro i
  rw [← lintegral_const_mul' c _ hc']
  exact lintegral_mono_ae (h i)

theorem inf_upper (μ : F → Measure Y) (f g : F → Y → ℝ≥0∞)
    {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞)
    (h : ∀ u, ∀ᵐ y ∂(μ u), g u y ≤ c * f u y) :
    infEnergy μ g ≤ c * infEnergy μ f := by
  unfold infEnergy
  rw [ENNReal.mul_iInf_of_ne hc hc']
  apply iInf_mono
  intro i
  rw [← lintegral_const_mul' c _ hc']
  exact lintegral_mono_ae (h i)

theorem zero_iff {f g c C : ℝ≥0∞} (hc : c ≠ 0)
    (lo : c*f ≤ g) (hi : g ≤ C*f) : g = 0 ↔ f = 0 := by
  constructor
  · intro h
    rw [h] at lo
    exact (mul_eq_zero.mp (le_antisymm lo bot_le)).resolve_left hc
  · intro h
    rw [h,mul_zero] at hi
    exact le_antisymm hi bot_le

variable {X : Type*} [MetricSpace X]
def Approaches (A : Set X) (p : X) :=
  {u : ℕ → X // (∀ i, u i ∈ A) ∧ Tendsto u atTop (𝓝 p)}

def relaxed (A : Set X) (p : X) (I : X → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ u : Approaches A p, liminf (fun i => I (u.val i)) atTop

def lower (A : Set X) (p : X) (D : ℕ → X → EReal) : EReal :=
  ⨅ u : Approaches A p, liminf (fun i => D i (u.val i)) atTop

def upper (A : Set X) (p : X) (D : ℕ → X → EReal) : EReal :=
  ⨅ u : Approaches A p, limsup (fun i => D i (u.val i)) atTop

variable {A B : Set X} {p : X} {D : ℕ → X → EReal} {f g : X → ℝ≥0∞}

theorem lower_le_upper (incl : B ⊆ A) (p : X) (D : ℕ → X → EReal) :
    lower A p D ≤ upper B p D := by
  apply le_iInf
  intro u
  let v : Approaches A p := ⟨u.val,fun i => incl (u.property.1 i),u.property.2⟩
  exact (iInf_le (fun w : Approaches A p => liminf (fun i => D i (w.val i)) atTop) v).trans
    liminf_le_limsup

theorem relaxed_comparison (p : X) {c C : ℝ≥0∞} (c0 : c ≠ 0) (ct : c ≠ ∞)
    (C0 : C ≠ 0) (Ct : C ≠ ∞) (cmp : ∀ x ∈ A, c*f x ≤ g x ∧ g x ≤ C*f x) :
    c * relaxed A p f ≤ relaxed A p g ∧ relaxed A p g ≤ C * relaxed A p f := by
  unfold relaxed
  rw [ENNReal.mul_iInf_of_ne c0 ct, ENNReal.mul_iInf_of_ne C0 Ct]
  constructor
  · apply iInf_mono
    intro u
    rw [← ENNReal.liminf_const_mul_of_ne_zero_of_ne_top c0 ct]
    exact liminf_le_liminf (Eventually.of_forall fun i => (cmp _ (u.property.1 i)).1)
  · apply iInf_mono
    intro u
    rw [← ENNReal.liminf_const_mul_of_ne_zero_of_ne_top C0 Ct]
    exact liminf_le_liminf (Eventually.of_forall fun i => (cmp _ (u.property.1 i)).2)

/-- For each row an eventual property suffices to choose a slowly
    diverging row index that still has the property in every late column. -/
theorem slow_diagonal (P : ℕ → ℕ → Prop) (row : ∀ j, ∀ᶠ n in atTop, P j n) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ᶠ n in atTop, P (k n) n := by
  classical
  let k := fun n => Nat.findGreatest (fun j => P j n) n
  refine ⟨k, tendsto_atTop.2 ?_, ?_⟩
  · intro j
    filter_upwards [eventually_ge_atTop j,row j] with n h hj
    exact Nat.le_findGreatest h hj
  · filter_upwards [row 0] with n hn
    exact Nat.findGreatest_spec (P := fun j => P j n) (Nat.zero_le n) hn

theorem choose_near {u : ℕ → X} (hu : Tendsto u atTop (𝓝 p))
    {h : ℕ → EReal} {b : EReal} (hb : liminf h atTop < b)
    (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ j ≥ m, dist (u j) p < ε ∧ h j < b := by
  have freq : ∃ᶠ j in atTop, h j < b := frequently_lt_of_liminf_lt (h := hb)
  obtain ⟨j,hh,hd,hm⟩ := (freq.and_eventually
    ((Metric.tendsto_nhds.mp hu ε hε).and (eventually_ge_atTop m))).exists
  exact ⟨j,hm,hd,hh⟩

def eps (m : ℕ) : ℝ := 1 / ((m:ℝ)+1)
theorem eps_pos (m : ℕ) : 0 < eps m := by unfold eps; positivity
theorem eps_lim : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem tendsto_of_eps {u : ℕ → X} (h : ∀ m, dist (u m) p < eps m) :
    Tendsto u atTop (𝓝 p) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eps_lim.eventually (gt_mem_nhds hε)] with m hm using (h m).trans hm

theorem le_coe_inf {α : Sort*} (a : EReal) (u : α → ℝ≥0∞)
    (h : ∀ i, a ≤ (u i : EReal)) : a ≤ ((⨅ i, u i : ℝ≥0∞) : EReal) := by
  have he : a.toENNReal ≤ ⨅ i, u i := by
    apply le_iInf
    intro i
    simpa using EReal.toENNReal_le_toENNReal (h i)
  exact le_trans (by rw [EReal.coe_toENNReal_eq_max]; exact le_max_right _ _)
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr he)

theorem liminf_cast (u : ℕ → ℝ≥0∞) :
    liminf (fun i => (u i : EReal)) atTop ≤ ((liminf u atTop : ℝ≥0∞) : EReal) := by
  rw [liminf_eq_iSup_iInf_of_nat, liminf_eq_iSup_iInf_of_nat]
  apply iSup_le
  intro n
  refine le_trans ?_ (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (le_iSup _ n))
  apply le_coe_inf
  intro i
  apply le_coe_inf
  intro hi
  exact (iInf_le _ i).trans (iInf_le _ hi)

/-- Main diagonal inequality in B3, without a uniform convergence rate. -/
theorem upper_le_relaxed (p : X) (fixed : ∀ x ∈ B, Tendsto (fun n => D n x) atTop (𝓝 (f x : EReal))) :
    upper B p D ≤ (relaxed B p f : EReal) := by
  apply le_coe_inf
  intro u
  refine le_trans ?_ (liminf_cast (fun i => f (u.val i)))
  by_contra! h
  obtain ⟨t,ht,lt⟩ := exists_between h
  choose j hj using fun m => choose_near u.property.2 ht m _ (eps_pos m)
  let v := fun m => u.val (j m)
  have hv : Tendsto v atTop (𝓝 p) := tendsto_of_eps fun m => (hj m).2.1
  have row : ∀ m, ∀ᶠ n in atTop, D n (v m) < t :=
    fun m => (fixed _ (u.property.1 (j m))).eventually (gt_mem_nhds (hj m).2.2)
  obtain ⟨k,hk,good⟩ := slow_diagonal (fun m n => D n (v m) < t) row
  let w : Approaches B p := ⟨v ∘ k,fun _ => u.property.1 _,hv.comp hk⟩
  have hx : limsup (fun n => D n (w.val n)) atTop ≤ t :=
    limsup_le_of_le (h := good.mono fun _ h' => h'.le)
  exact lt.not_ge ((iInf_le (fun z : Approaches B p =>
    limsup (fun n => D n (z.val n)) atTop) w).trans hx)

/-- A zero lower relaxation yields an actual vanishing sequence with
    particle counts tending to infinity. -/
theorem extract_zero
    (nonneg : ∀ (k : ℕ → ℕ) (v : ℕ → X), Tendsto k atTop atTop → (∀ m, v m ∈ A) →
      Tendsto v atTop (𝓝 p) → 0 ≤ liminf (fun m => D (k m) (v m)) atTop)
    (h : lower A p D = 0) :
    ∃ (k : ℕ → ℕ) (v : ℕ → X), Tendsto k atTop atTop ∧
      (∀ m, v m ∈ A) ∧ Tendsto v atTop (𝓝 p) ∧ Tendsto (fun m => D (k m) (v m)) atTop (𝓝 0) := by
  have small (m : ℕ) : ∃ u : Approaches A p,
      liminf (fun n => D n (u.val n)) atTop < (eps m : EReal) := by
    apply iInf_lt_iff.mp
    change lower A p D < _
    rw [h]
    exact EReal.coe_pos.mpr (eps_pos m)
  choose u hu using small
  choose k hk using fun m => choose_near (u m).property.2 (hu m) m _ (eps_pos m)
  let v := fun m => (u m).val (k m)
  refine ⟨k,v,tendsto_atTop_mono (fun m => (hk m).1) tendsto_id,
    fun m => (u m).property.1 _,tendsto_of_eps (fun m => (hk m).2.1),?_⟩
  have up := EReal.tendsto_coe.mpr eps_lim
  rw [EReal.coe_zero] at up
  refine tendsto_of_le_liminf_of_limsup_le (nonneg k v (tendsto_atTop_mono
    (fun m => (hk m).1) tendsto_id) (fun m => (u m).property.1 _)
    (tendsto_of_eps (fun m => (hk m).2.1))) ?_
  exact (limsup_le_limsup (Eventually.of_forall fun m => (hk m).2.2.le)).trans_eq up.limsup_eq

/-- B3 with the geometric and particle inputs explicit. The two uniform
    comparisons are imposed on fixed smooth domains in B alone.
    There is no lower comparison of lower A p D by the relaxed geometric
    cost at positive values. -/
theorem moving_shells {c C : ℝ≥0∞} {Compatible : Prop}
    (incl : B ⊆ A)
    (c0 : c ≠ 0) (ct : c ≠ ∞) (C0 : C ≠ 0) (Ct : C ≠ ∞)
    (cmp : ∀ x ∈ B, c*f x ≤ g x ∧ g x ≤ C*f x)
    (geom : relaxed B p f = 0 ↔ Compatible)
    (fixed : ∀ x ∈ B, Tendsto (fun n => D n x) atTop (𝓝 (g x : EReal)))
    (nonneg : ∀ (k : ℕ → ℕ) (v : ℕ → X), Tendsto k atTop atTop → (∀ m, v m ∈ A) →
      Tendsto v atTop (𝓝 p) → 0 ≤ liminf (fun m => D (k m) (v m)) atTop)
    (rigid : ∀ (k : ℕ → ℕ) (v : ℕ → X), Tendsto k atTop atTop → (∀ m, v m ∈ A) →
      Tendsto v atTop (𝓝 p) → Tendsto (fun m => D (k m) (v m)) atTop (𝓝 0) → Compatible) :
    0 ≤ lower A p D ∧ lower A p D ≤ upper B p D ∧ upper B p D ≤ (relaxed B p g : EReal) ∧
    c * relaxed B p f ≤ relaxed B p g ∧ relaxed B p g ≤ C * relaxed B p f ∧
    (lower A p D = 0 ↔ Compatible) ∧ (upper B p D = 0 ↔ Compatible) ∧
    (relaxed B p g = 0 ↔ Compatible) ∧ (relaxed B p f = 0 ↔ Compatible) := by
  have lo : 0 ≤ lower A p D := le_iInf fun u =>
    nonneg id u.val tendsto_id u.property.1 u.property.2
  have mid := lower_le_upper incl p D
  have hi := upper_le_relaxed p fixed
  obtain ⟨a,b⟩ := relaxed_comparison p c0 ct C0 Ct cmp
  have ig := (zero_iff c0 a b).trans geom
  have nec : lower A p D = 0 → Compatible := by
    intro h
    obtain ⟨k,v,hk,hA,hv,z⟩ := extract_zero nonneg h
    exact rigid k v hk hA hv z
  have suff : Compatible → upper B p D = 0 := by
    intro h
    rw [ig.mpr h, EReal.coe_ennreal_zero] at hi
    exact le_antisymm hi (lo.trans mid)
  have down : upper B p D = 0 → lower A p D = 0 :=
    fun h => le_antisymm (mid.trans_eq h) lo
  exact ⟨lo,mid,hi,a,b,⟨nec,down ∘ suff⟩,⟨nec ∘ down,suff⟩,ig,geom⟩

end
end CrystalLean.Relaxation
