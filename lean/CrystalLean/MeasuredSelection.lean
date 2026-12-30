module
public import CrystalLean.VolumeFloor
public import CrystalLean.ShellSelectionLimit
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
open Classification Classification.Polytope Relaxation

/-! # Theorems B3 and B4, implications for the measured families

These are conditional reductions. S stands for the admissible smooth
shells, f for the geometric cost and g for the fixed-shell particle limit.
Only recovery on the listed shapes is used in B3. For B4 the single
cube recovery suffices. The moving input is stated using actual compatible
polytopes, independent of the classification and optimisation theorems. -/

abbrev CompatibleBody (K : Body) := CompatiblePolytope (K : Set V)

structure FixedComparison (A v s : ℝ) (S : Set Body) (f g : Body → ℝ≥0∞)
    (c C : ℝ≥0∞) : Prop where
  incl : S ⊆ {K | admissible A v K}
  c0 : c ≠ 0
  ct : c ≠ ∞
  C0 : C ≠ 0
  Ct : C ≠ ∞
  cmp : ∀ K ∈ S, c*f K ≤ g K ∧ g K ≤ C*f K
  fixed : ∀ K ∈ S, Tendsto (fun n => D A s n K) atTop (𝓝 (g K : EReal))

variable {A v s : ℝ} {S : Set Body} {f g : Body → ℝ≥0∞} {c C : ℝ≥0∞} {K : Body}

theorem FixedComparison.upper_zero (F : FixedComparison A v s S f g c C)
    (h : relaxed S K f = 0) : upper S K (D A s) ≤ 0 := by
  have hh := (relaxed_comparison K F.c0 F.ct F.C0 F.Ct F.cmp).2
  rw [h,mul_zero] at hh
  have e := le_antisymm hh bot_le
  simpa only [e,EReal.coe_ennreal_zero] using upper_le_relaxed K F.fixed

theorem b3_from_recovery (hv : 0 < v) (F : FixedComparison A v s S f g c C)
    (H : MovingInput A v s CompatibleBody)
    (recov : admissible A v K → Listed (K : Set V) → relaxed S K f = 0) :
    let T := {B | admissible A v B}
    let fits := admissible A v K ∧ Listed (K : Set V)
    0 ≤ lower T K (D A s) ∧ lower T K (D A s) ≤ upper S K (D A s) ∧
    upper S K (D A s) ≤ (relaxed S K g : EReal) ∧
    c * relaxed S K f ≤ relaxed S K g ∧ relaxed S K g ≤ C * relaxed S K f ∧
    (lower T K (D A s) = 0 ↔ fits) ∧ (upper S K (D A s) = 0 ↔ fits) ∧
    (relaxed S K g = 0 ↔ fits) ∧ (relaxed S K f = 0 ↔ fits) := by
  let T := {B | admissible A v B}
  have nonneg (k : ℕ → ℕ) (B : ℕ → Body) (hk : Tendsto k atTop atTop)
      (hb : ∀ i, B i ∈ T) (ht : Tendsto B atTop (𝓝 K)) :
      0 ≤ liminf (fun i => D A s (k i) (B i)) atTop :=
    H.lower_bound _ _ _ hk hb ht
  have rigid (k : ℕ → ℕ) (B : ℕ → Body) (hk : Tendsto k atTop atTop)
      (hb : ∀ i, B i ∈ T) (ht : Tendsto B atTop (𝓝 K))
      (hz : Tendsto (fun i => D A s (k i) (B i)) atTop (𝓝 0)) :
      admissible A v K ∧ Listed (K : Set V) :=
    ⟨admissible_limit hv ht (Eventually.of_forall hb),
      compatiblePolytope_iff.mp (H.classify k B K hk hb ht hz)⟩
  refine moving_shells F.incl F.c0 F.ct F.C0 F.Ct F.cmp ⟨?_,fun h => recov h.1 h.2⟩
    F.fixed nonneg rigid
  intro h
  have lo : 0 ≤ lower T K (D A s) := le_iInf fun u =>
    nonneg id u.val tendsto_id u.property.1 u.property.2
  have he := le_antisymm ((lower_le_upper F.incl K (D A s)).trans (F.upper_zero h)) lo
  obtain ⟨k,B,hk,hb,ht,hz⟩ := extract_zero nonneg he
  exact rigid k B hk hb ht hz

theorem critical_orbit (hA : 0 < A) (he : v = A ^ (4/3 : ℝ) / 16)
    (ha : admissible A v K) (hc : CompatibleBody K) : K ∈ orbit (regularCube A) := by
  have hr : v / A ^ (4/3 : ℝ) = 1/16 := by
    rw [he,div_right_comm,div_self (by positivity)]
  obtain ⟨o,Q,h⟩ := (critical_iff hA hr).mp (show Selected A v K from ⟨ha,hc⟩)
  exact ⟨Q.toIsometryEquiv.trans (IsometryEquiv.addLeft o),SetLike.coe_injective h⟩

/-- Attainment, asymptotic selection, and convergence modulo rigid motions.
There is no separate orbit uniqueness, joint compactness, feasible competitor
or lower relaxation hypothesis. Recovery is only required at the cube. -/
theorem b4_from_cube_recovery (hA : 0 < A) (hv : 0 < v) (hs : 0 < s)
    (hfloor : v ≤ A ^ (4/3 : ℝ) / 16) (F : FixedComparison A v s S f g c C)
    (H : MovingInput A v s CompatibleBody) (recov : relaxed S (regularCube A) f = 0) :
    (∀ N : ℕ, 2 ≤ N → ∃ K ∈ normalized A v, ∃ X : Finset V, X.card = N ∧
      (X : Set V) ⊆ frontier (K : Set V) ∧ setEnergy s X = sInf (costs A v s N)) ∧
    (∀ N : ℕ, ∃ K, Minimizes A v s N K) ∧
    ∀ M : ℕ → Body, (∀ n, Minimizes A v s n (M n)) →
      Tendsto (fun n => scaled A s n (M n)) atTop (𝓝 0) ∧
      (∀ (k : ℕ → ℕ) (u : ℕ → V) (K : Body), Tendsto k atTop atTop →
        Tendsto (fun i => translate (u i) (M (k i))) atTop (𝓝 K) →
        Selected A v K ∧ Listed (K : Set V)) ∧
      (v = A ^ (4/3 : ℝ) / 16 →
        Tendsto (fun n => orbitDist (regularCube A) (M n)) atTop (𝓝 0)) := by
  have hn : ∃ K, admissible A v K :=
    ⟨regularCube A,(regularCube_admissible hA).mpr hfloor⟩
  refine ⟨fun _ h => lemma22_4 hA hv hs h hn,
    fun n => exists_minimizer hA hv hs n hn,fun M hm => ?_⟩
  obtain ⟨hz,hl,ho⟩ := selection_from_recovery hA hv H hm F.incl (F.upper_zero recov)
  refine ⟨hz,?_,fun he => ho (fun _ ha hc => critical_orbit hA he ha hc)⟩
  intro k u K hk ht
  obtain ⟨ha,hc⟩ := hl k u K hk ht
  exact ⟨⟨ha,hc⟩,compatiblePolytope_iff.mp hc⟩

end CrystalLean.Shell
end

