module
public import CrystalLean.FacetWalk
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace
open Set

/-! # Lemma 8.2 for finite walks across ridges

Adjacent facets have distinct unit normals and share a noncollinear
triple. A walk crosses only such pairs. Preserving a single triad on
all closed walks based at each facet is equivalent to a compatible
family of triads. We choose the initial facet separately on each
component of the adjacency graph. No connectedness or approximation
of continuous paths is assumed here. -/

namespace ModelUnfolding

structure Adjacent (P : Set E) (n : E) (b : ℝ) (m : E) (c : ℝ) : Prop where
  first : Facet P n b
  second : Facet P m c
  ne : n ≠ m
  shared : ∃ x y z : E, ¬ Collinear ℝ {x,y,z} ∧
    ∀ p ∈ ({x,y,z} : Set E), p ∈ P ∧ ⟪n,p⟫ = b ∧ ⟪m,p⟫ = c

inductive RidgeWalk (P : Set E) (n : E) (b : ℝ) :
    E → ℝ → (E ≃ₗᵢ[ℝ] E) → Prop where
  | start (hf : Facet P n b) : RidgeWalk P n b n b (LinearIsometryEquiv.refl ℝ E)
  | step {m u : E} {c d : ℝ} {T : E ≃ₗᵢ[ℝ] E}
      (prev : RidgeWalk P n b m c T) (ha : Adjacent P m c u d) :
      RidgeWalk P n b u d (T.trans (turn m u))

def HasRidgeTriads (P : Set E) : Prop :=
  ∃ A : E → ℝ → Fin 3 → E, (∀ n b, Facet P n b → Triad n (A n b)) ∧
    ∀ n b m c, Adjacent P n b m c → turn n m '' lines (A n b) = lines (A m c)

def ClosedRidgeTriads (P : Set E) : Prop :=
  ∀ n b, Facet P n b → ∃ a, Triad n a ∧
    ∀ T, RidgeWalk P n b n b T → T '' lines a = lines a

variable {P : Set E} {n m u : E} {b c d : ℝ} {T U : E ≃ₗᵢ[ℝ] E}

theorem Adjacent.symm (h : Adjacent P n b m c) : Adjacent P m c n b := by
  obtain ⟨x,y,z,hn,hs⟩ := h.shared
  refine ⟨h.second,h.first,h.ne.symm,x,y,z,hn,?_⟩
  intro p hp
  obtain ⟨h₁,h₂,h₃⟩ := hs p hp
  exact ⟨h₁,h₃,h₂⟩

theorem Adjacent.hit (h : Adjacent P n b m c) :
    ∃ x ∈ P, ⟪n,x⟫ = b ∧ ⟪m,x⟫ = c := by
  obtain ⟨x,y,z,_,hs⟩ := h.shared
  exact ⟨x,hs x (by simp)⟩

/-- Reversal is exact on the whole ambient space. Split an arbitrary
vector into its tangent and normal parts. -/
theorem Adjacent.turn_symm (h : Adjacent P n b m c) :
    (turn n m).symm = turn m n := by
  apply LinearIsometryEquiv.ext
  intro x
  apply (turn n m).symm_apply_eq.mpr
  have he := h.second.1.trans h.first.1.symm
  have ht : ⟪m,x - ⟪m,x⟫ • m⟫ = 0 := by
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,h.second.1]
    ring
  have hr := turn_reverse he ht
  rw [map_sub,map_smul,turn_normal he,map_sub,map_smul,turn_normal he.symm] at hr
  exact (sub_left_inj.mp hr).symm

theorem RidgeWalk.walk (w : RidgeWalk P n b m c T) : Walk P n b m c T := by
  induction w with
  | start hf => exact .start hf
  | step _ ha ih => exact .step ih ha.second ha.ne ha.hit

theorem RidgeWalk.initial (w : RidgeWalk P n b m c T) : Facet P n b := by
  induction w with
  | start hf => exact hf
  | step _ _ ih => exact ih

theorem RidgeWalk.normal (w : RidgeWalk P n b m c T) : T n = m := by
  induction w with
  | start _ => rfl
  | step _ ha ih =>
    rw [LinearIsometryEquiv.trans_apply,ih,turn_normal (ha.first.1.trans ha.second.1.symm)]

theorem RidgeWalk.append (w : RidgeWalk P n b m c T) (w' : RidgeWalk P m c u d U) :
    RidgeWalk P n b u d (T.trans U) := by
  induction w' with
  | start _ => exact w
  | step _ ha ih =>
    rw [LinearIsometryEquiv.trans_assoc]
    exact .step ih ha

theorem RidgeWalk.reverse (w : RidgeWalk P n b m c T) :
    RidgeWalk P m c n b T.symm := by
  induction w with
  | start hf => exact .start hf
  | step _ ha ih =>
    rw [LinearIsometryEquiv.symm_trans,ha.turn_symm]
    exact (RidgeWalk.step (.start ha.second) ha.symm).append ih

theorem HasRidgeTriads.closed (h : HasRidgeTriads P) : ClosedRidgeTriads P := by
  obtain ⟨A,ha,hr⟩ := h
  have lift (n b m c T) (w : RidgeWalk P n b m c T) :
      T '' lines (A n b) = lines (A m c) := by
    induction w with
    | start _ => exact image_id _
    | @step m u c d T _ hab ih =>
      change ((turn m u) ∘ T) '' _ = _
      rw [image_comp,ih,hr _ _ _ _ hab]
  exact fun n b hf => ⟨A n b,ha _ _ hf,fun T w => lift _ _ _ _ T w⟩

/-- Two walks with the same endpoints yield the same three axes when
all loops at their starting point preserve the chosen axes. -/
theorem RidgeWalk.lines_eq {a : Fin 3 → E}
    (h : ∀ R, RidgeWalk P n b n b R → R '' lines a = lines a)
    (w : RidgeWalk P n b m c T) (w' : RidgeWalk P n b m c U) :
    T '' lines a = U '' lines a := by
  have hs := h _ (w.append w'.reverse)
  change (U.symm ∘ T) '' _ = _ at hs
  rw [image_comp] at hs
  apply (image_injective.mpr U.symm.injective)
  rw [hs,image_image]
  simp

theorem lines_map (T : E ≃ₗᵢ[ℝ] E) (a : Fin 3 → E) :
    lines (T ∘ a) = T '' lines a := by
  apply Set.Subset.antisymm
  · rintro _ ⟨i,r,rfl⟩
    exact ⟨r • a i,⟨i,r,rfl⟩,map_smul T r (a i)⟩
  · rintro _ ⟨_,⟨i,r,rfl⟩,rfl⟩
    exact ⟨i,r,map_smul T r (a i)⟩

/-- The predicate passed to epsilon depends only on the component. -/
private def root (P : Set E) (n : E) (b : ℝ) : E × ℝ :=
  Classical.epsilon fun q : E × ℝ => ∃ T, RidgeWalk P q.1 q.2 n b T

private theorem root_walk (hf : Facet P n b) :
    ∃ T, RidgeWalk P (root P n b).1 (root P n b).2 n b T := by
  apply Classical.epsilon_spec (p := fun q : E × ℝ => ∃ T, RidgeWalk P q.1 q.2 n b T)
  exact ⟨(n,b),_,.start hf⟩

private theorem root_eq (ha : Adjacent P n b m c) : root P n b = root P m c := by
  unfold root
  apply congrArg Classical.epsilon
  funext q
  apply propext
  constructor
  · rintro ⟨_,w⟩
    exact ⟨_,w.step ha⟩
  · rintro ⟨_,w⟩
    exact ⟨_,w.step ha.symm⟩

/-- Choose a triad at each root and transport along a chosen walk to
each facet. Only the three unoriented axes must be independent of the walk. -/
theorem ClosedRidgeTriads.family (h : ClosedRidgeTriads P) : HasRidgeTriads P := by
  classical
  let base (q : E × ℝ) := if hf : Facet P q.1 q.2 then (h _ _ hf).choose else 0
  have hbase (q : E × ℝ) (hf : Facet P q.1 q.2) :
      Triad q.1 (base q) ∧
        ∀ R, RidgeWalk P q.1 q.2 q.1 q.2 R → R '' lines (base q) = lines (base q) := by
    simp only [base,dite_eq_left hf]
    exact (h _ _ hf).choose_spec
  let tr (n : E) (b : ℝ) :=
    if hf : Facet P n b then (root_walk hf).choose else LinearIsometryEquiv.refl ℝ E
  have hw (n b) (hf : Facet P n b) :
      RidgeWalk P (root P n b).1 (root P n b).2 n b (tr n b) := by
    simp only [tr,dite_eq_left hf]
    exact (root_walk hf).choose_spec
  refine ⟨fun n b => tr n b ∘ base (root P n b),?_,?_⟩
  · intro n b hf
    have w := hw _ _ hf
    have ht := (hbase _ w.initial).1.map (tr n b)
    rwa [w.normal] at ht
  · intro n b m c ha
    have w := hw _ _ ha.first
    have w' := hw _ _ ha.second
    rw [← root_eq ha] at w'
    rw [lines_map,lines_map,← root_eq ha,← image_comp]
    exact RidgeWalk.lines_eq (hbase _ w.initial).2 (w.step ha) w'

theorem closed_ridge_iff : ClosedRidgeTriads P ↔ HasRidgeTriads P :=
  ⟨ClosedRidgeTriads.family, HasRidgeTriads.closed⟩

theorem proper_closed_ridge_iff (hi : (interior P).Nonempty) :
    (∀ n b, Facet P n b → ∃ a, Triad n a ∧ ∀ T, RidgeWalk P n b n b T →
      T n = n ∧ T.toLinearMap.det = 1 ∧ T '' lines a = lines a) ↔ HasRidgeTriads P := by
  constructor
  · intro h
    apply ClosedRidgeTriads.family
    intro n b hf
    obtain ⟨a,ha,hw⟩ := h n b hf
    exact ⟨a,ha,fun T w => (hw T w).2.2⟩
  · intro h n b hf
    obtain ⟨a,ha,hw⟩ := h.closed n b hf
    exact ⟨a,ha,fun T w => ⟨w.normal,(w.walk.proper hi).2,hw T w⟩⟩

theorem HasTriads.ridge (h : HasTriads P) : HasRidgeTriads P := by
  obtain ⟨A,ha,hc⟩ := h
  refine ⟨A,ha,?_⟩
  intro n b m c h
  exact (hc _ _ _ _ h.first h.second h.ne h.hit).lines_image
    (ha _ _ h.first) (ha _ _ h.second)

end ModelUnfolding
open ModelUnfolding

theorem Listed.ridge_triads {P : Set E} (h : Listed P) : HasRidgeTriads P :=
  h.triads.ridge

theorem Listed.closed_ridge_triads {P : Set E} (h : Listed P) : ClosedRidgeTriads P :=
  h.ridge_triads.closed

end CrystalLean.Classification
end
