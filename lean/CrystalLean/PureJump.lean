module
public import CrystalLean.TraceRecovery
public import CrystalLean.CommonClass
public import CrystalLean.PlanarAction
@[expose] public section

/-! Lemma 3.4 in both dimensions, from the weak derivative on a bounded
interval. Finite atomic variation is given by a norm-summable family of
masses in chronological order. We recover the regulated tensor
representative, determine the trace classes and allow every choice of
minimising connecting rotations. No discreteness of the set of atoms
in time is required. -/
set_option autoImplicit false
noncomputable section
open CrystalLean.Jumps CrystalLean.Angular
open MeasureTheory Filter Topology

namespace CrystalLean.Spatial
variable {ι : Type*} [LinearOrder ι] [Countable ι]
    {a b : ℝ} {F : ℝ → V} {τ : ι → ℝ} {D : ι → V}

theorem segment_data (h : Segment a b T F τ D) :
    ∃ x y pre post, Representative a b T F τ D x y pre post ∧
      Traces x y pre post := by
  have hc : IsClosed (Set.range T) := (isCompact_range T_continuous).isClosed
  obtain ⟨x,y,pre,post,r⟩ := recover h hc
  have e : D = fun i => T (post i) - T (pre i) := funext r.increments
  refine ⟨x,y,pre,post,r,?_,?_,?_⟩
  · have hv := h.variation
    rw [e] at hv
    exact hv
  · have hb := r.before
    rw [e] at hb
    exact hb
  · have ht := r.total
    rw [e] at ht
    exact ht

theorem pure_jump_path (h : Segment a b T F τ D) :
    ∃ (x y : Orientation) (pre post : ι → Orientation),
      Representative a b T F τ D x y pre post ∧
      (∃ W : ι → Rot, ∀ i, W i • pre i = post i ∧ dist 1 (W i) = dist (pre i) (post i)) ∧
      Summable (fun i => dist (pre i) (post i)) ∧
      ∀ W : ι → Rot, (∀ i, W i • pre i = post i ∧ dist 1 (W i) = dist (pre i) (post i)) →
        ∃ P : Rot, Tendsto (net W) atTop (𝓝 P) ∧ P • x = y ∧
          angle3 (mat P) ≤ ∑' i, dist (pre i) (post i) ∧ dist x y ≤ ∑' i, dist (pre i) (post i) := by
  obtain ⟨x,y,pre,post,r,t⟩ := segment_data h
  obtain ⟨W,hw⟩ := connectors pre post
  exact ⟨x,y,pre,post,r,⟨W,hw⟩,(jump_path t W hw).1,fun W' hw' => (jump_path t W' hw').2⟩

theorem loop_from_segment (h : Segment a b T F τ D) {x y : Orientation}
    (hx : Tendsto F (𝓝[>] a) (𝓝 (T x))) (hy : Tendsto F (𝓝[<] b) (𝓝 (T y))) :
    ∃ pre post, Representative a b T F τ D x y pre post ∧ Traces x y pre post := by
  obtain ⟨u,v,pre,post,r,t⟩ := segment_data h
  have xeq : x = u := T_injective
    (ae_right r.agrees le_rfl h.interval hx r.start)
  have yeq : y = v := T_injective
    (ae_left r.agrees h.interval le_rfl hy r.finish)
  subst x
  subst y
  exact ⟨pre,post,r,t⟩
end CrystalLean.Spatial

namespace CrystalLean.PlanarAction
variable {ι : Type*} [LinearOrder ι] [Countable ι]
    {a b : ℝ} {F : ℝ → ℂ} {τ : ι → ℝ} {D : ι → ℂ}

theorem segment_data (h : Segment a b T F τ D) :
    ∃ x y pre post, Representative a b T F τ D x y pre post ∧
      Traces x y pre post := by
  have hc : IsClosed (Set.range T) := tensor_embedding.isClosed_range
  obtain ⟨x,y,pre,post,r⟩ := recover h hc
  have e : D = diff pre post := funext r.increments
  refine ⟨x,y,pre,post,r,?_,?_,?_⟩
  · have hv := h.variation
    rw [e] at hv
    exact hv
  · have hb := r.before
    rw [e] at hb
    exact hb
  · have ht := r.total
    rw [e] at ht
    exact ht

theorem pure_jump_path (h : Segment a b T F τ D) :
    ∃ (x y : Orbit) (pre post : ι → Orbit),
      Representative a b T F τ D x y pre post ∧
      (∃ W : ι → Spin, ∀ i, W i • pre i = post i ∧ dist 1 (W i) = dist (pre i) (post i)) ∧
      Summable (fun i => dist (pre i) (post i)) ∧
      ∀ W : ι → Spin, (∀ i, W i • pre i = post i ∧ dist 1 (W i) = dist (pre i) (post i)) →
        ∃ P : Spin, Tendsto (net W) atTop (𝓝 P) ∧ P • x = y ∧
          angle2 P.z ≤ ∑' i, dist (pre i) (post i) ∧ dist x y ≤ ∑' i, dist (pre i) (post i) := by
  obtain ⟨x,y,pre,post,r,t⟩ := segment_data h
  let W := turn pre post
  have hw : ∀ i, W i • pre i = post i ∧ dist 1 (W i) = dist (pre i) (post i) :=
    turn_spec _ _
  exact ⟨x,y,pre,post,r,⟨W,hw⟩,(jump_path t W hw).1,fun W' hw' => (jump_path t W' hw').2⟩

theorem loop_from_segment (h : Segment a b T F τ D) {x y : Orbit}
    (hx : Tendsto F (𝓝[>] a) (𝓝 (T x))) (hy : Tendsto F (𝓝[<] b) (𝓝 (T y))) :
    ∃ pre post, Representative a b T F τ D x y pre post ∧ Traces x y pre post := by
  obtain ⟨u,v,pre,post,r,t⟩ := segment_data h
  have xeq : x = u := tensor_embedding.injective
    (ae_right r.agrees le_rfl h.interval hx r.start)
  have yeq : y = v := tensor_embedding.injective
    (ae_left r.agrees h.interval le_rfl hy r.finish)
  subst x
  subst y
  exact ⟨pre,post,r,t⟩
end CrystalLean.PlanarAction

end
