module
public import CrystalLean.AtomicDerivative
@[expose] public section
/-! §3.4. Derive all trace classes from a purely atomic weak derivative
and almost-everywhere membership in a closed tensor orbit. The endpoint
values always refer to the limiting representative. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Jumps
open MeasureTheory Set Filter Topology
variable {ι Y V : Type*} [LinearOrder ι] [Countable ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {a b : ℝ} {τ : ι → ℝ} {D : ι → V} {F : ℝ → V}

structure Segment (a b : ℝ) (T : Y → V) (F : ℝ → V) (τ : ι → ℝ) (D : ι → V) : Prop where
  interval : a < b
  inside : ∀ i, τ i ∈ Ioo a b
  ordered : StrictMono τ
  variation : Summable fun i => ‖D i‖
  integrable : IntegrableOn F (Ioo a b)
  derivative : AtomicDerivative a b F τ D
  orbit : ∀ᵐ t ∂volume.restrict (Ioo a b), F t ∈ Set.range T

structure Representative (a b : ℝ) (T : Y → V) (F : ℝ → V) (τ : ι → ℝ) (D : ι → V)
    (x y : Y) (pre post : ι → Y) : Prop where
  agrees : ∀ᵐ t ∂volume.restrict (Ioo a b), F t = T x + primitive τ D t
  start : Tendsto (fun t => T x + primitive τ D t) (𝓝[>] a) (𝓝 (T x))
  finish : Tendsto (fun t => T x + primitive τ D t) (𝓝[<] b) (𝓝 (T y))
  left : ∀ i, Tendsto (fun t => T x + primitive τ D t) (𝓝[<] τ i) (𝓝 (T (pre i)))
  right : ∀ i, Tendsto (fun t => T x + primitive τ D t) (𝓝[>] τ i) (𝓝 (T (post i)))
  increments : ∀ i, D i = T (post i) - T (pre i)
  before : ∀ i, T (pre i) = T x + partialSum D (Iio i)
  total : T y = T x + partialSum D univ

omit [NormedSpace ℝ V] [CompleteSpace V] in
theorem right_closed {S : Set V} (hc : IsClosed S)
    (hp : ∀ᵐ t ∂volume.restrict (Ioo a b), F t ∈ S)
    {x : ℝ} {v : V} (hax : a ≤ x) (hxb : x < b)
    (ht : Tendsto F (𝓝[>] x) (𝓝 v)) : v ∈ S := by
  refine hc.mem_of_frequently_of_tendsto ?_ ht
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨s,hs,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  obtain ⟨t,hit,h⟩ := ae_inside hp hax (lt_min hxb hs) (min_le_left b s)
  exact ⟨t,hsub ⟨hit.1,hit.2.trans_le (min_le_right _ _)⟩,h⟩

omit [NormedSpace ℝ V] [CompleteSpace V] in
theorem left_closed {S : Set V} (hc : IsClosed S)
    (hp : ∀ᵐ t ∂volume.restrict (Ioo a b), F t ∈ S)
    {x : ℝ} {v : V} (hax : a < x) (hxb : x ≤ b)
    (ht : Tendsto F (𝓝[<] x) (𝓝 v)) : v ∈ S := by
  refine hc.mem_of_frequently_of_tendsto ?_ ht
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨s,hs,hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hU
  obtain ⟨t,hit,h⟩ := ae_inside hp (le_max_left a s) (max_lt hax hs) hxb
  exact ⟨t,hsub ⟨(le_max_right _ _).trans_lt hit.1,hit.2⟩,h⟩

variable {T : Y → V}
omit [Countable ι] in
theorem left_trace (h : Segment a b T F τ D) (c : V) (i : ι) :
    Tendsto (fun t => c + primitive τ D t) (𝓝[<] τ i) (𝓝 (c + partialSum D (Iio i))) := by
  simpa only [h.ordered.lt_iff_lt,Iio] using
    (tendsto_const_nhds (x := c)).add (left_limit h.variation τ (τ i))

omit [Countable ι] in
theorem right_trace (h : Segment a b T F τ D) (c : V) (i : ι) :
    Tendsto (fun t => c + primitive τ D t) (𝓝[>] τ i) (𝓝 (c + partialSum D (Iic i))) := by
  simpa only [h.ordered.le_iff_le,Iic] using
    (tendsto_const_nhds (x := c)).add (right_limit h.variation τ (τ i))

theorem recover (h : Segment a b T F τ D) (hc : IsClosed (Set.range T)) :
    ∃ x y pre post, Representative a b T F τ D x y pre post := by
  obtain ⟨c,ha⟩ := representation h.variation h.inside h.integrable h.derivative
  have ho : ∀ᵐ t ∂volume.restrict (Ioo a b), c + primitive τ D t ∈ Set.range T :=
    (ha.and h.orbit).mono fun _ hh => hh.1 ▸ hh.2
  have start : Tendsto (fun t => c + primitive τ D t) (𝓝[>] a) (𝓝 c) := by
    have he : {i | τ i ≤ a} = ∅ := by ext i; simp [(h.inside i).1.not_ge]
    simpa [he,partialSum] using (tendsto_const_nhds (x := c)).add (right_limit h.variation τ a)
  have finish : Tendsto (fun t => c + primitive τ D t) (𝓝[<] b)
      (𝓝 (c + partialSum D univ)) := by
    have he : {i | τ i < b} = univ := Set.eq_univ_iff_forall.mpr (fun i => (h.inside i).2)
    simpa only [he] using (tendsto_const_nhds (x := c)).add (left_limit h.variation τ b)
  obtain ⟨x,hx⟩ := right_closed hc ho le_rfl h.interval start
  obtain ⟨y,hy⟩ := left_closed hc ho h.interval le_rfl finish
  choose pre hpre using fun i => left_closed hc ho
    (h.inside i).1 (h.inside i).2.le (left_trace h c i)
  choose post hpost using fun i => right_closed hc ho
    (h.inside i).1.le (h.inside i).2 (right_trace h c i)
  subst c
  refine ⟨x,y,pre,post,ha,start,?_,?_,?_,?_,hpre,hy⟩
  · rwa [hy]
  · intro i
    rw [hpre]
    exact left_trace h _ _
  · intro i
    rw [hpost]
    exact right_trace h _ _
  · intro i
    rw [hpre,hpost,add_sub_add_left_eq_sub,sum_jump h.variation]

end CrystalLean.Jumps
end
