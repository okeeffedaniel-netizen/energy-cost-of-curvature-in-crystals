module
public import CrystalLean.PolyGraph
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope
open Set
open scoped RealInnerProductSpace

/-! # The cone of displacements at a vertex
Normalize the rays from a vertex by an exposing functional. Each vertex
of this new slice is the direction of an exposed edge. This yields an
actual nonnegative decomposition, with no closure or limit required.
-/

variable {P : Set E} {ι : Type*} [Fintype ι]

/-- The cone with a prescribed finite list of generators. -/
def generated (u : ι → E) : Set E :=
  {z | ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ z = ∑ i, c i • u i}

theorem generated_zero (u : ι → E) : 0 ∈ generated u :=
  ⟨fun _ => 0, fun _ => le_rfl, by simp⟩

theorem generated_mem (u : ι → E) (j : ι) : u j ∈ generated u := by
  classical
  refine ⟨fun i => if i = j then 1 else 0, ?_, ?_⟩
  · intro i
    by_cases he : i = j <;> simp [he]
  · simp [ite_smul]

theorem generated_smul {u : ι → E} {x : E} (hx : x ∈ generated u)
    {a : ℝ} (ha : 0 ≤ a) : a • x ∈ generated u := by
  obtain ⟨c, hc, rfl⟩ := hx
  exact ⟨fun i => a * c i, fun i => mul_nonneg ha (hc i), by simp [Finset.smul_sum, mul_smul]⟩

theorem generated_add {u : ι → E} {x y : E} (hx : x ∈ generated u)
    (hy : y ∈ generated u) : x + y ∈ generated u := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨d, hd, rfl⟩ := hy
  exact ⟨fun i => c i + d i, fun i => add_nonneg (hc i) (hd i),
    by simp [add_smul, Finset.sum_add_distrib]⟩

theorem generated_convex (u : ι → E) : Convex ℝ (generated u) :=
  fun _ hx _ hy _ _ ha hb _ => generated_add (generated_smul hx ha) (generated_smul hy hb)

/-- Every displacement to a point of a polytope is a nonnegative combination
of incident edge displacements. The enumeration can include repetitions. -/
theorem FiniteHull.conic (h : FiniteHull P) (v : Vertex P) (e : ι → Vertex P)
    (cover : ∀ w, Edge P v w → ∃ i, e i = w) {z : E} (hz : z ∈ P) :
    ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ z - v = ∑ i, c i • ((e i : E) - v) := by
  let u := fun i => (e i : E) - v
  obtain ⟨f, hf⟩ := h.expose v
  let Q := convexHull ℝ (slice v f)
  have hQ : FiniteHull Q := ⟨_, h.slice_finite v f, rfl⟩
  have hs : Q ⊆ generated u := by
    rw [← hQ.hull_extreme]
    apply convexHull_min _ (generated_convex u)
    intro x hx
    obtain ⟨w, hw, rfl⟩ := extremePoints_convexHull_subset hx
    obtain ⟨i, rfl⟩ := cover w (h.edge_of_ray_extreme v f hf hw hx)
    exact generated_smul (generated_mem u i) (inv_nonneg.mpr (sub_pos.mpr (hf _ hw)).le)
  have ht : P ⊆ (fun x : E => x + -(v : E)) ⁻¹' generated u := by
    apply Subset.trans h.hull_extreme.ge
    apply convexHull_min _ ((generated_convex u).translate_preimage_left _)
    intro x hx
    let w : Vertex P := ⟨x, hx⟩
    change (w : E) + -(v : E) ∈ generated u
    rw [← sub_eq_add_neg]
    by_cases hw : w = v
    · rw [hw, sub_self]
      exact generated_zero u
    have hr : ray v f w ∈ Q := subset_convexHull _ _ ⟨w, hw, rfl⟩
    have hp := sub_pos.mpr (hf w hw)
    have hd := generated_smul (hs hr) hp.le
    rwa [ray, smul_inv_smul₀ hp.ne'] at hd
  exact ht hz

/-- A positive summand in a displacement along a supporting face is itself
a displacement along the same face. -/
theorem positive_mem_face {v : Vertex P} {e : ι → Vertex P} {z : E} {c : ι → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hs : z - v = ∑ i, c i • ((e i : E) - v))
    {F : Set E} (hf : IsExposed ℝ P F) (hv : (v : E) ∈ F) (hz : z ∈ F)
    {i : ι} (hp : 0 < c i) : (e i : E) ∈ F := by
  obtain ⟨f, rfl⟩ := hf ⟨v, hv⟩
  have hle (j : ι) : f (e j) ≤ f v := hv.2 _ (e j).property.1
  have he : f z = f v := le_antisymm (hv.2 _ hz.1) (hz.2 _ hv.1)
  have hsum : ∑ j, c j * (f (e j) - f v) = 0 := by
    have H := congrArg (fun t => f t) hs
    simp only [map_sub, map_sum, map_smul, smul_eq_mul, he, sub_self] at H
    exact H.symm
  have heq := (Finset.sum_eq_zero_iff_of_nonpos
    (fun j _ => mul_nonpos_of_nonneg_of_nonpos (hc j) (sub_nonpos.mpr (hle j)))).mp
      hsum i (Finset.mem_univ _)
  have hi := sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hp.ne')
  exact ⟨(e i).property.1, fun w hw => (hv.2 w hw).trans_eq hi.symm⟩

/-- The finite indexing type of all genuine adjacent vertices. -/
abbrev FiniteHull.neighbors (h : FiniteHull P) (v : Vertex P) :
    Fintype {w : Vertex P // Edge P v w} := by
  let : Finite (Vertex P) := h.vertices.to_subtype
  exact Fintype.ofFinite _

theorem FiniteHull.displacement_mem (h : FiniteHull P) (v : Vertex P) (V : Submodule ℝ E)
    (hin : ∀ w, Edge P v w → (w : E) - v ∈ V) {z : E} (hz : z ∈ P) : z - v ∈ V := by
  let : Fintype {w : Vertex P // Edge P v w} := h.neighbors v
  obtain ⟨c, _, hs⟩ := h.conic v (fun w : {w : Vertex P // Edge P v w} => w.val)
    (fun w hw => ⟨⟨w, hw⟩, rfl⟩) hz
  rw [hs]
  exact V.sum_mem (fun i _ => V.smul_mem _ (hin _ i.property))

theorem FiniteHull.span_eq_top (h : FiniteHull P) (hi : (interior P).Nonempty)
    (v : Vertex P) (V : Submodule ℝ E) (hin : ∀ w, Edge P v w → (w : E) - v ∈ V) :
    V = ⊤ := by
  apply V.eq_top_of_nonempty_interior'
  let W := (fun x : E => x + v) ⁻¹' interior P
  have hopen : IsOpen W := isOpen_interior.preimage (continuous_id.add continuous_const)
  have hsub : W ⊆ (V : Set E) := by
    intro x hx
    have hm := h.displacement_mem v V hin (z := x + v) (interior_subset hx)
    rwa [add_sub_cancel_right] at hm
  obtain ⟨z, hz⟩ := hi
  refine ⟨z - v, interior_maximal hsub hopen ?_⟩
  change z - v + v ∈ interior P
  rwa [sub_add_cancel]

theorem FiniteHull.inner_nonneg (h : FiniteHull P) (v : Vertex P) (u : E)
    (hin : ∀ w, Edge P v w → 0 ≤ ⟪(w : E) - v, u⟫) {z : E} (hz : z ∈ P) :
    0 ≤ ⟪z - v, u⟫ := by
  let : Fintype {w : Vertex P // Edge P v w} := h.neighbors v
  obtain ⟨c, hc, hs⟩ := h.conic v (fun w : {w : Vertex P // Edge P v w} => w.val)
    (fun w hw => ⟨⟨w, hw⟩, rfl⟩) hz
  rw [hs, sum_inner]
  apply Finset.sum_nonneg
  intro i _
  rw [real_inner_smul_left]
  exact mul_nonneg (hc i) (hin _ i.property)

/-- Nonobtuseness on the incident edges implies nonobtuseness everywhere
in the entire cone at the vertex. -/
theorem FiniteHull.nonobtuse (h : FiniteHull P) (v : Vertex P)
    (hin : ∀ w t, Edge P v w → Edge P v t → 0 ≤ ⟪(w : E) - v, (t : E) - v⟫)
    {z y : E} (hz : z ∈ P) (hy : y ∈ P) : 0 ≤ ⟪z - v, y - v⟫ := by
  apply h.inner_nonneg v _ _ hz
  intro w hw
  rw [real_inner_comm]
  exact h.inner_nonneg v _ (fun t ht => hin t w ht hw) hy

end CrystalLean.Classification.Polytope
end
