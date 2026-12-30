module
public import CrystalLean.PolyGraph

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope
open scoped RealInnerProductSpace
open Filter

/-! # Edges of an exposed face

The outer objective f is minimized on the face. A second objective g
singles out the two endpoints on that face. Because there are only
finitely many vertices, g − t f exposes the desired edge in the full
polytope for every sufficiently large t. -/

variable {P : Set E} {v x y z : Vertex P}

theorem FiniteHull.edge_of_subface (h : FiniteHull P) (hxy : x ≠ y)
    (f : E →ₗ[ℝ] ℝ) (hf : ∀ w : Vertex P, 0 ≤ f ((w:E)-v))
    (hx : f ((x:E)-v) = 0) (hy : f ((y:E)-v) = 0)
    (g : E →L[ℝ] ℝ) (hg : g y = g x)
    (hs : ∀ w : Vertex P, f ((w:E)-v) = 0 → w ≠ x → w ≠ y → g w < g x) :
    Edge P x y := by
  let : Finite (Vertex P) := h.vertices.to_subtype
  have ht : ∀ᶠ t : ℝ in atTop, ∀ w : Vertex P, (g w - g x) / f ((w:E)-v) < t :=
    eventually_all.mpr (fun _ => eventually_gt_atTop _)
  obtain ⟨t,ht⟩ := ht.exists
  rw [map_sub] at hx hy
  apply h.edge_of_pair hxy (g - t • f.toContinuousLinearMap)
  · change g y - t * f y = g x - t * f x
    rw [hg,sub_eq_zero.mp hy,sub_eq_zero.mp hx]
  intro w hwx hwy
  change g w - t * f w < g x - t * f x
  rcases (hf w).eq_or_lt with hw|hw
  · have hgw := hs w hw.symm hwx hwy
    rw [map_sub] at hw
    rw [sub_eq_zero.mp hw.symm,sub_eq_zero.mp hx]
    linarith only [hgw]
  · have htw := (div_lt_iff₀ hw).mp (ht w)
    rw [map_sub] at htw
    rw [sub_eq_zero.mp hx]
    linarith only [htw]

/-- If f is largest at v and f y ≤ f x, raise the value of −f at x
by adding a nonnegative multiple of a form exposing x. -/
private theorem balance_pair (h : FiniteHull P) (hvx : v ≠ x) (hxy : x ≠ y)
    (f : E →L[ℝ] ℝ) (hfx : f x < f v) (hfy : f y ≤ f x) :
    ∃ g : E →L[ℝ] ℝ, g y = g x ∧ g v < g x := by
  obtain ⟨u,hu⟩ := h.expose x
  have ha := sub_pos.mpr (hu y hxy.symm)
  let t := (f x - f y) / (u x - u y)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hfy) ha.le
  have he : t * (u x - u y) = f x - f y := div_mul_cancel₀ _ ha.ne'
  refine ⟨t • u - f,?_,?_⟩
  · change t * u y - f y = t * u x - f x
    linarith only [he]
  · change t * u v - f v < t * u x - f x
    linarith only [hfx,mul_le_mul_of_nonneg_left (hu v hvx).le ht]

theorem FiniteHull.triangle_edge (h : FiniteHull P)
    (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y)
    (f : E →ₗ[ℝ] ℝ) (hf : ∀ w : Vertex P, 0 ≤ f ((w:E)-v))
    (hz : ∀ w : Vertex P, f ((w:E)-v) = 0 ↔ w = v ∨ w = x ∨ w = y) :
    Edge P x y := by
  obtain ⟨u,hu⟩ := h.expose v
  have he : ∃ g : E →L[ℝ] ℝ, g y = g x ∧ g v < g x := by
    rcases le_total (u y) (u x) with h1|h1
    · exact balance_pair h hvx hxy u (hu x hvx.symm) h1
    · obtain ⟨g,hg,hg'⟩ := balance_pair h hvy hxy.symm u (hu y hvy.symm) h1
      exact ⟨g,hg.symm,hg'.trans_eq hg.symm⟩
  obtain ⟨g,hg,hg'⟩ := he
  refine h.edge_of_subface hxy f hf ((hz x).mpr (.inr (.inl rfl)))
    ((hz y).mpr (.inr (.inr rfl))) g hg ?_
  intro w hw hwx hwy
  rcases (hz w).mp hw with rfl|hx|hy
  · exact hg'
  · exact (hwx hx).elim
  · exact (hwy hy).elim

theorem FiniteHull.rectangle_edge (h : FiniteHull P)
    (hvx : v ≠ x) (hxz : x ≠ z)
    (he : (z:E)-y = (x:E)-v) (ho : ⟪(x:E)-v,(y:E)-v⟫ = 0)
    (f : E →ₗ[ℝ] ℝ) (hf : ∀ w : Vertex P, 0 ≤ f ((w:E)-v))
    (hz : ∀ w : Vertex P, f ((w:E)-v) = 0 ↔ w = v ∨ w = x ∨ w = y ∨ w = z) :
    Edge P x z := by
  let g := innerSL ℝ ((x:E)-v)
  have hg : g z = g x := by
    rw [← sub_eq_zero,← map_sub, sub_eq_sub_iff_sub_eq_sub.mp he]
    exact ho
  have hy : g y = g v := by
    rw [← sub_eq_zero,← map_sub]
    exact ho
  have hv : g v < g x := by
    rw [← sub_pos,← map_sub]
    change 0 < ⟪(x:E)-v,(x:E)-v⟫
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (fun e => hvx (Subtype.ext e.symm)))) _
  refine h.edge_of_subface hxz f hf ((hz x).mpr (.inr (.inl rfl)))
    ((hz z).mpr (.inr (.inr (.inr rfl)))) g hg ?_
  intro w hw hwx hwz
  rcases (hz w).mp hw with rfl|hx|rfl|hz'
  · exact hv
  · exact (hwx hx).elim
  · exact hy.trans_lt hv
  · exact (hwz hz').elim

end CrystalLean.Classification.Polytope
end
