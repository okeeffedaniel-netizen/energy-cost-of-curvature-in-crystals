module
public import CrystalLean.ShellChartLimit
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.Gradient.Basic

@[expose] public section

/-! # Concavity and the upper graph slope bound, Lemma 13.2(a) -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell.Chart
open TopologicalSpace Metric Set Filter Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : E} {D : Set (Base e)} {L : NonemptyCompacts E}

theorem height_concave (e : E) (hc : Convex ℝ (L : Set E)) :
    ConcaveOn ℝ (project e '' (L : Set E)) (height L e) := by
  have hp : Convex ℝ (project e '' (L : Set E)) := hc.linear_image (project e).toLinearMap
  refine ⟨hp,?_⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨hX,hx'⟩ := psi_spec hx
  obtain ⟨hY,hy'⟩ := psi_spec hy
  obtain ⟨hZ,hz'⟩ := psi_spec (hp hx hy ha hb hab)
  have h := hZ.2 _ (hc hX.1 hY.1 ha hb hab) (by rw [map_add,map_smul,map_smul,hx',hy',hz'])
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right] at h
  exact h

/-- Bound the height increment directly by a normal at the lower point,
without differentiating the graph. -/
theorem slope_one_side (he : ‖e‖ = 1) {z w : Base e}
    (hz : z ∈ project e '' (L : Set E)) (hw : w ∈ project e '' (L : Set E))
    {n : E} (hn : UnitOuter (L : Set E) (psi L e z) n)
    {b : ℝ} (hb : 0 < b) (hge : b ≤ ⟪n,e⟫) :
    height L e w - height L e z ≤ ‖w-z‖ / b := by
  have h := hn.2 _ (psi_spec hw).1.1
  have hψ : psi L e w - psi L e z =
      (height L e w - height L e z) • e - (z.val - w.val) := by
    rw [psi_eq he hw,psi_eq he hz,sub_smul]
    abel
  rw [hψ,inner_sub_right,real_inner_smul_right,sub_nonpos] at h
  have hnorm := real_inner_le_norm n (z.val - w.val)
  rw [hn.1,one_mul,norm_sub_rev] at hnorm
  rcases le_total (height L e w - height L e z) 0 with h'|h'
  · exact h'.trans (div_nonneg (norm_nonneg _) hb.le)
  · exact (le_div_iff₀ hb).mpr
      ((mul_le_mul_of_nonneg_left hge h').trans (h.trans hnorm))

variable [FiniteDimensional ℝ E]

/-- A positive normal floor implies a Lipschitz estimate on the whole
patch, including its boundary, with no differentiability assumption. -/
theorem slope (he : ‖e‖ = 1) (hc : Convex ℝ (L : Set E))
    (hd : D ⊆ project e '' (L : Set E)) {b : ℝ} (hb : 0 < b)
    (hmin : ∀ p ∈ pairs (L : Set E) e D, b ≤ ⟪p.2,e⟫)
    {w z : Base e} (hw : w ∈ D) (hz : z ∈ D) :
    ‖height L e w - height L e z‖ ≤ ‖w-z‖ / b := by
  have hh : ∀ u ∈ D, ∀ v ∈ D, height L e u - height L e v ≤ ‖u-v‖ / b := by
    intro u hu v hv
    obtain ⟨hp,hv'⟩ := psi_spec (hd hv)
    obtain ⟨n,hn⟩ := supporting_normal L.isCompact hc (Upper.frontier he hp)
    exact slope_one_side he (hd hv) (hd hu) hn hb
      (hmin (psi L e v,n) ⟨hp,show project e (psi L e v) ∈ D by rwa [hv'],hn⟩)
  rw [Real.norm_eq_abs,abs_sub_le_iff]
  exact ⟨hh w hw z hz,by rw [norm_sub_rev]; exact hh z hz w hw⟩

/-- The derivative bound of Lemma 13.2(a). This gives a Lipschitz
estimate independently of smoothness. Mathlib's gradient is defined as
zero at points where differentiability fails. -/
theorem eventual_slope (he : ‖e‖ = 1) (hc : Convex ℝ (L : Set E))
    (hi : (interior (L : Set E)).Nonempty)
    (hD : IsClosed D) (hd : D ⊆ interior (project e '' (L : Set E)))
    {K : ℕ → NonemptyCompacts E} (hK : Tendsto K atTop (𝓝 L))
    (hcK : ∀ᶠ i in atTop, Convex ℝ (K i : Set E))
    {κ : ℝ} (hκ : 0 < κ) (hmin : ∀ p ∈ pairs (L : Set E) e D, κ ≤ ⟪p.2,e⟫) :
    ∀ᶠ i in atTop, (∀ w ∈ D, ∀ z ∈ D,
        ‖height (K i) e w - height (K i) e z‖ ≤ (2/κ) * ‖w-z‖) ∧
      (∀ z ∈ interior D, ‖gradient (height (K i) e) z‖ ≤ 2/κ) := by
  filter_upwards [projected_domain hD hd hK hcK,hcK,
    normals_floor he hc hi hD hd hK hcK hκ hmin] with i hdi hci hfi
  have h : ∀ w ∈ D, ∀ z ∈ D,
      ‖height (K i) e w - height (K i) e z‖ ≤ (2/κ) * ‖w-z‖ := by
    intro w hw z hz
    convert slope he hci (hdi.trans interior_subset) (half_pos hκ) hfi hw hz using 1
    field_simp
  refine ⟨h,fun z hz => ?_⟩
  rw [gradient,LinearIsometryEquiv.norm_map]
  apply norm_fderiv_le_of_lip' ℝ (by positivity)
  filter_upwards [mem_interior_iff_mem_nhds.mp hz] with w hw
  exact h w hw z (interior_subset hz)

end CrystalLean.Shell.Chart
end
