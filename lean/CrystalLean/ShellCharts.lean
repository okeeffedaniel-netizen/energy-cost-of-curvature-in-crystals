module
public import CrystalLean.ShellNormals
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Upper graph normals, Lemma 13.2

Write the graph as the relation of attaining maximum height on a
projection fiber. Its normals over an interior patch can be characterized
by the closed condition of supporting with nonnegative vertical component.
-/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell.Chart
open TopologicalSpace Metric Set Filter Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} {e x y n : E}

abbrev Base (e : E) := (ℝ ∙ e)ᗮ

abbrev project (e : E) : E →L[ℝ] Base e := (Base e).orthogonalProjectionOnto

variable {z : Base e}

/-- The fiber of a projected interior point meets the original interior. -/
theorem interior_lift (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hz : z ∈ interior (project e '' K)) :
    ∃ y ∈ interior K, project e y = z := by
  obtain ⟨w, hw⟩ := hi
  let f := fun t : ℝ => z + t • (z - project e w)
  have hf : Continuous f := by unfold f; fun_prop
  have h₀ : f 0 ∈ interior (project e '' K) := by simpa [f] using hz
  have hnb : ∀ᶠ s in 𝓝[>] (0:ℝ), f s ∈ interior (project e '' K) :=
    (hf.continuousAt.continuousWithinAt).eventually (isOpen_interior.eventually_mem h₀)
  obtain ⟨s,hgt,hs⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and hnb).exists
  obtain ⟨u, hu, he⟩ := interior_subset hs
  let a := s/(s+1)
  let b := 1/(s+1)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hsum : a+b = 1 := by unfold a b; field_simp
  have hmul : b*s = a := by unfold a b; ring
  refine ⟨_,hc.combo_interior_self_mem_interior hw hu ha hb.le hsum,?_⟩
  rw [map_add,map_smul,map_smul,he]
  unfold f
  rw [smul_add,smul_smul,hmul,smul_sub]
  calc
    _ = a • z + b • z := by abel
    _ = _ := by rw [← add_smul,hsum,one_smul]

theorem same_fiber (h : project e x = project e y) :
    ∃ t : ℝ, x - y = t • e := by
  have h₀ : project e (x-y) = 0 := by rw [map_sub,h,sub_self]
  change (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (x-y) = 0 at h₀
  rw [Submodule.orthogonalProjectionOnto_eq_zero_iff,Submodule.orthogonal_orthogonal,
    Submodule.mem_span_singleton] at h₀
  exact ⟨h₀.choose,h₀.choose_spec.symm⟩

theorem fiber_height (he : ‖e‖ = 1) (h : project e x = project e y) :
    x - y = (⟪e,x⟫ - ⟪e,y⟫) • e := by
  obtain ⟨t,ht⟩ := same_fiber h
  rw [← inner_sub_right,ht,real_inner_smul_right,real_inner_self_eq_norm_mul_norm,he,one_mul,mul_one]

/-- The points of the upper graph of K in direction e. -/
def Upper (K : Set E) (e x : E) : Prop :=
  x ∈ K ∧ ∀ y ∈ K, project e y = project e x → ⟪e,y⟫ ≤ ⟪e,x⟫

theorem upper_exists (hK : IsCompact K) (hz : z ∈ project e '' K) :
    ∃ x, Upper K e x ∧ project e x = z := by
  let S := K ∩ {y | project e y = z}
  have hS : IsCompact S :=
    hK.inter_right (isClosed_eq (project e).continuous continuous_const)
  obtain ⟨w,hw,hwz⟩ := hz
  obtain ⟨x,hx,hmax⟩ := hS.exists_isMaxOn (show S.Nonempty from ⟨w,hw,hwz⟩)
    ((continuous_const.inner continuous_id : Continuous (fun y : E => ⟪e,y⟫)).continuousOn)
  exact ⟨x,⟨hx.1,fun y hy he => hmax (show y ∈ S from ⟨hy,he.trans hx.2⟩)⟩,hx.2⟩

theorem Upper.unique (he : ‖e‖ = 1) (hx : Upper K e x) (hy : Upper K e y)
    (h : project e x = project e y) : x = y := by
  have h₀ := le_antisymm (hy.2 x hx.1 h) (hx.2 y hy.1 h.symm)
  apply sub_eq_zero.mp
  rw [fiber_height he h,h₀,sub_self,zero_smul]

theorem Upper.frontier (he : ‖e‖ = 1) (hx : Upper K e x) : x ∈ frontier K := by
  refine ⟨subset_closure hx.1,fun hi => ?_⟩
  have hf : Continuous (fun t : ℝ => t • e + x) := by fun_prop
  have h₀ : (0:ℝ) • e + x ∈ interior K := by simpa using hi
  have hnb : ∀ᶠ s in 𝓝[>] (0:ℝ), s • e + x ∈ interior K :=
    (hf.continuousAt.continuousWithinAt).eventually (isOpen_interior.eventually_mem h₀)
  obtain ⟨s,hgt,hs⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and hnb).exists
  have hz : project e e = 0 :=
    Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero e
  have h := hx.2 _ (interior_subset hs) (by rw [map_add,map_smul,hz,smul_zero,zero_add])
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_mul_norm,he,one_mul,mul_one] at h
  linarith only [hgt,h]

theorem Upper.normal_pos (he : ‖e‖ = 1) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hz : project e x ∈ interior (project e '' K)) (hx : Upper K e x)
    (hn : UnitOuter K x n) : 0 < ⟪n,e⟫ := by
  obtain ⟨y,hy,hye⟩ := interior_lift hc hi hz
  have h := hn.strict hy
  rw [fiber_height he hye,real_inner_smul_right] at h
  by_contra! hne
  exact h.not_ge (mul_nonneg_of_nonpos_of_nonpos
    (sub_nonpos.mpr (hx.2 y (interior_subset hy) hye)) hne)

/-- Over an interior patch, the upper and lower normals are separated even
before taking compact minima. -/
theorem upper_of_nonneg (he : ‖e‖ = 1) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hz : project e x ∈ interior (project e '' K)) (hx : x ∈ K)
    (hn : UnitOuter K x n) (hne : 0 ≤ ⟪n,e⟫) : Upper K e x := by
  obtain ⟨w,hw,hwe⟩ := interior_lift hc hi hz
  have h := hn.strict hw
  rw [fiber_height he hwe,real_inner_smul_right] at h
  have hpos : 0 < ⟪n,e⟫ := hne.lt_of_ne fun ha => by
    rw [← ha,mul_zero] at h
    exact lt_irrefl _ h
  refine ⟨hx,fun y hy hye => ?_⟩
  have hs := hn.2 y hy
  rw [fiber_height he hye,real_inner_smul_right] at hs
  by_contra! hlt
  exact hs.not_gt (mul_pos (sub_pos.mpr hlt) hpos)

variable {D : Set (Base e)}

/-- Graph-normal pairs above D; the first coordinate is the actual graph
point, the second its unit supporting normal. -/
def pairs (K : Set E) (e : E) (D : Set (Base e)) : Set (E × E) :=
  {p | Upper K e p.1 ∧ project e p.1 ∈ D ∧ UnitOuter K p.1 p.2}

theorem pairs_eq (he : ‖e‖ = 1) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hd : D ⊆ interior (project e '' K)) :
    pairs K e D = (K ×ˢ sphere (0:E) 1) ∩
      ({p : E × E | project e p.1 ∈ D} ∩ {p | 0 ≤ ⟪p.2,e⟫} ∩
        {p | ∀ y ∈ K, ⟪p.2,y-p.1⟫ ≤ 0}) := by
  ext ⟨x,n⟩
  constructor
  · rintro ⟨hx,hz,hn⟩
    exact ⟨⟨hx.1,by simpa [mem_sphere] using hn.1⟩,
      ⟨hz,(Upper.normal_pos he hc hi (hd hz) hx hn).le⟩,hn.2⟩
  · rintro ⟨⟨hx,hu⟩,⟨hz,hne⟩,ho⟩
    have hn : UnitOuter K x n := ⟨by simpa [mem_sphere] using hu,ho⟩
    exact ⟨upper_of_nonneg he hc hi (hd hz) hx hn hne,hz,hn⟩

variable [FiniteDimensional ℝ E]

theorem compact_pairs (he : ‖e‖ = 1) (hK : IsCompact K)
    (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hD : IsClosed D) (hd : D ⊆ interior (project e '' K)) : IsCompact (pairs K e D) := by
  rw [pairs_eq he hc hi hd]
  apply (hK.prod (isCompact_sphere _ _)).inter_right
  refine IsClosed.inter ((hD.preimage ((project e).continuous.comp continuous_fst)).inter
    (isClosed_le continuous_const (continuous_snd.inner continuous_const))) ?_
  simp_rw [Set.ofPred_forall]
  exact isClosed_iInter fun y => isClosed_iInter fun _ =>
    isClosed_le (continuous_snd.inner (continuous_const.sub continuous_fst)) continuous_const

theorem pairs_nonempty (he : ‖e‖ = 1) (hK : IsCompact K) (hc : Convex ℝ K)
    (hne : D.Nonempty) (hd : D ⊆ project e '' K) : (pairs K e D).Nonempty := by
  obtain ⟨z,hz⟩ := hne
  obtain ⟨x,hx,hxz⟩ := upper_exists hK (hd hz)
  obtain ⟨n,hu,ho⟩ := supporting_normal hK hc (Upper.frontier he hx)
  exact ⟨(x,n),hx,hxz.symm ▸ hz,hu,ho⟩

/-- The minimum κ₀ in Lemma 13.2 is attained and strictly positive, on
any nonempty closed patch contained in the projected interior. -/
theorem kappa_pos (he : ‖e‖ = 1) (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (hD : IsClosed D) (hne : D.Nonempty)
    (hd : D ⊆ interior (project e '' K)) :
    ∃ κ : ℝ, 0 < κ ∧ IsLeast ((fun p : E × E => ⟪p.2,e⟫) '' pairs K e D) κ := by
  obtain ⟨p,hp,hmin⟩ := (compact_pairs he hK hc hi hD hd).exists_isMinOn
    (pairs_nonempty he hK hc hne (hd.trans interior_subset))
    ((continuous_snd.inner continuous_const : Continuous (fun p : E × E => ⟪p.2,e⟫)).continuousOn)
  refine ⟨⟪p.2,e⟫,Upper.normal_pos he hc hi (hd hp.2.1) hp.1 hp.2.2,⟨p,hp,rfl⟩,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  exact hmin hq

end CrystalLean.Shell.Chart
end
