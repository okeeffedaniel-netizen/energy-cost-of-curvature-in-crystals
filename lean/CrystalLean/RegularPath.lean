module
public import CrystalLean.RidgeWalk
public import Mathlib.Topology.UnitInterval

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace unitInterval
open Set

/-! # Finite unfoldings along continuous regular paths

The locus used here consists of points of P with one supporting facet or
two supporting facets meeting along a ridge. Each chart is based at a
point of this locus. Its ambient open set excludes every supporting
facet plane not through the centre. On each incident facet the chart
is a translated linear isometry, and these formulas agree on overlaps.
Transitions below refer to the linear parts of these unfoldings.

The results concern these explicit charts. Identifying the locus with
the intrinsic regular stratum and the unfoldings with local isometries
for the intrinsic length metric are separate geometric assertions. -/

namespace ModelUnfolding

abbrev FaceKey (P : Set E) := ↥{q : E × ℝ | Facet P q.1 q.2}
variable {P : Set E}

namespace FaceKey

abbrev n (f : FaceKey P) := f.val.1
abbrev b (f : FaceKey P) := f.val.2
theorem facet (f : FaceKey P) : Facet P f.n f.b := f.property

def through (f : FaceKey P) (x : E) : Prop := ⟪f.n,x⟫ = f.b

end FaceKey

/-- Exactly one facet, or exactly two which share a ridge. -/
def RegularAt (P : Set E) (x : E) : Prop :=
  x ∈ P ∧ ((∃ f : FaceKey P, ∀ g : FaceKey P, g.through x ↔ g = f) ∨
    ∃ f g : FaceKey P, Adjacent P f.n f.b g.n g.b ∧
      ∀ k : FaceKey P, k.through x ↔ k = f ∨ k = g)

variable {x y : E} {f g : FaceKey P}

theorem RegularAt.face (h : RegularAt P x) : ∃ f : FaceKey P, f.through x := by
  rcases h.2 with ⟨u,hu⟩|⟨u,v,_,hu⟩
  · exact ⟨u,(hu u).mpr rfl⟩
  · exact ⟨u,(hu u).mpr (.inl rfl)⟩

theorem RegularAt.adjacent (h : RegularAt P x) (hf : f.through x) (hg : g.through x)
    (hne : f ≠ g) : Adjacent P f.n f.b g.n g.b := by
  rcases h.2 with ⟨u,hu⟩|⟨u,v,ha,hu⟩
  · exact (hne (((hu _).mp hf).trans ((hu _).mp hg).symm)).elim
  · rcases (hu _).mp hf with rfl|rfl <;> rcases (hu _).mp hg with rfl|rfl
    · exact (hne rfl).elim
    · exact ha
    · exact ha.symm
    · exact (hne rfl).elim

structure FoldChart (P : Set E) where
  center : E
  regular : RegularAt P center
  base : FaceKey P
  incident : base.through center

namespace FoldChart
variable (C : FoldChart P)

/-- Relative to P, every incident face at a point of this open set passes
through the centre of the chart. -/
def domain : Set E := {y | ∀ f : FaceKey P, f.through y → f.through C.center}

theorem center_mem : C.center ∈ C.domain := fun _ h => h

theorem domain_open (hfin : Set.Finite {q : E × ℝ | Facet P q.1 q.2}) : IsOpen C.domain := by
  let : Finite (FaceKey P) := hfin.to_subtype
  have he : C.domain = ⋂ f : FaceKey P, {y | f.through y → f.through C.center} := by
    ext y
    simp [domain]
  rw [he]
  apply isOpen_iInter_of_finite
  intro f
  by_cases h : f.through C.center
  · simp [h]
  · simp only [h,imp_false]
    exact (isClosed_eq (show Continuous fun y : E => ⟪f.n,y⟫ by fun_prop)
      (continuous_const (y := f.b))).isOpen_compl

/-- Isometric linear part on a facet, pointing into the base tangent space. -/
def frame (f : FaceKey P) : E ≃ₗᵢ[ℝ] E := by
  classical
  exact if f = C.base then LinearIsometryEquiv.refl ℝ E else turn f.n C.base.n

theorem frame_normal (f : FaceKey P) : C.frame f f.n = C.base.n := by
  classical
  unfold frame
  split
  · rename_i he
    rw [he]
    rfl
  · exact turn_normal (f.facet.1.trans C.base.facet.1.symm)

theorem frame_walk (hf : f.through C.center) :
    RidgeWalk P f.n f.b C.base.n C.base.b (C.frame f) := by
  classical
  unfold frame
  split
  · rename_i he
    rw [he]
    exact .start C.base.facet
  · rename_i hne
    have hw := RidgeWalk.step (.start f.facet) (C.regular.adjacent hf C.incident hne)
    rwa [LinearIsometryEquiv.refl_trans] at hw

theorem frame_common (hf : f.through C.center) (hy : f.through y) (hb : C.base.through y) :
    C.frame f (y - C.center) = y - C.center := by
  classical
  unfold frame
  split
  · rfl
  · apply turn_common
    · rw [inner_sub_right,hy,hf,sub_self]
    · rw [inner_sub_right,hb,C.incident,sub_self]

theorem frame_agree (hy : y ∈ C.domain) (hf : f.through y) (hg : g.through y) :
    C.frame f (y - C.center) = C.frame g (y - C.center) := by
  by_cases he : f = g
  · rw [he]
  have hb : C.base.through y := by
    have h₁ := hy f hf
    have h₂ := hy g hg
    have h₃ := C.incident
    rcases C.regular.2 with ⟨u,hu⟩|⟨u,v,_,hu⟩
    · exact (he (((hu _).mp h₁).trans ((hu _).mp h₂).symm)).elim
    · have h₄ := (hu _).mp h₁
      have h₅ := (hu _).mp h₂
      have h₆ := (hu _).mp h₃
      have hb : C.base = f ∨ C.base = g := by grind
      rcases hb with e|e
      · rwa [e]
      · rwa [e]
  rw [C.frame_common (hy f hf) hf hb,C.frame_common (hy g hg) hg hb]

/-- A single formula on the regular domain, independent of which
of the incident faces at y is used. -/
def unfoldPoint (y : E) : E := by
  classical
  exact if h : RegularAt P y then C.frame h.face.choose (y - C.center) else 0

theorem unfold_on (hr : RegularAt P y) (hy : y ∈ C.domain) (hf : f.through y) :
    C.unfoldPoint y = C.frame f (y - C.center) := by
  classical
  unfold unfoldPoint
  rw [dite_eq_left hr]
  exact C.frame_agree hy hr.face.choose_spec hf

theorem unfold_tangent (hr : RegularAt P y) (hy : y ∈ C.domain) :
    ⟪C.base.n,C.unfoldPoint y⟫ = 0 := by
  obtain ⟨f,hf⟩ := hr.face
  rw [C.unfold_on hr hy hf,← C.frame_normal f,LinearIsometryEquiv.inner_map_map,
    inner_sub_right,hf,hy f hf,sub_self]

theorem unfold_dist (hr : RegularAt P x) (hs : RegularAt P y)
    (hx : x ∈ C.domain) (hy : y ∈ C.domain) (hf : f.through x) (hg : f.through y) :
    dist (C.unfoldPoint x) (C.unfoldPoint y) = dist x y := by
  rw [C.unfold_on hr hx hf,C.unfold_on hs hy hg,LinearIsometryEquiv.dist_map,dist_sub_right]

theorem unfold_continuous (hfin : Set.Finite {q : E × ℝ | Facet P q.1 q.2}) :
    ContinuousOn C.unfoldPoint (C.domain ∩ {y | RegularAt P y}) := by
  intro x hx
  have hr : RegularAt P x := hx.2
  obtain ⟨f,hf⟩ := hr.face
  let D : FoldChart P := ⟨x,hr,f,hf⟩
  obtain ⟨δ,hδ,hD⟩ := Metric.isOpen_iff.mp (D.domain_open hfin) _ D.center_mem
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  refine ⟨min δ ε,lt_min hδ hε,?_⟩
  intro y hy hxy
  have hs : RegularAt P y := hy.2
  obtain ⟨g,hg⟩ := hs.face
  have hd : y ∈ D.domain := hD (Metric.mem_ball.mpr (lt_min_iff.mp hxy).1)
  rw [C.unfold_dist hs hr hy.1 hx.1 hg (hd g hg)]
  exact (lt_min_iff.mp hxy).2

def transport (f g : FaceKey P) := (C.frame f).trans (C.frame g).symm

theorem transport_walk (hx : x ∈ C.domain) (hy : y ∈ C.domain)
    (hf : f.through x) (hg : g.through y) :
    RidgeWalk P f.n f.b g.n g.b (C.transport f g) :=
  (C.frame_walk (hx _ hf)).append (C.frame_walk (hy _ hg)).reverse

end FoldChart

variable {γ : I → E}

/-- A finite partition and one unfolding on each closed piece. Repeated
division points are allowed. -/
def InCharts (γ : I → E) (N : ℕ) (t : ℕ → I) (C : ℕ → FoldChart P) : Prop :=
  t 0 = 0 ∧ Monotone t ∧ t N = 1 ∧
  ∀ i < N, ∀ u ∈ Icc (t i) (t (i+1)), γ u ∈ (C i).domain

theorem subdivision (hfin : Set.Finite {q : E × ℝ | Facet P q.1 q.2})
    (hc : Continuous γ) (hr : ∀ t, RegularAt P (γ t)) :
    ∃ (N : ℕ) (t : ℕ → I) (C : ℕ → FoldChart P), InCharts γ N t C := by
  let U (C : FoldChart P) := γ ⁻¹' C.domain
  have hu (C : FoldChart P) : IsOpen (U C) := (C.domain_open hfin).preimage hc
  have hcover : (univ : Set I) ⊆ ⋃ C, U C := by
    intro t _
    obtain ⟨f,hf⟩ := (hr t).face
    let C : FoldChart P := ⟨γ t,hr t,f,hf⟩
    exact mem_iUnion.mpr ⟨C,C.center_mem⟩
  obtain ⟨t,h₀,hm,⟨N,hN⟩,hs⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hu hcover
  choose C hC using hs
  exact ⟨N,t,C,h₀,hm,hN N le_rfl,fun i _ u hu => hC i hu⟩

/-- Apply each piece's entry frame and then the inverse exit frame.
At a shared endpoint the same incident facet is used on both pieces. -/
def unfoldProduct (C : ℕ → FoldChart P) (F : ℕ → FaceKey P) : ℕ → (E ≃ₗᵢ[ℝ] E)
  | 0 => LinearIsometryEquiv.refl ℝ E
  | i+1 => (unfoldProduct C F i).trans ((C i).transport (F i) (F (i+1)))

/-- Transport specified directly by a chart subdivision. No walks or
triad constraints occur in this definition. -/
def ChartTransport (P : Set E) (γ : I → E) (f g : FaceKey P) (T : E ≃ₗᵢ[ℝ] E) : Prop :=
  Continuous γ ∧ (∀ u, RegularAt P (γ u)) ∧
  ∃ (N : ℕ) (t : ℕ → I) (C : ℕ → FoldChart P) (F : ℕ → FaceKey P),
    InCharts γ N t C ∧ F 0 = f ∧ F N = g ∧
    (∀ i ≤ N, (F i).through (γ (t i))) ∧ unfoldProduct C F N = T

theorem chartTransport_exists (hfin : Set.Finite {q : E × ℝ | Facet P q.1 q.2})
    (hc : Continuous γ) (hr : ∀ t, RegularAt P (γ t))
    (hf : f.through (γ 0)) (hg : g.through (γ 1)) :
    ∃ T, ChartTransport P γ f g T := by
  obtain ⟨N,t,C,h⟩ := subdivision hfin hc hr
  have hn : N ≠ 0 := by
    intro e
    have h' := h.2.2.1
    rw [e,h.1] at h'
    exact zero_ne_one h'
  let F (i : ℕ) := if i = 0 then f else if i = N then g else (hr (t i)).face.choose
  refine ⟨_,hc,hr,N,t,C,F,h,by simp [F],by simp [F,hn],?_,rfl⟩
  intro i _
  by_cases h₀ : i = 0
  · simpa [F,h₀,h.1] using hf
  by_cases hN : i = N
  · simpa [F,hN,hn,h.2.2.1] using hg
  simp only [F,ite_eq_right h₀,ite_eq_right hN]
  exact (hr (t i)).face.choose_spec

theorem ChartTransport.ridge {T : E ≃ₗᵢ[ℝ] E} (h : ChartTransport P γ f g T) :
    RidgeWalk P f.n f.b g.n g.b T := by
  obtain ⟨_,_,N,t,C,F,⟨_,hm,_,hs⟩,rfl,rfl,hF,rfl⟩ := h
  have hw (i : ℕ) (hi : i ≤ N) :
      RidgeWalk P (F 0).n (F 0).b (F i).n (F i).b (unfoldProduct C F i) := by
    induction i with
    | zero => exact .start (F 0).facet
    | succ i ih =>
      have hle := hm (Nat.le_succ i)
      have h₁ := hs i hi (t i) ⟨le_rfl,hle⟩
      have h₂ := hs i hi (t (i+1)) ⟨hle,le_rfl⟩
      have hi' : i ≤ N := by omega
      rw [unfoldProduct]
      exact (ih hi').append ((C i).transport_walk h₁ h₂ (hF i hi') (hF _ hi))
  exact hw N le_rfl

end ModelUnfolding
open ModelUnfolding

private theorem finite_facet_index {P : Set E} {ι : Type*} [Finite ι] (N : ι → E) (B : ι → ℝ)
    (hf : ∀ {n b}, Facet P n b → ∃ i, n = N i ∧ b = B i) :
    Set.Finite {q : E × ℝ | Facet P q.1 q.2} := by
  apply (finite_range (fun i => (N i,B i))).subset
  rintro ⟨n,b⟩ h
  obtain ⟨i,hn,hb⟩ := hf h
  exact ⟨i,Prod.ext hn.symm hb.symm⟩

theorem Model.facets_finite {P : Set E} (h : Model P) :
    Set.Finite {q : E × ℝ | Facet P q.1 q.2} := by
  cases h with
  | box l hl =>
    exact finite_facet_index BoxTriads.normal (BoxTriads.bound l)
      (BoxTriads.facet_index hl)
  | simplex =>
    exact finite_facet_index SimplexTriads.normal SimplexTriads.bound
      SimplexTriads.facet_index
  | prism L hL =>
    exact finite_facet_index PrismTriads.normal (PrismTriads.offset L)
      (PrismTriads.facet_index hL)

theorem Listed.facets_finite {P : Set E} (h : Listed P) :
    Set.Finite {q : E × ℝ | Facet P q.1 q.2} := by
  obtain ⟨M,o,Q,s,hm,hs,rfl⟩ := h
  apply (hm.facets_finite.image (fun q => (Q q.1,⟪Q q.1,o⟫ + s*q.2))).subset
  rintro ⟨n,b⟩ hf
  have hf' : Facet (simil o Q s '' M) n b := hf
  refine ⟨(Q.symm n,pullBound o s n b),pull_facet o Q s hs hf',?_⟩
  change (Q (Q.symm n),⟪Q (Q.symm n),o⟫ + s * pullBound o s n b) = (n,b)
  rw [Q.apply_symm_apply,pullBound,mul_div_cancel₀ _ hs.ne']
  exact Prod.ext rfl (by dsimp; ring)

theorem Listed.regular_exists {P : Set E} (h : Listed P) {γ : I → E}
    (hc : Continuous γ) (hr : ∀ t, RegularAt P (γ t))
    {f g : FaceKey P} (hf : f.through (γ 0)) (hg : g.through (γ 1)) :
    ∃ T, ChartTransport P γ f g T :=
  chartTransport_exists h.facets_finite hc hr hf hg

/-- A single triad at the base facet works for every closed regular
path and every choice of the subdivision and incident facets. -/
theorem Listed.regular_transport {P : Set E} (h : Listed P) (hi : (interior P).Nonempty)
    (f : FaceKey P) :
    ∃ a, Triad f.n a ∧ ∀ γ : I → E, γ 1 = γ 0 → ∀ T, ChartTransport P γ f f T →
      T f.n = f.n ∧ T.toLinearMap.det = 1 ∧ T '' lines a = lines a := by
  obtain ⟨a,ha,hw⟩ := h.closed_walks hi f.facet
  exact ⟨a,ha,fun _ _ T ht => hw T ht.ridge.walk⟩

end CrystalLean.Classification
end
