module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import CrystalLean.Bridges
public import Mathlib.Tactic.FieldSimp

@[expose] public section
/-!
# Proposition 10.4, the five-ray obstruction

The two A-rays have indices 0,1, and the three C-rays have indices 2,3,4.
We use the scaled rays of §10. For a polyhedral cone, cofaciality is expressed
by an actual supporting linear form. The inputs are five exposed rays spanning
a four-dimensional space and cofacial angle data. We derive the five-vertex
bound of at most one noncofacial pair. The covering-space to link-isometry step and the
polytope theory giving these inputs are not proved here.
-/

noncomputable section
namespace CrystalLean.FiveRays
open scoped RealInnerProductSpace
open Real CrystalLean.Bridges
local notation "I" => Fin 5
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The four-vector dependence in the last paragraph of the proof. -/
theorem relation {u v x y : E}
    (hu : ⟪u,u⟫ = 1) (hv : ⟪v,v⟫ = 1) (hx : ⟪x,x⟫ = 3) (hy : ⟪y,y⟫ = 3)
    (huv : ⟪u,v⟫ = 0) (hux : ⟪u,x⟫ = 1) (huy : ⟪u,y⟫ = 1)
    (hvx : ⟪v,x⟫ = 1) (hvy : ⟪v,y⟫ = 1) (hxy : ⟪x,y⟫ = 1) :
    (2:ℝ) • (u+v) = x+y := by
  rw [← sub_eq_zero, ← @inner_self_eq_zero ℝ]
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    inner_add_left,inner_add_right, real_inner_comm u v, real_inner_comm u x,
    real_inner_comm u y, real_inner_comm v x, real_inner_comm v y, real_inner_comm x y,
    hu,hv,hx,hy,huv,hux,huy,hvx,hvy,hxy]
  norm_num

def Co (v : I → E) (i j : I) : Prop :=
  ∃ f : E →ₗ[ℝ] ℝ, f (v i) = 0 ∧ f (v j) = 0 ∧
    (∀ k, 0 ≤ f (v k)) ∧ ∃ k, 0 < f (v k)

def Exposed (v : I → E) : Prop :=
  ∀ i, ∃ f : E →ₗ[ℝ] ℝ, f (v i) = 0 ∧ ∀ k, k ≠ i → 0 < f (v k)

def OneMissing (v : I → E) : Prop :=
  ∀ i j, i < j → ¬Co v i j → ∀ k l, k < l → (k ≠ i ∨ l ≠ j) → Co v k l

variable {v : I → E}

/-- If four rays lie in one supporting hyperplane, the fifth is
cofacial with each of them. Subtract a multiple of the supporting
form to extend an exposing form from the base to the apex. -/
theorem apex (he : Exposed v) {f : E →ₗ[ℝ] ℝ} {t : I}
    (ht : 0 < f (v t)) (hz : ∀ k, k ≠ t → f (v k) = 0)
    (i : I) (hi : i ≠ t) : Co v i t := by
  obtain ⟨g,hg,hpos⟩ := he i
  let l := g - (g (v t) / f (v t)) • f
  have hl : l (v t) = 0 := by
    simp [l, div_mul_cancel₀ _ ht.ne']
  have hl' (k : I) (hk : k ≠ t) : l (v k) = g (v k) := by simp [l, hz k hk]
  refine ⟨l, (hl' i hi).trans hg, hl, ?_, ?_⟩
  · intro k
    by_cases h : k = t
    · simpa only [h,hl] using (le_refl (0:ℝ))
    rw [hl' k h]
    by_cases hki : k = i
    · simp [hki,hg]
    exact (hpos k hki).le
  · have hex : ∀ i t : I, ∃ k, k ≠ i ∧ k ≠ t := by decide
    obtain ⟨k,hki,hkt⟩ := hex i t
    exact ⟨k, (hl' k hkt).symm ▸ hpos k hki⟩

structure LocalGram (v : I → E) : Prop where
  u : ⟪v 0,v 0⟫ = 1
  w : ⟪v 1,v 1⟫ = 1
  cc_diag (i : I) : 2 ≤ i → ⟪v i,v i⟫ = 3
  aa : Co v 0 1 → ⟪v 0,v 1⟫ = 0
  ac (i j : I) : i < 2 → 2 ≤ j → Co v i j → ⟪v i,v j⟫ = 1
  cc (i j : I) : 2 ≤ i → 2 ≤ j → i ≠ j → Co v i j → ⟪v i,v j⟫ = 1

def Clique (v : I → E) (i j : I) : Prop :=
  Co v 0 i ∧ Co v 1 i ∧ Co v 0 j ∧ Co v 1 j ∧ Co v i j

theorem clique_zero (h : LocalGram v) (ha : Co v 0 1)
    {f : E →ₗ[ℝ] ℝ} (hf : ∀ k, 0 ≤ f (v k)) (h0 : f (v 0) = 0) (h1 : f (v 1) = 0)
    {i j : I} (hi : 2 ≤ i) (hj : 2 ≤ j) (hij : i ≠ j) (hc : Clique v i j) :
    f (v i) = 0 ∧ f (v j) = 0 := by
  obtain ⟨c0i,c1i,c0j,c1j,cij⟩ := hc
  have hr := relation h.u h.w (h.cc_diag i hi) (h.cc_diag j hj) (h.aa ha)
    (h.ac 0 i (by decide) hi c0i) (h.ac 0 j (by decide) hj c0j)
    (h.ac 1 i (by decide) hi c1i) (h.ac 1 j (by decide) hj c1j)
    (h.cc i j hi hj hij cij)
  have hz := congrArg f hr
  simp only [map_smul, map_add, h0, h1, smul_eq_mul] at hz
  constructor <;> linarith [hf i,hf j]

theorem clique_exists (hm : OneMissing v) :
    Clique v 2 3 ∨ Clique v 2 4 ∨ Clique v 3 4 := by
  by_cases h02 : Co v 0 2
  · by_cases h12 : Co v 1 2
    · by_cases h03 : Co v 0 3
      · by_cases h13 : Co v 1 3
        · by_cases h23 : Co v 2 3
          · exact Or.inl ⟨h02,h12,h03,h13,h23⟩
          · right; left
            refine ⟨h02,h12,?_,?_,?_⟩ <;> apply hm 2 3 (by decide) h23 <;> decide
        · right; left
          refine ⟨h02,h12,?_,?_,?_⟩ <;> apply hm 1 3 (by decide) h13 <;> decide
      · right; left
        refine ⟨h02,h12,?_,?_,?_⟩ <;> apply hm 0 3 (by decide) h03 <;> decide
    · right; right
      refine ⟨?_,?_,?_,?_,?_⟩ <;> apply hm 1 2 (by decide) h12 <;> decide
  · right; right
    refine ⟨?_,?_,?_,?_,?_⟩ <;> apply hm 0 2 (by decide) h02 <;> decide

/-- A supporting plane containing the two A-rays cannot exist. Two more
C-rays on it would make a quadrilateral base, and its apex would have to
lie on the same plane by a second application of the dependence relation. -/
theorem no_aa (he : Exposed v) (hm : OneMissing v) (h : LocalGram v) :
    ¬Co v 0 1 := by
  intro ha
  obtain ⟨f,h0,h1,hf,t,ht⟩ := id ha
  suffices bad : ∀ i j : I, 2 ≤ i → 2 ≤ j → i ≠ j → Clique v i j → False by
    rcases clique_exists hm with hc | hc | hc
    · exact bad 2 3 (by decide) (by decide) (by decide) hc
    · exact bad 2 4 (by decide) (by decide) (by decide) hc
    · exact bad 3 4 (by decide) (by decide) (by decide) hc
  intro i j hi hj hij hc
  have hz := clique_zero h ha hf h0 h1 hi hj hij hc
  have nt0 : 0 ≠ t := fun e => ht.ne' ((congrArg (fun k => f (v k)) e).symm.trans h0)
  have nt1 : 1 ≠ t := fun e => ht.ne' ((congrArg (fun k => f (v k)) e).symm.trans h1)
  have nti : i ≠ t := fun e => ht.ne' ((congrArg (fun k => f (v k)) e).symm.trans hz.1)
  have ntj : j ≠ t := fun e => ht.ne' ((congrArg (fun k => f (v k)) e).symm.trans hz.2)
  have hall (k : I) (hk : k ≠ t) : f (v k) = 0 := by
    have hk' : k = 0 ∨ k = 1 ∨ k = i ∨ k = j := by omega
    rcases hk' with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact hz.1
    · exact hz.2
  have hap := apex he ht hall
  have hc' : Clique v i t := ⟨hc.1, hc.2.1, hap 0 nt0, hap 1 nt1, hap i nti⟩
  exact ht.ne' (clique_zero h ha hf h0 h1 hi (by omega) nti hc').2

theorem co_symm {i j : I} (h : Co v i j) : Co v j i := by
  obtain ⟨f,hi,hj,hn,hp⟩ := h
  exact ⟨f,hj,hi,hn,hp⟩

/-- On distinct rays the only noncofacial pair is the A-pair. -/
theorem co_iff (he : Exposed v) (hm : OneMissing v) (h : LocalGram v)
    {i j : I} (hij : i ≠ j) : Co v i j ↔ 2 ≤ i ∨ 2 ≤ j := by
  have hn := no_aa he hm h
  constructor
  · intro hc
    by_contra contra
    rcases (show (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) by omega) with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hn hc
    · exact hn (co_symm hc)
  · intro h'
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hm 0 1 (by decide) hn i j hlt (by omega)
    · exact co_symm (hm 0 1 (by decide) hn j i hgt (by omega))

def angle (v : I → E) (i j : I) : ℝ :=
  arccos (⟪v i,v j⟫ / (‖v i‖ * ‖v j‖))

/-- Local alternatives from the cubic axes and upper bounds from link distances.
No particular noncofacial pair is specified here. -/
structure Link (v : I → E) : Prop where
  normA (i : I) : i < 2 → ‖v i‖ = 1
  normC (i : I) : 2 ≤ i → ‖v i‖ = √3
  aa : Co v 0 1 → angle v 0 1 = π/2
  ac (i j : I) : i < 2 → 2 ≤ j → Co v i j →
    (angle v i j = angleA ∨ angle v i j = π - angleA) ∧ angle v i j ≤ angleA
  cc (i j : I) : 2 ≤ i → 2 ≤ j → i ≠ j → Co v i j →
    (angle v i j = angleG ∨ angle v i j = π - angleG) ∧ angle v i j ≤ angleG

theorem pick_short {θ α : ℝ} (h : (θ = α ∨ θ = π - α) ∧ θ ≤ α) : θ = α ∨ π/2 ≤ α := by
  rcases h with ⟨h|h,hle⟩
  · exact Or.inl h
  · right; linarith

theorem ac_short (h : Link v) {i j : I} (hi : i < 2) (hj : 2 ≤ j) (hc : Co v i j) :
    angle v i j = angleA := by
  have ha : angleA < π/2 := Real.arccos_lt_pi_div_two.mpr (by positivity)
  exact (pick_short (h.ac i j hi hj hc)).resolve_right ha.not_ge

theorem cc_short (h : Link v) {i j : I} (hi : 2 ≤ i) (hj : 2 ≤ j) (hne : i ≠ j)
    (hc : Co v i j) : angle v i j = angleG := by
  have ha : angleG < π/2 := Real.arccos_lt_pi_div_two.mpr (by positivity)
  exact (pick_short (h.cc i j hi hj hne hc)).resolve_right ha.not_ge

theorem recover (x y : E) {m : ℝ} (hp : 0 < m) (hn : ‖x‖ * ‖y‖ = m)
    (ha : arccos (⟪x,y⟫ / (‖x‖ * ‖y‖)) = arccos (1/m)) (hm : 1 ≤ m) :
    ⟪x,y⟫ = 1 := by
  rw [hn] at ha
  have hb := abs_real_inner_le_norm x y
  rw [hn, abs_le] at hb
  have hl : -1 ≤ ⟪x,y⟫ / m := (le_div_iff₀ hp).mpr (by linarith)
  have hu : ⟪x,y⟫ / m ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have h' := congrArg cos ha
  rw [cos_arccos hl hu, cos_arccos ((le_div_iff₀ hp).mpr (by linarith))
    ((div_le_iff₀ hp).mpr (by linarith))] at h'
  exact (div_left_inj₀ hp.ne').mp h'

theorem local_gram (h : Link v) : LocalGram v := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  constructor
  · rw [real_inner_self_eq_norm_sq,h.normA 0 (by decide),one_pow]
  · rw [real_inner_self_eq_norm_sq,h.normA 1 (by decide),one_pow]
  · intro i hi
    rw [real_inner_self_eq_norm_sq,h.normC i hi,hs]
  · intro hc
    have he := Real.arccos_eq_pi_div_two.mp (h.aa hc)
    simpa [h.normA 0 (by decide),h.normA 1 (by decide)] using he
  · intro i j hi hj hc
    apply recover (v i) (v j) (m := √3) (by positivity) _ (ac_short h hi hj hc)
    · nlinarith [Real.sqrt_nonneg 3]
    · rw [h.normA i hi,h.normC j hj,one_mul]
  · intro i j hi hj hne hc
    apply recover (v i) (v j) (m := 3) (by norm_num) _ (cc_short h hi hj hne hc) (by norm_num)
    rw [h.normC i hi,h.normC j hj,← sq,hs]

/-- Replace the value of a form at the omitted index with a free scalar. -/
def sample (v : I → E) (r : I) : ((E →ₗ[ℝ] ℝ) × ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun x k := if k = r then x.2 else x.1 (v k)
  map_add' := by intro x y; funext k; by_cases hk : k = r <;> simp [hk]
  map_smul' := by intro c x; funext k; by_cases hk : k = r <;> simp [hk]

variable [FiniteDimensional ℝ E]

/-- If i,j are a noncofacial pair, omitting any other ray leaves a basis:
an arbitrary prescription on the remaining four rays can be interpolated. -/
theorem interpolate (hd : Module.finrank ℝ E = 4) (hs : Submodule.span ℝ (Set.range v) = ⊤)
    {i j r : I} (hn : ¬Co v i j) (hi : i ≠ r) (hj : j ≠ r) (t : I → ℝ) :
    ∃ f : E →ₗ[ℝ] ℝ, ∀ k, k ≠ r → f (v k) = t k := by
  have hinj : Function.Injective (sample v r) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨f,a⟩ ha
    have hz (k : I) (hk : k ≠ r) : f (v k) = 0 := by
      simpa [sample,hk] using congrFun ha k
    have hr : f (v r) = 0 := by
      by_contra hr
      let g := (f (v r))⁻¹ • f
      have hg (k : I) (hk : k ≠ r) : g (v k) = 0 := by simp [g,hz k hk]
      have hg' : 0 < g (v r) := by simp [g,hr]
      apply hn
      refine ⟨g,hg i hi,hg j hj,?_,r,hg'⟩
      intro k
      by_cases hk : k = r
      · exact hk.symm ▸ hg'.le
      · exact (hg k hk).ge
    have hf : f = 0 := by
      apply LinearMap.ext_on_range hs
      intro k
      by_cases hk : k = r
      · simp [hk,hr]
      · exact hz k hk
    have hzero : a = 0 := by simpa [sample] using congrFun ha r
    exact Prod.ext hf hzero
  have hdim : Module.finrank ℝ ((E →ₗ[ℝ] ℝ) × ℝ) = Module.finrank ℝ (I → ℝ) := by
    rw [Module.finrank_prod,Module.finrank_linearMap_self,hd,Module.finrank_self,
      Module.finrank_pi,Fintype.card_fin]
  obtain ⟨⟨f,a⟩,hf⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj t
  exact ⟨f, fun k hk => by simpa [sample,hk] using congrFun hf k⟩

/-- The five-vertex cofacial bound from rank and exposure alone. -/
theorem one_missing (hd : Module.finrank ℝ E = 4) (hs : Submodule.span ℝ (Set.range v) = ⊤)
    (he : Exposed v) : OneMissing v := by
  intro i j hij hn k l hkl hdiff
  have chooseOmitted : ∀ i j k l : I, ∃ r, i ≠ r ∧ j ≠ r ∧ k ≠ r ∧ l ≠ r := by decide
  obtain ⟨r,hir,hjr,hkr,hlr⟩ := chooseOmitted i j k l
  obtain ⟨u,hui,huj⟩ : ∃ u, (u = k ∨ u = l) ∧ u ≠ i ∧ u ≠ j := by
    by_cases hk : k = i ∨ k = j
    · exact ⟨l,Or.inr rfl,by omega⟩
    · exact ⟨k,Or.inl rfl,by omega⟩
  obtain ⟨z,hz⟩ : ∃ z, (z = i ∨ z = j) ∧ (k = i ∨ k = j → k = z) ∧
      (l = i ∨ l = j → l = z) := by
    by_cases hi : i = k ∨ i = l
    · exact ⟨i, by omega⟩
    · exact ⟨j, by omega⟩
  obtain ⟨g,hg,hpos⟩ := he z
  have gn (a : I) : 0 ≤ g (v a) := by
    by_cases ha : a = z
    · simp [ha,hg]
    exact (hpos a ha).le
  let t (a : I) := if a = i ∨ a = j then 0 else g (v a)
  obtain ⟨f,hf⟩ := interpolate hd hs hn hir hjr t
  have hi : f (v i) = 0 := by simp [hf i hir,t]
  have hj : f (v j) = 0 := by simp [hf j hjr,t]
  have hr : f (v r) < 0 := by
    by_contra! hr
    apply hn
    refine ⟨f,hi,hj,?_,u,?_⟩
    · intro a
      by_cases har : a = r
      · exact har.symm ▸ hr
      rw [hf a har]
      unfold t
      split <;> first | exact le_rfl | exact gn a
    · rw [hf u (by omega)]
      simpa [t,huj.1,huj.2] using hpos u (by omega)
  refine ⟨g-f,?_,?_,?_,r,?_⟩
  · simp only [LinearMap.sub_apply,hf k hkr,t]
    split
    · next hk => rw [hz.2.1 hk,hg,sub_zero]
    · exact sub_self _
  · simp only [LinearMap.sub_apply,hf l hlr,t]
    split
    · next hl => rw [hz.2.2 hl,hg,sub_zero]
    · exact sub_self _
  · intro a
    rw [LinearMap.sub_apply,sub_nonneg]
    by_cases har : a = r
    · subst a
      exact hr.le.trans (gn r)
    rw [hf a har]
    unfold t
    split <;> first | exact gn a | exact le_rfl
  · rw [LinearMap.sub_apply]
    linarith [gn r]

/-- Omit an apex b and an equatorial ray t. The other three indices
are precisely the zero set of one supporting form. -/
theorem triangle_support (hd : Module.finrank ℝ E = 4)
    (hs : Submodule.span ℝ (Set.range v) = ⊤) (he : Exposed v) (hn : ¬Co v 0 1)
    {b t : I} (hb : b < 2) (ht : 2 ≤ t) :
    ∃ f : E →ₗ[ℝ] ℝ, f (v b) = 1 ∧ 0 < f (v t) ∧
      ∀ k, k ≠ b → k ≠ t → f (v k) = 0 := by
  obtain ⟨f,hf⟩ := interpolate hd hs hn (r := t) (by omega) (by omega)
    (fun k => if k = b then 1 else 0)
  have fb : f (v b) = 1 := by simp [hf b (by omega)]
  have fz (k : I) (hk : k ≠ b) (hk' : k ≠ t) : f (v k) = 0 := by simp [hf k hk',hk]
  refine ⟨f,fb,?_,fz⟩
  by_contra! ft
  obtain ⟨a,ha,hab⟩ : ∃ a : I, a < 2 ∧ a ≠ b := by
    by_cases hb' : b = 0
    · exact ⟨1,by omega⟩
    · exact ⟨0,by omega⟩
  obtain ⟨g,ga,gp⟩ := he a
  let l := g - (g (v b)) • f
  have la : l (v a) = 0 := by simp [l,ga,fz a hab (by omega)]
  have lb : l (v b) = 0 := by simp [l,fb]
  have lz (k : I) (hk : k < 2) : l (v k) = 0 := by
    rcases (show k = a ∨ k = b by omega) with rfl | rfl
    · exact la
    · exact lb
  have lp (k : I) (hk : 2 ≤ k) : 0 < l (v k) := by
    have fk : f (v k) ≤ 0 := by
      by_cases hkt : k = t
      · exact hkt.symm ▸ ft
      exact (fz k (by omega) hkt).le
    exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos (gp b hab.symm).le fk).trans_lt
      (gp k (by omega)))
  apply hn
  refine ⟨l,lz 0 (by decide),lz 1 (by decide),?_,t,lp t ht⟩
  intro k
  rcases lt_or_ge k 2 with hk | hk
  · exact (lz k hk).ge
  · exact (lp k hk).le

omit [FiniteDimensional ℝ E] in
/-- Every proper supporting zero set is contained in one of those triangles.
Together with triangle_support this describes the maximal proper faces. -/
theorem support_contained (he : Exposed v) (hn : ¬Co v 0 1) (f : E →ₗ[ℝ] ℝ)
    (hf : ∀ k, 0 ≤ f (v k)) (hp : ∃ k, 0 < f (v k)) :
    ∃ b t : I, b < 2 ∧ 2 ≤ t ∧ 0 < f (v b) ∧ 0 < f (v t) := by
  have hA : ∃ b : I, b < 2 ∧ 0 < f (v b) := by
    by_contra! h
    exact hn ⟨f, le_antisymm (h 0 (by decide)) (hf 0),
      le_antisymm (h 1 (by decide)) (hf 1),hf,hp⟩
  obtain ⟨b,hb,hfb⟩ := hA
  suffices hc : ∃ t : I, 2 ≤ t ∧ 0 < f (v t) by
    obtain ⟨t,ht,hft⟩ := hc
    exact ⟨b,t,hb,ht,hfb,hft⟩
  by_contra! hc
  obtain ⟨g,g0,gp⟩ := he 0
  obtain ⟨l,l1,lp⟩ := he 1
  have g1 := gp 1 (by decide)
  have l0 := lp 0 (by decide)
  let c := f (v 1) / g (v 1)
  let d := f (v 0) / l (v 0)
  let m := c • g + d • l - f
  have m0 : m (v 0) = 0 := by simp [m,d,g0,div_mul_cancel₀ _ l0.ne']
  have m1 : m (v 1) = 0 := by simp [m,c,l1,div_mul_cancel₀ _ g1.ne']
  have mp (k : I) (hk : 2 ≤ k) : 0 < m (v k) := by
    have gk := gp k (by omega)
    have lk := lp k (by omega)
    have cp : 0 ≤ c := div_nonneg (hf 1) g1.le
    have dp : 0 ≤ d := div_nonneg (hf 0) l0.le
    change 0 < c * g (v k) + d * l (v k) - f (v k)
    apply sub_pos.mpr
    apply lt_of_le_of_lt (hc k hk)
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
    · exact add_pos_of_nonneg_of_pos (mul_nonneg cp gk.le) (mul_pos (div_pos hfb l0) lk)
    · exact add_pos_of_pos_of_nonneg (mul_pos (div_pos hfb g1) gk) (mul_nonneg dp lk.le)
  apply hn
  refine ⟨m,m0,m1,?_,2,mp 2 (by decide)⟩
  intro k
  rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk
  · exact m0.ge
  · exact m1.ge
  · exact (mp k hk).le

theorem five_ray_angles (hd : Module.finrank ℝ E = 4) (hs : Submodule.span ℝ (Set.range v) = ⊤)
    (he : Exposed v) (h : Link v) :
    (∀ i j : I, i ≠ j → (Co v i j ↔ 2 ≤ i ∨ 2 ≤ j)) ∧
    (∀ i j : I, i < 2 → 2 ≤ j → angle v i j = angleA) ∧
    (∀ i j : I, 2 ≤ i → 2 ≤ j → i ≠ j → angle v i j = angleG) := by
  have hc := @co_iff _ _ _ v he (one_missing hd hs he) (local_gram h)
  refine ⟨fun _ _ hij => hc hij,?_,?_⟩
  · intro i j hi hj
    exact ac_short h hi hj ((hc (by omega : i ≠ j)).mpr (Or.inr hj))
  · intro i j hi hj hij
    exact cc_short h hi hj hij ((hc hij).mpr (Or.inl hi))

/-- A set of ray indices is contained in a proper face iff it fits into
one of the six triangular faces of the bipyramid. The omitted indices
are one A-ray and one C-ray. -/
theorem bipyramid (hd : Module.finrank ℝ E = 4) (hs : Submodule.span ℝ (Set.range v) = ⊤)
    (he : Exposed v) (h : Link v) (s : Set I) :
    (∃ f : E →ₗ[ℝ] ℝ, (∀ k, 0 ≤ f (v k)) ∧ (∃ k, 0 < f (v k)) ∧
      ∀ k ∈ s, f (v k) = 0) ↔
    ∃ b t : I, b < 2 ∧ 2 ≤ t ∧ b ∉ s ∧ t ∉ s := by
  have hn := no_aa he (one_missing hd hs he) (local_gram h)
  constructor
  · rintro ⟨f,hf,hp,hz⟩
    obtain ⟨b,t,hb,ht,hfb,hft⟩ := support_contained he hn f hf hp
    exact ⟨b,t,hb,ht,fun hbs => hfb.ne' (hz b hbs),fun hts => hft.ne' (hz t hts)⟩
  · rintro ⟨b,t,hb,ht,hbs,hts⟩
    obtain ⟨f,fb,ft,fz⟩ := triangle_support hd hs he hn hb ht
    refine ⟨f,?_,⟨t,ft⟩,?_⟩
    · intro k
      by_cases hkb : k = b
      · simp [hkb,fb]
      by_cases hkt : k = t
      · exact hkt.symm ▸ ft.le
      exact (fz k hkb hkt).ge
    · intro k hk
      exact fz k (fun e => hbs (e ▸ hk)) (fun e => hts (e ▸ hk))

end CrystalLean.FiveRays
