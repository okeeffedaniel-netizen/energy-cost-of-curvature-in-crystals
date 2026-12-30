module
public import CrystalLean.RegularPath
public import CrystalLean.FiniteFacets
public import Mathlib.Tactic.LinearCombination

@[expose] public section
/-! Regular centres for facet and ridge charts in §8.2. In four dimensions,
three distinct facets cannot share a noncollinear triple. Indeed their
private points would supply three further independent directions besides
the two independent displacements of the triple. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.ModelUnfolding
open Set
open scoped RealInnerProductSpace

variable {P : Set E}

/-- The centre of a relatively open facet ball lies on that facet alone. -/
theorem FaceKey.center (f : FaceKey P) (hi : (interior P).Nonempty) :
    ∃ x ∈ P, ∀ g : FaceKey P, g.through x ↔ g = f := by
  obtain ⟨x,hx,hn,ε,hε,hball⟩ := f.facet.2.2
  refine ⟨x,hx,fun g => ⟨fun hg => ?_, ?_⟩⟩
  · obtain ⟨en,eb⟩ := f.facet.eq_of_ball g.facet hi hx hn hg hε hball
    exact Subtype.ext (Prod.ext en.symm eb.symm)
  · rintro rfl
    exact hn

private theorem triple_independent {x y z : E} (h : ¬ Collinear ℝ ({x,y,z} : Set E)) :
    LinearIndependent ℝ ![y-x,z-x] := by
  have ha := affineIndependent_iff_not_collinear_set.mpr h
  have hb := (affineIndependent_iff_linearIndependent_vsub ℝ _ 0).mp ha
  let p : Fin 2 → {i : Fin 3 // i ≠ 0} := ![⟨1,by decide⟩,⟨2,by decide⟩]
  have hp : Function.Injective p := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  convert hb.comp p hp using 1
  funext i
  fin_cases i <;> rfl

private theorem three_coefficients {a b c x y u v w z : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hz : 0 < z)
    (h₁ : b*x+c*y = 0) (h₂ : a*u+c*v = 0) (h₃ : a*w+b*z = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h : (u*y*z+w*x*v)*a = 0 := by
    linear_combination (-v*z)*h₁ + (y*z)*h₂ + (x*v)*h₃
  have ha := (mul_eq_zero.mp h).resolve_left (by positivity)
  rw [ha,zero_mul,zero_add] at h₂ h₃
  exact ⟨ha,(mul_eq_zero.mp h₃).resolve_right hz.ne',(mul_eq_zero.mp h₂).resolve_right hv.ne'⟩

private theorem five_directions {u v p q r a b c : E}
    (hl : LinearIndependent ℝ ![u,v])
    (ha : ⟪a,u⟫ = 0 ∧ ⟪a,v⟫ = 0 ∧ ⟪a,p⟫ = 0 ∧ 0 < ⟪a,q⟫ ∧ 0 < ⟪a,r⟫)
    (hb : ⟪b,u⟫ = 0 ∧ ⟪b,v⟫ = 0 ∧ ⟪b,q⟫ = 0 ∧ 0 < ⟪b,p⟫ ∧ 0 < ⟪b,r⟫)
    (hc : ⟪c,u⟫ = 0 ∧ ⟪c,v⟫ = 0 ∧ ⟪c,r⟫ = 0 ∧ 0 < ⟪c,p⟫ ∧ 0 < ⟪c,q⟫) :
    False := by
  suffices h : LinearIndependent ℝ ![u,v,p,q,r] by
    have hd := h.fintype_card_le_finrank
    simp [E] at hd
  apply Fintype.linearIndependent_iff.mpr
  intro d hd i
  simp [Fin.sum_univ_succ] at hd
  change d 0 • u + (d 1 • v + (d 2 • p + (d 3 • q + d 4 • r))) = 0 at hd
  have eq (w : E) := congrArg (fun z : E => ⟪w,z⟫) hd
  obtain ⟨a₁,a₂,a₃,a₄,a₅⟩ := ha
  obtain ⟨b₁,b₂,b₃,b₄,b₅⟩ := hb
  obtain ⟨c₁,c₂,c₃,c₄,c₅⟩ := hc
  obtain ⟨d₂,d₃,d₄⟩ := three_coefficients (a := d 2) (b := d 3) (c := d 4)
    a₄ a₅ b₄ b₅ c₄ c₅
    (by simpa only [inner_add_right, real_inner_smul_right, a₁,a₂,a₃, mul_zero, zero_add,
      inner_zero_right] using eq a)
    (by simpa only [inner_add_right, real_inner_smul_right, b₁,b₂,b₃, mul_zero, zero_add,
      inner_zero_right] using eq b)
    (by simpa only [inner_add_right, real_inner_smul_right, c₁,c₂,c₃, mul_zero, zero_add,
      add_zero, inner_zero_right] using eq c)
  simp only [d₂,d₃,d₄,zero_smul,add_zero] at hd
  have e := Fintype.linearIndependent_iff.mp hl ![d 0,d 1] (by
    simpa [Fin.sum_univ_succ] using hd)
  fin_cases i
  · exact e 0
  · exact e 1
  · exact d₂
  · exact d₃
  · exact d₄

variable {f g k : FaceKey P} {x y z : E}

/-- Any facet containing the same noncollinear triple as two distinct
facets must be one of those two. -/
theorem FaceKey.eq_of_shared_triple (hi : (interior P).Nonempty)
    (hfg : f ≠ g) (h : ¬ Collinear ℝ ({x,y,z} : Set E))
    (hf : f.through x ∧ f.through y ∧ f.through z)
    (hg : g.through x ∧ g.through y ∧ g.through z)
    (hk : k.through x ∧ k.through y ∧ k.through z) : k = f ∨ k = g := by
  by_contra! hne
  obtain ⟨p,hp,fp⟩ := f.center hi
  obtain ⟨q,hq,gq⟩ := g.center hi
  obtain ⟨r,hr,kr⟩ := k.center hi
  have zero {a : FaceKey P} {u v : E} (hu : a.through u) (hv : a.through v) :
      ⟪a.n,u-v⟫ = 0 := by
    rw [inner_sub_right,hu,hv,sub_self]
  have pos {a b : FaceKey P} {u : E} (hu : u ∈ P) (hx : a.through x)
      (hb : ∀ l : FaceKey P, l.through u ↔ l = b) (hab : a ≠ b) :
      0 < ⟪a.n,x-u⟫ := by
    rw [inner_sub_right,hx]
    exact sub_pos.mpr (lt_of_le_of_ne (a.facet.2.1 u hu) (fun e => hab ((hb a).mp e)))
  exact five_directions (triple_independent h)
    ⟨zero hf.2.1 hf.1, zero hf.2.2 hf.1, zero hf.1 ((fp f).mpr rfl),
      pos hq hf.1 gq hfg, pos hr hf.1 kr hne.1.symm⟩
    ⟨zero hg.2.1 hg.1, zero hg.2.2 hg.1, zero hg.1 ((gq g).mpr rfl),
      pos hp hg.1 fp hfg.symm, pos hr hg.1 kr hne.2.symm⟩
    ⟨zero hk.2.1 hk.1, zero hk.2.2 hk.1, zero hk.1 ((kr k).mpr rfl),
      pos hp hk.1 fp hne.1, pos hq hk.1 gq hne.2⟩

/-- At the barycentre of a triangle in a ridge, exactly its two defining
facets are incident. Convexity puts the barycentre in the polytope. -/
theorem Adjacent.center (ha : Adjacent P f.n f.b g.n g.b)
    (hi : (interior P).Nonempty) (hc : Convex ℝ P) :
    ∃ w ∈ P, ∀ k : FaceKey P, k.through w ↔ k = f ∨ k = g := by
  obtain ⟨x,y,z,hn,hxyz⟩ := ha.shared
  obtain ⟨hx,fx,gx⟩ := hxyz x (by simp)
  obtain ⟨hy,fy,gy⟩ := hxyz y (by simp)
  obtain ⟨hz,fz,gz⟩ := hxyz z (by simp)
  let u := (1/2 : ℝ) • y + (1/2 : ℝ) • z
  let w := (1/3 : ℝ) • x + (2/3 : ℝ) • u
  have hu : u ∈ P := hc hy hz (by norm_num) (by norm_num) (by norm_num)
  have hw : w ∈ P := hc hx hu (by norm_num) (by norm_num) (by norm_num)
  have key (k : FaceKey P) : k.through w ↔ k.through x ∧ k.through y ∧ k.through z := by
    unfold FaceKey.through w u
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,inner_add_right,
      real_inner_smul_right,real_inner_smul_right]
    constructor
    · intro he
      have a := k.facet.2.1 x hx
      have b := k.facet.2.1 y hy
      have c := k.facet.2.1 z hz
      constructor
      · linarith only [he,a,b,c]
      · constructor <;> linarith only [he,a,b,c]
    · rintro ⟨e₁,e₂,e₃⟩
      rw [e₁,e₂,e₃]
      ring
  refine ⟨w,hw,fun k => ?_⟩
  rw [key]
  have hfg : f ≠ g := fun e => ha.ne (congrArg FaceKey.n e)
  have hf : f.through x ∧ f.through y ∧ f.through z := ⟨fx,fy,fz⟩
  have hg : g.through x ∧ g.through y ∧ g.through z := ⟨gx,gy,gz⟩
  exact ⟨FaceKey.eq_of_shared_triple hi hfg hn hf hg, by rintro (rfl|rfl) <;> assumption⟩

end CrystalLean.Classification.ModelUnfolding
end
