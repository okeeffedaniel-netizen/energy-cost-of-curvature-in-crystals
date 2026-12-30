module
public import CrystalLean.FiveStar

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.FiveRays
open scoped RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {r : Fin 5 → V}

/-- The missing Gram entry for the bipyramid is forced. A different value
would give a supporting form vanishing on both apices and strictly positive
on all three equatorial rays. -/
theorem apex_inner (he : Exposed r) (hm : OneMissing r) (h : LocalGram r) :
    ⟪r 0,r 1⟫ = 1/5 := by
  have hn := no_aa he hm h
  have ac (i j : Fin 5) (hi : i < 2) (hj : 2 ≤ j) : ⟪r i,r j⟫ = 1 :=
    h.ac i j hi hj ((co_iff he hm h (by omega : i ≠ j)).mpr (.inr hj))
  have cc (i j : Fin 5) (hi : 2 ≤ i) (hj : 2 ≤ j) (hij : i ≠ j) : ⟪r i,r j⟫ = 1 :=
    h.cc i j hi hj hij ((co_iff he hm h hij).mpr (.inl hi))
  let d : ℝ := ⟪r 0,r 1⟫
  let q := r 2 + r 3 + r 4
  have qa (i : Fin 5) (hi : i < 2) : ⟪q, r i⟫ = 3 := by
    unfold q
    rw [real_inner_comm, inner_add_right, inner_add_right,
      ac i 2 hi (by decide), ac i 3 hi (by decide), ac i 4 hi (by decide)]
    norm_num
  have qc (i : Fin 5) (hi : 2 ≤ i) : ⟪q, r i⟫ = 5 := by
    unfold q
    rw [inner_add_left, inner_add_left]
    rcases (show i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl
    · rw [h.cc_diag 2 (by decide), cc 3 2 (by decide) (by decide) (by decide),
        cc 4 2 (by decide) (by decide) (by decide)]
      norm_num
    · rw [cc 2 3 (by decide) (by decide) (by decide), h.cc_diag 3 (by decide),
        cc 4 3 (by decide) (by decide) (by decide)]
      norm_num
    · rw [cc 2 4 (by decide) (by decide) (by decide), cc 3 4 (by decide) (by decide) (by decide),
        h.cc_diag 4 (by decide)]
      norm_num
  let f : V →ₗ[ℝ] ℝ := (1 - 5*d) • innerₗ V ((3:ℝ) • (r 0 + r 1) - (1+d) • q)
  have eval (i : Fin 5) : f (r i) =
      (1 - 5*d) * (3 * (⟪r 0,r i⟫ + ⟪r 1,r i⟫) - (1+d)*⟪q,r i⟫) := by
    change (1 - 5*d) * ⟪(3:ℝ) • (r 0 + r 1) - (1+d) • q, r i⟫ = _
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_add_left]
  have f0 : f (r 0) = 0 := by
    rw [eval, h.u, real_inner_comm (r 0) (r 1), qa 0 (by decide)]
    unfold d
    ring
  have f1 : f (r 1) = 0 := by
    rw [eval, h.w, qa 1 (by decide)]
    unfold d
    ring
  have fc (i : Fin 5) (hi : 2 ≤ i) : f (r i) = (1 - 5*d)^2 := by
    rw [eval, ac 0 i (by decide) hi, ac 1 i (by decide) hi, qc i hi]
    ring
  by_contra bad
  have hne : 1 - 5*d ≠ 0 := by unfold d; intro hzero; apply bad; linarith
  apply hn
  refine ⟨f, f0, f1, ?_, 2, ?_⟩
  · intro i
    rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl | rfl | hi
    · exact f0.ge
    · exact f1.ge
    · rw [fc i hi]
      exact sq_nonneg _
  · rw [fc 2 (by decide)]
    exact sq_pos_of_ne_zero hne

theorem ray_inner_nonneg (he : Exposed r) (hm : OneMissing r) (h : LocalGram r)
    (i j : Fin 5) : 0 ≤ ⟪r i,r j⟫ := by
  by_cases hij : i = j
  · subst j
    rw [real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hc := co_iff he hm h hij
  rcases lt_or_ge i 2 with hi | hi <;> rcases lt_or_ge j 2 with hj | hj
  · rcases (show (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [apex_inner he hm h]
      norm_num
    · rw [real_inner_comm, apex_inner he hm h]
      norm_num
  · rw [h.ac i j hi hj (hc.mpr (.inr hj))]
    norm_num
  · rw [real_inner_comm, h.ac j i hj hi (co_symm (hc.mpr (.inl hi)))]
    norm_num
  · rw [h.cc i j hi hj hij (hc.mpr (.inl hi))]
    norm_num

end CrystalLean.FiveRays

namespace CrystalLean.Classification.FamilyGraph.Graph.FiveStar
open scoped RealInnerProductSpace
variable {X : Type*} {G : Graph X} {v : X} (s : G.FiveStar v)
include s

theorem nonneg {x y : X} (hx : G.adj v x) (hy : G.adj v y) :
    0 ≤ ⟪G.p x - G.p v, G.p y - G.p v⟫ := by
  obtain ⟨i,rfl⟩ := s.exhaust x hx
  obtain ⟨j,rfl⟩ := s.exhaust y hy
  have h := FiveRays.ray_inner_nonneg s.exposed
    (FiveRays.one_missing (by simp [E]) s.span s.exposed) (FiveRays.local_gram s.link) i j
  rw [fiveRays, fiveRays, real_inner_smul_left, real_inner_smul_right] at h
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h (s.scale_pos i)) (s.scale_pos j)

/-- A triangular face omits one apex and one equatorial ray. Its exposing
linear form can be evaluated on the actual edge vectors. -/
theorem support_triangle {b t : Fin 5} (hb : b < 2) (ht : 2 ≤ t) :
    ∃ f : E →ₗ[ℝ] ℝ, ∀ k,
      0 ≤ f (G.p (s.g k) - G.p v) ∧ (f (G.p (s.g k) - G.p v) = 0 ↔ k ≠ b ∧ k ≠ t) := by
  have hn := FiveRays.no_aa s.exposed
    (FiveRays.one_missing (by simp [E]) s.span s.exposed) (FiveRays.local_gram s.link)
  obtain ⟨f,fb,ft,fz⟩ := FiveRays.triangle_support (by simp [E]) s.span s.exposed hn hb ht
  refine ⟨f, fun k => ?_⟩
  have hs := s.scale_pos k
  rw [← mul_nonneg_iff_of_pos_left hs, ← mul_eq_zero_iff_left hs.ne', ← s.eval_scale]
  by_cases hkb : k = b
  · subst k
    simp [fb]
  by_cases hkt : k = t
  · subst k
    simp [ft.le, ft.ne']
  simp [fz k hkb hkt, hkb, hkt]

omit s in
/-- Two triangles whose intersection is precisely the given pair. -/
private theorem two_triangles :
    ∀ i j : Fin 5, i ≠ j → (2 ≤ i ∨ 2 ≤ j) →
      ∃ b t c u : Fin 5, b < 2 ∧ 2 ≤ t ∧ c < 2 ∧ 2 ≤ u ∧
        ∀ k : Fin 5, ((k ≠ b ∧ k ≠ t) ∧ (k ≠ c ∧ k ≠ u)) ↔ k = i ∨ k = j := by
  decide

/-- Expose the cone over a pair of cofacial rays by adding the two
forms of the triangles through that pair. -/
theorem support_pair {x y : X} (hx : G.adj v x) (hy : G.adj v y) (hne : x ≠ y)
    (hf : G.OnStarFace v {x,y}) :
    ∃ f : E →ₗ[ℝ] ℝ, ∀ z, G.adj v z →
      0 ≤ f (G.p z - G.p v) ∧ (f (G.p z - G.p v) = 0 ↔ z = x ∨ z = y) := by
  have h := (s.cofacial_iff hx hy hne).mp hf
  obtain ⟨i,rfl⟩ := s.exhaust x hx
  obtain ⟨j,rfl⟩ := s.exhaust y hy
  have hij : i ≠ j := fun e => hne (congrArg s.g e)
  have hc : 2 ≤ i ∨ 2 ≤ j := by
    by_contra! hc
    exact h ⟨s.a i hc.1, s.a j hc.2⟩
  obtain ⟨b,t,c,u,hb,ht,hc,hu,he⟩ := two_triangles i j hij hc
  obtain ⟨f,hf⟩ := s.support_triangle hb ht
  obtain ⟨g,hg⟩ := s.support_triangle hc hu
  refine ⟨f+g, fun z hz => ?_⟩
  obtain ⟨k,rfl⟩ := s.exhaust z hz
  obtain ⟨fpos,fzero⟩ := hf k
  obtain ⟨gpos,gzero⟩ := hg k
  rw [LinearMap.add_apply, add_eq_zero_iff_of_nonneg fpos gpos, fzero, gzero,
    he k, s.inj.eq_iff, s.inj.eq_iff]
  exact ⟨add_nonneg fpos gpos, Iff.rfl⟩

end CrystalLean.Classification.FamilyGraph.Graph.FiveStar
end
