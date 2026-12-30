module
public import CrystalLean.Polygonal
public import CrystalLean.FiveRays

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.FamilyGraph.Graph
open CornerCases Real
open scoped RealInnerProductSpace

/-! # Five-ray vertices in the polygonal incidence argument

We index the two A-edges first and the three C-edges last. The rescaling of
§10 puts their direction vectors on spheres of radii 1 and √3. The resulting
supporting hyperplanes and angles are transported back to the graph. -/
variable {X : Type*}

def rayScale (G : Graph X) (v : X) (g : Fin 5 → X) (i : Fin 5) : ℝ :=
  (if i < 2 then 1 else √3) / ‖G.p (g i) - G.p v‖

def fiveRays (G : Graph X) (v : X) (g : Fin 5 → X) (i : Fin 5) : E :=
  G.rayScale v g i • (G.p (g i) - G.p v)

structure FiveStar (G : Graph X) (v : X) where
  g : Fin 5 → X
  inj : Function.Injective g
  exhaust : ∀ x, G.adj v x → ∃ i, g i = x
  a : ∀ i, i < 2 → G.A v (g i)
  c : ∀ i, 2 ≤ i → G.C v (g i)
  span : Submodule.span ℝ (Set.range (G.fiveRays v g)) = ⊤
  exposed : FiveRays.Exposed (G.fiveRays v g)
  link : FiveRays.Link (G.fiveRays v g)

/-- The neighbours in S lie in a proper face of the cone on the edges at v. -/
def OnStarFace (G : Graph X) (v : X) (S : Set X) : Prop :=
  ∃ f : E →ₗ[ℝ] ℝ,
    (∀ x, G.adj v x → 0 ≤ f (G.p x - G.p v)) ∧
    (∃ x, G.adj v x ∧ 0 < f (G.p x - G.p v)) ∧
    ∀ x ∈ S, f (G.p x - G.p v) = 0

namespace FiveStar
variable {G : Graph X} {v : X} (s : G.FiveStar v)
include s

theorem five : G.five v :=
  ⟨s.g 0, s.g 1, s.g 2, s.g 3, s.g 4, s.a _ (by decide), s.a _ (by decide),
   s.inj.ne (by decide), s.c _ (by decide), s.c _ (by decide), s.c _ (by decide),
   s.inj.ne (by decide), s.inj.ne (by decide), s.inj.ne (by decide)⟩

theorem adj (i : Fin 5) : G.adj v (s.g i) := by
  rcases lt_or_ge i 2 with h|h
  · exact ⟨_,s.a i h⟩
  · exact ⟨_,s.c i h⟩

theorem not_b : ¬ G.b v := by
  rintro ⟨_,x,_,_,_,h,_⟩
  obtain ⟨k,rfl⟩ := s.exhaust x ⟨_,h⟩
  rcases lt_or_ge k 2 with hk|hk
  · cases G.unique h (s.a k hk)
  · cases G.unique h (s.c k hk)

theorem scale_pos (i : Fin 5) : 0 < G.rayScale v s.g i := by
  obtain ⟨_,he⟩ := s.adj i
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (G.edge_ne he).symm)
  unfold rayScale
  split <;> positivity

theorem angle_eq (i j : Fin 5) :
    FiveRays.angle (G.fiveRays v s.g) i j =
    EuclideanGeometry.angle (G.p (s.g i)) (G.p v) (G.p (s.g j)) := by
  let u := G.p (s.g i) - G.p v
  let w := G.p (s.g j) - G.p v
  let a := G.rayScale v s.g i
  let b := G.rayScale v s.g j
  have ha : 0 < a := s.scale_pos i
  have hb : 0 < b := s.scale_pos j
  change arccos (⟪a • u, b • w⟫ / (‖a • u‖ * ‖b • w‖)) =
    arccos (⟪u,w⟫ / (‖u‖ * ‖w‖))
  rw [real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
    Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le, ← mul_assoc a b,
    mul_mul_mul_comm a ‖u‖ b ‖w‖, mul_div_mul_left _ _ (mul_pos ha hb).ne']

theorem ac {i j : Fin 5} (hi : i < 2) (hj : 2 ≤ j) :
    G.Corner v (s.g i) (s.g j) .alpha := by
  have h := (FiveRays.five_ray_angles (by simp [E]) s.span s.exposed s.link).2.1 i j hi hj
  rw [s.angle_eq] at h
  refine ⟨?_,cosAt_of_angle (k := .alpha) h, by simp, by simp⟩
  intro k l hk hl
  rw [G.unique hk (s.a _ hi), G.unique hl (s.c _ hj)]
  exact .ac

theorem cc {i j : Fin 5} (hi : 2 ≤ i) (hj : 2 ≤ j) (hne : i ≠ j) :
    G.Corner v (s.g i) (s.g j) .gamma := by
  have h := (FiveRays.five_ray_angles (by simp [E]) s.span s.exposed s.link).2.2 i j hi hj hne
  rw [s.angle_eq] at h
  refine ⟨?_,cosAt_of_angle (k := .gamma) h, by simp, by simp⟩
  intro k l hk hl
  rw [G.unique hk (s.c _ hi), G.unique hl (s.c _ hj)]
  exact .cc

theorem corner_of_not_AA {x y : X} (hx : G.adj v x) (hy : G.adj v y)
    (hne : x ≠ y) (h : ¬ (G.A v x ∧ G.A v y)) : ∃ a, G.Corner v x y a := by
  obtain ⟨i,rfl⟩ := s.exhaust x hx
  obtain ⟨j,rfl⟩ := s.exhaust y hy
  rcases lt_or_ge i 2 with hi|hi <;> rcases lt_or_ge j 2 with hj|hj
  · exact False.elim (h ⟨s.a i hi, s.a j hj⟩)
  · exact ⟨_,s.ac hi hj⟩
  · exact ⟨_,(s.ac hj hi).swap⟩
  · exact ⟨_,s.cc hi hj (fun e => hne (congrArg s.g e))⟩

theorem corner {x y : X} {i j : Label} (hx : G.side v x i) (hy : G.side v y j)
    (hne : x ≠ y) (h : i ≠ .A ∨ j ≠ .A ∨ ¬ G.five v) : ∃ a, G.Corner v x y a := by
  apply s.corner_of_not_AA ⟨i,hx⟩ ⟨j,hy⟩ hne
  rintro ⟨ha,hb⟩
  rcases h with hi|hj|hf
  · exact hi (G.unique hx ha)
  · exact hj (G.unique hy hb)
  · exact hf s.five

theorem eval_scale (f : E →ₗ[ℝ] ℝ) (i : Fin 5) :
    f (G.fiveRays v s.g i) = G.rayScale v s.g i * f (G.p (s.g i) - G.p v) := by
  rw [fiveRays, map_smul, smul_eq_mul]

/-- Transfer the six supporting triangles to the original edge vectors. -/
theorem bipyramid {S : Set X} (hs : ∀ x ∈ S, G.adj v x) :
    G.OnStarFace v S ↔
    ∃ b t : Fin 5, b < 2 ∧ 2 ≤ t ∧ s.g b ∉ S ∧ s.g t ∉ S := by
  change G.OnStarFace v S ↔
    ∃ b t : Fin 5, b < 2 ∧ 2 ≤ t ∧ b ∉ s.g ⁻¹' S ∧ t ∉ s.g ⁻¹' S
  rw [← FiveRays.bipyramid (by simp [E]) s.span s.exposed s.link]
  constructor
  · rintro ⟨f,hn,⟨x,hx,hp⟩,hz⟩
    obtain ⟨i,rfl⟩ := s.exhaust x hx
    refine ⟨f,?_,⟨i,?_⟩,?_⟩
    · intro k
      rw [s.eval_scale]
      exact mul_nonneg (s.scale_pos k).le (hn _ (s.adj k))
    · rw [s.eval_scale]
      exact mul_pos (s.scale_pos i) hp
    · intro k hk
      rw [s.eval_scale, hz _ hk, mul_zero]
  · rintro ⟨f,hn,⟨i,hp⟩,hz⟩
    refine ⟨f,?_,⟨_,s.adj i,?_⟩,?_⟩
    · intro x hx
      obtain ⟨k,rfl⟩ := s.exhaust x hx
      have hk := hn k
      rw [s.eval_scale] at hk
      exact nonneg_of_mul_nonneg_right hk (s.scale_pos k)
    · rw [s.eval_scale] at hp
      exact pos_of_mul_pos_right hp (s.scale_pos i).le
    · intro x hx
      obtain ⟨k,rfl⟩ := s.exhaust x (hs x hx)
      have hk := hz k hx
      rw [s.eval_scale] at hk
      exact (mul_eq_zero.mp hk).resolve_left (s.scale_pos k).ne'

/-- In terms of the graph, the only missing pair is the pair of A-edges. -/
theorem cofacial_iff {x y : X} (hx : G.adj v x) (hy : G.adj v y) (hne : x ≠ y) :
    G.OnStarFace v {x,y} ↔ ¬ (G.A v x ∧ G.A v y) := by
  have hs : ∀ z ∈ ({x,y} : Set X), G.adj v z := by
    simp [hx,hy]
  rw [s.bipyramid hs]
  obtain ⟨i,rfl⟩ := s.exhaust x hx
  obtain ⟨j,rfl⟩ := s.exhaust y hy
  have hij : i ≠ j := fun e => hne (congrArg s.g e)
  have ha (k : Fin 5) : G.A v (s.g k) ↔ k < 2 := by
    refine ⟨fun e => ?_, s.a k⟩
    by_contra! hk
    cases G.unique e (s.c k hk)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, s.inj.eq_iff, ha]
  constructor
  · rintro ⟨b,t,hb,_,hb',_⟩
    omega
  · intro h
    have hb : ∃ b : Fin 5, b < 2 ∧ ¬ (b = i ∨ b = j) := by
      by_cases he : i = 0 ∨ j = 0
      · exact ⟨1,by decide,by omega⟩
      · exact ⟨0,by decide,by omega⟩
    obtain ⟨b,hb,hb'⟩ := hb
    by_cases h2 : i = 2 ∨ j = 2
    · by_cases h3 : i = 3 ∨ j = 3
      · exact ⟨b,4,hb,by decide,hb',by omega⟩
      · exact ⟨b,3,hb,by decide,hb',by omega⟩
    · exact ⟨b,2,hb,by decide,hb',by omega⟩

theorem corner_of_cofacial {x y : X} (hx : G.adj v x) (hy : G.adj v y)
    (hne : x ≠ y) (hf : G.OnStarFace v {x,y}) : ∃ a, G.Corner v x y a :=
  s.corner_of_not_AA hx hy hne ((s.cofacial_iff hx hy hne).mp hf)

end FiveStar
end CrystalLean.Classification.FamilyGraph.Graph
end
