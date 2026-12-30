module
public import CrystalLean.PathCriterion
public import CrystalLean.TriadCoordinates
public import CrystalLean.Faithfulness
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace unitInterval
open Matrix

/-! # Holonomy in the rotation group of the cube
Use the orientation convention of §8. Append the outer normal after the
three tangent basis vectors to obtain a positive frame of four-space.
A closed chart transport fixes that normal, so its tangent determinant
equals its ambient determinant. In these coordinates the triad condition
is exactly membership in the signed permutation group of determinant one
used for the orientation tensor in §2. -/

namespace ModelUnfolding

variable {n : E} {a : Fin 3 → E} {T : E ≃ₗᵢ[ℝ] E}

def frameVectors (n : E) (a : Fin 3 → E) : Fin 4 → E :=
  Fin.snoc a n

def frameMatrix (n : E) (a : Fin 3 → E) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => frameVectors n a j i

def OrientedFrame (n : E) (a : Fin 3 → E) : Prop :=
  Triad n a ∧ (frameMatrix n a).det = 1

def tangentMatrix (a : Fin 3 → E) (T : E ≃ₗᵢ[ℝ] E) : Faithfulness.Mat :=
  Matrix.of fun i j => ⟪a i, T (a j)⟫

theorem Triad.orthonormal_frame (ha : Triad n a) (hn : ‖n‖ = 1) :
    Orthonormal ℝ (frameVectors n a) := by
  rw [orthonormal_iff_ite]
  intro i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · simp only [frameVectors, Fin.snoc_last]
    simp [hn]
  · simp only [frameVectors, Fin.snoc_last, Fin.snoc_castSucc]
    rw [ite_eq_right (Fin.castSucc_ne_last _).symm, ha.2]
  · simp only [frameVectors, Fin.snoc_last, Fin.snoc_castSucc]
    rw [ite_eq_right (Fin.castSucc_ne_last _), real_inner_comm, ha.2]
  · simp [frameVectors,orthonormal_iff_ite.mp ha.1]

theorem Triad.frame_orthogonal (ha : Triad n a) (hn : ‖n‖ = 1) :
    (frameMatrix n a)ᵀ * frameMatrix n a = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have he := orthonormal_iff_ite.mp (ha.orthonormal_frame hn) i j
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct] at he
  simpa only [frameMatrix, Matrix.transpose_apply, Matrix.of_apply, dotProduct,
    Pi.star_apply, star_trivial] using he

/-- Negating all three tangent axes preserves their lines and reverses
the orientation of the appended four-frame. -/
theorem Triad.oriented (ha : Triad n a) (hn : ‖n‖ = 1) :
    ∃ b, OrientedFrame n b ∧ lines b = lines a := by
  have hs := congrArg Matrix.det (ha.frame_orthogonal hn)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← pow_two] at hs
  rcases sq_eq_one_iff.mp hs with hp | hm
  · exact ⟨a, ⟨ha,hp⟩, rfl⟩
  let b := fun i => -a i
  have hb : Triad n b := by
    refine ⟨orthonormal_iff_ite.mpr ?_, ?_⟩
    · intro i j
      simp [b, inner_neg_left, inner_neg_right, orthonormal_iff_ite.mp ha.1]
    · intro i
      simp [b, inner_neg_right, ha.2]
  let d : Fin 4 → ℝ := ![-1,-1,-1,1]
  have he : frameMatrix n b = Matrix.of (fun i j => d j * frameMatrix n a i j) := by
    ext i j
    fin_cases j <;> simp [frameMatrix, frameVectors, d, b, Fin.snoc]
  refine ⟨b, ⟨hb, ?_⟩, ?_⟩
  · rw [he, Matrix.det_mul_row, hm]
    norm_num [d, Fin.prod_univ_four]
  · ext y
    constructor
    · rintro ⟨i,c,rfl⟩
      exact ⟨i,-c,by rw [neg_smul]; simp [b]⟩
    · rintro ⟨i,c,rfl⟩
      exact ⟨i,-c,by simp [b]⟩

theorem Triad.det_tangent (ha : Triad n a) (hn : ‖n‖ = 1) (ht : T n = n) :
    (tangentMatrix a T).det = T.toLinearMap.det := by
  have hv := ha.orthonormal_frame hn
  have hs := hv.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [E])
  let B := OrthonormalBasis.mk hv hs.ge
  have he : ⇑B = frameVectors n a := OrthonormalBasis.coe_mk _ _
  let M := LinearMap.toMatrix B.toBasis B.toBasis T.toLinearMap
  have entry (i j : Fin 4) : M i j = ⟪frameVectors n a i, T (frameVectors n a j)⟫ := by
    unfold M
    rw [LinearMap.toMatrix_apply, B.coe_toBasis,
      B.coe_toBasis_repr_apply, B.repr_apply_apply, he]
    rfl
  have col (i : Fin 4) : M i (Fin.last 3) = if i = Fin.last 3 then 1 else 0 := by
    rw [entry, show frameVectors n a (Fin.last 3) = n from Fin.snoc_last _ _, ht]
    simpa only [frameVectors, Fin.snoc_last] using
      orthonormal_iff_ite.mp hv i (Fin.last 3)
  have sub : M.submatrix Fin.castSucc Fin.castSucc = tangentMatrix a T := by
    ext i j
    rw [Matrix.submatrix_apply, entry]
    simp [frameVectors, tangentMatrix]
  rw [← LinearMap.det_toMatrix B.toBasis]
  change (tangentMatrix a T).det = M.det
  rw [Matrix.det_succ_column M (Fin.last 3)]
  rw [Finset.sum_eq_single (Fin.last 3)]
  · rw [col, Fin.succAbove_last, sub]
    norm_num
  · intro i _ hne
    rw [col, ite_eq_right hne, mul_zero, zero_mul]
  · simp

theorem Triad.tangent_action (ha : Triad n a) (hn : ‖n‖ = 1) (ht : T n = n) (j : Fin 3) :
    ∑ i, tangentMatrix a T i j • a i = T (a j) := by
  apply ha.expand hn
  rw [← ht, T.inner_map_map, ha.2]

theorem Triad.tangent_orthogonal (ha : Triad n a) (hn : ‖n‖ = 1) (ht : T n = n) :
    (tangentMatrix a T)ᵀ * tangentMatrix a T = 1 := by
  ext i j
  have he := congrArg (fun x : E => ⟪x,T (a j)⟫) (ha.tangent_action hn ht i)
  rw [Matrix.mul_apply, Matrix.one_apply]
  simpa only [sum_inner, real_inner_smul_left, T.inner_map_map, orthonormal_iff_ite.mp ha.1,
    Matrix.transpose_apply, tangentMatrix, Matrix.of_apply] using he

/-- A proper isometry fixing the unit normal has a cubic tangent matrix
exactly when it maps the three unoriented lines onto themselves. -/
theorem Triad.g3_iff (ha : Triad n a) (hn : ‖n‖ = 1) (ht : T n = n)
    (hd : T.toLinearMap.det = 1) :
    Faithfulness.G3 (tangentMatrix a T) ↔ T '' lines a = lines a := by
  constructor
  · rintro ⟨_,perm,s,hs,hm⟩
    have hact (j : Fin 3) : T (a j) = s j • a (perm j) := by
      rw [← ha.tangent_action hn ht j]
      simp [hm, ite_smul]
    apply Set.Subset.antisymm
    · rintro _ ⟨_,⟨j,c,rfl⟩,rfl⟩
      exact ⟨perm j,c*s j,by rw [map_smul,hact,mul_smul]⟩
    · rintro _ ⟨i,c,rfl⟩
      obtain ⟨j,rfl⟩ := perm.surjective i
      refine ⟨(c*s j) • a j,⟨j,c*s j,rfl⟩,?_⟩
      rw [map_smul, hact, smul_smul, mul_assoc, ← pow_two, hs, mul_one]
  · intro h
    obtain ⟨perm,hperm⟩ := ha.signed_perm T h
    have signs (j : Fin 3) : ∃ s : ℝ, s^2 = 1 ∧ T (a j) = s • a (perm j) := by
      rcases hperm j with hj | hj
      · exact ⟨1, by norm_num, by rw [one_smul, hj]⟩
      · exact ⟨-1, by norm_num, by rw [neg_one_smul, hj]⟩
    choose s hs hact using signs
    refine ⟨(ha.det_tangent hn ht).trans hd, perm, s, hs, ?_⟩
    intro i j
    change ⟪a i,T (a j)⟫ = _
    rw [hact, real_inner_smul_right, orthonormal_iff_ite.mp ha.1]
    split <;> simp

variable {P : Set E} {γ : I → E} {f : FaceKey P}

/-- These identities hold for every chart subdivision returning to the
same base facet, even before imposing any cube symmetry. -/
theorem ChartTransport.proper (ht : ChartTransport P γ f f T) (hi : (interior P).Nonempty) :
    T f.n = f.n ∧ T.toLinearMap.det = 1 :=
  ⟨ht.ridge.normal, (ht.ridge.walk.proper hi).2⟩

theorem ChartTransport.tangent_rotation (ht : ChartTransport P γ f f T)
    (hi : (interior P).Nonempty) (ha : Triad f.n a) :
    (tangentMatrix a T)ᵀ * tangentMatrix a T = 1 ∧ (tangentMatrix a T).det = 1 :=
  ⟨ha.tangent_orthogonal f.facet.1 (ht.proper hi).1,
    (ha.det_tangent f.facet.1 (ht.proper hi).1).trans (ht.proper hi).2⟩

theorem ChartTransport.g3_iff (ht : ChartTransport P γ f f T)
    (hi : (interior P).Nonempty) (ha : Triad f.n a) :
    Faithfulness.G3 (tangentMatrix a T) ↔ T '' lines a = lines a :=
  ha.g3_iff f.facet.1 (ht.proper hi).1 (ht.proper hi).2

end ModelUnfolding
open ModelUnfolding

/-- One oriented tangent frame at the base point works simultaneously
for all continuous regular loops and every chart subdivision. -/
def CubeHolonomy (P : Set E) : Prop :=
  ∀ x : E, RegularAt P x → ∀ f : FaceKey P, f.through x →
    ∃ a, OrientedFrame f.n a ∧ ∀ γ : I → E, γ 0 = x → γ 1 = x →
      ∀ T, ChartTransport P γ f f T → Faithfulness.G3 (tangentMatrix a T)

theorem cube_holonomy_iff {P : Set E} (hi : (interior P).Nonempty) :
    CubeHolonomy P ↔ PathTriads P := by
  constructor
  · intro h x hx f hf
    obtain ⟨a,ha,hg⟩ := h x hx f hf
    exact ⟨a,ha.1,fun γ h₀ h₁ T ht => (ht.g3_iff hi ha.1).mp (hg γ h₀ h₁ T ht)⟩
  · intro h x hx f hf
    obtain ⟨a,ha,hg⟩ := h x hx f hf
    obtain ⟨b,hb,he⟩ := ha.oriented f.facet.1
    refine ⟨b,hb,fun γ h₀ h₁ T ht => (ht.g3_iff hi hb.1).mpr ?_⟩
    rw [he]
    exact hg γ h₀ h₁ T ht

theorem cube_holonomy_facet_iff {P : Set E} (h : Polytope.FiniteHull P)
    (hi : (interior P).Nonempty) : CubeHolonomy P ↔ HasRidgeTriads P :=
  (cube_holonomy_iff hi).trans (path_facet_iff h hi)

end CrystalLean.Classification
end
