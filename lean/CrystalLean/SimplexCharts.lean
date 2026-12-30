module
public import CrystalLean.SimplexVolume
public import CrystalLean.SimplexTriads
public import CrystalLean.TriadCoordinates
public import CrystalLean.CubeShell
public import Mathlib.Analysis.Normed.Lp.Matrix

@[expose] public section
/-! # Three-dimensional charts on the right simplex

The coordinate facets are isometric to the standard tetrahedron. In the
orthonormal triad on the slanted facet the edge vectors at the first
coordinate point form a matrix with determinant −2. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.SimplexTriads
open MeasureTheory Set ModelUnfolding CrystalLean.Shell
open scoped ENNReal RealInnerProductSpace

theorem normal_injective : Function.Injective normal := by
  have h (i : Fin 4) : m ≠ -e i := by
    intro he
    have h₁ := me i
    rw [he,inner_neg_left,e_inner,ite_eq_left rfl] at h₁
    norm_num at h₁
  rintro (_|i) (_|j) he
  · rfl
  · exact (h j he).elim
  · exact (h i he.symm).elim
  · have h₁ : e i = e j := neg_injective he
    by_cases hij : i = j
    · rw [hij]
    · have h₂ := e_inner i j
      rw [ite_eq_right hij,h₁,e_inner,ite_eq_left rfl] at h₂
      exact (one_ne_zero h₂).elim

theorem coordinate_patch (i : Fin 4) :
    {x ∈ SimplexModelHull.region | ⟪normal (some i),x⟫ = bound (some i)} =
      faceMap i 0 '' StandardSimplex.region 3 := by
  ext x
  simp only [mem_ofPred_eq, coord_inner,bound, neg_eq_zero]
  constructor
  · rintro ⟨⟨hx,hs⟩,hi⟩
    refine ⟨WithLp.toLp 2 (i.removeNth x.ofLp), ⟨fun j => hx (i.succAbove j),?_⟩, ?_⟩
    · rw [Fin.sum_univ_succAbove _ i,hi,zero_add] at hs
      exact hs
    · rw [← hi]
      simp only [faceMap, Fin.insertNth_self_removeNth, WithLp.toLp_ofLp]
  · rintro ⟨y,⟨hy,hs⟩,rfl⟩
    refine ⟨⟨?_,?_⟩,by simp [faceMap]⟩
    · rw [i.forall_iff_succAbove]
      simpa [faceMap] using hy
    · rw [Fin.sum_univ_succAbove _ i]
      simpa [faceMap] using hs

def slant (x : W3) : E := faceMap 0 (1 - ∑ i, x i) x

theorem slant_patch :
    {x ∈ SimplexModelHull.region | ⟪normal none,x⟫ = bound none} =
      slant '' StandardSimplex.region 3 := by
  ext x
  simp only [mem_ofPred_eq, sum_inner, bound, div_left_inj₀ (by norm_num : (2:ℝ) ≠ 0)]
  constructor
  · rintro ⟨⟨hx,_⟩,hs⟩
    rw [Fin.sum_univ_succ] at hs
    refine ⟨WithLp.toLp 2 (fun i => x i.succ), ⟨fun j => hx j.succ,?_⟩,?_⟩
    · change ∑ i : Fin 3, x i.succ ≤ 1
      linarith [hx 0]
    · ext i
      cases i using Fin.cases
      · simp [slant,faceMap]
        linarith
      · simp [slant,faceMap]
  · rintro ⟨y,⟨hy,hs⟩,rfl⟩
    have he : ∑ i, slant y i = 1 := by
      rw [Fin.sum_univ_succ]
      simp [slant,faceMap]
    refine ⟨⟨?_,he.le⟩,he⟩
    rw [Fin.forall_fin_succ]
    simpa [slant,faceMap] using And.intro (sub_nonneg.mpr hs) hy

def slantMatrix : Matrix (Fin 3) (Fin 3) ℝ := !![0,-1,-1; -1,0,-1; -1,-1,0]

theorem slantMatrix_det : slantMatrix.det = -2 := by
  norm_num [slantMatrix, Matrix.det_fin_three]

theorem slant_chart :
    ∃ f : W3 → E, Isometry f ∧ slant = f ∘ (slantMatrix.toLpLin 2 2) := by
  obtain ⟨φ,hφ⟩ := (triad none).chart
  refine ⟨fun y => e 0 + φ y, ?_, ?_⟩
  · apply Isometry.of_dist_eq
    intro x y
    rw [dist_add_left, φ.isometry.dist_eq]
  have hv (y : W3) : y = ∑ i : Fin 3, y i • EuclideanSpace.single i (1:ℝ) := by
    ext i
    fin_cases i <;> simp [Fin.sum_univ_three]
  funext x
  change slant x = e 0 + φ (slantMatrix.toLpLin 2 2 x)
  rw [hv (slantMatrix.toLpLin 2 2 x),map_sum]
  simp only [map_smul, hφ]
  ext i
  cases i using Fin.cases
  · simp [slant,faceMap,Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three,
      slantMatrix,axes,diagonal,e,m]
    ring
  · rename_i j
    simp only [slant,faceMap, WithLp.ofLp_toLp, Fin.insertNth_zero,Fin.cons_succ]
    fin_cases j <;>
      simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three,slantMatrix,axes,diagonal,e,m] <;>
      ring

theorem slant_volume (S : Set W3) : volume (slantMatrix.toLpLin 2 2 '' S) = 2 * volume S := by
  rw [Measure.addHaar_image_linearMap, LinearMap.det_toLpLin, slantMatrix_det]
  norm_num

end CrystalLean.Classification.SimplexTriads
end
