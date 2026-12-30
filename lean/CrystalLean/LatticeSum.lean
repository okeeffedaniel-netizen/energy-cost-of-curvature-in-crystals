module

public import CrystalLean.Covolume
public import CrystalLean.TriangularPressure

@[expose] public section

/-! # Euclidean coordinates for the pressure constants

This identifies the infinite sums from Lemma 22.2 with sums on the actual
punctured Euclidean lattices whose covolumes were computed in Lemma 22.1.
-/
noncomputable section
namespace CrystalLean.Covolume
open CrystalLean.Lattices CrystalLean.Series CrystalLean.Series.Planar Module

abbrev Punctured {n : ℕ} (b : Basis (Fin n) ℝ (Eucl n)) :=
  {x : Eucl n // x ∈ lattice b ∧ x ≠ 0}

def riesz {n : ℕ} (b : Basis (Fin n) ℝ (Eucl n)) (s : ℝ) :=
  ∑' x : Punctured b, ‖x.val‖ ^ (-s)

theorem tri_zero : toEucl 2 (pairCoords (0,0)) = 0 := by
  have h : pairCoords (0,0) = 0 := by
    funext i
    fin_cases i <;> simp [pairCoords,L2]
  rw [h,map_zero]

theorem fcc_zero : toEucl 3 (tripleCoords (0,0,0)) = 0 := by
  have h : tripleCoords (0,0,0) = 0 := by
    funext i
    fin_cases i <;> simp [tripleCoords,L3]
  rw [h,map_zero]

def triPoint (w : Site2) : Punctured triBasis :=
  ⟨_,(tri_mem _).mpr ⟨w.val,rfl⟩,fun h => (triangle_site w.val).mp w.property
    (tri_inj (h.trans tri_zero.symm))⟩

def fccPoint (w : Site) : Punctured fccBasis :=
  ⟨_,(fcc_mem _).mpr ⟨w.val,w.property.1,rfl⟩,fun h => ((fcc_site w.val).mp w.property).2
    (fcc_inj (h.trans fcc_zero.symm))⟩

theorem tri_bijective : Function.Bijective triPoint := by
  constructor
  · intro w u h
    exact Subtype.ext (tri_inj (congrArg Subtype.val h))
  · rintro ⟨x,hx,hne⟩
    obtain ⟨v,rfl⟩ := (tri_mem x).mp hx
    exact ⟨⟨v,(triangle_site v).mpr (by rintro rfl; exact hne tri_zero)⟩,rfl⟩

theorem fcc_bijective : Function.Bijective fccPoint := by
  constructor
  · intro w u h
    exact Subtype.ext (fcc_inj (congrArg Subtype.val h))
  · rintro ⟨x,hx,hne⟩
    obtain ⟨v,hv,rfl⟩ := (fcc_mem x).mp hx
    exact ⟨⟨v,(fcc_site v).mpr ⟨hv,by rintro rfl; exact hne fcc_zero⟩⟩,rfl⟩

def triEquiv := Equiv.ofBijective triPoint tri_bijective
def fccEquiv := Equiv.ofBijective fccPoint fcc_bijective

theorem tri_kernel (s : ℝ) (w : Site2) : ‖(triEquiv w).val‖ ^ (-s) = kernel s (point w) := by
  change ‖toEucl 2 (pairCoords w.val)‖ ^ (-s) = _
  rw [tri_norm,kernel,point_sq,L2_length]

theorem fcc_kernel (s : ℝ) (w : Site) : ‖(fccEquiv w).val‖ ^ (-s) = kernel s (pos w) := by
  change ‖toEucl 3 (tripleCoords w.val)‖ ^ (-s) = _
  rw [fcc_norm,kernel,pos_sq,L3_length]

theorem tri_constant (s : ℝ) : riesz triBasis s = Z₂ s := by
  unfold riesz
  rw [← triEquiv.tsum_eq]
  simp_rw [tri_kernel]
  rfl

theorem fcc_constant (s : ℝ) : riesz fccBasis s = Z₃ s := by
  unfold riesz
  rw [← fccEquiv.tsum_eq]
  simp_rw [fcc_kernel]
  rfl

theorem tri_convergence {s : ℝ} (hs : 2 < s) :
    Summable (fun x : Punctured triBasis => ‖x.val‖ ^ (-s)) := by
  rw [← triEquiv.summable_iff]
  change Summable (fun w : Site2 => ‖(triEquiv w).val‖ ^ (-s))
  simp_rw [tri_kernel,kernel_sq]
  exact summable_tri hs

theorem fcc_convergence {s : ℝ} (hs : 3 < s) :
    Summable (fun x : Punctured fccBasis => ‖x.val‖ ^ (-s)) := by
  rw [← fccEquiv.summable_iff]
  change Summable (fun w : Site => ‖(fccEquiv w).val‖ ^ (-s))
  simp_rw [fcc_kernel,kernel_sq]
  exact summable_FCC hs

open CrystalLean.FirstVariation

def perturb2 (B : Mat2) (t : ℝ) (x : Eucl 2) : Eucl 2 :=
  toEucl 2 ![x 0+t*(B.a*x 0+B.b*x 1), x 1+t*(B.c*x 0+B.d*x 1)]

def perturb3 (B : Mat) (t : ℝ) (x : Eucl 3) : Eucl 3 :=
  toEucl 3 ![x 0+t*(B.a*x 0+B.b*x 1+B.c*x 2), x 1+t*(B.d*x 0+B.e*x 1+B.f*x 2),
    x 2+t*(B.g*x 0+B.h*x 1+B.i*x 2)]

def triSum (s : ℝ) (B : Mat2) (t : ℝ) :=
  ∑' x : Punctured triBasis, ‖perturb2 B t x.val‖ ^ (-s)

def fccSum (s : ℝ) (B : Mat) (t : ℝ) :=
  ∑' x : Punctured fccBasis, ‖perturb3 B t x.val‖ ^ (-s)

theorem perturb_tri_kernel (s : ℝ) (B : Mat2) (t : ℝ) (w : Site2) :
    ‖perturb2 B t (triEquiv w).val‖ ^ (-s) = kernel s (move B.lift (point w) t) := by
  change ‖perturb2 B t (toEucl 2 (pairCoords w.val))‖ ^ (-s) = _
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_two]
  simp [perturb2, toEucl_apply, Real.norm_eq_abs, kernel, move, point, Mat2.lift, Vec.sq,
    Mat.act,pairCoords]

theorem perturb_fcc_kernel (s : ℝ) (B : Mat) (t : ℝ) (w : Site) :
    ‖perturb3 B t (fccEquiv w).val‖ ^ (-s) = kernel s (move B (pos w) t) := by
  change ‖perturb3 B t (toEucl 3 (tripleCoords w.val))‖ ^ (-s) = _
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_three]
  simp only [perturb3, toEucl_apply, Real.norm_eq_abs,sq_abs]
  rfl

theorem triSum_eq (s : ℝ) (B : Mat2) : triSum s B = energy2 s B := by
  funext t
  unfold triSum
  rw [← triEquiv.tsum_eq]
  simp_rw [perturb_tri_kernel,kernel_sq]
  rfl

theorem fccSum_eq (s : ℝ) (B : Mat) : fccSum s B = CrystalLean.Series.energy s B := by
  funext t
  unfold fccSum
  rw [← fccEquiv.tsum_eq]
  simp_rw [perturb_fcc_kernel,kernel_sq]
  rfl

theorem tri_pressure {s : ℝ} (hs : 2 < s) (B : Mat2) :
    HasDerivAt (triSum s B) (-(s * riesz triBasis s / 2) * (B.a+B.d)) 0 := by
  rw [triSum_eq,tri_constant,← base_tri s B]
  exact pressure_tri hs B

theorem fcc_pressure {s : ℝ} (hs : 3 < s) (B : Mat) :
    HasDerivAt (fccSum s B) (-(s * riesz fccBasis s / 3) * B.tr) 0 := by
  rw [fccSum_eq,fcc_constant,← base_FCC s B]
  exact pressure_FCC hs B

theorem tri_stationary {s : ℝ} (hs : 2 < s) (B : Mat2) :
    HasDerivAt (fun t => ((1+t*B.a)*(1+t*B.d)-(t*B.b)*(t*B.c)) ^ (s/2) * triSum s B t) 0 0 := by
  rw [triSum_eq]
  exact stationary_tri hs B

theorem fcc_stationary {s : ℝ} (hs : 3 < s) (B : Mat) :
    HasDerivAt (fun t => detPath B t ^ (s / 3) * fccSum s B t) 0 0 := by
  rw [fccSum_eq]
  exact stationary_FCC hs B

theorem tri_path_convergence {s : ℝ} (hs : 2 < s) (B : Mat2) {t : ℝ} (ht : t ∈ window B.lift) :
    Summable (fun x : Punctured triBasis => ‖perturb2 B t x.val‖ ^ (-s)) := by
  rw [← triEquiv.summable_iff]
  change Summable (fun w : Site2 => ‖perturb2 B t (triEquiv w).val‖ ^ (-s))
  simp_rw [perturb_tri_kernel]
  exact summable_tri_path hs B ht

theorem fcc_path_convergence {s : ℝ} (hs : 3 < s) (B : Mat) {t : ℝ} (ht : t ∈ window B) :
    Summable (fun x : Punctured fccBasis => ‖perturb3 B t x.val‖ ^ (-s)) := by
  rw [← fccEquiv.summable_iff]
  change Summable (fun w : Site => ‖perturb3 B t (fccEquiv w).val‖ ^ (-s))
  simp_rw [perturb_fcc_kernel]
  exact summable_FCC_path hs B ht

end CrystalLean.Covolume
