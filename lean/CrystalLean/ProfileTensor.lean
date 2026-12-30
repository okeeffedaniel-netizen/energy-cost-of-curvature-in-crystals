module

public import CrystalLean.ProfileVariation
public import CrystalLean.Covolume
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

/-! # Tensor and geometric formulations of Lemma 48.1

The matrix equality is a statement about a convergent sum of actual rank-one
matrices. The area statement uses the covolume of the deformed contact
lattice in Euclidean space.
-/
noncomputable section
namespace CrystalLean.ProfileVariation
open CrystalLean.Lattices CrystalLean.FirstVariation CrystalLean.Series CrystalLean.Series.Planar
open CrystalLean.Covolume Module MeasureTheory ZSpan

def position (w : Site2) : Fin 2 → ℝ := ![(contact w).x,(contact w).y]

def tensorTerm (g : ℝ → ℝ) (w : Site2) : Matrix (Fin 2) (Fin 2) ℝ :=
  g (length w) • Matrix.vecMulVec (position w) (position w)

private def test (i j : Fin 2) : Mat2 :=
  ⟨if i = 0 ∧ j = 0 then 1 else 0, if i = 0 ∧ j = 1 then 1 else 0,
   if i = 1 ∧ j = 0 then 1 else 0, if i = 1 ∧ j = 1 then 1 else 0⟩

private theorem tensor_entry (g : ℝ → ℝ) (w : Site2) (i j : Fin 2) :
    tensorTerm g w i j = g (length w) * (test i j).lift.quad (contact w) := by
  fin_cases i <;> fin_cases j <;>
    simp [tensorTerm,position,test,Mat2.lift,Mat.quad,Mat.act]

private theorem trace_test (i j : Fin 2) :
    (test i j).a + (test i j).d = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
  fin_cases i <;> fin_cases j <;> simp [test]

theorem summable_tensor (g : ℝ → ℝ)
    (h : Summable (fun w => g (length w) * length w ^ 2)) :
    Summable (tensorTerm g) := by
  apply Matrix.summable_iff.mpr
  intro i j
  refine Summable.of_norm_bounded (h.norm.mul_left (control (test i j).lift)) ?_
  intro w
  rw [tensor_entry,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (length w)),
    length_sq]
  exact (mul_le_mul_of_nonneg_left (quad_bound (test i j).lift (contact w)) (abs_nonneg _)).trans
    (by apply le_of_eq; ring)

/-- The radial second-moment tensor is exactly scalar. -/
theorem isotropy_tensor (g : ℝ → ℝ) (h : Summable (tensorTerm g)) :
    (∑' w, tensorTerm g w) =
      ((1/2:ℝ) * ∑' w, g (length w) * length w ^ 2) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  have hs := Matrix.summable_iff.mp h i j
  rw [Matrix.tsum_apply h,Matrix.smul_apply,smul_eq_mul]
  simp_rw [tensor_entry] at hs ⊢
  rw [isotropy g (test i j) hs,trace_test]
  ring

theorem profile_tensor {p : ℝ} {Φ dΦ : ℝ → ℝ} (hp : 3 < p) (bound : Decay p Φ dΦ) :
    (∑' w, tensorTerm (fun r => dΦ r / r) w) =
      ((1/2:ℝ) * moment dΦ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have he (w : Site2) : dΦ (length w) / length w * length w ^ 2 =
      length w * dΦ (length w) := by
    have h := (length_pos w).ne'
    field_simp
  have hs : Summable (fun w => dΦ (length w) / length w * length w ^ 2) := by
    simp_rw [he]
    exact summable_moment hp bound
  rw [isotropy_tensor _ (summable_tensor _ hs)]
  simp_rw [he]
  rfl

/-! ## Area of a deformed fundamental cell -/
def transformed (B : Mat2) (t : ℝ) (p : Pair) : Coordinates 2 :=
  let x := (direction p).1
  let y := (direction p).2
  ![x + t*(B.a*x + B.b*y),y + t*(B.c*x + B.d*y)]

def generators (B : Mat2) (t : ℝ) : Fin 2 → Coordinates 2 :=
  ![transformed B t (1,0),transformed B t (0,1)]

def deformedLattice (B : Mat2) (t : ℝ) : Submodule ℤ (Eucl 2) :=
  Submodule.span ℤ (Set.range (fun i => toEucl 2 (generators B t i)))

theorem generator_det (B : Mat2) (t : ℝ) :
    (Matrix.of (generators B t)).det = height * detPath B.lift t := by
  rw [Matrix.det_fin_two,det_lift]
  simp [generators,transformed,direction]
  ring

theorem determinant_area (B : Mat2) (t : ℝ) :
    |(Matrix.of (generators B t)).det| = area B t := by
  rw [generator_det,abs_mul,abs_of_pos height_pos,area]

theorem deformed_independent (B : Mat2) (t : ℝ) (h : detPath B.lift t ≠ 0) :
    LinearIndependent ℝ (generators B t) :=
  Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of (generators B t))
    (by rw [generator_det]; exact mul_ne_zero height_pos.ne' h)

def coordBasis (B : Mat2) (t : ℝ) (h : detPath B.lift t ≠ 0) :
    Basis (Fin 2) ℝ (Coordinates 2) :=
  basisOfLinearIndependentOfCardEqFinrank' (generators B t) (deformed_independent B t h)
    (finrank_fintype_fun_eq_card ℝ).symm

def deformedBasis (B : Mat2) (t : ℝ) (h : detPath B.lift t ≠ 0) :
    Basis (Fin 2) ℝ (Eucl 2) := (coordBasis B t h).map (toEucl 2)

theorem deformedBasis_apply (B : Mat2) (t : ℝ) (h : detPath B.lift t ≠ 0) (i : Fin 2) :
    deformedBasis B t h i = toEucl 2 (generators B t i) := by
  rw [deformedBasis,Basis.map_apply,coordBasis,coe_basisOfLinearIndependentOfCardEqFinrank']

theorem deformed_span (B : Mat2) (t : ℝ) (h : detPath B.lift t ≠ 0) :
    deformedLattice B t = lattice (deformedBasis B t h) := by
  have he : ⇑(deformedBasis B t h) = fun i => toEucl 2 (generators B t i) :=
    funext (deformedBasis_apply B t h)
  rw [deformedLattice,lattice,he]

theorem volume_domain (B : Mat2) (t : ℝ) (h : detPath B.lift t ≠ 0) :
    volume.real (fundamentalDomain (deformedBasis B t h)) = area B t := by
  have hp : MeasurePreserving (toEucl 2).symm volume volume := PiLp.volume_preserving_ofLp (Fin 2)
  rw [deformedBasis, ← map_fundamentalDomain, LinearEquiv.image_eq_preimage_symm,
    hp.measureReal_preimage (fundamentalDomain_measurableSet _).nullMeasurableSet,
    volume_real_fundamentalDomain,coordBasis,coe_basisOfLinearIndependentOfCardEqFinrank',
    determinant_area]

theorem covolume_eq_area (B : Mat2) (t : ℝ) (h : detPath B.lift t ≠ 0) :
    ZLattice.covolume (deformedLattice B t) = area B t := by
  rw [deformed_span B t h,ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain _ volume), volume_domain]

theorem covolume_at_zero (B : Mat2) :
    ZLattice.covolume (deformedLattice B 0) = height := by
  rw [covolume_eq_area B 0 (by rw [detPath_zero]; norm_num), area, detPath_zero, abs_one, mul_one]

theorem covolume_variation (B : Mat2) :
    HasDerivAt (fun t => ZLattice.covolume (deformedLattice B t)) (height * (B.a+B.d)) 0 := by
  apply (area_variation B).congr_of_eventuallyEq
  have h : detPath B.lift 0 ≠ 0 := by rw [detPath_zero]; norm_num
  exact ((det_variation B.lift).continuousAt.eventually_ne h).mono
    (fun t ht => covolume_eq_area B t ht)

/-! ## Reindexing over actual deformed Euclidean sites -/

theorem expansion (B : Mat2) (t : ℝ) (c : Fin 2 → ℤ) :
    ∑ i, c i • toEucl 2 (generators B t i) = toEucl 2 (transformed B t (c 0,c 1)) := by
  rw [Fin.sum_univ_two,← map_zsmul,← map_zsmul,← map_add]
  congr 1
  funext i
  fin_cases i <;> simp [generators,transformed,direction,zsmul_eq_mul] <;> ring

theorem deformed_mem (B : Mat2) (t : ℝ) (x : Eucl 2) :
    x ∈ deformedLattice B t ↔ ∃ v : Pair, toEucl 2 (transformed B t v) = x := by
  rw [deformedLattice,Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨(c 0,c 1),(expansion B t c).symm⟩
  · rintro ⟨⟨a,b⟩,rfl⟩
    exact ⟨![a,b],expansion B t ![a,b]⟩

theorem deformed_zero (B : Mat2) (t : ℝ) : toEucl 2 (transformed B t (0,0)) = 0 := by
  have he : transformed B t (0,0) = 0 := by
    funext i
    fin_cases i <;> simp [transformed,direction]
  rw [he,map_zero]

theorem deformed_injective (B : Mat2) (t : ℝ) (h : detPath B.lift t ≠ 0) :
    Function.Injective (fun v => toEucl 2 (transformed B t v)) := by
  intro v w he
  have he' := (toEucl 2).injective he
  have hx := congrFun he' 0
  have hy := congrFun he' 1
  simp [transformed] at hx hy
  apply direction_injective
  apply Prod.ext
  · apply mul_left_cancel₀ h
    rw [det_lift]
    linarith only [congrArg (fun a : ℝ => (1+t*B.d)*a) hx,
      congrArg (fun a : ℝ => (t*B.b)*a) hy]
  · apply mul_left_cancel₀ h
    rw [det_lift]
    linarith only [congrArg (fun a : ℝ => (1+t*B.a)*a) hy,
      congrArg (fun a : ℝ => (t*B.c)*a) hx]

theorem radius_norm (B : Mat2) (w : Site2) (t : ℝ) :
    ‖toEucl 2 (transformed B t w.val)‖ = radiusAt B w t := by
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_two]
  simp [toEucl_apply,Real.norm_eq_abs,transformed,radiusAt,contact,move,Mat2.lift,Vec.sq,Mat.act]

abbrev NonzeroSites (B : Mat2) (t : ℝ) :=
  {x : Eucl 2 // x ∈ deformedLattice B t ∧ x ≠ 0}

def site (B : Mat2) (t : ℝ) (h : detPath B.lift t ≠ 0) (w : Site2) : NonzeroSites B t :=
  ⟨_,(deformed_mem B t _).mpr ⟨w.val,rfl⟩,fun he =>
    (triangle_site w.val).mp w.property
      (deformed_injective B t h (he.trans (deformed_zero B t).symm))⟩

theorem site_bijective (B : Mat2) (t : ℝ) (h : detPath B.lift t ≠ 0) :
    Function.Bijective (site B t h) := by
  constructor
  · intro w u he
    exact Subtype.ext (deformed_injective B t h (congrArg Subtype.val he))
  · rintro ⟨x,hx,hne⟩
    obtain ⟨v,rfl⟩ := (deformed_mem B t x).mp hx
    exact ⟨⟨v,(triangle_site v).mpr (by rintro rfl; exact hne (deformed_zero B t))⟩,rfl⟩

def siteEquiv (B : Mat2) (t : ℝ) (h : detPath B.lift t ≠ 0) :=
  Equiv.ofBijective _ (site_bijective B t h)

theorem site_norm (B : Mat2) (t : ℝ) (h : detPath B.lift t ≠ 0) (w : Site2) :
    ‖(siteEquiv B t h w).val‖ = radiusAt B w t := radius_norm B w t

def latticeEnergy (Φ : ℝ → ℝ) (B : Mat2) (t : ℝ) :=
  ∑' x : NonzeroSites B t, Φ ‖x.val‖

theorem latticeEnergy_eq (Φ : ℝ → ℝ) (B : Mat2) (t : ℝ) (h : detPath B.lift t ≠ 0) :
    latticeEnergy Φ B t = energy Φ B t := by
  unfold latticeEnergy
  rw [← (siteEquiv B t h).tsum_eq]
  simp_rw [site_norm]
  rfl

theorem latticeEnergy_zero (Φ : ℝ → ℝ) (B : Mat2) : latticeEnergy Φ B 0 = Z Φ := by
  rw [latticeEnergy_eq Φ B 0 (by rw [detPath_zero]; norm_num),energy_zero]

theorem latticeEnergy_summable {p : ℝ} {Φ dΦ : ℝ → ℝ} (hp : 3 < p) (bound : Decay p Φ dΦ)
    (B : Mat2) {t : ℝ} (ht : t ∈ window B.lift) (h : detPath B.lift t ≠ 0) :
    Summable (fun x : NonzeroSites B t => Φ ‖x.val‖) := by
  rw [← (siteEquiv B t h).summable_iff]
  change Summable (fun w : Site2 => Φ ‖(siteEquiv B t h w).val‖)
  simp_rw [site_norm]
  exact summable_deformed hp bound B ht

/-- Lemma 48.1 for profiles satisfying the stated bounds, with the sum and
the area both taken on the deformed lattice in Euclidean space. -/
theorem geometric_first_variation {p : ℝ} {Φ dΦ : ℝ → ℝ}
    (hp : 3 < p) (hd : ∀ t : ℝ, 0 < t → HasDerivAt Φ (dΦ t) t)
    (bound : Decay p Φ dΦ) (B : Mat2) :
    HasDerivAt (latticeEnergy Φ B) (-height * pressure dΦ * (B.a+B.d)) 0 ∧
      HasDerivAt (fun t => ZLattice.covolume (deformedLattice B t))
        (height * (B.a+B.d)) 0 := by
  refine ⟨?_,covolume_variation B⟩
  apply (first_variation hp hd bound B).1.congr_of_eventuallyEq
  have h : detPath B.lift 0 ≠ 0 := by rw [detPath_zero]; norm_num
  exact ((det_variation B.lift).continuousAt.eventually_ne h).mono
    (fun t ht => latticeEnergy_eq Φ B t ht)

/-! ## Fixed contact lattice and action of the deformation -/

def zeroMatrix : Mat2 := ⟨0,0,0,0⟩
abbrev Lambda := deformedLattice zeroMatrix 0
abbrev Punctured := NonzeroSites zeroMatrix 0
def index : Site2 ≃ Punctured := siteEquiv zeroMatrix 0 (by rw [detPath_zero]; norm_num)

theorem lambda_covolume : ZLattice.covolume Lambda = height := covolume_at_zero zeroMatrix

theorem index_norm (w : Site2) : ‖(index w).val‖ = length w :=
  (site_norm zeroMatrix 0 _ w).trans (radius_zero zeroMatrix w)

theorem index_coords (w : Site2) : (toEucl 2).symm (index w).val = position w := by
  change (toEucl 2).symm (toEucl 2 (transformed zeroMatrix 0 w.val)) = _
  rw [LinearEquiv.symm_apply_apply]
  simp [transformed,position,contact]

theorem lambda_mem (x : Eucl 2) :
    x ∈ Lambda ↔ ∃ p : Pair, toEucl 2 ![(direction p).1,(direction p).2] = x := by
  rw [Lambda,deformed_mem]
  simp [transformed]

theorem nearest_distance : IsLeast (Set.range (fun x : Punctured => ‖x.val‖)) 1 := by
  constructor
  · let w : Site2 := ⟨(1,0),by decide⟩
    refine ⟨index w,?_⟩
    dsimp only
    rw [index_norm,length,contact_sq]
    norm_num [w,triQ]
  · rintro _ ⟨x,rfl⟩
    obtain ⟨w,rfl⟩ := index.surjective x
    dsimp only
    rw [index_norm]
    exact length_one w

def deform (B : Mat2) (t : ℝ) (x : Eucl 2) : Eucl 2 :=
  toEucl 2 ![x 0+t*(B.a*x 0+B.b*x 1),x 1+t*(B.c*x 0+B.d*x 1)]

theorem deform_coords (B : Mat2) (t : ℝ) (p : Pair) :
    deform B t (toEucl 2 ![(direction p).1,(direction p).2]) =
      toEucl 2 (transformed B t p) := rfl

theorem lattice_image (B : Mat2) (t : ℝ) :
    deform B t '' (Lambda : Set (Eucl 2)) = (deformedLattice B t : Set (Eucl 2)) := by
  ext x
  change x ∈ deform B t '' (Lambda : Set (Eucl 2)) ↔ x ∈ deformedLattice B t
  rw [deformed_mem]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨p,rfl⟩ := (lambda_mem y).mp hy
    exact ⟨p,(deform_coords B t p).symm⟩
  · rintro ⟨p,rfl⟩
    exact ⟨_,(lambda_mem _).mpr ⟨p,rfl⟩,deform_coords B t p⟩

theorem index_transformed (B : Mat2) (t : ℝ) (w : Site2) :
    ‖deform B t (index w).val‖ = radiusAt B w t := by
  have he : (index w).val = toEucl 2 ![(direction w.val).1,(direction w.val).2] := by
    rw [← LinearEquiv.apply_symm_apply (toEucl 2) (index w).val,index_coords]
    rfl
  rw [he,deform_coords,radius_norm]

def weightedTensor (g : ℝ → ℝ) (x : Punctured) : Matrix (Fin 2) (Fin 2) ℝ :=
  g ‖x.val‖ • Matrix.vecMulVec ((toEucl 2).symm x.val) ((toEucl 2).symm x.val)

theorem tensor_eq (g : ℝ → ℝ) (w : Site2) :
    weightedTensor g (index w) = tensorTerm g w := by
  rw [weightedTensor,index_norm,index_coords,tensorTerm]

theorem geometric_isotropy (g : ℝ → ℝ) (h : Summable (weightedTensor g)) :
    (∑' x, weightedTensor g x) =
      ((1/2:ℝ) * ∑' x : Punctured, g ‖x.val‖ * ‖x.val‖^2) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hs : Summable (fun w => weightedTensor g (index w)) := index.summable_iff.mpr h
  simp_rw [tensor_eq] at hs
  rw [← index.tsum_eq (weightedTensor g),
    ← index.tsum_eq (fun x : Punctured => g ‖x.val‖ * ‖x.val‖^2)]
  simp_rw [tensor_eq,index_norm]
  exact isotropy_tensor g hs

theorem moment_geometric (dΦ : ℝ → ℝ) :
    (∑' x : Punctured, ‖x.val‖ * dΦ ‖x.val‖) = moment dΦ := by
  rw [← index.tsum_eq]
  simp_rw [index_norm]
  rfl

theorem pressure_geometric (dΦ : ℝ → ℝ) :
    pressure dΦ = -(1 / (2 * height)) * ∑' x : Punctured, ‖x.val‖ * dΦ ‖x.val‖ := by
  rw [moment_geometric,pressure]

theorem fixed_sum (Φ : ℝ → ℝ) (B : Mat2) (t : ℝ) :
    (∑' x : Punctured, Φ ‖deform B t x.val‖) = energy Φ B t := by
  rw [← index.tsum_eq]
  simp_rw [index_transformed]
  rfl

/-- Both equalities in the derivative formula, and the area derivative,
with a fixed index set on the contact lattice throughout the deformation. -/
theorem contact_first_variation {p : ℝ} {Φ dΦ : ℝ → ℝ}
    (hp : 3 < p) (hd : ∀ t : ℝ, 0 < t → HasDerivAt Φ (dΦ t) t)
    (bound : Decay p Φ dΦ) (B : Mat2) :
    HasDerivAt (fun t => ∑' x : Punctured, Φ ‖deform B t x.val‖)
        (((B.a+B.d)/2) * ∑' x : Punctured, ‖x.val‖ * dΦ ‖x.val‖) 0 ∧
    HasDerivAt (fun t => ∑' x : Punctured, Φ ‖deform B t x.val‖)
        (-height * pressure dΦ * (B.a+B.d)) 0 ∧
    HasDerivAt (fun t => ZLattice.covolume (deformedLattice B t))
        (height * (B.a+B.d)) 0 := by
  simp_rw [fixed_sum,moment_geometric]
  exact ⟨first_variation_moment hp hd bound B,(first_variation hp hd bound B).1,
    covolume_variation B⟩

end CrystalLean.ProfileVariation
