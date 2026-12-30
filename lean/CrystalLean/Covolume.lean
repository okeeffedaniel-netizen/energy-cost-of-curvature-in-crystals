module

public import CrystalLean.Lattices
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-! # Measure-theoretic normalisation of the two reference lattices (Lemma 22.1)

The explicit generators below give real bases in Euclidean space. Their integer
spans are discrete full lattices. The coordinates are proved to give exactly
the triangular lattice and the scaled even-sum triples. We use Lebesgue volume
on half-open fundamental domains to obtain the two covolumes.
-/
noncomputable section
namespace CrystalLean.Covolume
open CrystalLean.Lattices MeasureTheory Module ZSpan

abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Coordinates (n : ℕ) := Fin n → ℝ

variable {n : ℕ}

def toEucl (n : ℕ) : Coordinates n ≃ₗ[ℝ] Eucl n :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv

theorem independence (v : Fin n → Coordinates n) (h : |(Matrix.of v).det| = 1) :
    LinearIndependent ℝ v :=
  Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of v) (by
    intro he
    rw [he,abs_zero] at h
    exact zero_ne_one h)

def coordinateBasis (v : Fin n → Coordinates n) (h : |(Matrix.of v).det| = 1) :
    Basis (Fin n) ℝ (Coordinates n) :=
  basisOfLinearIndependentOfCardEqFinrank' v (independence v h)
    (finrank_fintype_fun_eq_card ℝ).symm

def euclBasis (v : Fin n → Coordinates n) (h : |(Matrix.of v).det| = 1) :
    Basis (Fin n) ℝ (Eucl n) := (coordinateBasis v h).map (toEucl n)

theorem euclBasis_apply (v : Fin n → Coordinates n) (h : |(Matrix.of v).det| = 1) (i : Fin n) :
    euclBasis v h i = toEucl n (v i) := by
  rw [euclBasis,Basis.map_apply,coordinateBasis,coe_basisOfLinearIndependentOfCardEqFinrank']

abbrev lattice (b : Basis (Fin n) ℝ (Eucl n)) := Submodule.span ℤ (Set.range b)

theorem domain (b : Basis (Fin n) ℝ (Eucl n)) :
    IsAddFundamentalDomain (lattice b) (fundamentalDomain b) volume :=
  ZSpan.isAddFundamentalDomain b volume

theorem domain_measure (v : Fin n → Coordinates n) (h : |(Matrix.of v).det| = 1) :
    volume (fundamentalDomain (euclBasis v h)) = 1 := by
  have hp : MeasurePreserving (toEucl n).symm volume volume := PiLp.volume_preserving_ofLp (Fin n)
  rw [euclBasis, ← map_fundamentalDomain, LinearEquiv.image_eq_preimage_symm,
    hp.measure_preimage (fundamentalDomain_measurableSet _).nullMeasurableSet,
    volume_fundamentalDomain]
  rw [coordinateBasis,coe_basisOfLinearIndependentOfCardEqFinrank',h,ENNReal.ofReal_one]

theorem covolume (v : Fin n → Coordinates n) (h : |(Matrix.of v).det| = 1) :
    ZLattice.covolume (lattice (euclBasis v h)) = 1 := by
  unfold lattice
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain _ volume),Measure.real,domain_measure]
  exact ENNReal.toReal_one

def pairCoords (p : Pair) : Coordinates 2 := ![(L2 p).1,(L2 p).2]
def tripleCoords (p : Triple) : Coordinates 3 := ![(L3 p).1,(L3 p).2.1,(L3 p).2.2]

def triVectors : Fin 2 → Coordinates 2 := ![pairCoords (1,0),pairCoords (0,1)]
def fccVectors : Fin 3 → Coordinates 3 :=
  ![tripleCoords (1,1,0),tripleCoords (1,0,1),tripleCoords (0,1,1)]

theorem tri_det : |(Matrix.of triVectors).det| = 1 := by
  rw [Matrix.det_fin_two,← triangular_area]
  congr 1
  simp only [Matrix.of_apply,triVectors,pairCoords,Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

theorem fcc_det : |(Matrix.of fccVectors).det| = 1 := by
  rw [Matrix.det_fin_three,← cubic_volume]
  congr 1
  simp [fccVectors,tripleCoords,det3]
  ring

def triBasis := euclBasis triVectors tri_det
def fccBasis := euclBasis fccVectors fcc_det

theorem tri_domain : IsAddFundamentalDomain (lattice triBasis)
    (fundamentalDomain triBasis) volume := domain triBasis

theorem fcc_domain : IsAddFundamentalDomain (lattice fccBasis)
    (fundamentalDomain fccBasis) volume := domain fccBasis

theorem tri_domain_measure : volume (fundamentalDomain triBasis) = 1 :=
  domain_measure triVectors tri_det

theorem fcc_domain_measure : volume (fundamentalDomain fccBasis) = 1 :=
  domain_measure fccVectors fcc_det

theorem tri_covolume : ZLattice.covolume (lattice triBasis) = 1 :=
  covolume triVectors tri_det

theorem fcc_covolume : ZLattice.covolume (lattice fccBasis) = 1 :=
  covolume fccVectors fcc_det

theorem tri_expansion (c : Fin 2 → ℤ) :
    ∑ i, c i • triBasis i = toEucl 2 (pairCoords (c 0,c 1)) := by
  rw [Fin.sum_univ_two,triBasis,euclBasis_apply,euclBasis_apply,← map_zsmul,← map_zsmul,
    ← map_add]
  congr 1
  funext i
  fin_cases i <;> simp [triVectors,pairCoords,L2,zsmul_eq_mul] <;> ring

theorem fcc_expansion (c : Fin 3 → ℤ) :
    ∑ i, c i • fccBasis i = toEucl 3
      (tripleCoords (c 0+c 1,c 0+c 2,c 1+c 2)) := by
  rw [Fin.sum_univ_three,fccBasis,euclBasis_apply,euclBasis_apply,euclBasis_apply,
    ← map_zsmul,← map_zsmul,← map_zsmul,← map_add,← map_add]
  congr 1
  funext i
  fin_cases i <;> simp [fccVectors,tripleCoords,L3,zsmul_eq_mul] <;> ring

theorem tri_mem (x : Eucl 2) :
    x ∈ lattice triBasis ↔ ∃ v : Pair, toEucl 2 (pairCoords v) = x := by
  rw [lattice,Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨(c 0,c 1),(tri_expansion c).symm⟩
  · rintro ⟨⟨a,b⟩,rfl⟩
    exact ⟨![a,b],tri_expansion ![a,b]⟩

theorem fcc_mem (x : Eucl 3) :
    x ∈ lattice fccBasis ↔ ∃ v : Triple, D3 v ∧ toEucl 3 (tripleCoords v) = x := by
  rw [lattice,Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨_,(d3_basis _).mpr ⟨c 0,c 1,c 2,rfl⟩,(fcc_expansion c).symm⟩
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨a,b,c,rfl⟩ := (d3_basis v).mp hv
    exact ⟨![a,b,c],fcc_expansion ![a,b,c]⟩

/-- Each lattice carries the discrete subspace topology. -/
theorem discrete (b : Basis (Fin n) ℝ (Eucl n)) :
    DiscreteTopology (lattice b) := by infer_instance

theorem full (b : Basis (Fin n) ℝ (Eucl n)) :
    IsZLattice ℝ (lattice b) := by infer_instance

def integerBasis (b : Basis (Fin n) ℝ (Eucl n)) : Basis (Fin n) ℤ (lattice b) :=
  b.restrictScalars ℤ

theorem integerBasis_apply (b : Basis (Fin n) ℝ (Eucl n)) (i : Fin n) :
    (integerBasis b i : Eucl n) = b i := b.restrictScalars_apply ℤ i

theorem tri_integerBasis (i : Fin 2) :
    (integerBasis triBasis i : Eucl 2) = toEucl 2 (triVectors i) := by
  rw [integerBasis_apply,triBasis,euclBasis_apply]

theorem fcc_integerBasis (i : Fin 3) :
    (integerBasis fccBasis i : Eucl 3) = toEucl 3 (fccVectors i) := by
  rw [integerBasis_apply,fccBasis,euclBasis_apply]

theorem toEucl_apply (x : Coordinates n) (i : Fin n) : toEucl n x i = x i := rfl

theorem tri_norm (v : Pair) :
    ‖toEucl 2 (pairCoords v)‖ = Real.sqrt (sq2 (L2 v)) := by
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_two]
  simp only [toEucl_apply,Real.norm_eq_abs,sq_abs]
  rfl

theorem fcc_norm (v : Triple) :
    ‖toEucl 3 (tripleCoords v)‖ = Real.sqrt (sq3 (L3 v)) := by
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_three]
  simp only [toEucl_apply,Real.norm_eq_abs,sq_abs]
  rfl

theorem tri_inj : Function.Injective (fun v => toEucl 2 (pairCoords v)) := by
  intro v w h
  have e := (toEucl 2).injective h
  exact L2_injective (Prod.ext (congrFun e 0) (congrFun e 1))

theorem fcc_inj : Function.Injective (fun v => toEucl 3 (tripleCoords v)) := by
  intro v w h
  have e := (toEucl 3).injective h
  exact L3_injective (Prod.ext (congrFun e 0) (Prod.ext (congrFun e 1) (congrFun e 2)))

end CrystalLean.Covolume
