module

public import CrystalLean.TriangularCoordinates
public import CrystalLean.Covolume
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

@[expose] public section

/-! # The planar lattice and its dual in the Gaussian minorant argument

The dual is defined by integer pairing with *all* contact sites. The
normalisation identifies the rescaled primal with the Euclidean lattice
from Lemma 22.1. Gaussian summability follows from coercivity of the
quadratic form and a product of one-dimensional Gaussian sums.
-/
noncomputable section
namespace CrystalLean.Planar
open CrystalLean.Lattices CrystalLean.Covolume
open scoped RealInnerProductSpace

def primalSite (m : ℤ × ℤ) : Plane := primal ((m.1:ℝ),(m.2:ℝ))
def reciprocalSite (m : ℤ × ℤ) : Plane := reciprocal ((m.1:ℝ),(m.2:ℝ))

def primalLattice := Set.range primalSite
def reciprocalLattice := Set.range reciprocalSite

theorem primalSite_injective : Function.Injective primalSite := by
  intro u v h
  have e := primal.injective h
  exact Prod.ext (Int.cast_injective (congrArg Prod.fst e))
    (Int.cast_injective (congrArg Prod.snd e))

theorem reciprocalSite_injective : Function.Injective reciprocalSite := by
  intro u v h
  have e := reciprocal.injective h
  exact Prod.ext (Int.cast_injective (congrArg Prod.fst e))
    (Int.cast_injective (congrArg Prod.snd e))

@[simp] theorem primalSite_zero : primalSite 0 = 0 := by
  change primal ((↑(0:ℤ):ℝ),(↑(0:ℤ):ℝ)) = 0
  rw [Int.cast_zero,show ((0:ℝ),(0:ℝ)) = 0 by rfl,map_zero]

@[simp] theorem reciprocalSite_zero : reciprocalSite 0 = 0 := by
  change reciprocal ((↑(0:ℤ):ℝ),(↑(0:ℤ):ℝ)) = 0
  rw [Int.cast_zero,show ((0:ℝ),(0:ℝ)) = 0 by rfl,map_zero]

theorem primal_pairing (m : ℤ × ℤ) (x : Plane) :
    ⟪primalSite m,x⟫ = m.1 * x 0 + m.2 * (x 0 / 2 + height * x 1) := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, primalSite]
  ring

theorem pairing_sites (m n : ℤ × ℤ) :
    ⟪primalSite m,reciprocalSite n⟫ = ((m.1*n.1 + m.2*n.2:ℤ):ℝ) := by
  rw [primal_pairing,reciprocalSite,reciprocal_fst,reciprocal_snd,
    mul_div_cancel₀ _ height_pos.ne']
  push_cast
  ring

theorem dual_primal : dual primalLattice = reciprocalLattice := by
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := hx (primalSite (1,0)) ⟨_,rfl⟩
    obtain ⟨b,hb⟩ := hx (primalSite (0,1)) ⟨_,rfl⟩
    simp [primal_pairing] at ha hb
    refine ⟨(a,b),?_⟩
    ext i
    fin_cases i
    · exact ha.symm
    · change ((b:ℝ) - (a:ℝ)/2)/height = x 1
      rw [div_eq_iff height_pos.ne']
      linarith only [ha,hb]
  · rintro ⟨n,rfl⟩ _ ⟨m,rfl⟩
    exact ⟨_,pairing_sites m n⟩

theorem dual_reciprocal : dual reciprocalLattice = primalLattice := by
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := hx (reciprocalSite (1,0)) ⟨_,rfl⟩
    obtain ⟨b,hb⟩ := hx (reciprocalSite (0,1)) ⟨_,rfl⟩
    simp [PiLp.inner_apply, Fin.sum_univ_two, reciprocalSite] at ha hb
    have hh := height_pos.ne'
    field_simp at ha hb
    refine ⟨(a,b),?_⟩
    ext i
    fin_cases i
    · change (a:ℝ) + (b:ℝ)/2 = x 0
      apply mul_left_cancel₀ hh
      linarith only [ha,hb]
    · change height * (b:ℝ) = x 1
      linarith only [hb]
  · rintro ⟨m,rfl⟩ _ ⟨n,rfl⟩
    exact ⟨_,(real_inner_comm _ _).trans (pairing_sites m n)⟩

theorem scale_height : (Real.sqrt height)⁻¹ = a2 := by
  rw [a2,Real.sqrt_eq_rpow,← Real.rpow_neg height_pos.le,neg_div]

theorem scaled_primalSite (m : ℤ × ℤ) :
    (Real.sqrt height)⁻¹ • primalSite m = toEucl 2 (pairCoords m) := by
  rw [scale_height]
  ext i
  fin_cases i <;> simp [primalSite,toEucl_apply,pairCoords,L2,mul_assoc]

theorem scaled_primal :
    scaled primalLattice (Real.sqrt height) = (lattice triBasis : Set Plane) := by
  ext x
  change x ∈ scaled primalLattice (Real.sqrt height) ↔ x ∈ lattice triBasis
  rw [tri_mem]
  constructor
  · rintro ⟨_,⟨m,rfl⟩,rfl⟩
    exact ⟨m,(scaled_primalSite m).symm⟩
  · rintro ⟨m,rfl⟩
    exact ⟨_,⟨m,rfl⟩,scaled_primalSite m⟩

/-! ## Absolute summability of Gaussian lattice energies -/

theorem primal_norm_sq (m : ℤ × ℤ) : ‖primalSite m‖^2 = (triQ m : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,← direction_length]
  simp only [primalSite,primal_fst,primal_snd,direction,sq2,Real.norm_eq_abs,sq_abs]

theorem primal_lower (m : ℤ × ℤ) :
    ((m.1:ℝ)^2 + (m.2:ℝ)^2)/2 ≤ ‖primalSite m‖^2 := by
  rw [primal_norm_sq,triQ]
  push_cast
  linarith only [sq_nonneg ((m.1:ℝ) + m.2)]

theorem reciprocal_norm_sq (m : ℤ × ℤ) :
    ‖reciprocalSite m‖^2 = (4/3:ℝ) * ((m.1:ℝ)^2 - (m.1:ℝ)*m.2 + (m.2:ℝ)^2) := by
  have h : height ^ 2 = 3 / 4 := by
    unfold height
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  simp only [reciprocalSite,reciprocal_fst,reciprocal_snd,Real.norm_eq_abs,sq_abs,
    div_pow,h]
  ring

theorem reciprocal_lower (m : ℤ × ℤ) :
    ((m.1:ℝ)^2 + (m.2:ℝ)^2)/2 ≤ ‖reciprocalSite m‖^2 := by
  rw [reciprocal_norm_sq]
  linarith only [sq_nonneg ((m.1:ℝ) - m.2),sq_nonneg (m.1:ℝ),sq_nonneg (m.2:ℝ)]

theorem summable_integer_gaussian {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => Real.exp (-a * (n:ℝ)^2)) := by
  have h : Summable (fun n : ℕ => Real.exp (-a * (n:ℝ)^2)) := by
    apply Real.summable_exp_nat_mul_of_ge (neg_lt_zero.mpr ha)
    intro n
    exact_mod_cast (show n ≤ n^2 by nlinarith)
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor <;> simpa using h

theorem summable_gaussian_of_lower (f : ℤ × ℤ → Plane)
    (hl : ∀ m : ℤ × ℤ, ((m.1:ℝ)^2 + (m.2:ℝ)^2)/2 ≤ ‖f m‖^2)
    {v : ℝ} (hv : 0 < v) : Summable (fun w => Real.exp (-v * ‖f w‖^2)) := by
  have h := summable_integer_gaussian (by positivity : 0 < v/2)
  have h₂ := h.mul_of_nonneg h (fun i => (Real.exp_pos _).le) (fun i => (Real.exp_pos _).le)
  refine Summable.of_nonneg_of_le (fun m => (Real.exp_pos _).le) ?_ h₂
  intro m
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonpos_left (hl m) (neg_nonpos.mpr hv.le)]

theorem summable_primal_gaussian {v : ℝ} (hv : 0 < v) :
    Summable (fun w : ℤ × ℤ => Real.exp (-v * ‖primalSite w‖^2)) :=
  summable_gaussian_of_lower _ primal_lower hv

theorem summable_reciprocal_gaussian {v : ℝ} (hv : 0 < v) :
    Summable (fun w : ℤ × ℤ => Real.exp (-v * ‖reciprocalSite w‖^2)) :=
  summable_gaussian_of_lower _ reciprocal_lower hv

end CrystalLean.Planar
