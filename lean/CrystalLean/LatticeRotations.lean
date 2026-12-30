module

public import CrystalLean.PlanarRotations
public import CrystalLean.Covolume
public import CrystalLean.Symmetry

@[expose] public section

/-! # The rotational stabilizers of the Euclidean lattices (Lemma 22.1)

Every SO(2) and SO(3) matrix acts on the same Euclidean lattices used for
the covolume assertions. In the planar case we identify the six shortest
directions with the integer multiples of π/3, including both inclusions.
-/
noncomputable section
namespace CrystalLean.LatticeRotations
open Matrix CrystalLean.Lattices CrystalLean.Covolume CrystalLean.PlanarRotations
open scoped Matrix

def ray (k : ℤ) : ℝ × ℝ := (Real.cos (k * (Real.pi / 3)), Real.sin (k * (Real.pi / 3)))

theorem ray_reduce (k : ℤ) : ∃ r : ℤ, -2 ≤ r ∧ r ≤ 3 ∧ ray k = ray r := by
  let r := (k+2)%6 - 2
  let m := (k+2)/6
  have h : k = r + 6*m := by unfold r m; omega
  have he : (k:ℝ) * (Real.pi / 3) = (r:ℝ) * (Real.pi / 3) + (m:ℝ) * (2 * Real.pi) := by
    have he' : (k:ℝ) = (r:ℝ) + 6*m := by exact_mod_cast h
    rw [he']
    ring
  refine ⟨r,by unfold r; omega,by unfold r; omega,?_⟩
  unfold ray
  rw [he,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]

theorem ray_zero : ray 0 = direction (1,0) := by
  norm_num [ray,direction]
theorem ray_one : ray 1 = direction (0,1) := by
  norm_num [ray,direction,height,Real.cos_pi_div_three,Real.sin_pi_div_three]
theorem ray_mone : ray (-1) = direction (1,-1) := by
  norm_num [ray,direction,height,Real.cos_pi_div_three,Real.sin_pi_div_three,
    Real.cos_neg,Real.sin_neg]
theorem ray_two : ray 2 = direction (-1,1) := by
  have h : ((2:ℤ):ℝ) * (Real.pi / 3) = Real.pi - Real.pi / 3 := by push_cast; ring
  rw [ray,h,Real.cos_pi_sub,Real.sin_pi_sub]
  norm_num [direction,height,Real.cos_pi_div_three,Real.sin_pi_div_three]
theorem ray_mtwo : ray (-2) = direction (0,-1) := by
  have h : ((-2:ℤ):ℝ) * (Real.pi / 3) = -(Real.pi - Real.pi / 3) := by push_cast; ring
  rw [ray,h,Real.cos_neg,Real.sin_neg,Real.cos_pi_sub,Real.sin_pi_sub]
  norm_num [direction,height,Real.cos_pi_div_three,Real.sin_pi_div_three]
theorem ray_three : ray 3 = direction (-1,0) := by
  have h : ((3:ℤ):ℝ) * (Real.pi / 3) = Real.pi := by push_cast; ring
  rw [ray,h]
  norm_num [direction]

theorem directions (c : ℝ × ℝ) :
    (∃ p ∈ triFirst, direction p = c) ↔ ∃ k : ℤ, ray k = c := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    simp only [triFirst,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0,ray_zero⟩
    · exact ⟨3,ray_three⟩
    · exact ⟨1,ray_one⟩
    · exact ⟨-2,ray_mtwo⟩
    · exact ⟨-1,ray_mone⟩
    · exact ⟨2,ray_two⟩
  · rintro ⟨k,rfl⟩
    obtain ⟨r,hr,hr',h⟩ := ray_reduce k
    rw [h]
    have he : r = -2 ∨ r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_,by decide,ray_mtwo.symm⟩
    · exact ⟨_,by decide,ray_mone.symm⟩
    · exact ⟨_,by decide,ray_zero.symm⟩
    · exact ⟨_,by decide,ray_one.symm⟩
    · exact ⟨_,by decide,ray_two.symm⟩
    · exact ⟨_,by decide,ray_three.symm⟩

def first (Q : SO2) : ℝ × ℝ := (Q.val 0 0,Q.val 1 0)

theorem first_injective : Function.Injective first := by
  intro Q R h
  apply multiplier.injective
  apply Circle.ext
  exact Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem first_rotation (k : ℤ) : first (rotation (k*(Real.pi/3))) = ray k := by
  rw [first, rotation_matrix]
  rfl

theorem triangular_matrix (Q : SO2) :
    Set.range (fun v => rot (first Q) (L2 v)) = Set.range L2 ↔ triangular Q := by
  have unit : sq2 (first Q) = 1 := (entries Q).2.2
  have h := triangular_rotations (first Q)
  rw [and_iff_right unit,directions] at h
  rw [h]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k,first_injective (hk.symm.trans (first_rotation k).symm)⟩
  · rintro ⟨k,rfl⟩
    exact ⟨k,(first_rotation k).symm⟩

/-- Multiplication of a Euclidean column vector by a real matrix. -/
def action {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) (x : Eucl n) : Eucl n :=
  toEucl n (g *ᵥ (toEucl n).symm x)

def embed2 (u : ℝ × ℝ) : Eucl 2 := toEucl 2 ![u.1,u.2]
def embed3 (u : Symmetry.Point) : Eucl 3 := toEucl 3 (Symmetry.pack u)

theorem embed2_injective : Function.Injective embed2 := by
  intro u v h
  have e := (toEucl 2).injective h
  exact Prod.ext (congrFun e 0) (congrFun e 1)

theorem embed3_injective : Function.Injective embed3 :=
  fun _ _ h => Symmetry.pack_injective ((toEucl 3).injective h)

theorem image_tri :
    (lattice triBasis : Set (Eucl 2)) = embed2 '' (Set.range L2) := by
  ext x
  change x ∈ lattice triBasis ↔ _
  rw [tri_mem]
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨_,⟨v,rfl⟩,rfl⟩
  · rintro ⟨_,⟨v,rfl⟩,rfl⟩
    exact ⟨v,rfl⟩

theorem image_fcc :
    (lattice fccBasis : Set (Eucl 3)) = embed3 '' cubicLattice := by
  ext x
  change x ∈ lattice fccBasis ↔ _
  rw [fcc_mem]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨_,⟨v,hv,rfl⟩,rfl⟩
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨v,hv,rfl⟩

theorem action_two (Q : SO2) (u : ℝ × ℝ) :
    action Q.val (embed2 u) = embed2 (rot (first Q) u) := by
  rw [action,embed2,LinearEquiv.symm_apply_apply,embed2]
  congr 1
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,first,rot,(entries Q).1,(entries Q).2.1]
  ring

theorem action_three (g : Faithfulness.Mat) (u : Symmetry.Point) :
    action g (embed3 u) = embed3 (Symmetry.act g u) := by
  rw [action,embed3,LinearEquiv.symm_apply_apply,embed3,Symmetry.act,Symmetry.pack_unpack]

theorem transport {X Y : Type*} (e : X → Y) (he : Function.Injective e)
    (f : X → X) (g : Y → Y) (comm : ∀ u, g (e u) = e (f u)) (L : Set X) :
    g '' (e '' L) = e '' L ↔ f '' L = L := by
  have h : g ∘ e = e ∘ f := funext comm
  rw [Set.image_image]
  change (g ∘ e) '' L = e '' L ↔ _
  rw [h,Set.image_comp]
  exact he.image_injective.eq_iff

/-- Lemma 22.1(a), with actual SO(2) matrices on the covolume-one lattice. -/
theorem tri_rotations (Q : SO2) :
    action Q.val '' (lattice triBasis : Set (Eucl 2)) = (lattice triBasis : Set (Eucl 2)) ↔
      triangular Q := by
  rw [image_tri,transport embed2 embed2_injective _ _ (action_two Q),← Set.range_comp]
  exact triangular_matrix Q

/-- Lemma 22.1(b), with actual SO(3) matrices on the covolume-one lattice. -/
theorem fcc_rotations (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    action Q.val '' (lattice fccBasis : Set (Eucl 3)) = (lattice fccBasis : Set (Eucl 3)) ↔
      Faithfulness.G3 Q.val := by
  rw [image_fcc,transport embed3 embed3_injective _ _ (action_three Q.val)]
  exact Symmetry.fcc_rotations Q.property

/-! ## Euclidean shells

The explicit lists in Lattices.lean are transported to the same spaces in
which the preceding matrix groups act. The strict bounds certify that no
other nonzero points can occur before or between the listed radii.
-/

open Classical in
def triShell := triFirst.image (fun v => toEucl 2 (pairCoords v))
open Classical in
def fccShell := fccFirst.image (fun v => toEucl 3 (tripleCoords v))
open Classical in
def fccNext := fccSecond.image (fun v => toEucl 3 (tripleCoords v))

theorem counts : triShell.card = 6 ∧ fccShell.card = 12 ∧ fccNext.card = 6 := by
  simp only [triShell,fccShell,fccNext,Finset.card_image_of_injective _ tri_inj,
    Finset.card_image_of_injective _ fcc_inj]
  exact ⟨shell_counts.1,shell_counts.2.2⟩

theorem tri_radius (x : Eucl 2) (hx : x ∈ triShell) :
    x ∈ lattice triBasis ∧ ‖x‖ = a2 := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨(tri_mem _).mpr ⟨v,rfl⟩,(tri_norm v).trans (tri_first_length v hv)⟩

theorem fcc_radius (x : Eucl 3) (hx : x ∈ fccShell) :
    x ∈ lattice fccBasis ∧ ‖x‖ = (2:ℝ)^((1:ℝ)/6) := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨(fcc_mem _).mpr ⟨v,((cubic_first v).mp hv).1,rfl⟩,
    (fcc_norm v).trans (fcc_first_length v hv)⟩

theorem fcc_next_radius (x : Eucl 3) (hx : x ∈ fccNext) :
    x ∈ lattice fccBasis ∧ ‖x‖ = (2:ℝ)^((2:ℝ)/3) := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨(fcc_mem _).mpr ⟨v,((cubic_second v).mp hv).1,rfl⟩,
    (fcc_norm v).trans (fcc_second_length v hv)⟩

theorem tri_exhaustive (x : Eucl 2) (hx : x ∈ lattice triBasis) (hn : x ≠ 0)
    (hs : x ∉ triShell) : a2 < ‖x‖ := by
  obtain ⟨v,rfl⟩ := (tri_mem x).mp hx
  have hq : 1 < triQ v := by
    by_contra! h
    rcases triangular_classification v (by omega) with rfl | h₁ | h₂
    · apply hn
      have e : pairCoords (0,0) = 0 := by
        funext i
        fin_cases i <;> simp [pairCoords,L2]
      rw [e,map_zero]
    · exact hs (Finset.mem_image.mpr ⟨v,h₁.1,rfl⟩)
    · omega
  rw [tri_norm,L2_length,← Real.sqrt_sq a2_pos.le]
  have hq' : (1:ℝ) < triQ v := by exact_mod_cast hq
  apply Real.sqrt_lt_sqrt (sq_nonneg _)
  rw [Real.sqrt_sq a2_pos.le]
  exact lt_mul_of_one_lt_right (sq_pos_of_pos a2_pos) hq'

theorem fcc_order : (2:ℝ)^((1:ℝ)/6) < (2:ℝ)^((2:ℝ)/3) :=
  Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)

theorem fcc_exhaustive (x : Eucl 3) (hx : x ∈ lattice fccBasis) (hn : x ≠ 0)
    (hs : x ∉ fccShell) (ht : x ∉ fccNext) : (2:ℝ)^((2:ℝ)/3) < ‖x‖ := by
  obtain ⟨v,hv,rfl⟩ := (fcc_mem x).mp hx
  have hn' : v ≠ (0,0,0) := by
    rintro rfl
    apply hn
    have e : tripleCoords (0,0,0) = 0 := by
      funext i
      fin_cases i <;> simp [tripleCoords,L3]
    rw [e,map_zero]
  have h₁ : v ∉ fccFirst := fun h => hs (Finset.mem_image.mpr ⟨v,h,rfl⟩)
  have h₂ : v ∉ fccSecond := fun h => ht (Finset.mem_image.mpr ⟨v,h,rfl⟩)
  have gap := cubic_gap v hv hn' h₁ h₂
  have hv' : ((2,0,0) : Triple) ∈ fccSecond := by decide
  rw [fcc_norm,← fcc_second_length _ hv',L3_length,((cubic_second _).mp hv').2]
  apply Real.sqrt_lt_sqrt (by positivity)
  push_cast
  exact lt_of_lt_of_le (by linarith only [sq_pos_of_pos a3_pos]) gap

theorem tri_rotation_group (Q : SO2) :
    action Q.val '' (lattice triBasis : Set (Eucl 2)) = (lattice triBasis : Set (Eucl 2)) ↔
      Faithfulness.G2 (multiplier Q) :=
  (tri_rotations Q).trans (triangular_iff Q)

/-- All three claims of Lemma 22.1(a) on the same triangular lattice. -/
theorem triangular_reference :
    ZLattice.covolume (lattice triBasis) = 1 ∧
    triShell.card = 6 ∧ 0 < a2 ∧
    (∀ x ∈ triShell, x ∈ lattice triBasis ∧ ‖x‖ = a2) ∧
    (∀ x ∈ lattice triBasis, x ≠ 0 → x ∉ triShell → a2 < ‖x‖) ∧
    (∀ Q : SO2, action Q.val '' (lattice triBasis : Set (Eucl 2)) =
       (lattice triBasis : Set (Eucl 2)) ↔ triangular Q) :=
  ⟨tri_covolume, counts.1, a2_pos, tri_radius, tri_exhaustive, tri_rotations⟩

/-- All claims of Lemma 22.1(b) on the same scaled D₃ lattice. -/
theorem cubic_reference :
    ZLattice.covolume (lattice fccBasis) = 1 ∧
    fccShell.card = 12 ∧ fccNext.card = 6 ∧
    0 < (2:ℝ)^((1:ℝ)/6) ∧ (2:ℝ)^((1:ℝ)/6) < (2:ℝ)^((2:ℝ)/3) ∧
    (∀ x ∈ fccShell, x ∈ lattice fccBasis ∧ ‖x‖ = (2:ℝ)^((1:ℝ)/6)) ∧
    (∀ x ∈ fccNext, x ∈ lattice fccBasis ∧ ‖x‖ = (2:ℝ)^((2:ℝ)/3)) ∧
    (∀ x ∈ lattice fccBasis, x ≠ 0 → x ∉ fccShell → x ∉ fccNext → (2:ℝ)^((2:ℝ)/3) < ‖x‖) ∧
    (∀ Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
       action Q.val '' (lattice fccBasis : Set (Eucl 3)) =
       (lattice fccBasis : Set (Eucl 3)) ↔ Faithfulness.G3 Q.val) :=
  ⟨fcc_covolume, counts.2.1, counts.2.2, by positivity, fcc_order, fcc_radius, fcc_next_radius,
    fcc_exhaustive, fcc_rotations⟩

end CrystalLean.LatticeRotations
