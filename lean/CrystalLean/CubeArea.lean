module
public import CrystalLean.CubeExact
public import CrystalLean.CubeCompetitor
public import CrystalLean.CubeFaces
@[expose] public section
/-! # The exact cube threshold in B4 -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace


theorem openFace_area (p : Fin 4 × Bool) :
    ENNReal.ofReal (Real.pi/6) * (μH[3] : Measure V) (openFace p) = 1 := by
  rw [openFace,(faceMap_isometry _ _).hausdorffMeasure_image (Or.inl (by norm_num)),
    hausdorff3_eq_volume,openCube3_volume]

theorem surface_solidCube : surface (solidCube 4) = 8 := by
  apply le_antisymm surface_solidCube_le
  have hh := measure_mono (μ := (μH[3] : Measure V)) (iUnion_subset openFace_frontier)
  unfold surface
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh bot_le)
  rw [measure_iUnion openFace_disjoint openFace_measurable,tsum_fintype,Finset.mul_sum]
  norm_num [openFace_area]

def cubeSide (A : ℝ) := (A/8) ^ (1/3 : ℝ)
def regularCube (A : ℝ) : Body := dilate 0 (cubeSide A) cubeBody

theorem cubeSide_pos {A : ℝ} (h : 0 < A) : 0 < cubeSide A := by
  unfold cubeSide
  positivity

theorem cubeSide_pow {A : ℝ} (h : 0 < A) : cubeSide A ^ 3 = A/8 := by
  rw [cubeSide,← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem cubeSide_four {A : ℝ} (h : 0 < A) : cubeSide A ^ 4 = A ^ (4/3:ℝ) / 16 := by
  have ht := cubeSide_pos h
  apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
  rw [show (cubeSide A ^ 4)^3 = (cubeSide A ^ 3)^4 by ring, cubeSide_pow h,
    div_pow, div_pow, ← Real.rpow_mul_natCast h.le]
  norm_num [Real.rpow_ofNat]

theorem regularCube_area {A : ℝ} (h : 0 < A) :
    surface (regularCube A : Set V) = ENNReal.ofReal A := by
  have ht := cubeSide_pos h
  rw [regularCube,dilate_coe,surface_scale _ _ ht,← ENNReal.ofReal_pow ht.le,
    cubeSide_pow h,show surface (cubeBody : Set V) = 8 from surface_solidCube,
    show (8:ℝ≥0∞) = ENNReal.ofReal 8 by norm_num,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem regularCube_volume {A : ℝ} (h : 0 < A) :
    volume (regularCube A : Set V) = ENNReal.ofReal (A ^ (4/3:ℝ) / 16) := by
  rw [regularCube,volume_scale _ _ _ (cubeSide_pos h),← ENNReal.ofReal_pow (cubeSide_pos h).le,
    cubeSide_four h,show volume (cubeBody : Set V) = 1 from volume_solidCube 4,mul_one]

theorem regularCube_admissible {A v : ℝ} (h : 0 < A) :
    admissible A v (regularCube A) ↔ v ≤ A ^ (4/3:ℝ) / 16 := by
  have hc : Convex ℝ (regularCube A : Set V) :=
    (convex_solidCube 4).affine_image (AffineMap.homothety 0 (cubeSide A))
  rw [admissible,regularCube_volume h,regularCube_area h, ENNReal.ofReal_le_ofReal_iff (by positivity)]
  simp [hc]

end CrystalLean.Shell
end
