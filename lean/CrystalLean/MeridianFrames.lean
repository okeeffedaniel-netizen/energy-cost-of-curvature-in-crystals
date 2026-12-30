module
public import CrystalLean.MeridianAngles
public import CrystalLean.TriadCoordinates
public import CrystalLean.FacetAxes
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace
open Set

open CornerCases FamilyGraph
namespace Polytope
variable {P : Set E}

open ModelUnfolding Real

abbrev Deficits (P : Set E) := Vertex P → Vertex P → ℝ

def direction (v w : Vertex P) := ‖(w:E)-v‖⁻¹ • ((w:E)-v)

theorem direction_unit {v w : Vertex P} (e : Edge P v w) : ‖direction v w‖ = 1 := by
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_injective.ne e.1.symm))
  rw [direction,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']

theorem direction_tangent {n : E} {b : ℝ} {v w : Vertex P}
    (hv : ⟪n,(v:E)⟫ = b) (hw : ⟪n,(w:E)⟫ = b) : ⟪n,direction v w⟫ = 0 := by
  rw [direction,real_inner_smul_right,inner_sub_right,hv,hw,sub_self,mul_zero]

theorem scaled_direction (t : Turns P) (v w : Vertex P) :
    scaled t v w = √(sq (t v w) : ℝ) • direction v w := by
  rw [scaled,scale,div_eq_mul_inv,direction,mul_smul]

/-- The measured quadratic form of a meridian rotation on a facet.
The two orientations of the loop have the same quadratic form. -/
def RotationAt (T : E ≃ₗᵢ[ℝ] E) (n u : E) (b : ℝ) : Prop :=
  ∀ x : E, ⟪n,x⟫ = 0 → ‖x‖ = 1 →
    ⟪x,T x⟫ = cos b + (1-cos b)*⟪x,u⟫^2

def Incident (v w : Vertex P) (n : E) (b : ℝ) : Prop :=
  Facet P n b ∧ ⟪n,(v:E)⟫ = b ∧ ⟪n,(w:E)⟫ = b

/-- Geometric facts about the fan around an edge. No triad, axis type
or list of permitted angles enters this condition. -/
structure Meridians (B : Deficits P) : Prop where
  sym : ∀ v w, Edge P v w → B v w = B w v
  range : ∀ v w, Edge P v w → 0 < B v w ∧ B v w < 2*π
  loop : ∀ v w, Edge P v w → ∀ n b, Incident v w n b →
    ∃ T, RidgeWalk P n b n b T ∧ RotationAt T n (direction v w) (B v w)
  around : ∀ v w, Edge P v w → ∀ n b m c, Incident v w n b → Incident v w m c →
    ∃ T, RidgeWalk P n b m c T ∧ T (direction v w) = direction v w

/-- The triad is independent of all choices of edge and orientation. -/
structure Frames (P : Set E) where
  a : E → ℝ → Fin 3 → E
  triad : ∀ n b, Facet P n b → Triad n (a n b)
  along : ∀ n b m c, Adjacent P n b m c → turn n m '' lines (a n b) = lines (a m c)

namespace Frames
variable (F : Frames P)

theorem transport {n m : E} {b c : ℝ} {T : E ≃ₗᵢ[ℝ] E}
    (h : RidgeWalk P n b m c T) : T '' lines (F.a n b) = lines (F.a m c) := by
  induction h with
  | start _ => exact image_id _
  | @step m u c d T _ hab ih =>
    change ((turn m u) ∘ T) '' _ = _
    rw [image_comp,ih,F.along _ _ _ _ hab]

theorem same_axis {n m : E} {b c : ℝ} {T : E ≃ₗᵢ[ℝ] E}
    (h : RidgeWalk P n b m c T) (hg : Facet P m c) {u : E} (hu : T u = u)
    (j : Fin 3) : ∃ i, ⟪F.a m c j,u⟫^2 = ⟪F.a n b i,u⟫^2 := by
  have hy : F.a m c j ∈ T '' lines (F.a n b) := by
    rw [F.transport h]
    exact ⟨j,1,by simp⟩
  obtain ⟨x,⟨i,r,rfl⟩,e⟩ := hy
  have hn := congrArg norm e
  rw [T.norm_map,norm_smul,(F.triad _ _ h.initial).1.1 i,
    (F.triad _ _ hg).1.1 j, mul_one, Real.norm_eq_abs] at hn
  have hr : r^2 = 1 := by rw [← sq_abs,hn,one_pow]
  refine ⟨i,?_⟩
  calc
    _ = ⟪T (r • F.a n b i),T u⟫^2 := by rw [e,hu]
    _ = _ := by rw [T.inner_map_map,real_inner_smul_left,mul_pow,hr,one_mul]

def Axial (v w : Vertex P) (k : Turn) : Prop :=
  ∀ n b, Incident v w n b →
    BinarySquares (fun i => ⟪F.a n b i,direction v w⟫^2) k

end Frames

end Polytope

end CrystalLean.Classification
end

