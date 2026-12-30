module
public import CrystalLean.SectorFrame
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

abbrev Through (v w : Vertex P) := {q : E × ℝ // Incident v w q.1 q.2}

namespace SectorFrame
variable {v w : Vertex P}

def key (F : SectorFrame v w) : Through v w := ⟨(F.n,F.b),F.inc⟩

def total (l : List (Through v w)) : ℝ :=
  (l.map fun q => opening v w q.val.1 q.val.2).sum

inductive Steps (F : SectorFrame v w) : SectorFrame v w → List (Through v w) → Prop where
  | start : Steps F F []
  | step {G H : SectorFrame v w} {l} (p : Steps F G l) (next : G.Next H) :
      Steps F H (G.key :: l)

variable {F G : SectorFrame v w} {l : List (Through v w)}

structure Motion (F G : SectorFrame v w) (t : ℝ) (T : E ≃ₗᵢ[ℝ] E) : Prop where
  walk : RidgeWalk P F.n F.b G.n G.b T
  axis : T (direction v w) = direction v w
  first : T F.r = cos t • G.r - sin t • G.s
  second : T F.s = sin t • G.r + cos t • G.s

theorem Steps.motion (p : F.Steps G l) :
    ∃ T, Motion F G (total l) T := by
  induction p with
  | start =>
    refine ⟨_,.start F.inc.1,rfl,?_,?_⟩ <;> simp [total]
  | @step G H l _ e ih =>
    obtain ⟨T,m⟩ := ih
    have he : total (G.key :: l) = G.theta + total l := rfl
    rw [he]
    refine ⟨_,m.walk.step e.adj,?_,?_,?_⟩
    · rw [LinearIsometryEquiv.trans_apply,m.axis,e.fix_axis]
    · rw [LinearIsometryEquiv.trans_apply,m.first,map_sub,map_smul,map_smul,
        e.step.1,e.step.2,Real.cos_add,Real.sin_add]
      module
    · rw [LinearIsometryEquiv.trans_apply,m.second,map_add,map_smul,map_smul,
        e.step.1,e.step.2,Real.cos_add,Real.sin_add]
      module

theorem Steps.reach (p : F.Steps G l) (q : Through v w) (hq : q ∈ l) :
    ∃ T, RidgeWalk P F.n F.b q.val.1 q.val.2 T ∧ T (direction v w) = direction v w := by
  induction p with
  | start => simp at hq
  | @step G H l p _ ih =>
    rcases List.mem_cons.mp hq with rfl|hm
    · obtain ⟨T,m⟩ := p.motion
      exact ⟨T,m.walk,m.axis⟩
    · exact ih hm

theorem Motion.rotation {t : ℝ} {T : E ≃ₗᵢ[ℝ] E} (m : Motion F F t T) :
    RotationAt T F.n (direction v w) (2*π-t) := by
  intro x hx hu
  have he : ⟪direction v w,x⟫ • direction v w + ⟪F.r,x⟫ • F.r + ⟪F.s,x⟫ • F.s = x := by
    simpa [Fin.sum_univ_three] using F.tri.expand F.normal hx
  have hsq : ⟪direction v w,x⟫^2 + ⟪F.r,x⟫^2 + ⟪F.s,x⟫^2 = 1 := by
    simpa [Fin.sum_univ_three,hu] using (F.tri.norm_sq F.normal hx).symm
  have ht := congrArg T he
  rw [map_add,map_add,map_smul,map_smul,map_smul,m.axis,m.first,m.second] at ht
  rw [← ht,Real.cos_two_pi_sub]
  simp only [inner_add_right,inner_sub_right,real_inner_smul_right]
  rw [real_inner_comm (direction v w) x, real_inner_comm F.r x, real_inner_comm F.s x]
  linear_combination cos t * hsq

theorem total_eq (hd : l.Nodup) (hc : ∀ q, q ∈ l) :
    2*π - total l = edgeDeficit v w := by
  classical
  let : Fintype (Through v w) := ⟨l.toFinset,fun q => List.mem_toFinset.mpr (hc q)⟩
  unfold edgeDeficit
  rw [finsum_eq_sum_of_fintype]
  congr 1
  exact (List.sum_toFinset _ hd).symm

end SectorFrame

end Polytope

end CrystalLean.Classification
end

