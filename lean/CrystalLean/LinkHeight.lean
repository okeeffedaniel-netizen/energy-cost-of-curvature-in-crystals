module
public import CrystalLean.EdgeCircuits
public import CrystalLean.FacetSection
public import Mathlib.Algebra.Module.Submodule.Union
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace
open Set

open CornerCases FamilyGraph
namespace Polytope
variable {P : Set E}

open ModelUnfolding Real CrystalLean.Census
namespace VertexSection
variable {v : Vertex P}

/-! # A height sweep of the vertex figure
Choose a single linear form separating all normalized vertex displacements.
In particular its sign relative to each edge ray is nonzero at every
vertex of the transverse polygon of that edge. -/

abbrev Ray (v : Vertex P) := {w : Vertex P // Edge P v w}
abbrev Panel (v : Vertex P) :=
  {q : E × ℝ // Facet P q.1 q.2 ∧ ⟪q.1,(v:E)⟫ = q.2}

@[instance_reducible] def panels (h : FiniteHull P) (hi : (interior P).Nonempty) (v : Vertex P) :
    Fintype (Panel v) :=
  ((h.facets_finite hi).subset
    (show {q : E × ℝ | Facet P q.1 q.2 ∧ ⟪q.1,(v:E)⟫ = q.2} ⊆ _ from
      fun _ hq => hq.1)).fintype

def On (w : Ray v) (q : Panel v) := ⟪q.val.1,(w.val:E)⟫ = q.val.2

def panelOf (w : Ray v) (q : Through v w.val) : Panel v :=
  ⟨q.val,q.property.1,q.property.2.1⟩

def throughEquiv (w : Ray v) : Through v w.val ≃ {q : Panel v // On w q} where
  toFun q := ⟨panelOf w q,q.property.2.2⟩
  invFun q := ⟨q.val.val,q.val.property.1,q.val.property.2,q.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def neighborEquiv (q : Panel v) : Neighbor v q.val.1 q.val.2 ≃ {w : Ray v // On w q} where
  toFun w := ⟨⟨w.val,w.property.1⟩,w.property.2⟩
  invFun w := ⟨w.val.val,w.val.property,w.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (s : VertexSection v)

structure Sweep (s : VertexSection v) where
  f : E →ₗ[ℝ] ℝ
  sep : ∀ w : Ray v, ∀ z : Vertex P, z ≠ v → z ≠ w.val →
    f (s.normalize z) ≠ f (s.normalize w.val)

theorem sweep (h : FiniteHull P) : Nonempty (Sweep s) := by
  let : Finite (Vertex P) := h.vertices.to_subtype
  let I := {i : Ray v × Vertex P // i.2 ≠ v ∧ i.2 ≠ i.1.val}
  let d (i : I) := s.normalize i.val.2 - s.normalize i.val.1.val
  have ne (i : I) : d i ≠ 0 := by
    obtain ⟨l,hw,hp⟩ := i.val.1.property.exposing_form
    have pos := mul_pos (inv_pos.mpr (s.positive _ i.property.1))
      (hp _ i.property.1 i.property.2)
    intro he
    have he' := congrArg l he
    simp only [d,normalize,map_sub l _ _,map_smul,smul_eq_mul,map_zero] at he'
    rw [map_sub l] at hw pos
    rw [hw,mul_zero,sub_zero] at he'
    exact pos.ne' he'
  obtain ⟨f,hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) d ne
  refine ⟨f,fun w z h₁ h₂ => ?_⟩
  have he := hf ⟨(w,z),h₁,h₂⟩
  unfold d at he
  rw [map_sub] at he
  exact sub_ne_zero.mp he

namespace Sweep
variable {s} (H : Sweep s)

def height (w : Ray v) := H.f (s.normalize w.val)

theorem injective : Function.Injective H.height := by
  intro a b he
  by_contra h
  exact H.sep b a.val a.property.1.symm (Subtype.val_injective.ne h) he

def relative (w : Ray v) : E →ₗ[ℝ] ℝ := H.f - H.height w • s.f

def Mixed (w : Ray v) (q : Panel v) : Prop :=
  On w q ∧ (∃ z : Vertex P, ⟪q.val.1,(z:E)⟫ = q.val.2 ∧ H.relative w ((z:E)-v) < 0) ∧
    (∃ z : Vertex P, ⟪q.val.1,(z:E)⟫ = q.val.2 ∧ 0 < H.relative w ((z:E)-v))

theorem difference (w : Ray v) (z : Vertex P) (hz : z ≠ v) :
    H.relative w ((z:E)-v) = s.f ((z:E)-v) * (H.f (s.normalize z) - H.height w) := by
  simp only [relative,LinearMap.sub_apply,LinearMap.smul_apply,normalize,map_smul,smul_eq_mul]
  rw [mul_sub,← mul_assoc, mul_inv_cancel₀ (s.positive z hz).ne',one_mul,mul_comm (H.height w)]

theorem axial (w : Ray v) : H.relative w ((w.val:E)-v) = 0 := by
  rw [H.difference w _ w.property.1.symm]
  simp [height]

theorem projected (w : Ray v) (u : EdgeSection v w.val) (z : Vertex P) :
    H.relative w ((z:E)-v) = u.f ((z:E)-v) * H.relative w (u.normalize z)
    := by
  by_cases h : z = v
  · simp [h]
  by_cases g : z = w.val
  · rw [g,H.axial,u.axial,zero_mul]
  conv_lhs => rw [u.displacement z h g]
  rw [map_add,map_smul,map_smul,H.axial,smul_zero,add_zero,smul_eq_mul]

theorem avoids (w : Ray v) (u : EdgeSection v w.val) (x : Vertex u.body) :
    H.relative w x ≠ 0 := by
  obtain ⟨z,hv,hw,hz⟩ := u.vertex_generator x
  intro h
  have he := H.projected w u z
  rw [hz,h,mul_zero,H.difference w z hv] at he
  exact H.sep w z hv hw (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (s.positive z hv).ne'))

end Sweep

end VertexSection

end Polytope

end CrystalLean.Classification
end

