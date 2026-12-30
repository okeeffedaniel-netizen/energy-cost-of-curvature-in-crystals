module
public import CrystalLean.MeridianFrames
public import CrystalLean.GeometricDegree
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace
open Set

open CornerCases FamilyGraph
namespace Polytope
variable {P : Set E}

open ModelUnfolding Real SimpleVertex
namespace Frames
variable (F : Frames P)

/-- Lemma 8.5 using the meridian loop. The angle class and the squared
length are outputs. The same turn works in every facet through the edge. -/
theorem edge_turn (h : FiniteHull P) (hi : (interior P).Nonempty)
    {B : Deficits P} (m : Meridians B) {v w : Vertex P} (e : Edge P v w) :
    ∃ k, beta k = B v w ∧ F.Axial v w k := by
  obtain ⟨n,b,hf,hv,hw⟩ := h.edge_facet hi e
  have h₀ : Incident v w n b := ⟨hf,hv,hw⟩
  obtain ⟨T,ht,hr⟩ := m.loop v w e n b h₀
  have he := F.transport ht
  have ha := F.triad _ _ hf
  have hu := direction_tangent hv hw
  have hs := ha.norm_sq hf.1 hu
  rw [direction_unit e,one_pow] at hs
  obtain ⟨hb,hb'⟩ := m.range v w e
  obtain ⟨k,hk,hc⟩ := turn_of_diagonal hb hb'
    (fun i => ⟪F.a n b i,direction v w⟫^2) (fun i => ⟪F.a n b i,T (F.a n b i)⟫)
    (fun _ => sq_nonneg _) hs.symm (ha.diagonal T he) (ha.trace_ne_two T he)
    (fun i => hr _ (ha.2 i) (ha.1.1 i))
  refine ⟨k,hk,?_⟩
  intro n' b' h' j
  obtain ⟨U,hu',hfix⟩ := m.around v w e n b n' b' h₀ h'
  obtain ⟨i,heq⟩ := F.same_axis hu' h'.1 hfix j
  simpa only [heq] using hc i

theorem facet_axes {t : Turns P} (ha : ∀ v w, Edge P v w → F.Axial v w (t v w)) :
    FacetAxes t := by
  intro n b hf
  have a := F.triad n b hf
  obtain ⟨φ,hφ⟩ := a.chart
  refine ⟨φ,?_⟩
  intro v w e hv hw
  have hd := direction_tangent hv hw
  have hc := ha v w e n b ⟨hf,hv,hw⟩
  have hp : (0:ℝ) < sq (t v w) := by exact_mod_cast sq_pos (t v w)
  apply a.coordinates hf.1 _ φ hφ
  · exact norm_pos_iff.mp (by rw [norm_scaled t e]; positivity)
  · intro i
    rw [scaled_direction,real_inner_smul_right,mul_pow,Real.sq_sqrt hp.le]
    exact hc i
  · rw [scaled_direction,real_inner_smul_right,hd,mul_zero]

theorem turns (h : FiniteHull P) (hi : (interior P).Nonempty)
    {B : Deficits P} (m : Meridians B) :
    ∃ t : Turns P, (∀ v w, Edge P v w → beta (t v w) = B v w ∧ F.Axial v w (t v w)) ∧
      SymmetricTurns t ∧ FacetAxes t := by
  classical
  let t := fun v w => if e : Edge P v w then (F.edge_turn h hi m e).choose else (0:Turn)
  have he (v w) (e : Edge P v w) : beta (t v w) = B v w ∧ F.Axial v w (t v w) := by
    simp only [t,dite_eq_left e]
    exact (F.edge_turn h hi m e).choose_spec
  refine ⟨t,he,?_,F.facet_axes (fun v w e => (he v w e).2)⟩
  intro v w e
  rw [(he v w e).1,(he w v e.symm).1,m.sym v w e]

end Frames

end Polytope

end CrystalLean.Classification
end

