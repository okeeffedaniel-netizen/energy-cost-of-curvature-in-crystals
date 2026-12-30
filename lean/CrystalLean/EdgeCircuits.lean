module
public import CrystalLean.CycleAngles
public import CrystalLean.TransverseCycle
public import CrystalLean.TransverseFrame
public import CrystalLean.ClassificationLinks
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

/-! # The meridian of every exposed edge
The polygon in a positive transverse section records precisely the
incident facets. Traverse its sides, with the shared ray as the exit of
one wedge and the entry into the next. The angular perimeter is strictly
between zero and a full turn by the pyramid comparison. -/

variable {v w : Vertex P}

theorem circuit_of_period {n : ℕ} (F : ℕ → SectorFrame v w)
    (e : Fin n ≃ Through v w) (keys : ∀ i : Fin n, (F i.val).key = e i)
    (closed : F n = F 0) (next : ∀ i < n, (F i).Next (F (i+1))) : Circuit v w := by
  let l (k : ℕ) := ((List.range k).reverse.map fun i => (F i).key)
  have steps (k : ℕ) (hk : k ≤ n) : (F 0).Steps (F k) (l k) := by
    induction k with
    | zero => exact .start
    | succ k ih =>
      simpa [l,List.range_succ] using (ih (by omega)).step (next k hk)
  have hl := steps n le_rfl
  rw [closed] at hl
  refine ⟨F 0,l n,hl,?_,?_⟩
  · unfold l
    apply List.Nodup.map_on _ (show (List.range n).reverse.Nodup by simpa only [List.nodup_reverse] using (List.nodup_range (n := n)))
    intro i hi j hj he
    simp only [List.mem_reverse,List.mem_range] at hi hj
    have hh := e.injective ((keys ⟨i,hi⟩).symm.trans (he.trans (keys ⟨j,hj⟩)))
    exact congrArg Fin.val hh
  · intro q
    refine List.mem_map.mpr ⟨(e.symm q).val,?_,(keys _).trans (e.apply_symm_apply q)⟩
    simp

namespace EdgeSection
variable (s : EdgeSection v w)

include s in
theorem deficit_bounds (h : FiniteHull P) (hi : (interior P).Nonempty) :
    0 < edgeDeficit v w ∧ edgeDeficit v w < 2*π := by
  obtain ⟨c⟩ := (s.body_finite h).cycle (s.dimension h hi)
  obtain ⟨q,hq⟩ := s.side_equiv h hi c
  have hp := c.perimeter (s.body_finite h) (s.dimension h hi) s.f (fun _ hx => s.level hx)
  have he : edgeDeficit v w = 2*π -
      ∑ i ∈ Finset.range c.n, InnerProductGeometry.angle (c.point i) (c.point (i+1)) := by
    unfold edgeDeficit
    rw [← finsum_comp_equiv q,finsum_eq_sum_of_fintype,← Fin.sum_univ_eq_sum_range]
    congr 1
    exact Finset.sum_congr rfl fun i _ => s.opening_of_cut h (q i) (hq i)
  rw [he]
  exact ⟨sub_pos.mpr hp.2,sub_lt_self _ hp.1⟩

private theorem next_frame (h : FiniteHull P) {q p : Through v w}
    {x y u z : Vertex s.body} (hxy : x ≠ y) (huz : u ≠ z) (hxz : x ≠ z)
    (hc : s.cut q.val.1 = segment ℝ (x:E) (y:E))
    (hd : s.cut p.val.1 = segment ℝ (u:E) (z:E)) (he : y = u) :
    (s.frame q hxy hc).Next (s.frame p huz hd) := by
  subst u
  exact s.frame_next h hxy huz hxz hc hd

include s in
theorem circuit (h : FiniteHull P) (hi : (interior P).Nonempty) : Circuit v w := by
  obtain ⟨c⟩ := (s.body_finite h).cycle (s.dimension h hi)
  obtain ⟨q,hq⟩ := s.side_equiv h hi c
  have hn := c.lower
  let start : Fin c.n := ⟨0,by omega⟩
  let f (i : Fin c.n) := s.frame (q i) (c.side i.val i.isLt).1 (hq i)
  let F (i : ℕ) := if hi : i < c.n then f ⟨i,hi⟩ else f start
  have adj (i j : Fin c.n) (hij : c.g (i.val+1) = c.g j.val) : (f i).Next (f j) := by
    have hne : c.g i.val ≠ c.g (j.val+1) := by
      intro eq
      have he := c.segment_inj i.isLt j.isLt (by rw [eq,hij,segment_symm])
      exact (c.side i.val i.isLt).1 (by rw [hij,he])
    exact s.next_frame h _ _ hne (hq i) (hq j) hij
  refine circuit_of_period F q ?_ ?_ ?_
  · intro i
    rw [show F i.val = f i by simp [F,i.isLt]]
    rfl
  · simp [F,start,show 0 < c.n by omega]
  · intro i ih
    rw [show F i = f ⟨i,ih⟩ by simp [F,ih]]
    by_cases he : i+1 < c.n
    · rw [show F (i+1) = f ⟨i+1,he⟩ by simp [F,he]]
      exact adj _ _ rfl
    · rw [show F (i+1) = f start by simp [F,he]]
      apply adj
      change c.g (i+1) = c.g 0
      rw [show i+1 = c.n by omega,c.closed]

end EdgeSection

theorem FiniteHull.edgeFans (h : FiniteHull P) (hi : (interior P).Nonempty) :
    EdgeFans P :=
  ⟨fun _ _ e => e.sectionData.deficit_bounds h hi, fun _ _ e => e.sectionData.circuit h hi⟩

theorem classification_of_spherical_links (h : FiniteHull P) (hi : (interior P).Nonempty)
    (links : SphericalLinks P) : PathTriads P ↔ Listed P :=
  classification_from_links h hi (h.edgeFans hi) links

end Polytope

end CrystalLean.Classification
end

