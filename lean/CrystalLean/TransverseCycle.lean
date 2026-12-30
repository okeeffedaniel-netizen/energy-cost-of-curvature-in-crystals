module
public import CrystalLean.TransverseEdges
public import CrystalLean.PolygonCycle
public import CrystalLean.SectorMotion

@[expose] public section
/-! Enumerating the facets incident to an edge in the cyclic order
of the sides of the transverse polygon. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope
open Set

namespace Cycle
variable {S : Set E} (c : Cycle S)

private theorem next_index {i j : ℕ} (hi : i < c.n) (hj : j < c.n)
    (he : c.g i = c.g (j+1)) : i = j+1 ∨ (i = 0 ∧ j+1 = c.n) := by
  rcases (show j+1 ≤ c.n by omega).eq_or_lt with h | h
  · rw [h,c.closed] at he
    exact .inr ⟨c.inj hi (show 0 < c.n by omega) he,h⟩
  · exact .inl (c.inj hi h he)

/-- Even as unoriented segments, no two sides of this cycle coincide. -/
theorem segment_inj {i j : ℕ} (hi : i < c.n) (hj : j < c.n)
    (he : segment ℝ (c.g i : E) (c.g (i+1) : E) =
      segment ℝ (c.g j : E) (c.g (j+1) : E)) : i = j := by
  have endpt (a b : ℕ)
      (eq : segment ℝ (c.g a : E) (c.g (a+1) : E) =
        segment ℝ (c.g b : E) (c.g (b+1) : E)) :
      c.g a = c.g b ∨ c.g a = c.g (b+1) := by
    have hm := left_mem_segment ℝ (c.g a : E) (c.g (a+1) : E)
    rw [eq] at hm
    have hx := (mem_extremePoints_iff_forall_segment.mp (c.g a).property).2
      _ (c.g b).property.1 _ (c.g (b+1)).property.1 hm
    exact hx.imp (fun e => Subtype.ext e.symm) (fun e => Subtype.ext e.symm)
  rcases endpt i j he with h | h
  · exact c.inj hi hj h
  rcases endpt j i he.symm with k | k
  · exact c.inj hi hj k.symm
  have h₁ := c.next_index hi hj h
  have h₂ := c.next_index hj hi k
  have h₃ := c.lower
  omega

end Cycle

namespace EdgeSection
variable {P : Set E} {v w : Vertex P} (s : EdgeSection v w)

/-- The cyclic sides of the transverse polygon enumerate the incident
supporting facets bijectively, independently of any simplicity assumption. -/
theorem side_equiv (h : FiniteHull P) (hi : (interior P).Nonempty) (c : Cycle s.body) :
    ∃ q : Fin c.n ≃ Through v w, ∀ i, s.cut (q i).val.1 =
      segment ℝ (c.g i.val : E) (c.g (i.val+1) : E) := by
  have ex (i : Fin c.n) : ∃ q : Through v w, s.cut q.val.1 =
      segment ℝ (c.g i.val : E) (c.g (i.val+1) : E) := by
    obtain ⟨n,b,hn,he⟩ := s.incident_of_edge h hi (c.side i.val i.isLt)
    exact ⟨⟨(n,b),hn⟩,he⟩
  choose q hq using ex
  have hinj : Function.Injective q := by
    intro i j he
    apply Fin.ext
    apply c.segment_inj i.isLt j.isLt
    rw [← hq,← hq,he]
  have hsurj : Function.Surjective q := by
    intro r
    obtain ⟨x,y,e,he⟩ := s.cut_edge h hi r.property
    obtain ⟨i,hti,hi'⟩ := c.exhaust x y e
    let j : Fin c.n := ⟨i,hti⟩
    have hcut : s.cut (q j).val.1 = s.cut r.val.1 := by
      rw [hq j,he]
      rcases hi' with ⟨hx,hy⟩ | ⟨hy,hx⟩
      · rw [hx,hy]
      · rw [hx,hy]
        exact segment_symm _ _ _
    obtain ⟨hn,hb⟩ := s.cut_unique h hi (q j).property r.property hcut
    exact ⟨j,Subtype.ext (Prod.ext hn hb)⟩
  exact ⟨Equiv.ofBijective q ⟨hinj,hsurj⟩, hq⟩

end EdgeSection
end CrystalLean.Classification.Polytope
end
