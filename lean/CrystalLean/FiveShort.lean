module
public import CrystalLean.FacetSection
public import CrystalLean.FacetAxes
public import CrystalLean.SupportedAxes

@[expose] public section
/-! The cofacial bounds of Proposition 10.4 from the scalar products on
the individual facets. A supporting plane for a pair may contain fewer
than three rays, so we first enlarge that support to a genuine facet. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope
open ModelUnfolding Real CrystalLean.Bridges
open scoped RealInnerProductSpace
variable {P : Set E}

theorem Ordered.co_facet (h : FiniteHull P) (hi : (interior P).Nonempty)
    {t : Turns P} {v : Vertex P} {g : Fin 5 → Vertex P} (s : Ordered t v g)
    {i j : Fin 5} (hc : FiveRays.Co (scaled t v ∘ g) i j) :
    ∃ n b, Facet P n b ∧ ⟪n,(v:E)⟫ = b ∧ ⟪n,(g i:E)⟫ = b ∧ ⟪n,(g j:E)⟫ = b := by
  obtain ⟨f,fi,fj,fn,k,fk⟩ := hc
  have eval (a : Fin 5) : ∃ c : ℝ, 0 < c ∧
      f ((scaled t v ∘ g) a) = c * f ((g a:E)-v) := by
    obtain ⟨c,hc,eq⟩ := s.aligned a
    exact ⟨c,hc,by rw [eq,map_smul,smul_eq_mul]⟩
  have hn (z : Vertex P) : 0 ≤ f ((z:E)-v) := by
    apply h.linear_nonneg v f _ z.property.1
    intro w hw
    obtain ⟨a,rfl⟩ := s.cover w hw
    obtain ⟨c,hc,eq⟩ := eval a
    exact nonneg_of_mul_nonneg_right ((fn a).trans_eq eq) hc
  obtain ⟨c,hc,eq⟩ := eval k
  have hp := (mul_pos_iff_of_pos_left hc).mp (fk.trans_eq eq)
  obtain ⟨n,b,hf,he⟩ := h.containing_facet hi v f hn ⟨g k,hp⟩
  have touch (a : Fin 5) (ha : f ((scaled t v ∘ g) a) = 0) : ⟪n,(g a:E)⟫ = b := by
    obtain ⟨r,hr,er⟩ := eval a
    exact he (g a) ((mul_eq_zero.mp (er.symm.trans ha)).resolve_left hr.ne')
  exact ⟨n,b,hf,he v (by rw [sub_self,map_zero]),touch i fi,touch j fj⟩

/-- With the five prescribed ray types, products of one on the mixed
and equatorial pairs give exactly the two short angles. -/
theorem FiniteHull.short_of_products (h : FiniteHull P) (hi : (interior P).Nonempty)
    (t : Turns P) (v : Vertex P) (g : Fin 5 → Vertex P) (s : Ordered t v g)
    (ht : t v ∘ g = ![0,0,4,4,4])
    (he : ∀ (n : E) (b : ℝ), Facet P n b → ⟪n,(v:E)⟫ = b →
      ∀ x y : VertexSection.Neighbor v n b, x ≠ y →
        ⟪scaled t v x.val,scaled t v y.val⟫ =
          if sq (t v x.val) = 1 ∧ sq (t v y.val) = 1 then 0 else 1) :
    SimpleVertex.Short (scaled t v ∘ g) := by
  have types (i : Fin 5) : sq (t v (g i)) = if i < 2 then 1 else 3 := by
    change sq ((t v ∘ g) i) = _
    rw [ht]
    fin_cases i <;> decide
  have ha (i : Fin 5) (hi : i < 2) : ‖scaled t v (g i)‖ = 1 := by
    rw [norm_scaled t (s.edge i),types,ite_eq_left hi,Int.cast_one,sqrt_one]
  have hc (i : Fin 5) (hi : 2 ≤ i) : ‖scaled t v (g i)‖ = √3 := by
    rw [norm_scaled t (s.edge i),types,ite_eq_right hi.not_gt]
    norm_num
  have prod (i j : Fin 5) (hj : 2 ≤ j) (hne : i ≠ j)
      (hco : FiveRays.Co (scaled t v ∘ g) i j) :
      ⟪scaled t v (g i),scaled t v (g j)⟫ = 1 := by
    obtain ⟨n,b,hf,hv,hx,hy⟩ := s.co_facet h hi hco
    have eq := he n b hf hv ⟨g i,s.edge i,hx⟩ ⟨g j,s.edge j,hy⟩
      (fun e => s.inj.ne hne (congrArg Subtype.val e))
    have htj : sq (t v (g j)) ≠ 1 := by rw [types,ite_eq_right hj.not_gt]; decide
    simpa [htj] using eq
  constructor
  · intro i j hi hj hco
    rw [FiveRays.angle,Function.comp_apply,Function.comp_apply,prod i j hj (by omega) hco,
      ha i hi,hc j hj,one_mul,angleA]
  · intro i j hi hj hne hco
    rw [FiveRays.angle,Function.comp_apply,Function.comp_apply,prod i j hj hne hco,
      hc i hi,hc j hj,← _root_.sq,Real.sq_sqrt (by norm_num),angleG]

end CrystalLean.Classification.Polytope
end
