module
public import CrystalLean.WeightedEstimate
public import CrystalLean.FacetCorner
public import CrystalLean.ClassificationLinks
public import CrystalLean.WeightedTriangle

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope.VertexSection
open Set ModelUnfolding CrystalLean.Census
open scoped RealInnerProductSpace

/-! # Comparing the polygonal section with the scaled cubic rays

The vertex section uses a common exposing form. Cubic representatives
are independent positive rescalings of its vertices. This preserves
linear independence and the projected angles. -/

variable {P : Set E} {v : Vertex P} {n : E} {b : ℝ} (s : VertexSection v)

def cost (n : E) (b : ℝ) (t : Turns P) (L : ℝ →ₗ[ℚ] ℝ) : E → ℝ →ₗ[ℚ] ℝ :=
  Function.extend (fun w : Neighbor v n b => s.normalize w.val)
    (fun w => ((weight (sq (t v w.val)) : ℝ)⁻¹ • L)) (fun _ => 0)

theorem cost_apply (t : Turns P) (L : ℝ →ₗ[ℚ] ℝ) (w : Neighbor v n b) (r : ℝ) :
    s.cost n b t L (s.normalize w.val) r = L r / weight (sq (t v w.val)) := by
  have hinj : Function.Injective (fun x : Neighbor v n b => s.normalize x.val) :=
    fun _ _ e => s.normalized_inj e
  rw [cost,hinj.extend_apply,LinearMap.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem scaled_normalize (t : Turns P) (w : Neighbor v n b) :
    ∃ r : ℝ, 0 < r ∧ scaled t v w.val = r • s.normalize w.val := by
  have hp := s.positive w.val w.property.1.1.symm
  exact ⟨_,mul_pos (scale_pos t w.property.1) hp,by
    rw [normalize,mul_smul,smul_inv_smul₀ hp.ne',scaled]⟩

theorem normalized_angle (t : Turns P) (x y z : Neighbor v n b) :
    rayAngle (s.normalize x.val) (s.normalize y.val) (s.normalize z.val) =
      rayAngle (scaled t v x.val) (scaled t v y.val) (scaled t v z.val) := by
  obtain ⟨r,hr,hx⟩ := s.scaled_normalize t x
  obtain ⟨u,hu,hy⟩ := s.scaled_normalize t y
  obtain ⟨w,hw,hz⟩ := s.scaled_normalize t z
  rw [hx,hy,hz,rayAngle_smul _ _ _ hr hu hw]

include s in
theorem scaled_independent (h : FiniteHull P) (t : Turns P)
    {x y z : Neighbor v n b} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    LinearIndependent ℝ ![scaled t v x.val,scaled t v y.val,scaled t v z.val] := by
  let g : Neighbor v n b → Vertex (s.cut n b) := fun w => ⟨_,s.vertex h w⟩
  have hinj : Function.Injective g := fun _ _ e => s.normalized_inj (congrArg Subtype.val e)
  have hl := independent_of_level (P := s.cut n b) s.f (fun _ hz => s.level hz)
    (hinj.ne hxy) (hinj.ne hxz) (hinj.ne hyz)
  obtain ⟨r,hr,hx⟩ := s.scaled_normalize t x
  obtain ⟨u,hu,hy⟩ := s.scaled_normalize t y
  obtain ⟨w,hw,hz⟩ := s.scaled_normalize t z
  let a : Fin 3 → ℝˣ := ![Units.mk0 r hr.ne',Units.mk0 u hu.ne',Units.mk0 w hw.ne']
  rw [hx,hy,hz]
  convert hl.units_smul a using 1
  funext i
  fin_cases i <;> rfl

theorem corner_chart {t : Turns P} (ha : FacetAxes t)
    (hf : Facet P n b) (hv : ⟪n,(v:E)⟫ = b) (x y z : Neighbor v n b) :
    SimpleVertex.InChart (scaled t v x.val) (scaled t v y.val) (scaled t v z.val) := by
  obtain ⟨φ,hφ⟩ := ha n b hf
  obtain ⟨u,hu,hx⟩ := hφ _ _ x.property.1 hv x.property.2
  obtain ⟨w,hw,hy⟩ := hφ _ _ y.property.1 hv y.property.2
  obtain ⟨r,hr,hz⟩ := hφ _ _ z.property.1 hv z.property.2
  exact ⟨u,hu,w,hw,r,hr,φ,hx,hy,hz⟩

theorem cycle_sum (h : FiniteHull P) (hi : (interior P).Nonempty)
    (hf : Facet P n b) (hv : ⟪n,(v:E)⟫ = b) (c : Cycle (s.cut n b))
    [Fintype (Neighbor v n b)] :
    c.n = Fintype.card (Neighbor v n b) ∧
    ∀ W : E → ℝ →ₗ[ℚ] ℝ, c.weightedSum W =
      ∑ w : Neighbor v n b, W (s.normalize w.val) (opening v w.val n b) := by
  obtain ⟨q,hq⟩ := s.vertex_equiv h hf hv
  let f (i : Fin c.n) : Vertex (s.cut n b) := c.g i.val
  have hb : Function.Bijective f := by
    constructor
    · exact fun i j e => Fin.ext (c.inj i.isLt j.isLt e)
    · intro w
      obtain ⟨i,hi,he⟩ := c.cover w
      exact ⟨⟨i,hi⟩,he⟩
  let e := (Equiv.ofBijective f hb).trans q.symm
  have he (i : Fin c.n) : (c.g i.val : E) = s.normalize (e i).val := by
    rw [← hq]
    change (f i : E) = (q (q.symm (f i)) : E)
    rw [q.apply_symm_apply]
  refine ⟨by simpa using Fintype.card_congr e,?_⟩
  intro W
  rw [Cycle.weightedSum,← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_equiv e
  intro i
  rw [s.cycle_opening h hi hf hv c i.isLt (e i).property.1 (he i),← he i]
  rfl

end CrystalLean.Classification.Polytope.VertexSection
end
