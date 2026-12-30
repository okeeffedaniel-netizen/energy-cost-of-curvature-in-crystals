module
public import CrystalLean.SweepCount
public import CrystalLean.WeightedPolygon
public import CrystalLean.AngleTransform
public import CrystalLean.FiveShort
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

/-! # Direct valence proof for the classification
A rational-linear transformation of the angular identities assigns at
most 30 to each ray and at least 25 to each link triangle. The height
count gives at least 2n−4 triangles. Hence 25(2n−4) ≤ 30n. For n=5
every estimate is sharp. This proof does not use a link covering. -/

variable {F : Frames P} {t : Turns P}

def Products (t : Turns P) (v : Vertex P) :=
  ∀ n b, Facet P n b → ⟪n,(v:E)⟫ = b →
    ∀ x y : Neighbor v n b, x ≠ y →
      ⟪scaled t v x.val,scaled t v y.val⟫ =
        if sq (t v x.val) = 1 ∧ sq (t v y.val) = 1 then 0 else 1

def amount (L : ℝ →ₗ[ℚ] ℝ) (w : Ray v) (q : Panel v) : ℝ :=
  L (opening v w.val q.val.1 q.val.2)

def charge (L : ℝ →ₗ[ℚ] ℝ) (t : Turns P) (w : Ray v) (q : Panel v) : ℝ :=
  amount L w q / weight (sq (t v w.val))

theorem amount_sum (hm : Measured F t) (L : ℝ →ₗ[ℚ] ℝ) (w : Ray v) [Fintype (Side w)] :
    (∑ q : Side w, amount L w (panelOf w q)) = L (2*π - beta (t v w.val)) := by
  rw [(hm v w.val w.property).1,edgeDeficit,sub_sub_cancel,finsum_eq_sum_of_fintype,map_sum]
  rfl

theorem charge_sum (hm : Measured F t) (L : ℝ →ₗ[ℚ] ℝ) (hp : L π = 180)
    (w : Ray v) [Fintype (Side w)] :
    (∑ q : Side w, charge L t w (panelOf w q)) ≤ 30 ∧
    ((∑ q : Side w, charge L t w (panelOf w q)) = 30 ↔
      t v w.val = 0 ∨ t v w.val = 3 ∨ t v w.val = 4) := by
  simp only [charge,← Finset.sum_div,amount_sum hm]
  exact transform_bound L hp _

variable [Fintype (Ray v)] [Fintype (Panel v)]
  [∀ w : Ray v, Fintype (Side w)] [∀ q : Panel v, Fintype (Corner q)]

theorem vertex_bound (h : FiniteHull P) (hi : (interior P).Nonempty)
    (hm : Measured F t) {a b : Ray v} (hab : a ≠ b) :
    Fintype.card (Ray v) ≤ 5 ∧ (Fintype.card (Ray v) = 5 →
      (∀ w : Ray v, t v w.val = 0 ∨ t v w.val = 4) ∧
      (∑ w : Ray v, (360 - 30 * (units (t v w.val) : ℝ))) = 1260 ∧ Products t v) := by
  obtain ⟨L,hp,ha⟩ := exists_angle_transform
  let r (w : Ray v) := ∑ q : Side w, charge L t w (panelOf w q)
  let c (q : Panel v) := ∑ x : Corner q, charge L t (rayOf q x) q
  let m (q : Panel v) := (Fintype.card (Corner q) : ℝ) - 2
  have upper (w : Ray v) (_ : w ∈ Finset.univ) : r w ≤ 30 := (charge_sum hm L hp w).1
  have lower (q : Panel v) (_ : q ∈ Finset.univ) : 25 * m q ≤ c q :=
    ((h.vertexSection v).weighted_polygon h hi hm q.property.1 q.property.2 L hp ha).1
  have corners : ∑ w, r w = ∑ q, c q := flag_sum (charge L t)
  have count : 2 * ((Fintype.card (Ray v) : ℝ)-2) ≤ ∑ q, m q :=
    triangle_count h hi hab
  have hu := Finset.sum_le_sum upper
  have hl := Finset.sum_le_sum lower
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hu
  rw [← Finset.mul_sum] at hl
  have le : (Fintype.card (Ray v) : ℝ) ≤ 5 := by linarith only [count,hu,hl,corners]
  refine ⟨by exact_mod_cast le,?_⟩
  intro he
  have ee : (Fintype.card (Ray v) : ℝ) = 5 := by exact_mod_cast he
  have ts : ∑ q, m q = 6 := by linarith only [ee,count,hu,hl,corners]
  have re : ∑ w : Ray v, r w = ∑ _w : Ray v, (30 : ℝ) := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    linarith only [ee,ts,hu,hl,corners]
  have ce : ∑ q, 25 * m q = ∑ q, c q := by
    rw [← Finset.mul_sum]
    linarith only [ee,ts,hu,hl,corners]
  have sharp (q : Panel v) :=
    ((h.vertexSection v).weighted_polygon h hi hm q.property.1 q.property.2 L hp ha).2
      (((Finset.sum_eq_sum_iff_of_le lower).mp ce) q (Finset.mem_univ _)).symm
  refine ⟨?_,?_,?_⟩
  · intro w
    have hw := (charge_sum hm L hp w).2.mp
      (((Finset.sum_eq_sum_iff_of_le upper).mp re) w (Finset.mem_univ _))
    obtain ⟨n,b,hf,hv,ht⟩ := h.edge_facet hi w.property
    have ne : sq (t v w.val) ≠ 2 :=
      (sharp ⟨(n,b),hf,hv⟩).2.1 ⟨w.val,w.property,ht⟩
    rcases hw with e | e | e
    · exact .inl e
    · rw [e] at ne
      exact False.elim (ne rfl)
    · exact .inr e
  · calc
      _ = ∑ w : Ray v, ∑ q : Side w, amount L w (panelOf w q) :=
        Finset.sum_congr rfl fun w _ => ((amount_sum hm L w).trans (transform_beta L hp _)).symm
      _ = ∑ q : Panel v, ∑ x : Corner q, amount L (rayOf q x) q := flag_sum (amount L)
      _ = ∑ q, 210 * m q := Finset.sum_congr rfl fun q _ => (sharp q).1
      _ = _ := by rw [← Finset.mul_sum,ts]; norm_num
  · intro n b hf hv
    exact (sharp ⟨(n,b),hf,hv⟩).2.2

end VertexSection

end Polytope

end CrystalLean.Classification
end

