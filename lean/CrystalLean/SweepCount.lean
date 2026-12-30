module
public import CrystalLean.SweepCrossing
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

/-! # Counting triangles without a topological Euler formula
The number of triangles in any fan on a polygon of m vertices is m−2.
At most m−2 corners straddle the chosen height, while each ray except
the two extreme ones contributes at least twice. -/

abbrev Corner (q : Panel v) := Neighbor v q.val.1 q.val.2
abbrev Side (w : Ray v) := Through v w.val

def rayOf (q : Panel v) (x : Corner q) : Ray v := ⟨x.val,x.property.1⟩

def flags (v : Vertex P) : (Σ w : Ray v, Side w) ≃ (Σ q : Panel v, Corner q) where
  toFun x := ⟨panelOf x.1 x.2,x.1.val,x.1.property,x.2.property.2.2⟩
  invFun y := ⟨rayOf y.1 y.2,y.1.val,y.1.property.1,y.1.property.2,y.2.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem flag_sum [Fintype (Ray v)] [Fintype (Panel v)]
    [∀ w : Ray v, Fintype (Side w)] [∀ q : Panel v, Fintype (Corner q)]
    (A : Ray v → Panel v → ℝ) :
    (∑ w : Ray v, ∑ q : Side w, A w (panelOf w q)) =
    ∑ q : Panel v, ∑ x : Corner q, A (rayOf q x) q := by
  rw [← Fintype.sum_sigma (fun x : Σ w : Ray v, Side w => A x.1 (panelOf x.1 x.2)),
    ← Fintype.sum_sigma (fun x : Σ q : Panel v, Corner q => A (rayOf x.1 x.2) x.1)]
  exact Equiv.sum_comp (flags v) (fun x => A (rayOf x.1 x.2) x.1)

private theorem extremes {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : Function.Injective f)
    {a b : ι} (hab : a ≠ b) :
    ∃ x y, x ≠ y ∧ (∀ z, f x ≤ f z) ∧ ∀ z, f z ≤ f y := by
  have hn : (Finset.univ : Finset ι).Nonempty := ⟨a,Finset.mem_univ _⟩
  obtain ⟨x,_,hx⟩ := Finset.exists_min_image _ f hn
  obtain ⟨y,_,hy⟩ := Finset.exists_max_image _ f hn
  have lo z := hx z (Finset.mem_univ _)
  have up z := hy z (Finset.mem_univ _)
  refine ⟨x,y,?_,lo,up⟩
  rintro rfl
  exact hab (hf (le_antisymm ((up a).trans (lo b)) ((up b).trans (lo a))))

private theorem at_least_two {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hn : ∀ i, 0 ≤ f i) {a b : ι} (hab : a ≠ b) (ha : f a = 1) (hb : f b = 1) :
    2 ≤ ∑ i, f i := by
  classical
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({a,b} : Finset ι)) (f := f) (fun i _ _ => hn i)
  simpa [hab,ha,hb,one_add_one_eq_two] using h

namespace Sweep
variable {s : VertexSection v} (H : Sweep s)
open Classical in
def hit (w : Ray v) (q : Panel v) : ℝ := if H.Mixed w q then 1 else 0

theorem low (w : Ray v) (q : Panel v) : 0 ≤ H.hit w q := by
  unfold hit; split <;> norm_num
theorem high (w : Ray v) (q : Panel v) : H.hit w q ≤ 1 := by
  unfold hit; split <;> norm_num

theorem row [Fintype (Ray v)] [∀ w : Ray v, Fintype (Side w)]
    (h : FiniteHull P) (hi : (interior P).Nonempty) {a b : Ray v} (hab : a ≠ b) :
    2 * ((Fintype.card (Ray v) : ℝ)-2) ≤
      ∑ w : Ray v, ∑ q : Side w, H.hit w (panelOf w q) := by
  classical
  obtain ⟨x,y,hne,lo,up⟩ := extremes H.height H.injective hab
  let d (w : Ray v) := (2 : ℝ) - (if w = x then 2 else 0) - (if w = y then 2 else 0)
  have card : (∑ w, d w) = 2 * ((Fintype.card (Ray v) : ℝ)-2) := by
    simp [d,Finset.sum_sub_distrib]
    ring
  rw [← card]
  refine Finset.sum_le_sum fun w _ => ?_
  have nn := fun q : Side w => H.low w (panelOf w q)
  by_cases hx : w = x
  · simpa [d,hx,hne] using (Finset.sum_nonneg (s := Finset.univ) (fun q _ => nn q))
  by_cases hy : w = y
  · simpa [d,hx,hy,hne.symm] using (Finset.sum_nonneg (s := Finset.univ) (fun q _ => nn q))
  simp only [d, hx,hy,↓reduceIte, sub_zero]
  obtain ⟨q,r,hqr,mq,mr⟩ := H.two_mixed h hi w x y
    (lt_of_le_of_ne (lo _) (H.injective.ne (Ne.symm hx)))
    (lt_of_le_of_ne (up _) (H.injective.ne hy))
  let z : Side w := ⟨q.val,q.property.1,q.property.2,mq.1⟩
  let t : Side w := ⟨r.val,r.property.1,r.property.2,mr.1⟩
  exact at_least_two _ nn (show z ≠ t from fun e => hqr (congrArg (panelOf w) e))
    (show H.hit w q = 1 by simp [hit,mq]) (show H.hit w r = 1 by simp [hit,mr])

theorem column (q : Panel v) [Fintype (Corner q)]
    (h : FiniteHull P) (hi : (interior P).Nonempty) :
    (∑ x : Corner q, H.hit (rayOf q x) q) ≤ (Fintype.card (Corner q) : ℝ) - 2 := by
  obtain ⟨c⟩ := (s.cut_finite h _ _).cycle (s.dimension h hi q.property.1 q.property.2)
  obtain ⟨e,_⟩ := s.vertex_equiv h q.property.1 q.property.2
  have ine : Function.Injective (rayOf q) :=
    fun _ _ he => Subtype.ext (congrArg (fun x : Ray v => x.val) he)
  have hl := c.lower
  have hab := e.symm.injective.ne (c.side 0 (by omega)).1
  obtain ⟨x,y,hne,lo,up⟩ := extremes (H.height ∘ rayOf q) (H.injective.comp ine) hab
  have gen (z : Vertex P) (hz : ⟪q.val.1,(z:E)⟫ = q.val.2) :=
    s.generated_cut h q.property.1 q.property.2 (fun w : Corner q => s.normalize w.val)
      (fun w => ⟨w,rfl⟩) z.property.1 hz
  have val (w : Ray v) (a : Corner q) : H.relative w (s.normalize a.val) =
      H.height (rayOf q a) - H.height w := by
    rw [relative,LinearMap.sub_apply,LinearMap.smul_apply,s.level (s.generator a),
      smul_eq_mul,mul_one]
    rfl
  have hx : ¬H.Mixed (rayOf q x) q := by
    rintro ⟨_,⟨z,hz,he⟩,_⟩
    obtain ⟨d,hd,ed⟩ := gen z hz
    rw [ed,map_sum] at he
    apply he.not_ge
    refine Finset.sum_nonneg fun i _ => ?_
    rw [map_smul,val,smul_eq_mul]
    exact mul_nonneg (hd i) (sub_nonneg.mpr (lo i))
  have hy : ¬H.Mixed (rayOf q y) q := by
    rintro ⟨_,_,z,hz,he⟩
    obtain ⟨d,hd,ed⟩ := gen z hz
    rw [ed,map_sum] at he
    apply he.not_ge
    refine Finset.sum_nonpos fun i _ => ?_
    rw [map_smul,val,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hd i) (sub_nonpos.mpr (up i))
  have ht := at_least_two (fun a : Corner q => 1 - H.hit (rayOf q a) q)
    (fun _ => sub_nonneg.mpr (H.high _ _)) hne (by simp [hit,hx]) (by simp [hit,hy])
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at ht
  linarith

end Sweep

theorem triangle_count [Fintype (Ray v)] [Fintype (Panel v)]
    [∀ w : Ray v, Fintype (Side w)] [∀ q : Panel v, Fintype (Corner q)]
    (h : FiniteHull P) (hi : (interior P).Nonempty) {a b : Ray v} (hab : a ≠ b) :
    2 * ((Fintype.card (Ray v) : ℝ)-2) ≤
      ∑ q : Panel v, ((Fintype.card (Corner q) : ℝ)-2) := by
  obtain ⟨H⟩ := (h.vertexSection v).sweep h
  have ht := H.row h hi hab
  rw [flag_sum H.hit] at ht
  exact ht.trans (Finset.sum_le_sum fun q _ => H.column q h hi)

end VertexSection

end Polytope

end CrystalLean.Classification
end

