module
public import CrystalLean.LinkHeight

@[expose] public section
/-! Connectivity of the graph of facets joined across ridges. At each
vertex a generic height on the vertex figure descends along a common
facet. The transverse polygon then connects all facets through that
edge. The final propagation uses the connected exposed-edge graph. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope
open Set ModelUnfolding
open scoped RealInnerProductSpace
variable {P : Set E} {v : Vertex P}

namespace VertexSection.Sweep
variable {s : VertexSection v} (H : Sweep s)

/-- Every ray other than the lowest shares a facet with some lower ray. -/
theorem descend (h : FiniteHull P) (hi : (interior P).Nonempty)
    {w a : Ray v} (ha : H.height a < H.height w) :
    ∃ (z : Ray v) (q : Panel v), On w q ∧ On z q ∧ H.height z < H.height w := by
  let u := w.property.sectionData
  have aw : a.val ≠ w.val := fun e => ha.ne (congrArg H.height (Subtype.ext e))
  have hlo : H.relative w (u.normalize a.val) < 0 := by
    have he := H.projected w u a.val
    rw [H.difference w _ a.property.1.symm] at he
    exact neg_of_mul_neg_right (he ▸ mul_neg_of_pos_of_neg (s.positive a.val a.property.1.symm)
      (sub_neg.mpr ha)) (u.positive a.val a.property.1.symm aw).le
  have hex : ∃ x : Vertex u.body, H.relative w x < 0 := by
    by_contra! hn
    have he := (u.body_finite h).le_of_vertices (-(H.relative w)).toContinuousLinearMap 0
      (fun z => neg_nonpos.mpr (hn z)) _ (u.mem_body a.property.1.symm aw)
    exact hlo.not_ge (neg_nonpos.mp he)
  obtain ⟨x,hx⟩ := hex
  obtain ⟨c⟩ := (u.body_finite h).cycle (u.dimension h hi)
  obtain ⟨i,hti,rfl⟩ := c.cover x
  obtain ⟨n,b,hf,eq⟩ := u.incident_of_edge h hi (c.side i hti)
  obtain ⟨z,hv,hw,hz⟩ := u.vertex_source (c.g i)
  have hzb : ⟪n,(z:E)⟫ = b := (u.normalize_mem_cut hf hv hw).mp
    (by rw [hz,eq]; exact left_mem_segment _ _ _)
  have hneg : H.relative w ((z:E)-v) < 0 := by
    rw [H.projected w u z,hz]
    exact mul_neg_of_pos_of_neg (u.positive z hv hw) hx
  let : Finite (Vertex P) := h.vertices.to_subtype
  let : Fintype (Neighbor v n b) := Fintype.ofFinite _
  obtain ⟨d,hd,ed⟩ := s.generated_cut h hf.1 hf.2.1 (fun t : Neighbor v n b => s.normalize t.val)
    (fun t => ⟨t,rfl⟩) z.property.1 hzb
  have lower : ∃ t : Neighbor v n b, H.f (s.normalize t.val) < H.height w := by
    by_contra! he
    rw [ed,map_sum] at hneg
    apply hneg.not_ge
    refine Finset.sum_nonneg fun t _ => ?_
    rw [map_smul,smul_eq_mul,relative,LinearMap.sub_apply,LinearMap.smul_apply,
      s.level (s.generator t),smul_eq_mul,mul_one]
    exact mul_nonneg (hd t) (sub_nonneg.mpr (he t))
  obtain ⟨t,ht⟩ := lower
  exact ⟨⟨t.val,t.property.1⟩,⟨(n,b),hf.1,hf.2.1⟩,hf.2.2,t.property.2,ht⟩

include H in
theorem connected (h : FiniteHull P) (hi : (interior P).Nonempty)
    (S : Ray v → Prop) (hne : ∃ x, S x)
    (step : ∀ x y : Ray v, ∀ q : Panel v, S x → On x q → On y q → S y) :
    ∀ x, S x := by
  classical
  let : Fintype (Ray v) := h.neighbors v
  obtain ⟨x,hx⟩ := hne
  have hS : (Finset.univ.filter S).Nonempty :=
    ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
  obtain ⟨a,ha,amin⟩ := (Finset.univ.filter S).exists_min_image H.height hS
  have sa := (Finset.mem_filter.mp ha).2
  have low (b : Ray v) : H.height a ≤ H.height b := by
    by_contra! hlt
    obtain ⟨z,q,aq,zq,lz⟩ := H.descend h hi hlt
    exact lz.not_ge (amin z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,step a z q sa aq zq⟩))
  intro u
  by_contra hbad
  have hT : (Finset.univ.filter (fun b => ¬ S b)).Nonempty :=
    ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbad⟩⟩
  obtain ⟨b,hb,bmin⟩ := Finset.exists_min_image _ H.height hT
  have sb := (Finset.mem_filter.mp hb).2
  have ab : H.height a < H.height b :=
    lt_of_le_of_ne (low b) (fun e => sb (H.injective e ▸ sa))
  obtain ⟨z,q,bq,zq,lz⟩ := H.descend h hi ab
  exact lz.not_ge (bmin z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun sz =>
    sb (step z b q sz zq bq)⟩))

end VertexSection.Sweep
open VertexSection

namespace FiniteHull

theorem vertex_on_facet (h : FiniteHull P) (f : FaceKey P) :
    ∃ v : Vertex P, f.through v := by
  obtain ⟨p,hp,he,_⟩ := f.facet.2.2
  have hn : {x ∈ P | ⟪f.n,x⟫ = f.b}.Nonempty := ⟨p,hp,he⟩
  rw [← f.facet.contact_hull h,convexHull_nonempty_iff] at hn
  obtain ⟨z,hz,hz'⟩ := hn
  exact ⟨⟨z,hz⟩,hz'⟩

theorem ray_on_facet (h : FiniteHull P) (f : FaceKey P) (hv : f.through v) :
    ∃ w : Ray v, f.through w.val := by
  have hn := (h.vertexSection v).nonempty h f.facet hv
  rw [VertexSection.cut,convexHull_nonempty_iff] at hn
  obtain ⟨_,w,rfl⟩ := hn
  exact ⟨⟨w.val,w.property.1⟩,w.property.2⟩

/-- All facets through one vertex belong to a single ridge component. -/
theorem ridge_at (h : FiniteHull P) (hi : (interior P).Nonempty) (f g : FaceKey P)
    (hf : f.through v) (hg : g.through v) :
    ∃ T, RidgeWalk P f.n f.b g.n g.b T := by
  let S (w : Ray v) := ∃ (k : FaceKey P) (T : E ≃ₗᵢ[ℝ] E),
    RidgeWalk P f.n f.b k.n k.b T ∧ k.through v ∧ k.through w.val
  have advance (w : Ray v) (hw : S w) (k : FaceKey P)
      (kv : k.through v) (kw : k.through w.val) : ∃ T, RidgeWalk P f.n f.b k.n k.b T := by
    obtain ⟨p,T,hT,pv,pw⟩ := hw
    obtain ⟨U,hU,_⟩ := (h.edgeFans hi).meridians.around v w.val w.property p.n p.b k.n k.b
      ⟨p.facet,pv,pw⟩ ⟨k.facet,kv,kw⟩
    exact ⟨_,hT.append hU⟩
  obtain ⟨a,ha⟩ := h.ray_on_facet f hf
  obtain ⟨b,hb⟩ := h.ray_on_facet g hg
  obtain ⟨H⟩ := (h.vertexSection v).sweep h
  have base : S a := ⟨f,_,.start f.facet,hf,ha⟩
  have step : ∀ x y : Ray v, ∀ q : Panel v, S x → On x q → On y q → S y := by
    intro x y q hx xq yq
    let k : FaceKey P := ⟨q.val,q.property.1⟩
    obtain ⟨T,hT⟩ := advance x hx k q.property.2 xq
    exact ⟨k,T,hT,q.property.2,yq⟩
  exact advance b (H.connected h hi S ⟨a,base⟩ step b) g hg hb

/-- Connectedness holds for arbitrary full-dimensional finite convex hulls,
without a simplicity condition on vertices or parallel triads. -/
theorem ridge_connected (h : FiniteHull P) (hi : (interior P).Nonempty) (f g : FaceKey P) :
    ∃ T, RidgeWalk P f.n f.b g.n g.b T := by
  let S (v : Vertex P) := ∃ (k : FaceKey P) (T : E ≃ₗᵢ[ℝ] E),
    RidgeWalk P f.n f.b k.n k.b T ∧ k.through v
  obtain ⟨x,hx⟩ := h.vertex_on_facet f
  obtain ⟨y,hy⟩ := h.vertex_on_facet g
  have base : S x := ⟨f,_,.start f.facet,hx⟩
  have step (v w : Vertex P) (hv : S v) (e : Edge P v w) : S w := by
    obtain ⟨k,T,hT,hk⟩ := hv
    obtain ⟨n,b,hf,ht,hu⟩ := h.edge_facet hi e
    let p : FaceKey P := ⟨(n,b),hf⟩
    obtain ⟨U,hU⟩ := h.ridge_at hi k p hk ht
    exact ⟨p,_,hT.append hU,hu⟩
  obtain ⟨k,T,hT,hk⟩ := h.connected S ⟨x,base⟩ step y
  obtain ⟨U,hU⟩ := h.ridge_at hi k g hk hy
  exact ⟨_,hT.append hU⟩

end FiniteHull
end CrystalLean.Classification.Polytope
end
