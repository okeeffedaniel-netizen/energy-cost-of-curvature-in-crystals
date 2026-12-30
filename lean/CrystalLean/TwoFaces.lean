module
public import CrystalLean.FaceExhaustion
public import CrystalLean.FaceLabels
public import CrystalLean.Theorem10
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope
open MeasureTheory Set Shell
open scoped ENNReal RealInnerProductSpace
open CornerCases FamilyGraph Real Bridges

/-! # Lemma 10.5, angles and edge deficits of triangular faces. -/
variable {P S : Set E} {a b c : Vertex P} {i j k : Label} {u v w : Kind}

def FaceAngles (a b c : E) (x y z : ℝ) : Prop :=
  EuclideanGeometry.angle b a c = x ∧ EuclideanGeometry.angle a b c = y ∧
    EuclideanGeometry.angle a c b = z

def TriangleFace (P S : Set E) : Prop :=
  ∃ a b c : Vertex P, Edge P a b ∧ Edge P a c ∧ Edge P b c ∧
    S = convexHull ℝ ({(a:E),(b:E),(c:E)} : Set E) ∧
    (FaceAngles a b c (π/2) (π/4) (π/4) ∨ FaceAngles a b c (π/3) (π/3) (π/3) ∨
      (FaceAngles a b c angleA angleA angleG ∧
        edgeDeficit a b = π/2 ∧ edgeDeficit a c = 2*π/3 ∧ edgeDeficit b c = 2*π/3 ∧
        dist (b:E) c = dist (a:E) c ∧ dist (a:E) b = 2 * dist (a:E) c / √3))

def RectangleFace (P S : Set E) : Prop :=
  ∃ a b c d : Vertex P,
    Edge P a b ∧ Edge P a c ∧ Edge P b d ∧ Edge P c d ∧ b ≠ c ∧ a ≠ d ∧
    ⟪(b:E)-a,(c:E)-a⟫ = 0 ∧ (d:E)-c = (b:E)-a ∧
    S = convexHull ℝ ({(a:E),(b:E),(c:E),(d:E)} : Set E)

structure SideAngle (a b : Vertex P) (i : Label) : Prop where
  edge : Edge P a b
  fwd : edgeDeficit a b = i.deficit
  rev : edgeDeficit b a = i.deficit

theorem SideAngle.symm (h : SideAngle a b i) : SideAngle b a i :=
  ⟨h.edge.symm,h.rev,h.fwd⟩

theorem SideAngle.ne (h : SideAngle a b i) : (a:E) ≠ b := fun e => h.edge.1 (Subtype.ext e)

structure FaceData (S : Set E) (a b c : Vertex P) (i j k : Label) (u v w : Kind) : Prop where
  ab : SideAngle a b i
  ac : SideAngle a c j
  bc : SideAngle b c k
  hull : S = convexHull ℝ ({(a:E),(b:E),(c:E)} : Set E)
  tr : Triangle a b c i j k u v w

namespace FaceData

theorem rotate (h : FaceData S a b c i j k u v w) : FaceData S b c a k i j v w u := by
  refine ⟨h.bc,h.ab.symm,h.ac.symm,h.hull.trans ?_,h.tr.rotate⟩
  congr 1
  ext x
  simp only [mem_insert_iff,mem_singleton_iff]
  tauto

theorem swap (h : FaceData S a b c i j k u v w) : FaceData S a c b j i k u w v := by
  refine ⟨h.ac,h.ab,h.bc.symm,h.hull.trans ?_,h.tr.swap⟩
  congr 1
  ext x
  simp only [mem_insert_iff,mem_singleton_iff]
  tauto

theorem angles (h : FaceData S a b c i j k u v w) : FaceAngles a b c u.angle v.angle w.angle :=
  ⟨angle_of_cosAt h.ab.ne h.ac.ne h.tr.cosA,angle_of_cosAt h.ab.ne.symm h.bc.ne h.tr.cosB,
    angle_of_cosAt h.ac.ne.symm h.bc.ne.symm h.tr.cosC⟩

theorem first (h : FaceData S a b c .A .A k u v w) : TriangleFace P S := by
  obtain ⟨rfl,rfl,rfl,rfl,_⟩ := h.tr.aa
  exact ⟨a,b,c,h.ab.edge,h.ac.edge,h.bc.edge,h.hull,.inl h.angles⟩

theorem second (h : FaceData S a b c .B .B k u v w) : TriangleFace P S := by
  obtain ⟨rfl,rfl,rfl,rfl,_⟩ := h.tr.bb
  exact ⟨a,b,c,h.ab.edge,h.ac.edge,h.bc.edge,h.hull,.inr (.inl h.angles)⟩

theorem third (h : FaceData S a b c .A .C k u v w) : TriangleFace P S := by
  obtain ⟨rfl,rfl,rfl,rfl,ha⟩ := h.tr.ac
  exact ⟨a,b,c,h.ab.edge,h.ac.edge,h.bc.edge,h.hull,.inr (.inr
    ⟨h.angles,h.ab.fwd,h.ac.fwd,h.bc.fwd,acute_sides ha h.ac.ne h.bc.ne⟩)⟩

theorem classify (h : FaceData S a b c i j k u v w) : TriangleFace P S := by
  cases i <;> cases j
  · exact h.first
  · obtain rfl := h.tr.ab.1
    exact h.rotate.first
  · exact h.third
  · obtain rfl := h.tr.swap.ab.1
    exact h.swap.rotate.first
  · exact h.second
  · exact h.tr.bc.elim
  · exact h.swap.third
  · exact h.tr.swap.bc.elim
  · obtain rfl := h.tr.cc.1
    exact h.rotate.third

end FaceData

/-- Every exposed face of affine dimension two has one of the shapes
and edge assignments in Lemma 10.5. No enumeration of faces is a premise. -/
theorem lemma_10_5 (h : FiniteHull P) (hi : (interior P).Nonempty)
    (hp : Compatible P) (he : IsExposed ℝ P S)
    (hd : Module.finrank ℝ (vectorSpan ℝ S) = 2) :
    RectangleFace P S ∨ TriangleFace P S := by
  obtain ⟨F,t,hm,sy,ha⟩ := hp.measured h hi
  have H := hm.stars h hi sy ha
  rcases h.exhaust_face he hd (h.all_angles _ _ H) with ⟨x,y,z,ex,ey,ez,eq⟩|hr
  · right
    let G := h.graph (edgeLabel t) sy.labels
    have hf (p : Vertex P) : Nonempty (G.FourStar p) := by
      rcases H p with hh|hs
      · exact hh
      · exact (Graph.no_five (h.polygonal _ _ H).local_data p hs.some.five).elim
    have sides (a b : Vertex P) (e : Edge P a b) :
        SideAngle a b (edgeLabel t a b) := by
      refine ⟨e,hm.edge_deficit h hi ha a b e,?_⟩
      rw [sy.labels a b e]
      exact hm.edge_deficit h hi ha b a e.symm
    have lxy : G.side x y (edgeLabel t x y) := ⟨ex,rfl⟩
    have lxz : G.side x z (edgeLabel t x z) := ⟨ey,rfl⟩
    have lyz : G.side y z (edgeLabel t y z) := ⟨ez,rfl⟩
    obtain ⟨u,hu⟩ := (hf x).some.corner ⟨_,lxy⟩ ⟨_,lxz⟩ ez.1
    obtain ⟨v,hv⟩ := (hf y).some.corner ⟨_,G.rev lxy⟩ ⟨_,lyz⟩ ey.1
    obtain ⟨w,hw⟩ := (hf z).some.corner ⟨_,G.rev lxz⟩ ⟨_,G.rev lyz⟩ ex.1
    have tr : Triangle x y z (edgeLabel t x y) (edgeLabel t x z) (edgeLabel t y z) u v w :=
      Triangle.of_cos (G.edge_ne lxy) (G.edge_ne lxz) (G.edge_ne lyz)
        (hu.fits lxy lxz) (hv.fits (G.rev lxy) lyz) (hw.fits (G.rev lxz) (G.rev lyz))
        hu.cosine hv.cosine hw.cosine
    exact FaceData.classify ⟨sides x y ex,sides x z ey,sides y z ez,eq,tr⟩
  · exact Or.inl hr

end CrystalLean.Classification.Polytope
end
