module
public import CrystalLean.Axes
@[expose] public section
/-!
The arithmetic implication in Proposition 10.3, for arbitrary integer inputs.
N1 is stated directly as the existence of vector triples, with no list of
accepted Gram signatures as an assumption. N3 here is the integer direction
test, whose geometric interpretation still requires the angle argument.
-/
set_option autoImplicit false
namespace CrystalLean.Census

def triple (a b c x y z : Int) : Prop :=
  ∃ U ∈ axes, ∃ V ∈ axes, ∃ W ∈ axes, det U V W ≠ 0 ∧
    dot U U = a ∧ dot V V = b ∧ dot W W = c ∧
    dot U V = x ∧ dot U W = y ∧ dot V W = z

theorem square_class {U : Axis} (hu : U ∈ axes) : dot U U ∈ ([1,2,3] : List Int) := by
  have h : (axes.all fun v => ([1,2,3] : List Int).contains (dot v v)) = true := by
    decide +kernel
  simpa using List.all_eq_true.mp h U hu

variable {a b c d x y z u v w : Int}

theorem triple.prune (t : triple a b c x y z) :
    a ∈ ([1,2,3] : List Int) ∧ b ∈ ([1,2,3] : List Int) ∧ c ∈ ([1,2,3] : List Int) ∧
    x ∈ dots a b ∧ y ∈ dots a c ∧ z ∈ dots b c ∧ root (minor3 a b c x y z) ≠ 0 := by
  obtain ⟨U,hu,V,hv,W,hw,detN,rfl,rfl,rfl,rfl,rfl,rfl⟩ := t
  have hd := independent_test hu hv hw detN
  simp [allowed] at hd
  exact ⟨square_class hu,square_class hv,square_class hw,hd.1.1.1,hd.1.1.2,hd.1.2,hd.2⟩

theorem gram_cases
    (sorted : a ≤ b ∧ b ≤ c ∧ c ≤ d)
    (abc : triple a b c x y u) (abd : triple a b d x z v)
    (acd : triple a c d y z w) (bcd : triple b c d u v w)
    (positiveDet : 0 < det4 a b c d x y z u v w)
    (angular : 0 ∉ deficits ⟨a,b,c,d,x,y,z,u,v,w⟩) :
    (⟨a,b,c,d,x,y,z,u,v,w⟩ : Gram) = box ∨
    (⟨a,b,c,d,x,y,z,u,v,w⟩ : Gram) = simplex ∨
    (⟨a,b,c,d,x,y,z,u,v,w⟩ : Gram) = prism := by
  obtain ⟨ha,hb,hc,hx,hy,hu,h1⟩ := abc.prune
  obtain ⟨_,_,hd,_,hz,hv,h2⟩ := abd.prune
  obtain ⟨_,_,_,_,_,hw,h3⟩ := acd.prune
  obtain ⟨_,_,_,_,_,_,h4⟩ := bcd.prune
  have inDiag : (a,b,c,d) ∈ diag := by
    unfold diag
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,
        List.mem_flatMap.mpr ⟨c,hc,List.mem_flatMap.mpr ⟨d,hd,by simp [sorted]⟩⟩⟩⟩
  let M : Gram := ⟨a,b,c,d,x,y,z,u,v,w⟩
  have hin : M ∈ positive a b c d := by
    unfold positive
    refine List.mem_flatMap.mpr ⟨x,hx,List.mem_flatMap.mpr ⟨y,hy,
      List.mem_flatMap.mpr ⟨u,hu,?_⟩⟩⟩
    rw [ite_eq_right h1]
    refine List.mem_flatMap.mpr ⟨z,hz,List.mem_flatMap.mpr ⟨v,hv,?_⟩⟩
    rw [ite_eq_right h2]
    refine List.mem_flatMap.mpr ⟨w,hw,?_⟩
    simp [h3,h4,positiveDet,M]
  have hmem : M ∈ candidates := List.mem_flatMap.mpr ⟨_,inDiag,hin⟩
  have h : M ∈ winners := List.mem_filter.mpr ⟨hmem,by simpa [M] using angular⟩
  rw [classification] at h
  simpa [M] using h

end CrystalLean.Census
