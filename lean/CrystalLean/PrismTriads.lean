module
public import CrystalLean.FiniteHalfspaces
public import CrystalLean.PrismModelHull
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Proposition 9.1. Transport of triads on the disphenoid prism

The first four indices give the sides, then the lower and upper caps.
Integer coordinates encode the two orthogonal scales of the physical
normals and tangent axes. The transport test below clears the denominator
in the real unfolding formula and checks all directed adjacencies.
-/

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.PrismTriads
open scoped RealInnerProductSpace
open ModelUnfolding

def adjacent (f g : Fin 6) : Prop := f ≠ g ∧ (f.val < 4 ∨ g.val < 4)

structure Z where
  x : ℤ
  y : ℤ
  z : ℤ
  t : ℤ
  deriving DecidableEq

def normals : Fin 6 → Z :=
  ![⟨-1,1,0,0⟩,⟨-1,-1,0,0⟩,⟨1,0,1,0⟩,⟨1,0,-1,0⟩,⟨0,0,0,-1⟩,⟨0,0,0,1⟩]

def mkAxes (n : Z) : Fin 3 → Z :=
  ![⟨2-n.x*n.x, -n.x*n.y, -n.x*n.z, n.x⟩,
    ⟨-n.y*n.x, 2-n.y*n.y, -n.y*n.z, n.y⟩,
    ⟨-n.z*n.x, -n.z*n.y, 2-n.z*n.z, n.z⟩]

def basis (f : Fin 6) := mkAxes (normals f)

private def neg (n : Z) : Z := ⟨-n.x,-n.y,-n.z,-n.t⟩
private def add (m n : Z) : Z := ⟨m.x+n.x,m.y+n.y,m.z+n.z,m.t+n.t⟩
private def mul (d : ℤ) (n : Z) : Z := ⟨d*n.x,d*n.y,d*n.z,d*n.t⟩
private def dot (n m : Z) : ℤ := n.x*m.x + n.y*m.y + n.z*m.z + 2*n.t*m.t

/-- Scale of each spatial coordinate of the four side normals. -/
def k : ℝ := Real.sqrt 2 / 2

private theorem kk : k * k = 1/2 := by
  unfold k
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

def N (n : Z) : E :=
  WithLp.toLp 2 ![k*n.x,k*n.y,k*n.z,(n.t:ℝ)]

def A (n : Z) : E :=
  WithLp.toLp 2 ![(n.x:ℝ)/2,(n.y:ℝ)/2,(n.z:ℝ)/2,k*n.t]

def normal (f : Fin 6) : E := N (normals f)

def axes (f : Fin 6) (i : Fin 3) : E := A (basis f i)

private theorem N_add (m n : Z) : N (add m n) = N m + N n := by
  ext i
  fin_cases i <;> simp [N,add] <;> ring

private theorem A_neg (n : Z) : A (neg n) = -A n := by
  ext i
  fin_cases i <;> simp [A,neg] <;> ring

private theorem N_inner (n m : Z) : ⟪N n,N m⟫ = (dot n m : ℝ)/2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_four, N, dot]
  linear_combination ((n.x:ℝ)*m.x + (n.y:ℝ)*m.y + (n.z:ℝ)*m.z) * kk

private theorem A_inner (n m : Z) : ⟪A n,A m⟫ = (dot n m : ℝ)/4 := by
  simp [PiLp.inner_apply, Fin.sum_univ_four, A, dot]
  linear_combination ((n.t:ℝ)*m.t) * kk

private theorem NA_inner (n m : Z) : ⟪N n,A m⟫ = k * (dot n m : ℝ)/2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_four, N, A, dot]
  ring

private theorem normal_table : ∀ f, dot (normals f) (normals f) = 2 := by decide

private theorem tangent_table : ∀ f i, dot (normals f) (basis f i) = 0 := by decide

set_option maxHeartbeats 600000 in
private theorem axis_table : ∀ f i j, dot (basis f i) (basis f j) =
    if i = j then 4 else 0 := by decide

private def test (n m x y : Z) : Prop :=
  mul (dot (add n m) (add n m)) (add x (neg y)) = mul (2 * dot m x) (add n m)

private theorem denom_table : ∀ f g, adjacent f g →
    dot (add (normals f) (normals g)) (add (normals f) (normals g)) ≠ 0 := by
  unfold adjacent
  decide

set_option maxHeartbeats 2000000 in
private theorem transport_table : ∀ f g, adjacent f g → ∀ i, ∃ j,
    test (normals f) (normals g) (basis f i) (basis g j) ∨
    test (normals f) (normals g) (basis f i) (neg (basis g j)) := by
  unfold adjacent test
  decide

private theorem A_add (n m : Z) : A (add n m) = A n + A m := by
  ext i
  fin_cases i <;> simp [A,add] <;> ring

private theorem A_mul (s : ℤ) (n : Z) : A (mul s n) = (s:ℝ) • A n := by
  ext i
  fin_cases i <;> simp [A,mul] <;> ring

private theorem A_eq (n : Z) : A n = k • N n := by
  ext i
  fin_cases i <;> simp [A,N,← mul_assoc,kk] <;> ring

private theorem test_sound {n m x y : Z} (h : test n m x y)
    (ht : ⟪N n,A x⟫ = 0) (hd : dot (add n m) (add n m) ≠ 0) :
    turn (N n) (N m) (A x) = A y := by
  have hd' : (dot (add n m) (add n m):ℝ) ≠ 0 := by exact_mod_cast hd
  have he := congrArg A h
  rw [A_mul,A_mul,A_add,A_neg,← sub_eq_add_neg,A_eq (add n m),smul_smul] at he
  rw [turn_tangent ht,NA_inner,← N_add,N_inner,sub_eq_iff_eq_add,
    add_comm (A y),← sub_eq_iff_eq_add]
  apply smul_right_injective E hd'
  dsimp only
  rw [he,smul_smul]
  congr 1
  push_cast
  field_simp

theorem normal_unit (f : Fin 6) : ‖normal f‖ = 1 := by
  have he : ⟪normal f,normal f⟫ = 1 := by
    rw [normal,N_inner,normal_table]
    norm_num
  rw [real_inner_self_eq_norm_sq] at he
  nlinarith [norm_nonneg (normal f)]

theorem triad (f : Fin 6) : Triad (normal f) (axes f) := by
  constructor
  · rw [orthonormal_iff_ite]
    intro i j
    rw [axes,axes,A_inner,axis_table]
    split <;> norm_num
  · intro i
    rw [normal,axes,NA_inner,tangent_table]
    simp

theorem carries {f g : Fin 6} (h : adjacent f g) :
    Carries (normal f) (normal g) (axes f) (axes g) := by
  intro i
  obtain ⟨j,hj⟩ := transport_table f g h i
  have ht : ⟪N (normals f),A (basis f i)⟫ = 0 := (triad f).2 i
  refine ⟨j,?_⟩
  rcases hj with h'|h'
  · exact Or.inl (test_sound h' ht (denom_table f g h))
  · exact Or.inr ((test_sound h' ht (denom_table f g h)).trans (A_neg _))

theorem lines_image {f g : Fin 6} (h : adjacent f g) :
    turn (normal f) (normal g) '' lines (axes f) = lines (axes g) :=
  (carries h).lines_image (triad f) (triad g)

theorem normal_sum_ne {f g : Fin 6} (h : adjacent f g) : normal f + normal g ≠ 0 := by
  have hd : (dot (add (normals f) (normals g)) (add (normals f) (normals g)) : ℝ) ≠ 0 := by
    exact_mod_cast denom_table f g h
  intro e
  have hh : ⟪normal f + normal g,normal f + normal g⟫ = 0 := by rw [e,inner_zero_left]
  rw [normal,normal,← N_add,N_inner] at hh
  exact hd ((div_eq_zero_iff.mp hh).resolve_right (by norm_num))

def offset (L : ℝ) : Fin 6 → ℝ := ![0,0,k,0,0,L]

theorem slack (L : ℝ) (v : E) (f : Fin 6) :
    offset L f - ⟪normal f,v⟫ =
      ![k*(v 0-v 1),k*(v 0+v 1),k*(1-v 0-v 2),k*(v 2-v 0),v 3,L-v 3] f := by
  fin_cases f <;> simp [offset,normal,normals,N,PiLp.inner_apply,Fin.sum_univ_four] <;> ring

theorem mem_region (L : ℝ) (v : E) :
    v ∈ PrismModelHull.region L ↔ ∀ f, ⟪normal f,v⟫ ≤ offset L f := by
  have hk : 0 < k := by unfold k; positivity
  have hs (f : Fin 6) : ⟪normal f,v⟫ ≤ offset L f ↔
      0 ≤ ![k*(v 0-v 1),k*(v 0+v 1),k*(1-v 0-v 2),k*(v 2-v 0),v 3,L-v 3] f := by
    rw [← slack,sub_nonneg]
  simp_rw [hs]
  simp [PrismModelHull.region,abs_le,Fin.forall_fin_succ,mul_nonneg_iff_of_pos_left hk]
  constructor <;> intro h <;> simp only [and_assoc] at h ⊢ <;>
    obtain ⟨a,b,c,d,e,f⟩ := h <;> repeat' first | constructor | linarith

theorem region_halfspaces (L : ℝ) :
    PrismModelHull.region L = {x | ∀ i, ⟪normal i,x⟫ ≤ offset L i} := by
  ext x
  exact mem_region L x

theorem strict_point {L : ℝ} (hL : 0 < L) : ∃ y, ∀ i, ⟪normal i,y⟫ < offset L i := by
  have hk : 0 < k := by unfold k; positivity
  refine ⟨WithLp.toLp 2 ![1/4,0,1/2,L/2], fun i => ?_⟩
  rw [← sub_pos,slack]
  fin_cases i <;> norm_num <;> linarith

theorem adjacent_of_contact {L : ℝ} (hL : 0 < L) {f g : Fin 6} (hne : f ≠ g)
    {x : E} (hf : ⟪normal f,x⟫ = offset L f) (hg : ⟪normal g,x⟫ = offset L g) :
    adjacent f g := by
  refine ⟨hne,?_⟩
  by_contra h
  have hfg : (f = 4 ∧ g = 5) ∨ (f = 5 ∧ g = 4) := by omega
  have a := slack L x f
  have b := slack L x g
  rw [hf,sub_self] at a
  rw [hg,sub_self] at b
  rcases hfg with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at a b <;> linarith

theorem facet_index {L : ℝ} (hL : 0 < L) {n : E} {b : ℝ}
    (hf : Facet (PrismModelHull.region L) n b) :
    ∃ i, n = normal i ∧ b = offset L i :=
  facet_listed (region_halfspaces L) normal_unit (strict_point hL) hf

/-- Each base vertex misses just one of the four lateral facets.
The cap facet is determined by its height. -/
def incident (f : Fin 6) (u : Fin 4 × Bool) : Prop :=
  (f.val < 4 ∧ f ≠ (![2,3,1,0] : Fin 4 → Fin 6) u.1) ∨
  f = if u.2 then 5 else 4

private theorem shared_vertex : ∀ f g, adjacent f g →
    ∃ u, incident f u ∧ incident g u := by
  unfold adjacent incident
  decide

set_option maxHeartbeats 800000 in
theorem vertex_contact (L : ℝ) (f : Fin 6) (u : Fin 4 × Bool) (h : incident f u) :
    ⟪normal f,PrismGraph.model L u⟫ = offset L f := by
  symm
  rw [← sub_eq_zero,slack]
  rcases u with ⟨i,b⟩
  fin_cases f <;> fin_cases i <;> cases b <;>
    norm_num [incident] at h <;> norm_num [PrismGraph.model,prismCorner]

theorem adjacent_iff_contact {L : ℝ} (hL : 0 < L) {f g : Fin 6} :
    adjacent f g ↔ f ≠ g ∧ ∃ x ∈ PrismModelHull.region L,
      ⟪normal f,x⟫ = offset L f ∧ ⟪normal g,x⟫ = offset L g := by
  constructor
  · intro h
    obtain ⟨u,hf,hg⟩ := shared_vertex f g h
    exact ⟨h.1,_,PrismModelHull.model_mem hL.le u,vertex_contact L f u hf,vertex_contact L g u hg⟩
  · rintro ⟨hne,_,_,hf,hg⟩
    exact adjacent_of_contact hL hne hf hg

private def centre (L : ℝ) (i : Fin 6) : E :=
  WithLp.toLp 2 (![![1/4,1/4,1/2,L/2], ![1/4,-1/4,1/2,L/2],
    ![1/4,0,3/4,L/2], ![1/4,0,1/4,L/2], ![1/4,0,1/2,0], ![1/4,0,1/2,L]] i)

private theorem centre_on (L : ℝ) (i : Fin 6) : ⟪normal i,centre L i⟫ = offset L i := by
  symm
  rw [← sub_eq_zero,slack]
  fin_cases i <;> norm_num [centre]

set_option maxHeartbeats 800000 in
private theorem centre_strict {L : ℝ} (hL : 0 < L) (i j : Fin 6) (h : j ≠ i) :
    ⟪normal j,centre L i⟫ < offset L j := by
  have hk : 0 < k := by unfold k; positivity
  rw [← sub_pos,slack]
  fin_cases i <;> fin_cases j <;> norm_num at h <;> norm_num [centre] <;> linarith

private theorem unequal_inner : ∀ i j, i ≠ j → dot (normals i) (normals j) ≠ 2 := by decide

theorem normal_injective : Function.Injective normal := by
  intro i j hij
  by_contra hne
  apply unequal_inner i j hne
  have he : ⟪normal i,normal j⟫ = 1 := by
    rw [hij,real_inner_self_eq_norm_sq,normal_unit]
    norm_num
  rw [normal,normal,N_inner] at he
  exact_mod_cast (show (dot (normals i) (normals j) : ℝ) = 2 by linarith)

theorem facet {L : ℝ} (hL : 0 < L) (i : Fin 6) :
    Facet (PrismModelHull.region L) (normal i) (offset L i) :=
  listed_facet (region_halfspaces L) normal_unit i (centre L i)
    (centre_on L i) (centre_strict hL i)

theorem facet_count {L : ℝ} (hL : 0 < L) :
    Nat.card {nb : E × ℝ // Facet (PrismModelHull.region L) nb.1 nb.2} = 6 := by
  let F := fun i : Fin 6 =>
    (⟨(normal i,offset L i),facet hL i⟩ :
      {nb : E × ℝ // Facet (PrismModelHull.region L) nb.1 nb.2})
  have hb : Function.Bijective F := by
    constructor
    · intro i j h
      exact normal_injective (congrArg (fun x => x.val.1) h)
    · rintro ⟨⟨n,b⟩,h⟩
      obtain ⟨i,hn,hb⟩ := facet_index hL (n := n) (b := b) h
      subst n b
      exact ⟨i,rfl⟩
  simpa using Nat.card_congr (Equiv.ofBijective F hb).symm

theorem hasTriads {L : ℝ} (hL : 0 < L) : HasTriads (PrismModelHull.region L) := by
  refine hasTriads_of_listed (facet_index hL) triad ?_
  rintro i j hne ⟨_,_,hi,hj⟩
  exact carries (adjacent_of_contact hL (fun h => hne (congrArg normal h)) hi hj)

end CrystalLean.Classification.PrismTriads
end
