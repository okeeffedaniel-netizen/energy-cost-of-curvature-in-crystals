module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Tactic.Group

@[expose] public section
/-!
Part I §4, Part II §8. Encode transport in chosen coordinates at each
point by the group element labelling a directed edge. Edges may be
path segments or unfoldings. Their products are taken in travel order,
with later factors on the left. All theorems here are about transport.
They do not assert BV compactness, regularity or smooth realisability.
-/
set_option autoImplicit false
namespace CrystalLean.Transport
variable {X G : Type*} [Group G]

/-- The class represented by q is qS. -/
def Same (S : Subgroup G) (q r : G) : Prop := q⁻¹ * r ∈ S

/-- A single coset is fixed by the loop holonomy. -/
def Fixes (S : Subgroup G) (q h : G) : Prop := q⁻¹ * h * q ∈ S

/-- Finite path, including the empty path. -/
inductive Path (E : X → G → X → Prop) : X → G → X → Prop
  | nil (x) : Path E x 1 x
  | step {x y z a b} (p : Path E x a y) (e : E y b z) : Path E x (b * a) z

variable {E : X → G → X → Prop} {o x y z : X} {a b : G}

theorem Path.join (p : Path E x a y) (r : Path E y b z) : Path E x (b * a) z := by
  induction r with
  | nil => simpa using p
  | step _ e ih => simpa only [mul_assoc] using Path.step ih e

theorem Path.reverse (rev : ∀ {i j g}, E i g j → E j g⁻¹ i) (p : Path E x a y) :
    Path E y a⁻¹ x := by
  induction p with
  | nil => simp [Path.nil]
  | step _ e ih =>
    have r := Path.step (Path.nil _) (rev e)
    rw [mul_one] at r
    rw [mul_inv_rev]
    exact r.join ih

def Parallel (E : X → G → X → Prop) (S : Subgroup G) (F : X → G) : Prop :=
  ∀ ⦃i j g⦄, E i g j → Same S (F j) (g * F i)

def Common (E : X → G → X → Prop) (S : Subgroup G) (o : X) (q : G) : Prop :=
  ∀ ⦃h⦄, Path E o h o → Fixes S q h

variable {S : Subgroup G} {F : X → G} {q : G}

theorem Parallel.along (hf : Parallel E S F) (p : Path E x a y) :
    Same S (F y) (a * F x) := by
  induction p with
  | nil => simp [Same]
  | step _ e ih =>
    unfold Same at ih ⊢
    simpa only [← mul_assoc, mul_inv_cancel_right] using S.mul_mem (hf e) ih

theorem Parallel.holonomy (hf : Parallel E S F) (o : X) : Common E S o (F o) := by
  intro h loop
  simpa only [Same, Fixes, mul_assoc] using hf.along loop

theorem path_independent (rev : ∀ {i j g}, E i g j → E j g⁻¹ i)
    (h : Common E S o q) (p : Path E o a x) (r : Path E o b x) :
    Same S (b * q) (a * q) := by
  simpa only [Same, Fixes, mul_inv_rev, mul_assoc] using h (p.join (r.reverse rev))

/-- A compatible choice of facet classes exists iff one base class works
    simultaneously for all loops. The stronger version also controls the
    constructed section at the base point. -/
theorem construct (rev : ∀ {i j g}, E i g j → E j g⁻¹ i)
    (connected : ∀ i, ∃ g, Path E o g i) (h : Common E S o q) :
    ∃ F, Parallel E S F ∧ Same S q (F o) := by
  choose t ht using connected
  refine ⟨fun i => t i * q, ?_, ?_⟩
  · intro i j g e
    simpa only [mul_assoc] using path_independent (E := E) rev h ((ht i).step e) (ht j)
  · simpa only [Same, Fixes, mul_assoc] using h (ht o)

/-- Transport core of Theorem 4.1 and the facet compatibility lemma 8.2. -/
theorem parallel_iff_common (rev : ∀ {i j g}, E i g j → E j g⁻¹ i)
    (connected : ∀ i, ∃ g, Path E o g i) :
    (∃ F, Parallel E S F) ↔ ∃ q, Common E S o q := by
  constructor
  · rintro ⟨F,h⟩
    exact ⟨F o, h.holonomy o⟩
  · rintro ⟨q,h⟩
    obtain ⟨F,hF,_⟩ := construct (E := E) rev connected h
    exact ⟨F,hF⟩

theorem independence_of_base (rev : ∀ {i j g}, E i g j → E j g⁻¹ i)
    (p : Path E o a x) (h : Common E S o q) : Common E S x (a * q) := by
  intro b hb
  simpa only [Fixes, mul_inv_rev, mul_assoc] using h ((p.join hb).join (p.reverse rev))

end CrystalLean.Transport
