module

public import Std

@[expose] public section
/-!
§10 Proposition 10.3, integer stage of the simple-vertex census.
Coordinates x,y,z,u,v,w correspond to pairs 12,13,14,23,24,34.
All checks use reduction in the Lean kernel.

We prune using the possible scalar products of distinct nonparallel
signed cubic axes and the necessary positive-square test on all
three-row principal determinants. A principal triple of integral
vectors has Gram determinant equal to the square of its determinant.
The dihedral condition is tested by exact products in Z[√(-d)].
The reduction from convex tangent cones to these tests is a separate
geometric obligation. No floating point angle comparisons are used.
-/
set_option autoImplicit false
namespace CrystalLean.Census

structure Gram where
  a : Int
  b : Int
  c : Int
  d : Int
  x : Int
  y : Int
  z : Int
  u : Int
  v : Int
  w : Int
  deriving Repr, DecidableEq

def diag : List (Int × Int × Int × Int) :=
  [1,2,3].flatMap fun a : Int =>
  [1,2,3].flatMap fun b : Int =>
  [1,2,3].flatMap fun c : Int =>
  [1,2,3].flatMap fun d : Int =>
    if a ≤ b ∧ b ≤ c ∧ c ≤ d then [(a,b,c,d)] else []

def width (a b : Int) : Nat :=
  if a*b ≤ 1 then 1 else if a*b ≤ 4 then 3 else 5

theorem raw_count :
    (diag.map fun (a,b,c,d) =>
       width a b * width a c * width a d * width b c * width b d * width c d).sum
      = 55341 := by decide +kernel

def dots (a b : Int) : List Int :=
  if a*b = 1 then [0]
  else if a*b = 3 ∨ a*b = 9 then [-1,1]
  else if a*b = 6 then [-2,0,2]
  else [-1,0,1]

def minor3 (a b c x y u : Int) : Int :=
  a*b*c + 2*x*y*u - a*u*u - b*y*y - c*x*x

def root (n : Int) : Int :=
  if n = 1 then 1 else if n = 4 then 2 else if n = 9 then 3
  else if n = 16 then 4 else if n = 25 then 5 else 0

def det4 (a b c d x y z u v w : Int) : Int :=
  a * minor3 b c d u v w -
  x * (x*(c*d-w*w) - u*(y*d-w*z) + v*(y*w-c*z)) +
  y * (x*(u*d-w*v) - b*(y*d-w*z) + v*(y*v-u*z)) -
  z * (x*(u*w-c*v) - b*(y*w-c*z) + u*(y*v-u*z))

def positive (a b c d : Int) : List Gram :=
  (dots a b).flatMap fun x =>
  (dots a c).flatMap fun y =>
  (dots b c).flatMap fun u =>
  if root (minor3 a b c x y u) = 0 then [] else
  (dots a d).flatMap fun z =>
  (dots b d).flatMap fun v =>
  if root (minor3 a b d x z v) = 0 then [] else
  (dots c d).flatMap fun w =>
  if root (minor3 a c d y z w) = 0 then [] else
  if root (minor3 b c d u v w) = 0 then [] else
  if 0 < det4 a b c d x y z u v w then [⟨a,b,c,d,x,y,z,u,v,w⟩] else []

def candidates := diag.flatMap fun (a,b,c,d) => positive a b c d

def cmul (d : Int) (s t : Int × Int) : Int × Int :=
  (s.1*t.1 - d*s.2*t.2, s.1*t.2 + s.2*t.1)

/-- Three dihedral factors with common ray of squared length d.
The result is a deficit in units of π/6, or 0 for a rejected direction. -/
def defect (d x y z u v w r s t : Int) : Nat :=
  let p := cmul d (cmul d (d*u-x*y,r) (d*v-x*z,s)) (d*w-y*z,t)
  let a := p.1
  let b := p.2
  if d = 1 ∧ a = 0 ∧ b < 0 then 3 else
  if d = 1 ∧ a = 0 ∧ 0 < b then 9 else
  if d ≤ 2 ∧ b = 0 ∧ a < 0 then 6 else
  if d = 3 ∧ a < 0 ∧ b = a then 4 else
  if d = 3 ∧ a < 0 ∧ b = -a then 8 else 0

def deficits (M : Gram) : List Nat :=
  let ⟨a,b,c,d,x,y,z,u,v,w⟩ := M
  let r := root (minor3 a b c x y u)
  let s := root (minor3 a b d x z v)
  let t := root (minor3 a c d y z w)
  let l := root (minor3 b c d u v w)
  [defect a x y z u v w r s t, defect b x u v y z w r s l,
   defect c y u w x z v r t l, defect d z v w x y u s t l]

def winners := candidates.filter fun M => !(deficits M).contains 0

def box : Gram := ⟨1,1,1,1,0,0,0,0,0,0⟩
def simplex : Gram := ⟨1,2,2,2,1,1,1,1,1,1⟩
def prism : Gram := ⟨1,2,3,3,0,1,1,0,0,1⟩

set_option maxHeartbeats 3000000 in
theorem positive_count : candidates.length = 105 := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem classification : winners = [box, simplex, prism] := by decide +kernel

theorem deficit_table : [box, simplex, prism].map deficits =
    [[3,3,3,3],[3,6,6,6],[3,6,4,4]] := by decide +kernel

end CrystalLean.Census
