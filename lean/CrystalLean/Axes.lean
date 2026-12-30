module

public import CrystalLean.Census

@[expose] public section
/-!
§10.3. Cross-check the signature test used to prune the census.
All ordered triples of nonzero ternary vectors are considered in sound.
For completeness, witnesses are searched with the first axis in standard
position. This restriction makes the search smaller without weakening a
successful existential test. The geometry of a compatible polytope is not an
input to this calculation.
-/
set_option autoImplicit false
namespace CrystalLean.Census
abbrev Axis := Int × Int × Int
def axes : List Axis :=
  [-1,0,1].flatMap fun i : Int =>
  [-1,0,1].flatMap fun j : Int =>
  [-1,0,1].flatMap fun k : Int =>
  if i = 0 ∧ j = 0 ∧ k = 0 then [] else [(i,j,k)]
def dot (a b : Axis) := a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2
def det (a b c : Axis) :=
  a.1*(b.2.1*c.2.2-b.2.2*c.2.1) - a.2.1*(b.1*c.2.2-b.2.2*c.1) +
  a.2.2*(b.1*c.2.1-b.2.1*c.1)
def allowed (a b c x y z : Int) : Bool :=
  (dots a b).contains x && (dots a c).contains y && (dots b c).contains z &&
    root (minor3 a b c x y z) != 0
def soundAt (u v w : Axis) : Bool :=
  let a := dot u u
  let b := dot v v
  let c := dot w w
  let x := dot u v
  let y := dot u w
  let z := dot v w
  let h := det u v w
  h == 0 || (allowed a b c x y z && root (minor3 a b c x y z) == h.natAbs)
def first (a : Int) : Axis := if a = 1 then (1,0,0) else if a = 2 then (1,1,0) else (1,1,1)
def realizes (a b c x y z : Int) : Bool :=
  let u := first a
  axes.contains u && dot u u == a && axes.any fun v =>
    dot v v == b && dot u v == x && axes.any fun w =>
      dot w w == c && dot u w == y && dot v w == z && det u v w != 0
abbrev Triple := Int × Int × Int × Int × Int × Int
def signatures : List Triple :=
  [1,2,3].flatMap fun a : Int =>
  [1,2,3].flatMap fun b : Int =>
  [1,2,3].flatMap fun c : Int =>
  (dots a b).flatMap fun x =>
  (dots a c).flatMap fun y =>
  (dots b c).flatMap fun z =>
    if root (minor3 a b c x y z) = 0 then [] else [(a,b,c,x,y,z)]

theorem axis_count : axes.length = 26 := by decide +kernel
set_option maxHeartbeats 5000000 in
theorem sound : (axes.all fun u => axes.all fun v => axes.all fun w => soundAt u v w) = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem realized : (signatures.all fun (a,b,c,x,y,z) => realizes a b c x y z) = true := by
  decide +kernel

theorem signature_count : signatures.length = 240 := by decide +kernel

theorem independent_test {u v w : Axis} (hu : u ∈ axes) (hv : v ∈ axes) (hw : w ∈ axes)
    (h : det u v w ≠ 0) :
    allowed (dot u u) (dot v v) (dot w w) (dot u v) (dot u w) (dot v w) = true := by
  have hh : soundAt u v w = true := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp sound u hu) v hv) w hw
  simp [soundAt,h] at hh
  exact hh.1
end CrystalLean.Census
