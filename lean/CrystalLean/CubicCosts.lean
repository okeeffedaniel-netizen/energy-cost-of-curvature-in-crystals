module
public import CrystalLean.GramCases
@[expose] public section

set_option autoImplicit false
namespace CrystalLean.Census

/-! # Integer certificate for a weighted cubic triangle
For a projected cosine p / √d, record the acute angle by its image
under the rational linear functional sending π to 180 and α to 52.
The cosine identities justifying these values are proved separately.
A negative numerator selects the supplementary angle. -/

def weight (a : Int) : Int := if a = 1 then 9 else if a = 2 then 6 else 8

theorem weight_pos (a : Int) : 0 < weight a := by
  unfold weight
  split <;> first | decide | split <;> decide

namespace Cubic

def acute (p d : Int) : Int :=
  if p = 0 then 90
  else if 2*p*p = d then 45
  else if 4*p*p = 3*d then 30
  else if 4*p*p = d then 60
  else if 3*p*p = d then 52
  else if 3*p*p = 2*d then 38
  else if 9*p*p = d then 76
  else 14

abbrev Valid (p d a : Int) : Prop :=
  0 < d ∧ ((a = 90 ∧ p = 0) ∨
    (a = 45 ∧ 2*p*p = d) ∨
    (a = 30 ∧ 4*p*p = 3*d) ∨
    (a = 60 ∧ 4*p*p = d) ∨
    (a = 52 ∧ 3*p*p = d) ∨
    (a = 38 ∧ 3*p*p = 2*d) ∨
    (a = 76 ∧ 9*p*p = d) ∨
    (a = 14 ∧ 9*p*p = 8*d))

def degrees (p d : Int) : Int :=
  if p < 0 then 180 - acute p d else acute p d

def corner (a b c x y z : Int) : Int :=
  degrees (a*z-x*y) ((a*b-x*x)*(a*c-y*y))

abbrev Certified (a b c x y z : Int) : Prop :=
  let p := a*z-x*y
  let d := (a*b-x*x)*(a*c-y*y)
  Valid p d (acute p d)

abbrev Extremal (a b c x y z A B C : Int) : Prop :=
  a ≠ 2 ∧ b ≠ 2 ∧ c ≠ 2 ∧
    x = (if a = 1 ∧ b = 1 then 0 else 1) ∧
    y = (if a = 1 ∧ c = 1 then 0 else 1) ∧
    z = (if b = 1 ∧ c = 1 then 0 else 1) ∧ A + B + C = 210

abbrev Estimate (a b c x y z A B C : Int) : Prop :=
  let left := 25 * (weight a * weight b * weight c)
  let right := A * weight b * weight c + B * weight a * weight c + C * weight a * weight b
  left ≤ right ∧ (right = left → Extremal a b c x y z A B C)

abbrev Certificate (a b c x y z : Int) : Prop :=
  Certified a b c x y z ∧ Certified b a c x z y ∧ Certified c a b y z x ∧
    Estimate a b c x y z (corner a b c x y z) (corner b a c x z y) (corner c a b y z x)

instance validDec (p d t : Int) : Decidable (Valid p d t) := by
  unfold Valid
  infer_instance

instance certifiedDec (a b c x y z : Int) : Decidable (Certified a b c x y z) := by
  unfold Certified
  dsimp only
  infer_instance

instance extremalDec (a b c x y z A B C : Int) : Decidable (Extremal a b c x y z A B C) := by
  unfold Extremal
  infer_instance

instance estimateDec (a b c x y z A B C : Int) : Decidable (Estimate a b c x y z A B C) := by
  unfold Estimate
  dsimp only
  infer_instance

instance certificateDec (a b c x y z : Int) : Decidable (Certificate a b c x y z) := by
  unfold Certificate
  infer_instance

set_option maxHeartbeats 5000000 in
theorem checked :
    (signatures.all fun (a,b,c,x,y,z) => decide (Certificate a b c x y z)) = true := by
  decide +kernel

theorem triple_mem {a b c x y z : Int} (h : triple a b c x y z) : (a,b,c,x,y,z) ∈ signatures := by
  obtain ⟨ha,hb,hc,hx,hy,hz,hr⟩ := h.prune
  have hm : (a,b,c,x,y,z) ∈ signatures := by
    unfold signatures
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,List.mem_flatMap.mpr
      ⟨c,hc,List.mem_flatMap.mpr ⟨x,hx,List.mem_flatMap.mpr ⟨y,hy,List.mem_flatMap.mpr
        ⟨z,hz,by simp [hr]⟩⟩⟩⟩⟩⟩
  exact hm

theorem certify {a b c x y z : Int} (h : triple a b c x y z) : Certificate a b c x y z := by
  have ht := List.all_eq_true.mp checked (a,b,c,x,y,z) (triple_mem h)
  change decide (Certificate a b c x y z) = true at ht
  exact of_decide_eq_true ht

end Cubic
end CrystalLean.Census
