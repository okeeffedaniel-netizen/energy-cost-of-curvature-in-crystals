module
public import CrystalLean.GramMetric
public import CrystalLean.FanMetric
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace
open Set

open CrystalLean.Census Real
namespace SimpleVertex

def defects (r : Fin 4 → E) : Fin 4 → ℝ :=
  ![rayDeficit (r 0) (r 1) (r 2) (r 3),
    rayDeficit (r 1) (r 0) (r 2) (r 3),
    rayDeficit (r 2) (r 0) (r 1) (r 3),
    rayDeficit (r 3) (r 0) (r 1) (r 2)]

def ticks (M : Gram) : Fin 4 → ℕ :=
  ![atRay M.a M.b M.c M.d M.x M.y M.z M.u M.v M.w,
    atRay M.b M.a M.c M.d M.x M.u M.v M.y M.z M.w,
    atRay M.c M.a M.b M.d M.y M.u M.w M.x M.z M.v,
    atRay M.d M.a M.b M.c M.z M.v M.w M.x M.y M.u]

def Form (M : Gram) := M = box ∨ M = simplex ∨ M = prism

/-- The independent rays, actual facet coordinates and allowed deficits
suffice. The determinant sign and the integer tests are conclusions. -/
theorem recognize {M : Gram} {r : Fin 4 → E} (h : Realizes M r)
    (hi : LinearIndependent ℝ r) (ax : AxisData M)
    (hd : ∀ i, Allowed (entries M i i) (defects r i)) :
    Form M ∧ ∀ i, (ticks M i : ℝ) * (π/6) = defects r i := by
  have pos := det_pos h hi
  obtain ⟨a,b,c,d,x,y,z,u,v,w⟩ := M
  obtain ⟨sorted,abc,abd,acd,bcd⟩ := ax
  have f0 := @fan_metric (r 0) (r 1) (r 2) (r 3) a b c d x y z u v w
    (h 0 0) (h 1 1) (h 2 2) (h 3 3) (h 0 1) (h 0 2) (h 0 3) (h 1 2) (h 1 3) (h 2 3) (hd 0)
  have f1 := @fan_metric (r 1) (r 0) (r 2) (r 3) b a c d x u v y z w
    (h 1 1) (h 0 0) (h 2 2) (h 3 3) (h 1 0) (h 1 2) (h 1 3) (h 0 2) (h 0 3) (h 2 3) (hd 1)
  have f2 := @fan_metric (r 2) (r 0) (r 1) (r 3) c a b d y u w x z v
    (h 2 2) (h 0 0) (h 1 1) (h 3 3) (h 2 0) (h 2 1) (h 2 3) (h 0 1) (h 0 3) (h 1 3) (hd 2)
  have f3 := @fan_metric (r 3) (r 0) (r 1) (r 2) d a b c z v w x y u
    (h 3 3) (h 0 0) (h 1 1) (h 2 2) (h 3 0) (h 3 1) (h 3 2) (h 0 1) (h 0 2) (h 1 2) (hd 3)
  refine ⟨gram_angles sorted abc abd acd bcd pos f0.1 f1.1 f2.1 f3.1, ?_⟩
  have abc₀ := abc.prune.2.2.2.2.2.2
  have abd₀ := abd.prune.2.2.2.2.2.2
  have acd₀ := acd.prune.2.2.2.2.2.2
  have bcd₀ := bcd.prune.2.2.2.2.2.2
  have e0 : minor3 b a c x u y = minor3 a b c x y u := by unfold minor3; ring
  have e1 : minor3 b a d x v z = minor3 a b d x z v := by unfold minor3; ring
  have e2 : minor3 c a b y u x = minor3 a b c x y u := by unfold minor3; ring
  have e3 : minor3 c a d y w z = minor3 a c d y z w := by unfold minor3; ring
  have e4 : minor3 c b d u w v = minor3 b c d u v w := by unfold minor3; ring
  have e5 : minor3 d a b z v x = minor3 a b d x z v := by unfold minor3; ring
  have e6 : minor3 d a c z w y = minor3 a c d y z w := by unfold minor3; ring
  have e7 : minor3 d b c v w u = minor3 b c d u v w := by unfold minor3; ring
  have test0 := f0.2 abc₀ abd₀ acd₀
  have test1 := f1.2 (by rw [e0]; exact abc₀) (by rw [e1]; exact abd₀) bcd₀
  have test2 := f2.2 (by rw [e2]; exact abc₀) (by rw [e3]; exact acd₀) (by rw [e4]; exact bcd₀)
  have test3 := f3.2 (by rw [e5]; exact abd₀) (by rw [e6]; exact acd₀) (by rw [e7]; exact bcd₀)
  intro i
  fin_cases i
  · exact test0
  · exact test1
  · exact test2
  · exact test3

end SimpleVertex

end CrystalLean.Classification
end

