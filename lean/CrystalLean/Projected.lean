module
public import CrystalLean.Dihedral
@[expose] public section
/-!
Proposition 10.3 with the geometric angular condition, expressed by the
cosines of the projected angles of each of the four rays. Coordinates are
the Gram entries of scaled rays. No hypothesis about a computed list
of angles or a boolean direction test is needed.
-/
set_option autoImplicit false
namespace CrystalLean.Census
open Real
noncomputable section

theorem valid_root {n : ℤ} (h : root n ≠ 0) : 0 < root n ∧ (root n)^2 = n := by
  unfold root at *
  split_ifs at * <;> norm_num at * <;> omega

theorem projection_identity (d b c x y u : ℤ) :
    (d*b-x*x)*(d*c-y*y) - (d*u-x*y)^2 = d * minor3 d b c x y u := by
  unfold minor3
  ring

/-- The cosine formula for projections onto the orthogonal complement
    of the first ray, with the common positive denominator cleared. -/
def Projected (d b c x y u : ℤ) (A : ℝ) : Prop :=
  0 ≤ A ∧ A ≤ π ∧
  ((d*u-x*y:ℤ):ℝ) = √(((d*b-x*x)*(d*c-y*y):ℤ):ℝ) * cos A

theorem projected_polar {d b c x y u : ℤ} {A : ℝ}
    (hd : 0 < d) (hr : root (minor3 d b c x y u) ≠ 0)
    (h : Projected d b c x y u A) :
    Polar d (d*u-x*y,root (minor3 d b c x y u)) A := by
  obtain ⟨hp,hs⟩ := valid_root hr
  have eq := projection_identity d b c x y u
  rw [← hs] at eq
  have h₀ := mul_pos hd (pow_pos hp 2)
  have hpos : 0 < ((d*b-x*x)*(d*c-y*y) : ℤ) := by
    have hh := sq_nonneg (d*u-x*y)
    omega
  let r := √(((d*b-x*x)*(d*c-y*y):ℤ):ℝ)
  have hv : (0:ℝ) < ((d*b-x*x)*(d*c-y*y):ℤ) := by exact_mod_cast hpos
  have pr : 0 < r := sqrt_pos.mpr hv
  obtain ⟨lo,hi,hx⟩ := h
  change ((d*u-x*y:ℤ):ℝ) = r * cos A at hx
  refine ⟨r,pr,hx,?_⟩
  have hh : r^2 - ((d*u-x*y:ℤ):ℝ)^2 =
      (d:ℝ) * (root (minor3 d b c x y u) : ℝ)^2 := by
    rw [show r^2 = _ from sq_sqrt hv.le]
    exact_mod_cast eq
  rw [hx] at hh
  have sinp := sin_nonneg_of_nonneg_of_le_pi lo hi
  have pd : (0:ℝ) < d := by exact_mod_cast hd
  have py : (0:ℝ) < root (minor3 d b c x y u) := by exact_mod_cast hp
  change √(d:ℝ) * (root (minor3 d b c x y u):ℝ) = r * sin A
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,sq_sqrt pd.le,← hh]
  linear_combination -r^2 * sin_sq_add_cos_sq A

def Fan (d b c e x y z u v w : ℤ) : Prop :=
  ∃ A B C : ℝ, Projected d b c x y u A ∧ Projected d b e x z v B ∧
    Projected d c e y z w C ∧ Allowed d (2*π-(A+B+C))

def atRay (d b c e x y z u v w : ℤ) :=
  defect d x y z u v w (root (minor3 d b c x y u))
    (root (minor3 d b e x z v)) (root (minor3 d c e y z w))

theorem fan_passes {d b c e x y z u v w : ℤ} (f : Fan d b c e x y z u v w)
    (h₁ : root (minor3 d b c x y u) ≠ 0)
    (h₂ : root (minor3 d b e x z v) ≠ 0)
    (h₃ : root (minor3 d c e y z w) ≠ 0) : atRay d b c e x y z u v w ≠ 0 := by
  obtain ⟨A,B,C,hA,hB,hC,h⟩ := f
  have hd : 0 < d := by unfold Allowed at h; rcases h with h|h|h|h|h <;> omega
  exact (defect_of_angles (projected_polar hd h₁ hA) (projected_polar hd h₂ hB)
    (projected_polar hd h₃ hC) h).1

/-- N1 as actual axis witnesses, N2 as determinant positivity and
    N3 in radians using the projection formula. The rays are relabelled
    in nondecreasing order of squared length. -/
theorem gram_angles {a b c d x y z u v w : ℤ}
    (sorted : a ≤ b ∧ b ≤ c ∧ c ≤ d)
    (abc : triple a b c x y u) (abd : triple a b d x z v)
    (acd : triple a c d y z w) (bcd : triple b c d u v w)
    (positiveDet : 0 < det4 a b c d x y z u v w)
    (f0 : Fan a b c d x y z u v w)
    (f1 : Fan b a c d x u v y z w)
    (f2 : Fan c a b d y u w x z v)
    (f3 : Fan d a b c z v w x y u) :
    (⟨a,b,c,d,x,y,z,u,v,w⟩ : Gram) = box ∨
    (⟨a,b,c,d,x,y,z,u,v,w⟩ : Gram) = simplex ∨
    (⟨a,b,c,d,x,y,z,u,v,w⟩ : Gram) = prism := by
  apply gram_cases sorted abc abd acd bcd positiveDet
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
  have test0 := fan_passes f0 abc₀ abd₀ acd₀
  have test1 := fan_passes f1 (by rw [e0]; exact abc₀) (by rw [e1]; exact abd₀) bcd₀
  have test2 := fan_passes f2 (by rw [e2]; exact abc₀) (by rw [e3]; exact acd₀) (by rw [e4]; exact bcd₀)
  have test3 := fan_passes f3 (by rw [e5]; exact abd₀) (by rw [e6]; exact acd₀) (by rw [e7]; exact bcd₀)
  unfold atRay at test0 test1 test2 test3
  rw [e0,e1] at test1
  rw [e2,e3,e4] at test2
  rw [e5,e6,e7] at test3
  simp [deficits,Ne.symm test0,Ne.symm test1,Ne.symm test2,Ne.symm test3]

end
end CrystalLean.Census
