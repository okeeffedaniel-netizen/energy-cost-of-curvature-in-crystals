module
public import CrystalLean.PeriodicComparison
@[expose] public section
/-! Geometric form of Lemma 49.1. A period basis is arbitrary. Each translate
is counted once, and the puncture removes exactly the site being evaluated. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Planar
open MeasureTheory Real CrystalLean.Lattices CrystalLean.Poisson
open scoped SchwartzMap FourierTransform RealInnerProductSpace

open CrystalLean.Gaussian CrystalLean.ProfileVariation Set
variable {μ : Measure ℝ} {p : ℝ} {m : ℕ} (A : Change) (X : Fin m → Plane)

theorem all_period_bases (b : Module.Basis (Fin 2) ℝ Plane) :
    ∃ L : Change, periodBasis L = b := by
  let L := (contactBasis.equiv b (Equiv.refl _)).toContinuousLinearEquiv
  refine ⟨L,?_⟩
  ext i : 1
  exact contactBasis.equiv_apply i b (Equiv.refl _)

def arrangement : Set Plane := {z | ∃ i, z - X i ∈ periods A}

def minusPeriod (k : Index) : periods A :=
  ⟨-A (primalSite k),(periods A).neg_mem ((period_mem A _).mpr ⟨k,rfl⟩)⟩

def label (jk : Fin m × Index) : arrangement A X :=
  ⟨periodicPoint A X jk.1 (minusPeriod A jk.2),
    ⟨jk.1, by rw [periodicPoint, add_sub_cancel_right]; exact (minusPeriod A jk.2).property⟩⟩

theorem label_bijective (hs : separated A X) : Function.Bijective (label A X) := by
  constructor
  · rintro ⟨i,k⟩ ⟨j,l⟩ he
    obtain ⟨hij,hkl⟩ := periodic_distinct A X hs i j (minusPeriod A k) (minusPeriod A l)
      (congrArg Subtype.val he)
    exact Prod.ext hij (primalSite_injective (A.injective (neg_injective
      (congrArg Subtype.val hkl))))
  · rintro ⟨z,i,hz⟩
    obtain ⟨k,hk⟩ := (period_mem A _).mp ((periods A).neg_mem hz)
    refine ⟨(i,k),Subtype.ext ?_⟩
    change -A (primalSite k) + X i = z
    rw [hk,neg_neg,sub_add_cancel]

theorem label_eq (hs : separated A X) (i j : Fin m) (k : Index) :
    (label A X (j,k)).val = X i ↔ i = j ∧ k = 0 := by
  change -A (primalSite k) + X j = X i ↔ _
  constructor
  · intro he
    apply hs i j k
    rw [← he]
    abel
  · rintro ⟨rfl,rfl⟩
    simp

theorem geometric_cell (i : Fin m) :
    periodCell A X i = {x | ∀ z ∈ arrangement A X, dist x (X i) ≤ dist x z} := by
  ext x
  constructor
  · rintro h z ⟨j,hj⟩
    have h' := h j ⟨_,hj⟩
    simpa [periodicPoint] using h'
  · intro h j g
    simpa only [periodicPoint,Submodule.coe_zero,zero_add] using
      h (periodicPoint A X j g) ⟨j, by rw [periodicPoint,add_sub_cancel_right]; exact g.property⟩

theorem geometric_row (h : Profile μ p) (hs : separated A X) (i : Fin m) :
    (∑' z : {z : arrangement A X // z.val ≠ X i}, profile μ (dist (X i) z.val.val)) =
      periodRow A X (profile μ) i := by
  classical
  let E := Equiv.ofBijective (label A X) (label_bijective A X hs)
  let D : Set (arrangement A X) := {z | z.val ≠ X i}
  let f (z : arrangement A X) := profile μ (dist (X i) z.val)
  let t (jk : Fin m × Index) := pairTerm A X (profile μ) i jk.1 jk.2
  have he (jk : Fin m × Index) : D.indicator f (E jk) = t jk := by
    rcases jk with ⟨j,k⟩
    rw [Set.indicator_apply]
    change (if (label A X (j,k)).val ≠ X i then f (label A X (j,k)) else 0) =
      pairTerm A X (profile μ) i j k
    have hd : dist (X i) (label A X (j,k)).val = distance A X i j k := by
      rw [dist_eq_norm]
      change ‖X i - (-A (primalSite k) + X j)‖ = _
      rw [show X i - (-A (primalSite k) + X j) = X i - X j + A (primalSite k) by abel]
      rfl
    simp only [ne_eq,label_eq A X hs,f,hd,pairTerm,ite_not]
  have ht : Summable t := by
    apply (summable_prod_of_nonneg _).mpr
    · exact ⟨fun j => mixture_pair_summable A X h i j,(hasSum_fintype _).summable⟩
    · rintro ⟨j,k⟩
      change 0 ≤ pairTerm A X (profile μ) i j k
      unfold pairTerm
      split
      · exact le_rfl
      · exact nonnegative μ _
  change (∑' z : D, f z.val) = _
  rw [tsum_subtype,← E.tsum_eq]
  simp_rw [he]
  rw [ht.tsum_prod,tsum_fintype]
  rfl

def siteValue (Φ : ℝ → ℝ) (i : Fin m) := PlanarUnits.localEnergy Φ
  (∑' z : {z : arrangement A X // z.val ≠ X i}, Φ (dist (X i) z.val.val))
  (volume.real {x | ∀ z ∈ arrangement A X, dist x (X i) ≤ dist x z})

theorem lemma49_1 (gm : GM) (h : Profile μ p) (hm : 0 < m) (hs : separated A X) :
    let P := pressure (deriv (profile μ))
    let a := ZLattice.covolume (periods A)
    let x := height * (m:ℝ) / a
    P * a * (x-1)^2 ≤ ∑ i, siteValue A X (profile μ) i ∧
    0 ≤ P * a * (x-1)^2 := by
  simp only [period_covolume,siteValue,geometric_row A X h hs,← geometric_cell A X]
  exact periodic_comparison A X gm h hm hs

end CrystalLean.Planar
end
