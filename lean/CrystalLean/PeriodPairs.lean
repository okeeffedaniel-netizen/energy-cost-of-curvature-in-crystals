module
public import CrystalLean.PeriodPoisson
public import CrystalLean.PeriodSeries
@[expose] public section
/-! §49.1. The term with the same label and zero translation is removed
before any integration in the Gaussian parameter. The cell representatives
are required to be distinct modulo the periods in the mixture argument. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Planar
open MeasureTheory Real CrystalLean.Lattices CrystalLean.Poisson
open scoped SchwartzMap FourierTransform RealInnerProductSpace

open CrystalLean.Gaussian

variable {m : ℕ} {v : ℝ} (A : Change) (X : Fin m → Plane)

def density := height * (m:ℝ) / periodArea A

def separated : Prop := ∀ (i j : Fin m) (k : Index),
  X i - X j + A (primalSite k) = 0 → i = j ∧ k = 0

def distance (i j : Fin m) (k : Index) := ‖X i - X j + A (primalSite k)‖

def pairTerm (Φ : ℝ → ℝ) (i j : Fin m) (k : Index) :=
  if i = j ∧ k = 0 then 0 else Φ (distance A X i j k)

def pairSum (Φ : ℝ → ℝ) (i j : Fin m) := ∑' k, pairTerm A X Φ i j k
def periodRow (Φ : ℝ → ℝ) (i : Fin m) := ∑ j, pairSum A X Φ i j
def periodEnergy (Φ : ℝ → ℝ) := ∑ i, periodRow A X Φ i
def gauss (v t : ℝ) := kernel t v

theorem distinct_distance (h : separated A X) {i j : Fin m} {k : Index}
    (hk : ¬(i = j ∧ k = 0)) : 0 < distance A X i j k :=
  norm_pos_iff.mpr (fun he => hk (h i j k he))

theorem gaussian_remove (hv : 0 < v) (i j : Fin m) :
    periodicSum (fun z => gauss v ‖z‖) A (X i - X j) =
      pairSum A X (gauss v) i j + if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    have he := (summable_gaussian_shift hv A (X i - X i)).tsum_eq_add_tsum_ite 0
    rw [add_comm] at he
    simpa only [periodicSum,pairSum,pairTerm,distance,gauss,kernel,eq_self_iff_true,
      true_and,ite_true,primalSite_zero,map_zero,sub_self,zero_add,norm_zero,
      ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,Real.exp_zero] using he
  · simp [periodicSum,pairSum,pairTerm,distance,hij]

theorem sum_remove (hv : 0 < v) :
    (∑ i, ∑ j, periodicSum (fun z => gauss v ‖z‖) A (X i - X j)) =
      periodEnergy A X (gauss v) + m := by
  simp_rw [gaussian_remove A X hv,Finset.sum_add_distrib]
  simp [periodEnergy,periodRow]

theorem minorant_pair {F : 𝓢(Plane, ℝ)} (hv : 0 < v)
    (h : Minorant primalLattice v F) (i j : Fin m) :
    periodicSum F A (X i - X j) ≤ pairSum A X (gauss v) i j +
      (if i = j then F 0 else 0) := by
  let c (k : Index) := if i = j ∧ k = 0 then 1-F 0 else 0
  have hc : Summable c := summable_of_ne_finset_zero (s := {0}) (by
    intro k hk; simp only [Finset.mem_singleton] at hk; simp [c,hk])
  have hb (k : Index) : F (X i - X j + A (primalSite k)) + c k ≤
      Real.exp (-v * ‖X i - X j + A (primalSite k)‖^2) := by
    by_cases he : i = j ∧ k = 0
    · obtain ⟨rfl,rfl⟩ := he
      simp [c]
    · simpa only [c,ite_eq_right he,add_zero] using h.2.1 (X i - X j + A (primalSite k))
  have hs := shift_summable F A (X i - X j)
  have hu := (hs.add hc).tsum_le_tsum hb (summable_gaussian_shift hv A (X i - X j))
  rw [hs.tsum_add hc] at hu
  change periodicSum F A (X i - X j) + (∑' k, c k) ≤
    periodicSum (fun z => gauss v ‖z‖) A (X i - X j) at hu
  rw [gaussian_remove A X hv] at hu
  by_cases hij : i = j
  · simp [c,hij] at hu ⊢
    linarith
  · simpa [c,hij] using hu

theorem gaussian_periodic (gm : GM) (hv : 0 < v) :
    (m:ℝ) * (theta v - 1 + (density (m := m) A - 1)*slope v) ≤
      periodEnergy A X (gauss v) := by
  obtain ⟨F,h⟩ := gm v hv
  have hb := structure_bound F X A h.2.2.1
  have hu : (∑ i, ∑ j, periodicSum F A (X i - X j)) ≤
      periodEnergy A X (gauss v) + (m:ℝ)*F 0 := by
    refine (Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => minorant_pair A X hv h i j).trans_eq ?_
    simp [Finset.sum_add_distrib,periodEnergy,periodRow]
  have hi := hb.trans (mul_le_mul_of_nonneg_left hu (periodArea_pos A).le)
  have hs : (ft F 0).re / height - F 0 = theta v - 1 := h.sharp hv
  rw [← hs,← h.slope hv,density]
  have ha := periodArea_pos A
  have hd := height_pos
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hi hd.le,hi]

end CrystalLean.Planar
end
