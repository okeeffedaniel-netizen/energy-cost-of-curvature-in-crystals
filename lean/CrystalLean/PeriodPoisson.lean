module
public import CrystalLean.ShiftedPoisson
public import CrystalLean.StructureFactor
public import CrystalLean.ThetaVariation
@[expose] public section
/-! §49.1. From ordered pairs to the reciprocal lattice. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Planar
open MeasureTheory Real CrystalLean.Lattices CrystalLean.Poisson
open scoped SchwartzMap FourierTransform RealInnerProductSpace

variable {m : ℕ} {v : ℝ} {F : 𝓢(Plane, ℝ)}

theorem structure_bound (F : 𝓢(Plane, ℝ)) (X : Fin m → Plane) (A : Change)
    (hn : ∀ w, ∃ r : ℝ, 0 ≤ r ∧ ft F w = (r : ℂ)) :
    (m:ℝ)^2 * (ft F 0).re ≤
      periodArea A * ∑ i, ∑ j, periodicSum F A (X i - X j) := by
  have hs := structure_factor F X (frequency A) (frequency_zero A) hn
    (summable_dual F (periodDual A))
  simp_rw [← shift_poisson,← Finset.mul_sum,← Complex.ofReal_sum,← Complex.ofReal_mul,
    Complex.ofReal_re] at hs
  exact hs

theorem scaled_sum {x : ℝ} (hx : 0 < x) (hv : 0 < v)
    (h : Minorant primalLattice v F) :
    periodicSum F (scale (Real.sqrt x) (Real.sqrt_pos.mpr hx)) 0 - F 0 ≤ theta (v/x) - 1 := by
  let D := scale (Real.sqrt x) (Real.sqrt_pos.mpr hx)
  have he (i : Index) :
      Real.exp (-v * ‖(0:Plane) + D (primalSite i)‖^2) =
        Real.exp (-(v/x) * ‖primalSite i‖^2) := by
    rw [zero_add]
    change Real.exp (-v * ‖(Real.sqrt x)⁻¹ • primalSite i‖^2) = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),mul_pow,inv_pow,Real.sq_sqrt hx.le]
    congr 1
    field_simp
  let c : Index → ℝ := fun i => if i = 0 then 1-F 0 else 0
  have hc : Summable c := summable_of_ne_finset_zero (s := {0}) (by
    intro i hi; simp only [Finset.mem_singleton] at hi; simp [c,hi])
  have hb (i : Index) : F (0 + D (primalSite i)) + c i ≤
      Real.exp (-(v/x) * ‖primalSite i‖^2) := by
    by_cases hi : i = 0
    · simp [hi,c]
    · simpa only [c,ite_eq_right hi,add_zero] using (h.2.1 _).trans_eq (he i)
  have ht := (shift_summable F D 0).add hc
  have hu := ht.tsum_le_tsum hb (summable_primal_gaussian (div_pos hv hx))
  rw [(shift_summable F D 0).tsum_add hc,show (∑' i, c i) = 1-F 0 by simp [c]] at hu
  change periodicSum F D 0 + (1-F 0) ≤ theta (v/x) at hu
  change periodicSum F D 0 - F 0 ≤ _
  linarith

theorem Minorant.slope (hv : 0 < v) (h : Minorant primalLattice v F) :
    (ft F 0).re / height = Planar.slope v := by
  apply slope_eq hv
  intro x hx
  have hu := shift_origin_bound F (scale (Real.sqrt x) (Real.sqrt_pos.mpr hx)) h.2.2.1
  rw [periodArea_scale hx,div_mul_eq_mul_div,le_div_iff₀ hx] at hu
  have he : (ft F 0).re / height - F 0 = theta v - 1 := h.sharp hv
  refine le_trans ?_ (scaled_sum hx hv h)
  rw [← he, show (ft F 0).re / height - F 0 + (x-1) * ((ft F 0).re / height) =
    (ft F 0).re * x / height - F 0 by ring]
  gcongr
  rw [div_le_iff₀ height_pos,mul_comm _ height]
  exact hu

end CrystalLean.Planar
end
