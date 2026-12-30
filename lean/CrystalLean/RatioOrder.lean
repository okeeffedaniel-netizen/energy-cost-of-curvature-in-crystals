module
public import CrystalLean.Ratios

@[expose] public section
/-! # Strict separation of the simplex and optimal prism ratios -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Ratios

theorem simplex_below_prism : (1 : ℝ)/24 < prismMax := by
  have hs : Real.sqrt 2 < 3 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [prismMax, lt_div_iff₀ (by positivity)]
  exact lt_trans (b := 1) (by linarith) (Real.one_lt_rpow (by norm_num) (by norm_num))

end CrystalLean.Ratios
end
