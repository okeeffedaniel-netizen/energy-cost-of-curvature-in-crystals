module
public import CrystalLean.CubeMeasure
public import CrystalLean.CubeFiber
@[expose] public section
/-! # Normalised three-dimensional Hausdorff measure in Euclidean three-space -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

open Steiner

theorem isodiametric_three (S : Set W3) (hc : IsCompact S) :
    volume S ≤ volume (closedBall (0:W3) (diam S/2)) := by
  have h₀ := symm_compact 0 hc
  have h₁ := symm_compact 1 h₀
  exact (symm_volume 0 hc).trans ((symm_volume 1 h₀).trans
    ((symm_volume 2 h₁).trans (measure_mono (symm_ball hc))))

theorem hausdorff3_eq_volume (S : Set W3) :
    ENNReal.ofReal (Real.pi/6) * (μH[3] : Measure W3) S = volume S :=
  measure_of_diameter_bound isodiametric_three S

end CrystalLean.Shell
end
