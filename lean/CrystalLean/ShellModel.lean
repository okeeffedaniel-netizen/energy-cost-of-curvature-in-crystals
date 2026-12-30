module
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
@[expose] public section
/-! Shells for §22.4. The normalisation for three-dimensional Hausdorff
measure is the volume of a Euclidean three-ball of diameter one. Mathlib
uses diameter cubed without that coefficient in its covering definition. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

abbrev V := EuclideanSpace ℝ (Fin 4)
abbrev Body := TopologicalSpace.NonemptyCompacts V

def surface (K : Set V) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.pi/6) * (μH[3] : Measure V) (frontier K)

/-- Compactness and nonemptiness are bundled in Body. When v is positive,
the volume constraint and convexity imply nonempty interior. -/
def admissible (A v : ℝ) (K : Body) : Prop :=
  Convex ℝ (K : Set V) ∧ ENNReal.ofReal v ≤ volume (K : Set V) ∧
    surface (K : Set V) = ENNReal.ofReal A

def normalized (A v : ℝ) : Set Body :=
  {K | admissible A v K ∧ (0:V) ∈ (K : Set V)}

end CrystalLean.Shell
end
