module
public import CrystalLean.CubeHausdorff
@[expose] public section
/-! Midpoint symmetrisation in one coordinate of a three-dimensional set.
Each one-dimensional fibre is replaced by half of its difference set. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace Steiner

def symm (i : Fin 3) (S : Set W3) : Set W3 :=
  {z | ∃ x ∈ S, ∃ y ∈ S, z i = (x i - y i)/2 ∧ ∀ j, j ≠ i → z j = x j ∧ z j = y j}

end Steiner

end CrystalLean.Shell
end
