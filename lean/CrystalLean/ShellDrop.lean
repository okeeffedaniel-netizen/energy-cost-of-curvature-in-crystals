module

public import CrystalLean.CubeHausdorff

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell

/-- Projection onto the two coordinates other than i. -/
def dropAxis (i : Fin 3) (x : W3) : Fin 2 → ℝ := fun j => x (i.succAbove j)

theorem continuous_dropAxis (i : Fin 3) : Continuous (dropAxis i) :=
  continuous_pi fun j => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) (i.succAbove j)

end CrystalLean.Shell
end
