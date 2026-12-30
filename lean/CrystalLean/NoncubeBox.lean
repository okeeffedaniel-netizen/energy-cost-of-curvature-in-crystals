module
public import CrystalLean.CubeRatio

@[expose] public section
/-! # Noncubic boxes arbitrarily close to the optimal ratio -/

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.Polytope
open Shell Ratios Filter Topology

/-- Lengthening one side of the unit cube gives a strictly suboptimal
ratio that remains above any prescribed value below the maximum. -/
theorem noncube_box {r : ℝ} (hr : r < 1/16) :
    ∃ l : Fin 4 → ℝ, (∀ i, 0 < l i) ∧ r < volumeRatio (BoxGraph.brick l) ∧
      volumeRatio (BoxGraph.brick l) < 1/16 := by
  have h₁ : (0 : ℝ) < 1 := one_pos
  have he := (box_optimum h₁ h₁ h₁ h₁).2.mpr ⟨rfl,rfl,rfl⟩
  have hc : ContinuousAt (fun t : ℝ => boxRatio t 1 1 1) 1 := by
    unfold boxRatio eta boxArea
    fun_prop (disch := norm_num)
  have hnear : ∀ᶠ t in 𝓝[>] (1:ℝ), r < boxRatio t 1 1 1 :=
    hc.continuousWithinAt.eventually (lt_mem_nhds (hr.trans_eq he.symm))
  obtain ⟨t,ht,hr'⟩ :=
    ((show ∀ᶠ t in 𝓝[>] (1:ℝ), 1 < t from self_mem_nhdsWithin).and hnear).exists
  have hp := h₁.trans ht
  have hl : ∀ i : Fin 4, 0 < (![t,1,1,1] : Fin 4 → ℝ) i := by
    intro i
    fin_cases i <;> simp [hp]
  refine ⟨![t,1,1,1],hl,?_⟩
  rw [brick_ratio hl]
  obtain ⟨hu,heq⟩ := box_optimum hp h₁ h₁ h₁
  exact ⟨hr',hu.lt_of_ne (fun h => ht.ne' (heq.mp h).1)⟩

end CrystalLean.Classification.Polytope
end
