module
public import CrystalLean.PrismCoordinates
public import CrystalLean.PrismTriads

@[expose] public section

/-! # Six isometric parametrizations of the disphenoid prism

The four lateral facets use the same triangle times an interval, and
the two end facets are translates of the base. -/

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification.PrismModelHull
open Set PrismTriads
open scoped RealInnerProductSpace

def embed (L : ℝ) (i : Fin 6) (x : EuclideanSpace ℝ (Fin 3)) : E :=
  let u := x 0 / Real.sqrt 2
  let y := x 1
  let t := x 2
  WithLp.toLp 2 (![![u,u,y,t], ![u,-u,y,t],
    ![1/2-u,y-1/2,1/2+u,t], ![1/2-u,y-1/2,1/2-u,t],
    ![x 0,y,t,0], ![x 0,y,t,L]] i)

def parameter (L : ℝ) (i : Fin 6) : Set (EuclideanSpace ℝ (Fin 3)) :=
  if i.val < 4 then side L else base

set_option maxHeartbeats 600000 in
theorem embed_isometry (L : ℝ) (i : Fin 6) : Isometry (embed L i) := by
  rw [isometry_iff_dist_eq]
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (show (2:ℕ) ≠ 0 by decide)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [PiLp.inner_apply,Fin.sum_univ_four,Fin.sum_univ_three]
  fin_cases i <;> simp [embed] <;> field_simp <;> ring_nf <;> simp [hs] <;> ring

set_option maxHeartbeats 600000 in
private theorem embed_mem {L : ℝ} (hL : 0 ≤ L) (i : Fin 6)
    (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ parameter L i) :
    embed L i x ∈ region L ∧ ⟪normal i,embed L i x⟫ = offset L i := by
  constructor
  · by_cases hi : i.val < 4
    · rw [parameter,ite_eq_left hi] at hx
      obtain ⟨ha,hb,hc,hd⟩ := hx
      have hp : 0 ≤ x 0 / Real.sqrt 2 := by positivity
      obtain ⟨hd,he⟩ := hd
      fin_cases i <;> norm_num at hi <;> simp [embed,region,abs_le] <;>
        repeat' first | constructor | linarith
    · rw [parameter,ite_eq_right hi] at hx
      obtain ⟨ha,hb,hc⟩ := hx
      fin_cases i <;> norm_num at hi <;> simp [embed,region,ha,hb,hc,hL]
  · symm
    rw [← sub_eq_zero,slack]
    fin_cases i <;> simp [embed]
    right
    ring

set_option maxHeartbeats 850000 in
private theorem embed_surj {L : ℝ} (i : Fin 6) {x : E} (hx : x ∈ region L)
    (he : ⟪normal i,x⟫ = offset L i) :
    x ∈ embed L i '' parameter L i := by
  obtain ⟨ha,hb,hc,hd⟩ := hx
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
  have hk : k ≠ 0 := by unfold k; positivity
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have ho := slack L x i
  rw [he,sub_self,eq_comm] at ho
  by_cases hi : i.val < 4
  · rw [parameter,ite_eq_left hi]
    by_cases hi' : i.val < 2
    · refine ⟨WithLp.toLp 2 ![x 0 * Real.sqrt 2,x 2,x 3],?_,?_⟩
      · simpa [side,hs] using
          (show 0 ≤ x 0 * Real.sqrt 2 ∧ x 0 ≤ x 2 ∧ x 0 ≤ 1 - x 2 ∧ x 3 ∈ Icc 0 L from
            ⟨mul_nonneg ((abs_nonneg _).trans ha) (by positivity),hb,hc,hd⟩)
      · fin_cases i <;> norm_num at hi' <;> simp [hk] at ho <;>
          ext j <;> fin_cases j <;> simp [embed,hs] <;> linarith
    · refine ⟨WithLp.toLp 2 ![(1/2-x 0)*Real.sqrt 2,x 1+1/2,x 3],?_,?_⟩
      · have hm : 0 ≤ (1/2-x 0)*Real.sqrt 2 := mul_nonneg (by linarith) (by positivity)
        simp only [side,mem_ofPred_eq,Matrix.cons_val_zero,Matrix.cons_val_one,
          Matrix.cons_val,mul_div_cancel_right₀ _ hs]
        exact ⟨hm,by linarith,by linarith,hd⟩
      · fin_cases i <;> norm_num at hi <;> norm_num at hi' <;> simp [hk] at ho <;>
          ext j <;> fin_cases j <;> simp [embed,hs] <;> linarith
  · rw [parameter,ite_eq_right hi]
    refine ⟨WithLp.toLp 2 ![x 0,x 1,x 2], ⟨ha,hb,hc⟩,?_⟩
    fin_cases i <;> norm_num at hi <;> simp at ho <;>
      ext j <;> fin_cases j <;> simp [embed] <;> linarith

theorem embed_image {L : ℝ} (hL : 0 ≤ L) (i : Fin 6) :
    embed L i '' parameter L i = {x ∈ region L | ⟪normal i,x⟫ = offset L i} := by
  ext x
  exact ⟨by rintro ⟨y,hy,rfl⟩; exact embed_mem hL i y hy,fun hx => embed_surj i hx.1 hx.2⟩

end CrystalLean.Classification.PrismModelHull
end
