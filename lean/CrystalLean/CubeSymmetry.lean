module

public import CrystalLean.CubeSteiner

@[expose] public section
/-! # Three successive coordinate symmetrisations

On an arbitrary compact set the midpoint of the fibre difference need not
fill an interval. Compactness follows from a continuous image on compatible
pairs, and the squared distance between two images is bounded by the mean
of the two squared distances of their witnesses. After all three steps
the resulting set is centrally symmetric.
-/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell.Steiner
open Set Metric

private def mid (i : Fin 3) (p : W3 × W3) : W3 :=
  WithLp.toLp 2 (fun j => if j = i then (p.1 i - p.2 i)/2 else p.1 j)

private theorem mid_continuous (i : Fin 3) : Continuous (mid i) := by
  unfold mid
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro j
  by_cases h : j = i
  · simp only [h,ite_true]
    fun_prop
  · simp only [h,ite_false]
    fun_prop

private def compatible (i : Fin 3) : Set (W3 × W3) :=
  {p | ∀ j, j ≠ i → p.1 j = p.2 j}

private theorem compatible_closed (i : Fin 3) : IsClosed (compatible i) := by
  unfold compatible
  simp_rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro j
  apply isClosed_iInter
  intro _
  exact isClosed_eq (by fun_prop) (by fun_prop)

private theorem symm_eq_image (i : Fin 3) (S : Set W3) :
    symm i S = mid i '' (S ×ˢ S ∩ compatible i) := by
  ext z
  constructor
  · rintro ⟨x,hx,y,hy,hz,h⟩
    refine ⟨(x,y),⟨⟨hx,hy⟩,fun j hj => (h j hj).1.symm.trans (h j hj).2⟩,?_⟩
    ext j
    by_cases hj : j = i
    · subst j
      simpa [mid] using hz.symm
    · simpa [mid,hj] using (h j hj).1.symm
  · rintro ⟨⟨x,y⟩,⟨⟨hx,hy⟩,h⟩,rfl⟩
    refine ⟨x,hx,y,hy,by simp [mid],?_⟩
    intro j hj
    have he : x j = y j := h j hj
    simp [mid,hj,he]

theorem symm_compact (i : Fin 3) {S : Set W3} (hc : IsCompact S) : IsCompact (symm i S) := by
  rw [symm_eq_image]
  exact ((hc.prod hc).inter_right (compatible_closed i)).image (mid_continuous i)

private theorem coordinate_estimate {i : Fin 3} {x y z u v w : W3}
    (hz : z i = (x i - y i)/2) (h : ∀ j, j ≠ i → z j = x j ∧ z j = y j)
    (hw : w i = (u i - v i)/2) (k : ∀ j, j ≠ i → w j = u j ∧ w j = v j)
    (j : Fin 3) :
    2 * dist (z j) (w j)^2 ≤ dist (x j) (u j)^2 + dist (y j) (v j)^2 := by
  by_cases hj : j = i
  · subst j
    simp only [hz,hw,Real.dist_eq,sq_abs]
    linarith only [sq_nonneg ((x i-u i)+(y i-v i))]
  · rw [← (h j hj).1,← (h j hj).2,← (k j hj).1,← (k j hj).2,two_mul]

theorem symm_dist {i : Fin 3} {S : Set W3} (hc : IsCompact S)
    {z w : W3} (hz : z ∈ symm i S) (hw : w ∈ symm i S) : dist z w ≤ diam S := by
  obtain ⟨x,hx,y,hy,hz,h⟩ := hz
  obtain ⟨u,hu,v,hv,hw,k⟩ := hw
  have hs : 2 * dist z w ^ 2 ≤ dist x u ^ 2 + dist y v ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq,EuclideanSpace.dist_sq_eq,EuclideanSpace.dist_sq_eq,
      Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun j _ => coordinate_estimate hz h hw k j)
  have h₁ := pow_le_pow_left₀ dist_nonneg (dist_le_diam_of_mem hc.isBounded hx hu) 2
  have h₂ := pow_le_pow_left₀ dist_nonneg (dist_le_diam_of_mem hc.isBounded hy hv) 2
  exact (sq_le_sq₀ dist_nonneg diam_nonneg).mp (by linarith only [hs,h₁,h₂])

theorem symm_diam (i : Fin 3) {S : Set W3} (hc : IsCompact S) :
    diam (symm i S) ≤ diam S :=
  diam_le_of_forall_dist_le diam_nonneg (fun _ hz _ hw => symm_dist hc hz hw)

private def reflectAxis (i : Fin 3) (z : W3) : W3 :=
  WithLp.toLp 2 (fun j => if j = i then -z j else z j)

private theorem reflect_mem {i : Fin 3} {S : Set W3} {z : W3} (hz : z ∈ symm i S) :
    reflectAxis i z ∈ symm i S := by
  obtain ⟨x,hx,y,hy,hz,h⟩ := hz
  refine ⟨y,hy,x,hx,?_,?_⟩
  · simp [reflectAxis,hz]
    ring
  · intro j hj
    simpa [reflectAxis,hj] using (h j hj).symm

private theorem reflect_preserved {i j : Fin 3} {S : Set W3} (hne : i ≠ j)
    (hs : ∀ z ∈ S, reflectAxis i z ∈ S) :
    ∀ z ∈ symm j S, reflectAxis i z ∈ symm j S := by
  rintro z ⟨x,hx,y,hy,hz,h⟩
  refine ⟨_,hs x hx,_,hs y hy,?_,?_⟩
  · simpa [reflectAxis,hne.symm] using hz
  · intro k hk
    obtain ⟨hx',hy'⟩ := h k hk
    simp [reflectAxis,← hx',← hy']

private theorem reflect_all (z : W3) :
    reflectAxis 2 (reflectAxis 1 (reflectAxis 0 z)) = -z := by
  ext i
  fin_cases i <;> simp [reflectAxis]

theorem symm_neg {S : Set W3} {z : W3} (hz : z ∈ symm 2 (symm 1 (symm 0 S))) :
    -z ∈ symm 2 (symm 1 (symm 0 S)) := by
  have h₀ : ∀ x ∈ symm 2 (symm 1 (symm 0 S)), reflectAxis 0 x ∈ symm 2 (symm 1 (symm 0 S)) :=
    reflect_preserved (by decide)
      (reflect_preserved (by decide) (fun _ hx => reflect_mem hx))
  have h₁ : ∀ x ∈ symm 2 (symm 1 (symm 0 S)), reflectAxis 1 x ∈ symm 2 (symm 1 (symm 0 S)) :=
    reflect_preserved (by decide) (fun _ hx => reflect_mem hx)
  rw [← reflect_all]
  exact reflect_mem (h₁ _ (h₀ _ hz))

theorem symm_ball {S : Set W3} (hc : IsCompact S) :
    symm 2 (symm 1 (symm 0 S)) ⊆ closedBall (0:W3) (diam S / 2) := by
  intro z hz
  have h₀ := symm_compact 0 hc
  have h₁ := symm_compact 1 h₀
  have hd := ((symm_dist h₁ hz (symm_neg hz)).trans (symm_diam 1 h₀)).trans (symm_diam 0 hc)
  rw [dist_eq_norm,sub_neg_eq_add,← two_smul ℝ z,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 2)] at hd
  rw [mem_closedBall,dist_zero_right]
  linarith only [hd]

end CrystalLean.Shell.Steiner
