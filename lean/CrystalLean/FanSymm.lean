module
public import CrystalLean.FanMetric
@[expose] public section

/-! §10.3. The deficit depends only on the central ray and the unordered
triple of remaining rays, independently of their representatives. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Census
open CrystalLean.Classification

theorem projRay_smul (a b : E) {r s : ℝ} (hr : r ≠ 0) :
    projRay (r • a) (s • b) = s • projRay a b := by
  simp only [projRay_orthogonal, Submodule.span_singleton_smul_eq
    (isUnit_iff_ne_zero.mpr hr), map_smul]

theorem rayAngle_smul (a b c : E) {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    rayAngle (r • a) (s • b) (t • c) = rayAngle a b c := by
  rw [rayAngle, projRay_smul _ _ hr.ne', projRay_smul _ _ hr.ne',
    InnerProductGeometry.angle_smul_left_of_pos _ _ hs,
    InnerProductGeometry.angle_smul_right_of_pos _ _ ht, rayAngle]

theorem rayDeficit_smul (a b c e : E) {r s t u : ℝ} (hr : 0 < r) (hs : 0 < s)
    (ht : 0 < t) (hu : 0 < u) :
    rayDeficit (r • a) (s • b) (t • c) (u • e) = rayDeficit a b c e := by
  rw [rayDeficit, rayAngle_smul _ _ _ hr hs ht, rayAngle_smul _ _ _ hr hs hu,
    rayAngle_smul _ _ _ hr ht hu, rayDeficit]

theorem rayAngle_comm (a b c : E) : rayAngle a b c = rayAngle a c b :=
  InnerProductGeometry.angle_comm _ _

theorem rayDeficit_swap12 (a b c e : E) :
    rayDeficit a b c e = rayDeficit a c b e := by
  unfold rayDeficit
  rw [rayAngle_comm a b c]
  ring

theorem rayDeficit_swap23 (a b c e : E) :
    rayDeficit a b c e = rayDeficit a b e c := by
  unfold rayDeficit
  rw [rayAngle_comm a c e]
  ring

theorem rayDeficit_perm {a b c e b' c' e' : E} (h : [b,c,e].Perm [b',c',e']) :
    rayDeficit a b c e = rayDeficit a b' c' e' := by
  have aux {b c e c' e' : E} (h : [b,c,e].Perm [b,c',e']) :
      rayDeficit a b c e = rayDeficit a b c' e' := by
    have h' := h.cons_inv
    have hc : c ∈ [c',e'] := h'.mem_iff.mp (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · have he : e = e' := by simpa using h'.cons_inv
      rw [he]
    · have he : e = c' := by simpa using (h'.trans (List.Perm.swap _ _ _)).cons_inv
      rw [he, rayDeficit_swap23]
  have hb : b ∈ [b',c',e'] := h.mem_iff.mp (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact aux h
  · rw [rayDeficit_swap12 a b' b e']
    exact aux (h.trans (List.Perm.swap _ _ _))
  · rw [rayDeficit_swap23 a b' c' b, rayDeficit_swap12 a b' b c']
    exact aux ((h.trans ((List.Perm.swap _ _ _).cons _)).trans (List.Perm.swap _ _ _))

end CrystalLean.Census
end
