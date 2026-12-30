module
public import CrystalLean.SpatialAction
public import CrystalLean.Transport
public import Mathlib.Topology.Sequences
@[expose] public section
/-! §§4, 8. Connected transport systems with actual cubic orientation
classes. A sequence of fields with error tending to zero on each edge
has a single subsequence converging pointwise everywhere to a parallel
field. No countability of the vertices, edges or loops is required.
The hypothesis here is pointwise transport control on this system,
which is a separate issue from small integrated interface cost. -/

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Spatial
open Matrix Real CrystalLean.Faithfulness CrystalLean.Angular
open CrystalLean.Comparison CrystalLean.Jumps
open scoped Matrix
open Topology Filter

open CrystalLean.Transport

theorem cls_continuous : Continuous cls := by
  have h := orbit_continuous (cls 1)
  simpa only [smul_cls,mul_one] using h

instance : CompactSpace Orientation :=
  (show Function.Surjective cls from represent).compactSpace cls_continuous

theorem T_continuous : Continuous T := by
  apply (LipschitzWith.of_dist_le_mul (K := 3) ?_).continuous
  intro u v
  rw [dist_comm (T u),dist_eq_norm]
  simpa only [NNReal.coe_ofNat] using (comparison u v).2

theorem stabilizer_at (g Q : Rot) :
    g • cls Q = cls Q ↔ G3 ((mat Q)ᵀ * mat g * mat Q) := by
  rw [stabilizer]
  constructor
  · rintro ⟨a,ha,he⟩
    rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,ortho (special Q),one_mul,
      Matrix.mul_assoc,ortho (special Q),mul_one]
    exact ha
  · intro h
    refine ⟨_,h,?_⟩
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,ortho' (special Q),one_mul,
      Matrix.mul_assoc,ortho' (special Q),mul_one]

variable {X : Type*} {E : X → Rot → X → Prop} {o : X}
def Field (E : X → Rot → X → Prop) (U : X → Orientation) : Prop :=
  ∀ ⦃i j g⦄, E i g j → g • U i = U j
def Holonomy (E : X → Rot → X → Prop) (o : X) (Q : Rot) : Prop :=
  ∀ ⦃H⦄, Path E o H o → G3 ((mat Q)ᵀ * mat H * mat Q)

theorem Field.along {U : X → Orientation} (h : Field E U)
    {i j : X} {g : Rot} (p : Path E i g j) : g • U i = U j := by
  induction p with
  | nil => exact one_smul _ _
  | step _ e ih => rw [mul_smul,ih,h e]

theorem field_iff_common (rev : ∀ {i j g}, E i g j → E j g⁻¹ i)
    (conn : ∀ j, ∃ g, Path E o g j) :
    (∃ U, Field E U) ↔ ∃ Q, Holonomy E o Q := by
  constructor
  · rintro ⟨U,hu⟩
    obtain ⟨Q,hq⟩ := represent (U o)
    refine ⟨Q, fun H loop => (stabilizer_at _ _).mp ?_⟩
    rw [hq,hu.along loop]
  · rintro ⟨Q,hq⟩
    choose t ht using conn
    refine ⟨fun j => t j • cls Q,?_⟩
    intro i j g e
    have hp := ((ht i).step e).join ((ht j).reverse rev)
    have fix := (stabilizer_at _ _).mpr (hq hp)
    rw [mul_smul,mul_smul] at fix
    exact (inv_smul_eq_iff.mp fix)

def Approx (E : X → Rot → X → Prop) (u : ℕ → X → Orientation) : Prop :=
  ∀ ⦃i j g⦄, E i g j →
    Tendsto (fun n => dist (g • u n i) (u n j)) atTop (𝓝 0)

theorem Approx.along {u : ℕ → X → Orientation} (hu : Approx E u)
    {i j : X} {g : Rot} (p : Path E i g j) :
    Tendsto (fun n => dist (g • u n i) (u n j)) atTop (𝓝 0) := by
  induction p with
  | nil => simp
  | @step y z a b p e ih =>
    have h := ih.add (hu e)
    rw [add_zero] at h
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) h
    rw [mul_smul]
    exact (dist_triangle _ (b • u n y) _).trans_eq (by rw [isometric])

theorem limit_field {u : ℕ → X → Orientation} (hu : Approx E u)
    (conn : ∀ j, ∃ g, Path E o g j) :
    ∃ (k : ℕ → ℕ) (U : X → Orientation), StrictMono k ∧ Field E U ∧
      ∀ i, Tendsto (fun n => u (k n) i) atTop (𝓝 (U i)) := by
  obtain ⟨x,k,hk,ht⟩ := CompactSpace.tendsto_subseq (fun n => u n o)
  choose t hp using conn
  let U := fun j => t j • x
  have hlim (j) : Tendsto (fun n => u (k n) j) atTop (𝓝 (U j)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h₁ := (hu.along (hp j)).comp hk.tendsto_atTop
    have h₂ := tendsto_iff_dist_tendsto_zero.mp ht
    have h := h₁.add h₂
    rw [add_zero] at h
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h
    exact (dist_triangle _ (t j • u (k n) o) _).trans_eq (by
      dsimp [U]; rw [isometric,dist_comm (u (k n) j)])
  refine ⟨k,U,hk,?_,hlim⟩
  intro i j g e
  have cont : Continuous (fun y : Orientation => g • y) :=
    (show Isometry (fun y : Orientation => g • y) from Isometry.of_dist_eq (isometric g)).continuous
  have ht' := ((cont.tendsto (U i)).comp (hlim i)).dist (hlim j)
  exact dist_eq_zero.mp (tendsto_nhds_unique ht' ((hu e).comp hk.tendsto_atTop))

theorem approx_iff_common (rev : ∀ {i j g}, E i g j → E j g⁻¹ i)
    (conn : ∀ j, ∃ g, Path E o g j) :
    (∃ u, Approx E u) ↔ ∃ Q, Holonomy E o Q := by
  rw [← field_iff_common (E := E) (o := o) rev conn]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨_,U,_,h,_⟩ := limit_field hu conn
    exact ⟨U,h⟩
  · rintro ⟨U,h⟩
    refine ⟨fun _ => U,?_⟩
    intro i j g e
    simp only [h e,dist_self]
    exact tendsto_const_nhds

end CrystalLean.Spatial
end
