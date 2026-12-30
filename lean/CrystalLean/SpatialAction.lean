module
public import CrystalLean.OrientationSpace
@[expose] public section
/-! §3.4 and §5.2(b), in the actual 3D rotation and orientation spaces.
Starting data are traces, their summable tensor jumps and reconstruction
of the tensor at the cuts. The rotations and all metric hypotheses
of the ordered-product proof are supplied here. -/

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Spatial
open Matrix Real CrystalLean.Faithfulness CrystalLean.Angular
open CrystalLean.Comparison CrystalLean.Jumps
open scoped Matrix
open Topology Filter

theorem dist_reps (Q P : Rot) : dist (cls Q) (cls P) = d3 (mat Q) (mat P) :=
  dist_reps' _ _

theorem comparison (u v : Orientation) :
    dist u v ≤ π * ‖T v - T u‖ ∧ ‖T v - T u‖ ≤ 3 * dist u v := by
  obtain ⟨Q,rfl⟩ := represent u
  obtain ⟨P,rfl⟩ := represent v
  rw [dist_reps,T_cls,T_cls,← dist_eq_norm,dist_comm (tensor (mat P))]
  exact ⟨d3_le (special Q) (special P),(comparison_three (special Q) (special P)).2⟩

theorem left_le (g : Rot) (u v : Orientation) : dist (g • u) (g • v) ≤ dist u v := by
  obtain ⟨h,hh,he⟩ := choose_rotation u v
  have tr : (g*h*g⁻¹) • (g • u) = g • v := by
    rw [mul_smul,inv_smul_smul,mul_smul,hh]
  exact (candidate _ tr).trans_eq ((dist_conj g h).trans he)

theorem isometric (g : Rot) (u v : Orientation) : dist (g • u) (g • v) = dist u v := by
  have hi := left_le g⁻¹ (g • u) (g • v)
  rw [inv_smul_smul,inv_smul_smul] at hi
  exact le_antisymm (left_le _ _ _) hi

theorem orbit_contraction (u : Orientation) (g h : Rot) :
    dist (g • u) (h • u) ≤ dist g h := by
  have ht : (h*g⁻¹) • (g • u) = h • u := by rw [mul_smul,inv_smul_smul]
  have e := invariant.right g⁻¹ g h
  rw [mul_inv_cancel] at e
  exact (candidate _ ht).trans_eq e

theorem orbit_continuous (u : Orientation) : Continuous fun g : Rot => g • u :=
  (LipschitzWith.of_dist_le_mul (K := 1) (fun g h => by
    simpa only [NNReal.coe_one,one_mul] using orbit_contraction u g h)).continuous

theorem stabilizer (g Q : Rot) :
    g • cls Q = cls Q ↔ ∃ a, G3 a ∧ mat g = mat Q * a * (mat Q)ᵀ := by
  rw [smul_cls,same,mat_mul]
  constructor
  · rintro ⟨a,ha,e⟩
    exact ⟨a,ha,by rw [← e,Matrix.mul_assoc,ortho' (special Q),mul_one]⟩
  · rintro ⟨a,ha,e⟩
    exact ⟨a,ha,by rw [e,Matrix.mul_assoc,ortho (special Q),mul_one]⟩

theorem dist_stabilizer (H Q : Rot) :
    Metric.infDist H {g : Rot | g • cls Q = cls Q} =
    conjugateDistance (mat H) (mat Q) := by
  have hs : {g : Rot | g • cls Q = cls Q}.Nonempty := ⟨1,one_smul _ _⟩
  rw [conjugate_distance_eq]
  obtain ⟨a,ha,he,hm⟩ := d3_min (mat H * mat Q) (mat Q)
  have e (g : Rot) (b : Mat) (hb : mat g = mat Q * b * (mat Q)ᵀ) :
      dist H g = angle3 ((mat H * mat Q)ᵀ * (mat Q * b)) := by
    rw [dist_eq,hb,← Matrix.mul_assoc,angle_swap,transpose_mul,Matrix.mul_assoc (mat Q)ᵀ]
  apply le_antisymm
  · let g : Rot := (⟨_,SO_mul (SO_mul (special Q) (cubic_is_rotation ha))
        (SO_transpose (special Q))⟩ : Standard)
    have hg : g • cls Q = cls Q := (stabilizer g Q).mpr ⟨a,ha,rfl⟩
    exact (Metric.infDist_le_dist_of_mem (y := g) hg).trans_eq ((e g a rfl).trans he.symm)
  · rw [Metric.le_infDist hs]
    intro g hg
    obtain ⟨b,hb,h⟩ := (stabilizer g Q).mp hg
    rw [e g b h]
    exact hm b hb

variable {ι : Type*} [LinearOrder ι]

structure Traces (x y : Orientation) (pre post : ι → Orientation) : Prop where
  summable : Summable fun i => ‖T (post i) - T (pre i)‖
  before : ∀ i, T (pre i) = T x + partialSum (fun j => T (post j) - T (pre j)) (Set.Iio i)
  finish : T y = T x + partialSum (fun j => T (post j) - T (pre j)) Set.univ

variable {x y : Orientation} {pre post : ι → Orientation}

omit [LinearOrder ι] in
theorem connectors (pre post : ι → Orientation) :
    ∃ W : ι → Rot, ∀ i, W i • pre i = post i ∧ dist 1 (W i) = dist (pre i) (post i) := by
  choose W hw he using fun i => choose_rotation (pre i) (post i)
  exact ⟨W,fun i => ⟨hw i,he i⟩⟩

theorem Traces.after (h : Traces x y pre post) (i : ι) :
    T (post i) = T x + partialSum (fun j => T (post j) - T (pre j)) (Set.Iic i) := by
  let D := fun j => T (post j) - T (pre j)
  have ht : Summable D := .of_norm_bounded h.summable fun _ => le_rfl
  have hs : partialSum D (Set.Iic i) = partialSum D (Set.Iio i) + D i := by
    rw [← sub_eq_iff_eq_add']
    unfold partialSum
    rw [← (ht.indicator (Set.Iic i)).tsum_sub (ht.indicator (Set.Iio i)), tsum_eq_single i]
    · simp
    · intro j hj
      rcases lt_or_gt_of_ne hj with h' | h'
      · simp [h', h'.le]
      · simp [not_le.mpr h', not_lt.mpr h'.le]
  change T (post i) = T x + partialSum D (Set.Iic i)
  rw [hs, ← add_assoc]
  have he : T (pre i) = T x + partialSum D (Set.Iio i) := h.before i
  rw [← he]
  unfold D
  abel

theorem Traces.atomic (t : Traces x y pre post) (W : ι → Rot)
    (w : ∀ i, W i • pre i = post i ∧ dist 1 (W i) = dist (pre i) (post i)) :
    Atomic W T x y (fun j => T (post j) - T (pre j)) pre π where
  summable := t.summable
  factor := pi_pos.le
  comparison u v := (comparison u v).1
  action := isometric
  exactAngle i := by rw [(w i).1]; exact (w i).2
  increments i := by rw [(w i).1]
  before := t.before
  after i := by rw [(w i).1, t.after]
  finish := t.finish

theorem jump_path (t : Traces x y pre post) (W : ι → Rot)
    (w : ∀ i, W i • pre i = post i ∧ dist 1 (W i) = dist (pre i) (post i)) :
    Summable (fun i => dist (pre i) (post i)) ∧
    ∃ P : Rot, Tendsto (net W) atTop (𝓝 P) ∧ P • x = y ∧
      angle3 (mat P) ≤ ∑' i, dist (pre i) (post i) ∧
      dist x y ≤ ∑' i, dist (pre i) (post i) := by
  have e : cost W = fun i => dist (pre i) (post i) := funext fun i => (w i).2
  have h := (t.atomic W w).path invariant (orbit_continuous x) (fun g => candidate g rfl)
  rw [e] at h
  simpa only [dist_one] using h

theorem loop (H Q : Rot) (t : Traces (cls Q) (H⁻¹ • cls Q) pre post) :
    ∃ (W : ι → Rot) (P : Rot), (∀ i, W i • pre i = post i ∧ dist 1 (W i) = dist (pre i) (post i)) ∧
      Tendsto (net W) atTop (𝓝 P) ∧
      (∃ a, G3 a ∧ mat (H*P) = mat Q * a * (mat Q)ᵀ) ∧
      conjugateDistance (mat H) (mat Q) ≤ angle3 (mat P) ∧
      angle3 (mat P) ≤ ∑' i, dist (pre i) (post i) := by
  obtain ⟨W,w⟩ := connectors pre post
  have e : cost W = fun i => dist (pre i) (post i) := funext fun i => (w i).2
  obtain ⟨P,hp,hf,lo,hi⟩ := (t.atomic W w).loop_law invariant (orbit_continuous (cls Q))
  rw [dist_stabilizer,dist_one] at lo
  rw [dist_one,e] at hi
  exact ⟨W,P,w,hp,(stabilizer _ _).mp hf,lo,hi⟩

end CrystalLean.Spatial
end
