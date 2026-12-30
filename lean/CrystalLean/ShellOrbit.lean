module
public import CrystalLean.ShellEnergy
@[expose] public section
/-! The Hausdorff distance to the orbit of a reference body under rigid
motions. Translating a minimiser keeps both its excess and this distance. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

open TopologicalSpace CrystalLean.Relaxation

def rigidImage (Q : Body) (g : V ≃ᵢ V) : Body := Q.map g g.continuous
def orbit (Q : Body) : Set Body := Set.range (rigidImage Q)
def orbitDist (Q K : Body) : ℝ := infDist K (orbit Q)

theorem continuous_orbitDist (Q : Body) : Continuous (orbitDist Q) :=
  continuous_infDist_pt _

theorem translate_dist (u : V) (K L : Body) :
    dist (translate u K) (translate u L) = dist K L :=
  hausdorffDist_image (s := (K : Set V)) (t := (L : Set V))
    (IsometryEquiv.addLeft u).isometry

theorem translate_neg (u : V) (K : Body) : translate (-u) (translate u K) = K := by
  apply SetLike.coe_injective
  rw [translate_coe,translate_coe,image_image]
  simp only [neg_add_cancel_left, image_id']

theorem translate_orbit {Q K : Body} (u : V) (h : K ∈ orbit Q) :
    translate u K ∈ orbit Q := by
  obtain ⟨g,rfl⟩ := h
  refine ⟨g.trans (IsometryEquiv.addLeft u),?_⟩
  apply SetLike.coe_injective
  rw [translate_coe]
  change _ = (fun x => u+x) '' (g '' (Q : Set V))
  rw [image_image]
  rfl

theorem orbitDist_le (Q K : Body) (u : V) :
    orbitDist Q (translate u K) ≤ orbitDist Q K := by
  apply (le_infDist (range_nonempty (rigidImage Q))).mpr
  intro L hL
  rw [← translate_dist u K L]
  exact infDist_le_dist_of_mem (translate_orbit u hL)

theorem orbitDist_translate (Q K : Body) (u : V) :
    orbitDist Q (translate u K) = orbitDist Q K := by
  apply le_antisymm (orbitDist_le Q K u)
  simpa only [translate_neg] using orbitDist_le Q (translate u K) (-u)

theorem compact_modulo {A v : ℝ} (hA : 0 < A) (hv : 0 < v) (s : ℝ)
    (Q : Body) {M : ℕ → Body} (hm : ∀ i, admissible A v (M i)) :
    CompactModulo {K | admissible A v K} (D A s) M (orbitDist Q) := by
  intro k _
  choose x hx using fun i => (M (k i)).nonempty
  let z (i : ℕ) := translate (-x i) (M (k i))
  have hz (i : ℕ) : z i ∈ normalized A v := translated_normalized (hm _) (hx i)
  obtain ⟨q,hq,l,hl,ht⟩ := (compact_normalized hA hv).tendsto_subseq hz
  exact ⟨l,z ∘ l,q,hl.tendsto_atTop,hq.1,fun i => (hz (l i)).1,ht,
    fun _ => D_translate _ _ _ _ _,fun _ => orbitDist_translate _ _ _⟩

end CrystalLean.Shell
end
