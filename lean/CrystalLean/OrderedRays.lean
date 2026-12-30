module
public import CrystalLean.PolyRays
public import CrystalLean.LinkCount
public import CrystalLean.RayCoordinates
public import CrystalLean.GramCorners
@[expose] public section

set_option autoImplicit false
noncomputable section
namespace CrystalLean.Classification
open scoped RealInnerProductSpace
open Set

open CornerCases FamilyGraph
namespace Polytope
variable {P : Set E}

open Real SimpleVertex CrystalLean.Census

/-! The entries of Turn encode the six possible rotations of Lemma 8.5.
No short-turn restriction is made in the inputs. -/
def beta (t : Turn) : ℝ := (units t : ℝ) * (π/6)

theorem permitted (t : Turn) : Allowed (sq t) (beta t) := by
  fin_cases t
  · exact .inl ⟨rfl, by norm_num [beta,units]; ring⟩
  · exact .inr (.inr (.inl ⟨.inl rfl, by norm_num [beta,units]; ring⟩))
  · exact .inr (.inl ⟨rfl, by norm_num [beta,units]; ring⟩)
  · exact .inr (.inr (.inl ⟨.inr rfl, by norm_num [beta,units]; ring⟩))
  · exact .inr (.inr (.inr (.inl ⟨rfl, by norm_num [beta,units]; ring⟩)))
  · exact .inr (.inr (.inr (.inr ⟨rfl, by norm_num [beta,units]; ring⟩)))

theorem sq_pos : ∀ t, 0 < sq t := by decide +kernel

theorem sq_mono : Monotone sq := by
  change ∀ ⦃i j : Turn⦄, i ≤ j → sq i ≤ sq j
  decide +kernel

def fromAngle (b : ℝ) : Label :=
  if b = π/2 then .A else if b = π then .B else .C

theorem from_deficit (k : Label) : fromAngle k.deficit = k := by
  have h1 : π ≠ π/2 := by linarith [pi_pos]
  have h2 : 2*π/3 ≠ π/2 := by linarith [pi_pos]
  have h3 : 2*π/3 ≠ π := by linarith [pi_pos]
  cases k <;> simp [fromAngle, Label.deficit, h1, h2, h3]

abbrev Turns (P : Set E) := Vertex P → Vertex P → Turn

def edgeLabel (t : Turns P) (v w : Vertex P) := fromAngle (beta (t v w))

def scale (t : Turns P) (v w : Vertex P) : ℝ :=
  √(sq (t v w) : ℝ) / ‖(w:E)-v‖

def scaled (t : Turns P) (v w : Vertex P) : E :=
  scale t v w • ((w:E)-v)

theorem scale_pos (t : Turns P) {v w : Vertex P} (e : Edge P v w) :
    0 < scale t v w := by
  have hp : (0:ℝ) < sq (t v w) := by exact_mod_cast sq_pos (t v w)
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_injective.ne e.1.symm))
  exact div_pos (Real.sqrt_pos.2 hp) hn

theorem norm_scaled (t : Turns P) {v w : Vertex P} (e : Edge P v w) :
    ‖scaled t v w‖ = √(sq (t v w) : ℝ) := by
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_injective.ne e.1.symm))
  rw [scaled, norm_smul, Real.norm_of_nonneg (scale_pos t e).le, scale,
    div_mul_cancel₀ _ hn.ne']

theorem scaled_sq (t : Turns P) {v w : Vertex P} (e : Edge P v w) :
    ‖scaled t v w‖^2 = (sq (t v w) : ℝ) := by
  rw [norm_scaled t e, Real.sq_sqrt]
  exact_mod_cast (sq_pos (t v w)).le

structure Ordered (t : Turns P) (v : Vertex P) {n : ℕ} (g : Fin n → Vertex P) : Prop where
  inj : Function.Injective g
  edge : ∀ i, Edge P v (g i)
  cover : ∀ w, Edge P v w → ∃ i, g i = w
  sorted : Monotone (t v ∘ g)

namespace Ordered
variable {n : ℕ} {t : Turns P} {v : Vertex P} {g : Fin n → Vertex P}

theorem exists_ordered (h : FiniteHull P) (t : Turns P) (v : Vertex P) :
    ∃ n : ℕ, ∃ g : Fin n → Vertex P, Ordered t v g := by
  let I := {w : Vertex P // Edge P v w}
  let : Fintype I := h.neighbors v
  let e := (Fintype.equivFin I).symm
  let g := fun i => (e i).val
  let σ := Tuple.sort (t v ∘ g)
  refine ⟨_,g ∘ σ,?_,fun i => (e (σ i)).property,?_,Tuple.monotone_sort (t v ∘ g)⟩
  · exact (Subtype.val_injective.comp e.injective).comp σ.injective
  · intro w hw
    obtain ⟨i,hi⟩ := (e.surjective.comp σ.surjective) (⟨w,hw⟩ : I)
    exact ⟨i,congrArg Subtype.val hi⟩

theorem aligned (s : Ordered t v g) (i : Fin n) :
    ∃ a : ℝ, 0 < a ∧ (scaled t v ∘ g) i = a • ((g i : E)-v) :=
  ⟨_,scale_pos t (s.edge i),rfl⟩

theorem lower (s : Ordered t v g) (h : FiniteHull P) (hi : (interior P).Nonempty) :
    4 ≤ n := by
  have hd := finrank_range_le_card (R := ℝ) (scaled t v ∘ g)
  change Module.finrank ℝ (Submodule.span ℝ (Set.range (scaled t v ∘ g))) ≤ _ at hd
  rw [h.span_rays hi v g _ s.cover s.aligned] at hd
  simpa [E] using hd

end Ordered

end Polytope

end CrystalLean.Classification
end

