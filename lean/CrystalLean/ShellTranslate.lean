module

public import CrystalLean.ShellSelection
public import CrystalLean.ShellScale
public import CrystalLean.Existence
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

/-! # Feasibility and translation reduction for Lemma 22.4

The complement of a countable subset of four-dimensional Euclidean space
is connected. A compact set with nonempty interior therefore has uncountable
boundary. Translation carries admissible bodies and every ordered boundary
configuration into the normalized problem without changing the energy.
-/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell
open TopologicalSpace MeasureTheory Set
open scoped ENNReal

theorem boundary_uncountable {K : Body} (hi : (interior (K : Set V)).Nonempty) :
    ¬ (frontier (K : Set V)).Countable := by
  intro h
  have hr : 1 < Module.rank ℝ V :=
    Module.one_lt_rank_of_one_lt_finrank (by norm_num [V])
  have hpc := (h.isConnected_compl_of_one_lt_rank hr).isPreconnected
  have hc := K.isCompact.isClosed
  rw [frontier,hc.closure_eq] at hpc
  have hu : ((K : Set V) \ interior (K : Set V))ᶜ ⊆
      interior (K : Set V) ∪ (K : Set V)ᶜ := by
    intro x hx
    by_cases hx' : x ∈ (K : Set V)
    · exact Or.inl (by by_contra hn; exact hx ⟨hx',hn⟩)
    · exact Or.inr hx'
  obtain ⟨x,hx⟩ := hi
  obtain ⟨y,hy⟩ := Set.nonempty_compl.mpr K.isCompact.ne_univ
  obtain ⟨z,_,hz,hz'⟩ := hpc _ _ isOpen_interior hc.isOpen_compl hu
    ⟨x,fun h => h.2 hx,hx⟩ ⟨y,fun h => hy h.1,hy⟩
  exact hz' (interior_subset hz)

theorem boundary_infinite {K : Body} (_hc : Convex ℝ (K : Set V))
    (hi : (interior (K : Set V)).Nonempty) : (frontier (K : Set V)).Infinite :=
  fun hf => boundary_uncountable hi hf.countable

def translate (u : V) (K : Body) : Body :=
  K.map (fun x => u + x) (continuous_const.add continuous_id)

theorem translate_coe (u : V) (K : Body) :
    (translate u K : Set V) = (fun x => u+x) '' (K : Set V) := rfl

theorem translate_frontier (u : V) (K : Body) :
    frontier (translate u K : Set V) = (fun x => u+x) '' frontier (K : Set V) :=
  ((IsometryEquiv.addLeft u).toHomeomorph.image_frontier (K : Set V)).symm

theorem translate_volume (u : V) (K : Body) :
    volume (translate u K : Set V) = volume (K : Set V) := by
  have he : (translate u K : Set V) = (fun x => -u + x) ⁻¹' (K : Set V) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change -u + (u + y) ∈ (K : Set V)
      rw [neg_add_cancel_left]
      exact hy
    · intro hx
      exact ⟨-u+x,hx,add_neg_cancel_left u x⟩
  rw [he,measure_preimage_add]

theorem translate_admissible {A v : ℝ} {K : Body} (hK : admissible A v K) (u : V) :
    admissible A v (translate u K) :=
  ⟨hK.1.translate u,by rw [translate_volume]; exact hK.2.1,
    (surface_translate _ _).trans hK.2.2⟩

theorem translated_normalized {A v : ℝ} {K : Body} (hK : admissible A v K)
    {p : V} (hp : p ∈ (K : Set V)) : translate (-p) K ∈ normalized A v :=
  ⟨translate_admissible hK _,⟨p,hp,neg_add_cancel p⟩⟩

theorem normalize_body {A v : ℝ} {K : Body} (hK : admissible A v K) :
    (normalized A v).Nonempty := by
  obtain ⟨p,hp⟩ := K.nonempty
  exact ⟨_,translated_normalized hK hp⟩

theorem energy_translate {N : ℕ} (s : ℝ) (x : Fin N → V) (u : V) :
    Existence.energy s (fun i => u+x i) = Existence.energy s x := by
  simp [Existence.energy,dist_add_left]

theorem normalize_configuration {A v s : ℝ} {N : ℕ} {K : Body} {x : Fin N → V}
    (hK : admissible A v K) (hx : ∀ i, x i ∈ frontier (K : Set V))
    (hinj : Function.Injective x) :
    ∃ L ∈ normalized A v, ∃ y : Fin N → V,
      (∀ i, y i ∈ frontier (L : Set V)) ∧ Function.Injective y ∧
      Existence.energy s y = Existence.energy s x := by
  obtain ⟨p,hp⟩ := K.nonempty
  refine ⟨_,translated_normalized hK hp, fun i => -p+x i,?_,?_,energy_translate _ _ _⟩
  · intro i
    rw [translate_frontier]
    exact ⟨x i,hx i,rfl⟩
  · intro i j he
    exact hinj (add_left_cancel he)

theorem normalized_feasible {A v : ℝ} (N : ℕ) (hv : 0 < v)
    (h : ∃ K : Body, admissible A v K) :
    ∃ L ∈ normalized A v, ∃ x : Fin N → V,
      (∀ i, x i ∈ frontier (L : Set V)) ∧ Function.Injective x := by
  obtain ⟨K,hK⟩ := h
  obtain ⟨L,hL⟩ := normalize_body hK
  exact ⟨L,hL,Existence.feasible_of_infinite N
    (boundary_infinite hL.1.1 (admissible_interior hv hL.1))⟩

theorem minimum_of_normalized {A v s : ℝ} {N : ℕ} {x : Fin N → V}
    (hmin : ∀ L ∈ normalized A v, ∀ y : Fin N → V,
      (∀ i, y i ∈ frontier (L : Set V)) → Function.Injective y →
      Existence.energy s x ≤ Existence.energy s y) :
    ∀ K : Body, admissible A v K → ∀ z : Fin N → V,
      (∀ i, z i ∈ frontier (K : Set V)) → Function.Injective z →
      Existence.energy s x ≤ Existence.energy s z := by
  intro K hK z hz hi
  obtain ⟨L,hL,y,hy,hy',he⟩ := normalize_configuration (s := s) hK hz hi
  exact (hmin L hL y hy hy').trans_eq he

end CrystalLean.Shell
