module
public import CrystalLean.ShellMinimum
public import CrystalLean.Selection
public import CrystalLean.TriangularPressure
@[expose] public section
/-! §23. The boundary energy, its minimisers and signed excess in the
three-dimensional normalisation. The distance is the ambient chord length. -/
set_option autoImplicit false
noncomputable section
namespace CrystalLean.Shell
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

open CrystalLean.Existence

variable {A v s : ℝ} {N : ℕ} {K : Body}

def energyRange (s : ℝ) (N : ℕ) (K : Body) : Set ℝ :=
  {r | ∃ x : Fin N → V, (∀ i, x i ∈ frontier (K : Set V)) ∧
    Function.Injective x ∧ energy s x = r}

def boundaryMinimum (s : ℝ) (N : ℕ) (K : Body) := sInf (energyRange s N K)
def mesh (A : ℝ) (N : ℕ) : ℝ := (A / (N:ℝ)) ^ (1/3 : ℝ)
def scaled (A s : ℝ) (N : ℕ) (K : Body) :=
  mesh A N ^ 2 * (mesh A N ^ s * boundaryMinimum s N K - N * Series.Z₃ s)
def D (A s : ℝ) (N : ℕ) (K : Body) : EReal := scaled A s N K

theorem boundary_attained (hs : 0 < s) (hv : 0 < v) (hK : admissible A v K) (N : ℕ) :
    IsLeast (energyRange s N K) (boundaryMinimum s N K) := by
  have hc := K.isCompact.of_isClosed_subset isClosed_frontier
    K.isCompact.isClosed.frontier_subset
  obtain ⟨x,hx,hi,hm⟩ := fixed_minimum hs hc
    (feasible_of_infinite N (boundary_infinite hK.1 (admissible_interior hv hK)))
  have hl : IsLeast (energyRange s N K) (energy s x) := by
    refine ⟨⟨x,hx,hi,rfl⟩,?_⟩
    rintro _ ⟨y,hy,hyi,rfl⟩
    exact hm y hy hyi
  rwa [boundaryMinimum,hl.csInf_eq]

theorem range_translate (s : ℝ) (N : ℕ) (K : Body) (u : V) :
    energyRange s N (translate u K) = energyRange s N K := by
  ext r
  constructor
  · rintro ⟨y,hy,hi,rfl⟩
    refine ⟨fun i => -u + y i,fun i => ?_,fun i j he => hi (add_left_cancel he),
      energy_translate _ _ _⟩
    have h := hy i
    rw [translate_frontier] at h
    obtain ⟨z,hz,he⟩ := h
    change u+z=y i at he
    change -u + y i ∈ frontier (K : Set V)
    rwa [← he,neg_add_cancel_left]
  · rintro ⟨y,hy,hi,rfl⟩
    refine ⟨fun i => u + y i,fun i => ?_,fun i j he => hi (add_left_cancel he),
      energy_translate _ _ _⟩
    rw [translate_frontier]
    exact ⟨_,hy i,rfl⟩

theorem D_translate (A s : ℝ) (N : ℕ) (K : Body) (u : V) :
    D A s N (translate u K) = D A s N K := by
  rw [D,scaled,boundaryMinimum,range_translate]
  rfl

def Minimizes (A v s : ℝ) (N : ℕ) (K : Body) : Prop :=
  admissible A v K ∧ ∀ L : Body, admissible A v L →
    boundaryMinimum s N K ≤ boundaryMinimum s N L

theorem exists_minimizer (hA : 0 < A) (hv : 0 < v) (hs : 0 < s) (N : ℕ)
    (hn : ∃ K : Body, admissible A v K) : ∃ K : Body, Minimizes A v s N K := by
  obtain ⟨K,hK,x,hx,hi,hmin⟩ := joint_attainment hA hv hs N hn
  refine ⟨K,hK.1,fun L hL => ?_⟩
  obtain ⟨y,hy,hi',he⟩ := (boundary_attained hs hv hL N).1
  exact (boundary_attained hs hv hK.1 N).2 (show energy s x ∈ energyRange s N K from
    ⟨x,hx,hi,rfl⟩) |>.trans ((hmin L hL y hy hi').trans_eq he)

theorem Minimizes.le (h : Minimizes A v s N K) (hA : 0 < A)
    {L : Body} (hL : admissible A v L) : D A s N K ≤ D A s N L := by
  have hm : 0 ≤ mesh A N := by unfold mesh; positivity
  rw [D,D,EReal.coe_le_coe_iff,scaled,scaled]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right
    (mul_le_mul_of_nonneg_left (h.2 L hL) (Real.rpow_nonneg hm _)) _) (sq_nonneg _)

end CrystalLean.Shell
end
