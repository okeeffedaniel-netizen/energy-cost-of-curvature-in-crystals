module
public import CrystalLean.Observers
@[expose] public section

/-! # Equality case for the flat six-point problem (§25.1) -/
noncomputable section
namespace CrystalLean.Observers.Probe
open Finset

private theorem var_id (x : Six) :
    (∑ i, centre x i ^ 2) = (∑ i, x i ^ 2) - 6 * mean x ^ 2 := by
  have he (i : Fin 6) : centre x i ^ 2 = x i ^ 2 - (2 * mean x) * x i + mean x ^ 2 := by
    unfold centre
    ring
  simp_rw [he]
  simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, mean]
  ring

private theorem outside (a b c d : Fin 6) :
    ∃ i : Fin 6, i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d := by
  have h1 := card_insert_le c ({d} : Finset (Fin 6))
  have h2 := card_insert_le b ({c,d} : Finset (Fin 6))
  have h3 := card_insert_le a ({b,c,d} : Finset (Fin 6))
  have h4 : ({a,b,c,d} : Finset (Fin 6)).card < (univ : Finset (Fin 6)).card := by
    rw [card_univ, Fintype.card_fin]
    rw [card_singleton] at h1
    omega
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card h4
  exact ⟨i, by simpa using hi⟩

/-- Exactly the pairwise distances of the standard six vertices, after relabelling.
On the unit sphere this specifies the Gram matrix as well. -/
def Octa (x y z : Six) :=
  (∀ i, n x y z i = 1) ∧
  ∃ e : Equiv.Perm (Fin 6), ∀ i j, q x y z (e i) (e j) = q X Y Z i j

private theorem antipodes (x y z : Six)
    (hb : ∀ i, n x y z i ≤ 1)
    (hd : ∀ i j, i ≠ j → q x y z i j = 2 ∨ q x y z i j = 4)
    (hS : S (centre x) (centre y) (centre z) = 6) :
    (∀ i, n x y z i = 1) ∧ ∀ i, ∃ j, q x y z i j = 4 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
  have eq : (∑ i, n x y z i) = 6 ∧ mean x = 0 ∧ mean y = 0 ∧ mean z = 0 := by
    simp [S, n, Finset.sum_add_distrib, var_id] at h hS ⊢
    constructor
    · nlinarith [sq_nonneg (mean x), sq_nonneg (mean y), sq_nonneg (mean z)]
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [sq_nonneg (mean y), sq_nonneg (mean z)]
    · nlinarith [sq_nonneg (mean x), sq_nonneg (mean z)]
    · nlinarith [sq_nonneg (mean x), sq_nonneg (mean y)]
  obtain ⟨hs,hx,hy,hz⟩ := eq
  have he : ∑ i, n x y z i = ∑ _ : Fin 6, (1:ℝ) := by simpa using hs
  have hn (i) := (Finset.sum_eq_sum_iff_of_le (fun i _ => hb i)).mp he i (mem_univ i)
  refine ⟨hn, fun i => ?_⟩
  simp [mean] at hx hy hz
  have hi : ∑ j, q x y z i j = 12 := by
    simp [q, hn, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hx, hy, hz]
    norm_num
  by_contra! hne
  have hi' (j) : q x y z i j = 2 - if i = j then 2 else 0 := by
    split
    · subst j; simp [q_distance]
    · rw [(hd i j ‹_›).resolve_right (hne j)]; ring
  simp_rw [hi'] at hi
  norm_num [Finset.sum_sub_distrib] at hi

theorem antipode_coordinates (x y z : Six) (hn : ∀ i, n x y z i = 1)
    (i j) (h : q x y z i j = 4) :
    x j = -x i ∧ y j = -y i ∧ z j = -z i := by
  have hi := hn i
  have hj := hn j
  unfold q at h
  unfold n at hi hj h
  have key : (x i+x j)^2 + (y i+y j)^2 + (z i+z j)^2 = 0 := by linarith
  refine ⟨?_,?_,?_⟩
  · nlinarith [sq_nonneg (y i+y j), sq_nonneg (z i+z j)]
  · nlinarith [sq_nonneg (x i+x j), sq_nonneg (z i+z j)]
  · nlinarith [sq_nonneg (x i+x j), sq_nonneg (y i+y j)]

theorem orthogonal_coordinates (x y z : Six) (hn : ∀ i, n x y z i = 1)
    (i j) (h : q x y z i j = 2) : x i*x j + y i*y j + z i*z j = 0 := by
  rw [q, hn, hn] at h
  linarith


set_option maxHeartbeats 3000000 in
private theorem relabel (x y z : Six)
    (hb : ∀ i, n x y z i ≤ 1) (hsep : ∀ i j, i ≠ j → 0 < q x y z i j)
    (hd : ∀ i j, i ≠ j → q x y z i j = 2 ∨ q x y z i j = 4)
    (hS : S (centre x) (centre y) (centre z) = 6) : Octa x y z := by
  obtain ⟨hn, ha⟩ := antipodes x y z hb hd hS
  choose r hr using ha
  have uniq (i j) (h : q x y z i j = 4) : r i = j := by
    obtain ⟨h1,h2,h3⟩ := antipode_coordinates x y z hn i j h
    obtain ⟨h4,h5,h6⟩ := antipode_coordinates x y z hn i (r i) (hr i)
    by_contra h'
    have hp := hsep _ _ h'
    simp [q_distance, h1,h2,h3,h4,h5,h6] at hp
  have inv (i) : r (r i) = i := uniq _ _ (by
    have h := hr i
    rw [q_distance] at h ⊢
    linarith)
  have inj : Function.Injective r := fun i j h => by rw [← inv i, h, inv]
  have nd (i) : i ≠ r i := by
    intro h
    have hp := hr i
    rw [← h] at hp
    simp [q_distance] at hp
  have val (i j) : q x y z i j = if i = j then 0 else if r i = j then 4 else 2 := by
    split
    · subst j; simp [q_distance]
    · split
      · subst j; exact hr i
      · exact (hd i j ‹_›).resolve_right (mt (uniq i j) ‹_›)
  let a : Fin 6 := 0
  obtain ⟨b,ba,bra,_,_⟩ := outside a (r a) a a
  obtain ⟨c,ca,cra,cb,crb⟩ := outside a (r a) b (r b)
  let e : Fin 6 → Fin 6 := ![a, r a, b, r b, c, r c]
  have bar : r b ≠ a := fun h => bra (by rw [← h, inv])
  have car : r c ≠ a := fun h => cra (by rw [← h, inv])
  have cbr : r c ≠ b := fun h => crb (by rw [← h, inv])
  have ei : Function.Injective e := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [e, nd, fun i => (nd i).symm, inj.eq_iff, ba, bra, ca, cra, cb, crb,
        bar, car, cbr, ba.symm, bra.symm, ca.symm, cra.symm, cb.symm, crb.symm,
        bar.symm, car.symm, cbr.symm]
  let swap : Fin 6 → Fin 6 := ![1,0,3,2,5,4]
  have sw (i) : r (e i) = e (swap i) := by fin_cases i <;> simp [e, swap, inv]
  refine ⟨hn, Equiv.ofBijective e (Finite.injective_iff_bijective.mp ei), ?_⟩
  intro i j
  change q x y z (e i) (e j) = _
  rw [val, sw]
  simp only [ei.eq_iff]
  fin_cases i <;> fin_cases j <;> norm_num [q, X, Y, Z, n, swap]

/-- Theorem 25.1. Equality iff a permutation identifies the six unit
sites with the standard octahedron in squared-distance coordinates. -/
theorem equality_iff_octa (s : ℝ) (hs : 0 < s) (x y z : Six)
    (hb : ∀ i, n x y z i ≤ 1) (hsep : ∀ i j, i ≠ j → 0 < q x y z i j) :
    energy (fun r : ℝ => r^(-s/2)) x y z = 6*(2:ℝ)^(-s/2)*(4+2^(-s/2)) ↔
    Octa x y z := by
  constructor
  · intro h
    exact relabel x y z hb hsep (six_equal_distances s hs x y z hb hsep h)
      ((six_riesz_bound s hs x y z hb hsep).2 h)
  · rintro ⟨_,e,h⟩
    refine Eq.trans ?_ (octa_attains s)
    unfold energy
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Equiv.sum_comp e]
    simp only [h, e.injective.eq_iff]

set_option maxHeartbeats 1500000 in
theorem standard_admissible :
    (∀ i, n X Y Z i ≤ 1) ∧ (∀ i j, i ≠ j → 0 < q X Y Z i j) := by
  constructor
  · intro i; fin_cases i <;> norm_num [n, X, Y, Z]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [q, X, Y, Z, n]

/-- Actual attained minimum over admissible triples of coordinate arrays. -/
theorem flat_minimum (s : ℝ) (hs : 0 < s) :
    IsLeast {E : ℝ | ∃ x y z : Six, (∀ i, n x y z i ≤ 1) ∧
      (∀ i j, i ≠ j → 0 < q x y z i j) ∧ E = energy (fun r : ℝ => r^(-s/2)) x y z}
      (6*(2:ℝ)^(-s/2)*(4+2^(-s/2))) := by
  refine ⟨⟨X,Y,Z,standard_admissible.1,standard_admissible.2,(octa_attains s).symm⟩, ?_⟩
  rintro E ⟨x,y,z,hb,hsep,rfl⟩
  exact (six_riesz_bound s hs x y z hb hsep).1


/-- Euclidean ball parameterised by unit-ball coordinates, so physical distances
are ρ√q. The standard formula 4πρ³/3 for volume is used in the definition. -/
def euclideanKernel (s ρ r : ℝ) : ℝ :=
  (((4 * Real.pi / 3 * ρ^3 / 6) ^ ((1:ℝ)/3)) / (ρ * Real.sqrt r)) ^ s

theorem euclideanKernel_eq (s : ℝ) {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 ≤ r) :
    euclideanKernel s ρ r = (2*Real.pi/9)^(s/3) * r^(-s/2) := by
  have hp : 0 < 2*Real.pi/9 := by positivity
  have he : (ρ^3)^((1:ℝ)/3) = ρ := by
    rw [← Real.rpow_natCast_mul hρ.le]
    norm_num
  unfold euclideanKernel
  rw [show 4 * Real.pi / 3 * ρ^3 / 6 = ρ^3 * (2*Real.pi/9) by ring,
    Real.mul_rpow (by positivity) hp.le, he, mul_div_mul_left _ _ hρ.ne',
    Real.div_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hp.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hr,
    show (1:ℝ)/3*s=s/3 by ring, show (1:ℝ)/2*s=s/2 by ring,
    show -s/2 = -(s/2) by ring, Real.rpow_neg hr, div_eq_mul_inv]

theorem scale_energy (s : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (x y z : Six) :
    energy (euclideanKernel s ρ) x y z =
      (2*Real.pi/9)^(s/3) * energy (fun r : ℝ => r^(-s/2)) x y z := by
  unfold energy
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split
  · simp
  · apply euclideanKernel_eq s hρ
    rw [q_distance]
    positivity

theorem euclidean_minimum (s : ℝ) (hs : 0 < s) {ρ : ℝ} (hρ : 0 < ρ) :
    IsLeast {E : ℝ | ∃ x y z : Six, (∀ i, n x y z i ≤ 1) ∧
      (∀ i j, i ≠ j → 0 < q x y z i j) ∧ E = energy (euclideanKernel s ρ) x y z}
      ((2*Real.pi/9)^(s/3) * (6*(2:ℝ)^(-s/2)*(4+2^(-s/2)))) := by
  constructor
  · refine ⟨X,Y,Z,standard_admissible.1,standard_admissible.2,?_⟩
    rw [scale_energy s hρ, octa_attains]
  · rintro _ ⟨x,y,z,hb,hsep,rfl⟩
    rw [scale_energy s hρ]
    exact mul_le_mul_of_nonneg_left (six_riesz_bound s hs x y z hb hsep).1 (by positivity)

end CrystalLean.Observers.Probe
end

