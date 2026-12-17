/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under CC BY 4.0 / MIT compatible terms as part of `SamPetkov/mpemba-four-state`.
Author: Samuil Petkov
-/
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-state reversible Markov chains, slow-mode amplitudes, and AFG triplet tests

This module formalizes the setting of Section 1 of the manuscript:
- Boltzmann weights `q(β)_i = exp(-β E_i)`, partition function `Z(β)`, and thermal
  equilibrium distribution `π(β)_i = exp(-β E_i) / Z(β)`;
- continuous-time Markov generators `M` (rate `j → i` in entry `M i j`), column conservation,
  positivity of off-diagonal rates, detailed balance, and stationarity `M π(β_b) = 0`;
- reversibility: constructing the normalized right eigenvector `V_2 = diag(π(β_b)) ℓ / (ℓᵀ diag(π(β_b)) ℓ)`
  with `ℓᵀ V_2 = 1` from a left eigenvector `ℓ`, orthogonality `ℓᵀ π(β_b) = 0` for `λ ≠ 0`,
  and scale invariance of the direct Mpemba inequality `|b(β_h)| < |b(β_c)|`;
- the triplet rate tests of Avitan, Factor, and Gelbwaser-Klimovsky (Eqs. (1)-(2) of the
  manuscript) and their relative failure margins.
-/

namespace MpembaFourState

/-- Unnormalized Boltzmann weight `exp(-β E_i)` of level `i` at inverse temperature `β`. -/
noncomputable def boltzmannWeight {N : ℕ} (E : Fin N → ℝ) (β : ℝ) (i : Fin N) : ℝ :=
  Real.exp (-β * E i)

/-- Partition function `Z(β) = ∑_i exp(-β E_i)`. -/
noncomputable def partitionFn {N : ℕ} (E : Fin N → ℝ) (β : ℝ) : ℝ :=
  ∑ i : Fin N, boltzmannWeight E β i

/-- Gibbs thermal probability distribution `π(β)_i = exp(-β E_i) / Z(β)`. -/
noncomputable def thermalDist {N : ℕ} (E : Fin N → ℝ) (β : ℝ) (i : Fin N) : ℝ :=
  boltzmannWeight E β i / partitionFn E β

theorem boltzmannWeight_pos {N : ℕ} (E : Fin N → ℝ) (β : ℝ) (i : Fin N) :
    0 < boltzmannWeight E β i :=
  Real.exp_pos _

theorem partitionFn_pos {N : ℕ} (hN : 0 < N) (E : Fin N → ℝ) (β : ℝ) :
    0 < partitionFn E β := by
  let i0 : Fin N := ⟨0, hN⟩
  have h1 : 0 < boltzmannWeight E β i0 := boltzmannWeight_pos E β i0
  have h2 : 0 ≤ ∑ i ∈ Finset.univ.erase i0, boltzmannWeight E β i :=
    Finset.sum_nonneg (fun i _ => le_of_lt (boltzmannWeight_pos E β i))
  unfold partitionFn
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  linarith

theorem thermalDist_pos {N : ℕ} (hN : 0 < N) (E : Fin N → ℝ) (β : ℝ) (i : Fin N) :
    0 < thermalDist E β i :=
  div_pos (boltzmannWeight_pos E β i) (partitionFn_pos hN E β)

theorem sum_thermalDist {N : ℕ} (hN : 0 < N) (E : Fin N → ℝ) (β : ℝ) :
    ∑ i : Fin N, thermalDist E β i = 1 := by
  unfold thermalDist
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (partitionFn_pos hN E β))

/-- Column sums of a continuous-time Markov generator vanish: `∑_i M_{ij} = 0`. -/
def IsColumnConservative {N : ℕ} (M : Fin N → Fin N → ℝ) : Prop :=
  ∀ j : Fin N, ∑ i : Fin N, M i j = 0

/-- Off-diagonal transition rates are nonnegative. -/
def HasNonnegOffDiag {N : ℕ} (M : Fin N → Fin N → ℝ) : Prop :=
  ∀ i j : Fin N, i ≠ j → 0 ≤ M i j

/-- Off-diagonal transition rates are strictly positive. -/
def HasPosOffDiag {N : ℕ} (M : Fin N → Fin N → ℝ) : Prop :=
  ∀ i j : Fin N, i ≠ j → 0 < M i j

/-- Detailed balance with respect to positive weights `q`: `M_{ij} q_j = M_{ji} q_i`. -/
def SatisfiesDetailedBalance {N : ℕ} (M : Fin N → Fin N → ℝ) (q : Fin N → ℝ) : Prop :=
  ∀ i j : Fin N, M i j * q j = M j i * q i

/-- Standard inner product `uᵀ v = ∑_i u_i v_i`. -/
def dot {N : ℕ} (u v : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, u i * v i

/-- `v` is a right eigenvector of `M` for eigenvalue `lam` (`v ≠ 0` and `M v = lam • v`). -/
def IsRightEigenvector {N : ℕ} (M : Fin N → Fin N → ℝ) (lam : ℝ) (v : Fin N → ℝ) : Prop :=
  v ≠ 0 ∧ ∀ i : Fin N, ∑ j : Fin N, M i j * v j = lam * v i

/-- `ell` is a left eigenvector of `M` for eigenvalue `lam` (`ell ≠ 0` and `Mᵀ ell = lam • ell`). -/
def IsLeftEigenvector {N : ℕ} (M : Fin N → Fin N → ℝ) (lam : ℝ) (ell : Fin N → ℝ) : Prop :=
  ell ≠ 0 ∧ ∀ j : Fin N, ∑ i : Fin N, M i j * ell i = lam * ell j

/-- Slow-mode overlap amplitude `b(β) = ℓᵀ π(β)`. -/
noncomputable def modeAmplitude {N : ℕ} (E : Fin N → ℝ) (ell : Fin N → ℝ) (β : ℝ) : ℝ :=
  dot ell (thermalDist E β)

theorem modeAmplitude_eq_dot_div {N : ℕ} (E ell : Fin N → ℝ) (β : ℝ) :
    modeAmplitude E ell β = dot ell (boltzmannWeight E β) / partitionFn E β := by
  unfold modeAmplitude dot thermalDist
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Detailed balance and column conservation imply stationarity `M q = 0`. -/
theorem stationary_of_detailedBalance {N : ℕ}
    (M : Fin N → Fin N → ℝ) (q : Fin N → ℝ)
    (hcons : IsColumnConservative M) (hdb : SatisfiesDetailedBalance M q) :
    ∀ i : Fin N, ∑ j : Fin N, M i j * q j = 0 := by
  intro i
  calc ∑ j : Fin N, M i j * q j
      = ∑ j : Fin N, M j i * q i := by
        apply Finset.sum_congr rfl
        intro j _
        exact hdb i j
    _ = (∑ j : Fin N, M j i) * q i := by rw [Finset.sum_mul]
    _ = 0 * q i := by rw [hcons i]
    _ = 0 := zero_mul _

/-- Detailed balance with respect to unnormalized Boltzmann weights transfers to `π(β_b)`. -/
theorem detailedBalance_thermalDist_of_weights {N : ℕ}
    (M : Fin N → Fin N → ℝ) (E : Fin N → ℝ) (β_b : ℝ)
    (hdb : SatisfiesDetailedBalance M (boltzmannWeight E β_b)) :
    SatisfiesDetailedBalance M (thermalDist E β_b) := by
  intro i j
  unfold thermalDist
  have h := hdb i j
  calc M i j * (boltzmannWeight E β_b j / partitionFn E β_b)
      = (M i j * boltzmannWeight E β_b j) / partitionFn E β_b := by ring
    _ = (M j i * boltzmannWeight E β_b i) / partitionFn E β_b := by rw [h]
    _ = M j i * (boltzmannWeight E β_b i / partitionFn E β_b) := by ring

/-- Any left eigenvector for a nonzero eigenvalue `lam ≠ 0` is orthogonal to any stationary vector. -/
theorem leftEigenvector_orthog_stationary {N : ℕ}
    (M : Fin N → Fin N → ℝ) (pi ell : Fin N → ℝ) (lam : ℝ)
    (hstat : ∀ i : Fin N, ∑ j : Fin N, M i j * pi j = 0)
    (heig : ∀ j : Fin N, ∑ i : Fin N, M i j * ell i = lam * ell j)
    (hlam : lam ≠ 0) :
    dot ell pi = 0 := by
  have hmul : lam * dot ell pi = 0 := by
    calc lam * dot ell pi
        = ∑ j : Fin N, lam * (ell j * pi j) := by
          unfold dot
          rw [Finset.mul_sum]
      _ = ∑ j : Fin N, (lam * ell j) * pi j := by
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = ∑ j : Fin N, (∑ i : Fin N, M i j * ell i) * pi j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [heig j]
      _ = ∑ j : Fin N, ∑ i : Fin N, ell i * (M i j * pi j) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = ∑ i : Fin N, ∑ j : Fin N, ell i * (M i j * pi j) := Finset.sum_comm
      _ = ∑ i : Fin N, ell i * (∑ j : Fin N, M i j * pi j) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.mul_sum]
      _ = ∑ i : Fin N, ell i * 0 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hstat i]
      _ = 0 := by simp only [mul_zero, Finset.sum_const_zero]
  rcases mul_eq_zero.1 hmul with h | h
  · exact absurd h hlam
  · exact h

/-- Reversibility (Section 3(iii)): from a left eigenvector `ell` of a detailed-balance chain
with positive stationary distribution `pi`, `V i = pi i * ell i / (∑ k, pi k * ell k ^ 2)` is a
right eigenvector with `dot ell V = 1`. -/
theorem rightEigenvector_of_leftEigenvector {N : ℕ}
    (M : Fin N → Fin N → ℝ) (pi ell : Fin N → ℝ) (lam : ℝ)
    (hpi : ∀ i : Fin N, 0 < pi i)
    (hdb : SatisfiesDetailedBalance M pi)
    (hell : IsLeftEigenvector M lam ell) :
    ∃ V : Fin N → ℝ, IsRightEigenvector M lam V ∧ dot ell V = 1 := by
  let normSq : ℝ := ∑ i : Fin N, pi i * ell i ^ 2
  have hex : ∃ i0 : Fin N, ell i0 ≠ 0 := by
    by_contra hall
    apply hell.1
    funext i
    by_contra hi
    exact hall ⟨i, hi⟩
  obtain ⟨i0, hi0⟩ := hex
  have hnorm_pos : 0 < normSq := by
    have h0 : 0 < pi i0 * ell i0 ^ 2 := by
      have hsq : 0 < ell i0 ^ 2 := by
        rcases lt_or_gt_of_ne hi0 with h | h <;> nlinarith
      exact mul_pos (hpi i0) hsq
    have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase i0, pi i * ell i ^ 2 :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (le_of_lt (hpi i)) (sq_nonneg (ell i)))
    change 0 < ∑ i : Fin N, pi i * ell i ^ 2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    linarith
  have hnorm_ne : normSq ≠ 0 := ne_of_gt hnorm_pos
  let V : Fin N → ℝ := fun i => pi i * ell i / normSq
  refine ⟨V, ⟨?_, ?_⟩, ?_⟩
  · intro hV0
    have hVi0 : V i0 = 0 := congr_fun hV0 i0
    have hnum_ne : pi i0 * ell i0 ≠ 0 := mul_ne_zero (ne_of_gt (hpi i0)) hi0
    have : pi i0 * ell i0 / normSq ≠ 0 := div_ne_zero hnum_ne hnorm_ne
    exact this hVi0
  · intro i
    calc ∑ j : Fin N, M i j * V j
        = ∑ j : Fin N, (M i j * pi j) * ell j / normSq := by
          apply Finset.sum_congr rfl
          intro j _
          change M i j * (pi j * ell j / normSq) = (M i j * pi j) * ell j / normSq
          ring
      _ = ∑ j : Fin N, (M j i * pi i) * ell j / normSq := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hdb i j]
      _ = (pi i / normSq) * ∑ j : Fin N, M j i * ell j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = (pi i / normSq) * (lam * ell i) := by rw [hell.2 i]
      _ = lam * V i := by
          change (pi i / normSq) * (lam * ell i) = lam * (pi i * ell i / normSq)
          ring
  · unfold dot
    calc ∑ i : Fin N, ell i * V i
        = ∑ i : Fin N, (pi i * ell i ^ 2) / normSq := by
          apply Finset.sum_congr rfl
          intro i _
          change ell i * (pi i * ell i / normSq) = (pi i * ell i ^ 2) / normSq
          ring
      _ = (∑ i : Fin N, pi i * ell i ^ 2) / normSq := by rw [← Finset.sum_div]
      _ = 1 := div_self hnorm_ne

/-- Scaling a left eigenvector by `c ≠ 0` scales the mode amplitude by `c`. -/
theorem modeAmplitude_scale {N : ℕ} (E ell : Fin N → ℝ) (c β : ℝ) :
    modeAmplitude E (fun i => c * ell i) β = c * modeAmplitude E ell β := by
  unfold modeAmplitude dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The direct Mpemba inequality `|b(β_h)| < |b(β_c)|` is invariant under nonzero rescaling of `ℓ`. -/
theorem directMpemba_of_scale {N : ℕ} (E ell ell' : Fin N → ℝ) (c β_h β_c : ℝ)
    (hc : c ≠ 0) (hscale : ∀ i : Fin N, ell' i = c * ell i)
    (hmp : |modeAmplitude E ell β_h| < |modeAmplitude E ell β_c|) :
    |modeAmplitude E ell' β_h| < |modeAmplitude E ell' β_c| := by
  have heq : ell' = fun i => c * ell i := funext hscale
  rw [heq, modeAmplitude_scale, modeAmplitude_scale, abs_mul, abs_mul]
  exact mul_lt_mul_of_pos_left hmp (abs_pos.2 hc)

/-- Reversible generator constructed from weights `q`, symmetric conductances `d`, and time unit `τ`:
`a_{ij} = q_i d_{ij} / τ` for `i ≠ j`, and `M_{jj} = -∑_{i ≠ j} a_{ij}`. -/
noncomputable def reversibleGenerator {N : ℕ} (q : Fin N → ℝ) (d : Fin N → Fin N → ℝ) (τ : ℝ) :
    Fin N → Fin N → ℝ :=
  fun i j =>
    if i = j then
      -(∑ k ∈ Finset.univ.erase j, q k * d k j / τ)
    else
      q i * d i j / τ

theorem reversibleGenerator_isColumnConservative {N : ℕ}
    (q : Fin N → ℝ) (d : Fin N → Fin N → ℝ) (τ : ℝ) :
    IsColumnConservative (reversibleGenerator q d τ) := by
  intro j
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  simp only [reversibleGenerator, ite_true]
  have hsum :
      ∑ i ∈ Finset.univ.erase j,
        (if i = j then -(∑ k ∈ Finset.univ.erase j, q k * d k j / τ) else q i * d i j / τ) =
      ∑ i ∈ Finset.univ.erase j, q i * d i j / τ := by
    apply Finset.sum_congr rfl
    intro i hi
    exact if_neg (Finset.mem_erase.1 hi).1
  rw [hsum]
  ring

theorem reversibleGenerator_hasPosOffDiag {N : ℕ}
    (q : Fin N → ℝ) (d : Fin N → Fin N → ℝ) (τ : ℝ)
    (hq : ∀ i : Fin N, 0 < q i)
    (hd : ∀ i j : Fin N, i ≠ j → 0 < d i j)
    (hτ : 0 < τ) :
    HasPosOffDiag (reversibleGenerator q d τ) := by
  intro i j hij
  simp only [reversibleGenerator, if_neg hij]
  exact div_pos (mul_pos (hq i) (hd i j hij)) hτ

theorem reversibleGenerator_detailedBalance {N : ℕ}
    (q : Fin N → ℝ) (d : Fin N → Fin N → ℝ)
    (hd : ∀ i j : Fin N, d i j = d j i) (τ : ℝ) :
    SatisfiesDetailedBalance (reversibleGenerator q d τ) q := by
  intro i j
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp only [reversibleGenerator, if_neg hij, if_neg hji, hd i j]
    ring

theorem reversibleGenerator_scale {N : ℕ}
    (q : Fin N → ℝ) (d : Fin N → Fin N → ℝ) (τ : ℝ) (i j : Fin N) :
    reversibleGenerator q d τ i j = reversibleGenerator q d 1 i j / τ := by
  by_cases hij : i = j
  · subst hij
    simp only [reversibleGenerator, ite_true, div_one, neg_div]
    congr 1
    rw [Finset.sum_div]
  · simp only [reversibleGenerator, if_neg hij, div_one]

/-! ### Triplet tests of Avitan, Factor, and Gelbwaser-Klimovsky (Section 1, Eqs. (1)-(2)) -/

/-- Boltzmann ratio `exp(-β_b (E_j - E_i))` for levels `i < j`. -/
noncomputable def tripletS {N : ℕ} (E : Fin N → ℝ) (β_b : ℝ) (i j : Fin N) : ℝ :=
  Real.exp (-β_b * (E j - E i))

/-- Coefficient `C_{+-} = 1 + (1/2) exp(-β_b (E_k - E_i))`. -/
noncomputable def tripletCpm {N : ℕ} (E : Fin N → ℝ) (β_b : ℝ) (i k : Fin N) : ℝ :=
  1 + (1 / 2 : ℝ) * Real.exp (-β_b * (E k - E i))

/-- Coefficient `C_{+0} = 1 + (1/2) exp(-β_b (E_k - E_j))`. -/
noncomputable def tripletCp0 {N : ℕ} (E : Fin N → ℝ) (β_b : ℝ) (j k : Fin N) : ℝ :=
  1 + (1 / 2 : ℝ) * Real.exp (-β_b * (E k - E j))

/-- Ratio `κ = (a_{-+} + a_{0+}) / (a_{-0} (1 + exp(-β_b Δ_{0-})))`. -/
noncomputable def tripletKappa {N : ℕ}
    (M : Fin N → Fin N → ℝ) (E : Fin N → ℝ) (β_b : ℝ) (i j k : Fin N) : ℝ :=
  (M i k + M j k) / (M i j * (1 + tripletS E β_b i j))

/-- Residual of Eq. (1) (`κ ≥ 1` branch): LHS minus RHS. -/
noncomputable def tripletResidual1 {N : ℕ}
    (M : Fin N → Fin N → ℝ) (E : Fin N → ℝ) (β_b : ℝ) (i j k : Fin N) : ℝ :=
  M i k * tripletCpm E β_b i k - M j k * tripletCp0 E β_b j k -
    M i j * (1 - tripletS E β_b i j)

/-- Residual of Eq. (2) (`κ ≤ 1` branch): LHS minus RHS. -/
noncomputable def tripletResidual2 {N : ℕ}
    (M : Fin N → Fin N → ℝ) (E : Fin N → ℝ) (β_b : ℝ) (i j k : Fin N) : ℝ :=
  M i k * tripletS E β_b i j - M j k

/-- A triplet `(i, j, k)` passes the necessary condition Eqs. (1)-(2). -/
def TripletPasses {N : ℕ}
    (M : Fin N → Fin N → ℝ) (E : Fin N → ℝ) (β_b : ℝ) (i j k : Fin N) : Prop :=
  (1 ≤ tripletKappa M E β_b i j k ∧ 0 < tripletResidual1 M E β_b i j k) ∨
  (tripletKappa M E β_b i j k ≤ 1 ∧ 0 < tripletResidual2 M E β_b i j k)

/-- A triplet `(i, j, k)` strictly fails its branch of Eqs. (1)-(2) (with `κ ≠ 1`). -/
def TripletFailsStrictly {N : ℕ}
    (M : Fin N → Fin N → ℝ) (E : Fin N → ℝ) (β_b : ℝ) (i j k : Fin N) : Prop :=
  (1 < tripletKappa M E β_b i j k ∧ tripletResidual1 M E β_b i j k < 0) ∨
  (tripletKappa M E β_b i j k < 1 ∧ tripletResidual2 M E β_b i j k < 0)

theorem not_tripletPasses_of_failsStrictly {N : ℕ}
    {M : Fin N → Fin N → ℝ} {E : Fin N → ℝ} {β_b : ℝ} {i j k : Fin N}
    (h : TripletFailsStrictly M E β_b i j k) :
    ¬ TripletPasses M E β_b i j k := by
  intro hp
  rcases h with ⟨hk, hr⟩ | ⟨hk, hr⟩ <;> rcases hp with ⟨hkp, hrp⟩ | ⟨hkp, hrp⟩ <;> linarith

/-- Relative margin `-(residual) / max(a_{-0}, a_{-+}, a_{0+})` for a triplet (Section 5). -/
noncomputable def tripletRelativeMargin {N : ℕ}
    (M : Fin N → Fin N → ℝ) (E : Fin N → ℝ) (β_b : ℝ) (i j k : Fin N) : ℝ :=
  -(if 1 ≤ tripletKappa M E β_b i j k then tripletResidual1 M E β_b i j k
    else tripletResidual2 M E β_b i j k) /
    max (M i j) (max (M i k) (M j k))

theorem tripletS_eq_ratio {N : ℕ} (E : Fin N → ℝ) (β_b : ℝ) (i j : Fin N) :
    tripletS E β_b i j = boltzmannWeight E β_b j / boltzmannWeight E β_b i := by
  unfold tripletS boltzmannWeight
  rw [← Real.exp_sub]
  congr 1
  ring

theorem tripletCpm_eq_ratio {N : ℕ} (E : Fin N → ℝ) (β_b : ℝ) (i k : Fin N) :
    tripletCpm E β_b i k = 1 + boltzmannWeight E β_b k / (2 * boltzmannWeight E β_b i) := by
  unfold tripletCpm
  have hs := tripletS_eq_ratio E β_b i k
  unfold tripletS at hs
  rw [hs]
  ring

theorem tripletCp0_eq_ratio {N : ℕ} (E : Fin N → ℝ) (β_b : ℝ) (j k : Fin N) :
    tripletCp0 E β_b j k = 1 + boltzmannWeight E β_b k / (2 * boltzmannWeight E β_b j) := by
  unfold tripletCp0
  have hs := tripletS_eq_ratio E β_b j k
  unfold tripletS at hs
  rw [hs]
  ring

/-- Exhaustive case split over the four ordered triplets in `Fin 4`. -/
theorem forall_fin4_triple {P : Fin 4 → Fin 4 → Fin 4 → Prop}
    (h012 : P 0 1 2) (h013 : P 0 1 3) (h023 : P 0 2 3) (h123 : P 1 2 3) :
    ∀ i j k : Fin 4, i < j → j < k → P i j k := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ hij hjk
  have hij' : i < j := hij
  have hjk' : j < k := hjk
  have hcases : (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨
      (i = 0 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 3) := by omega
  rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact h012
  · exact h013
  · exact h023
  · exact h123

end MpembaFourState
