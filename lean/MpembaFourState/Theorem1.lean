/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under CC BY 4.0 / MIT compatible terms as part of `SamPetkov/mpemba-four-state`.
Author: Samuil Petkov
-/
import MpembaFourState.IntervalMatrix4
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Theorem 1 and Remark 2: First four-state counterexample family

This module formalizes **Theorem 1** (`thm:main`, Sections 2–3) and **Remark 2** (Sign of `b`
and non-monotonicity of `ℓ`) of the manuscript for every `U > 0`, `τ > 0`, and `0 < ε ≤ 10⁻⁶`:
- Energies `E = U (0, 1, 2, 64)`, bath inverse temperature `β_b = ln(2) / U`, initial inverse
  temperatures `β_h = ln(256/255) / U < β_c = ln(128/127) / U < β_b`, and symmetric conductances
  `(1 + ε, 5/3, 2, 102, 3, 3 + ε)`;
- Exact symbolic proof that all four triplets strictly fail the AFG tests Eqs. (1)–(2);
- Exact symbolic characteristic polynomial `det(z I - τ M_ε) = z f_ε(z)` (including the
  displayed `ε = 0` formula in symbolic `δ`), direct interval certification of strict sign
  changes of `f_ε` at all six shifted interval endpoints for all `ε ∈ [0, 10⁻⁶]`, yielding
  simplicity and ordering of all four eigenvalues with `μ_2 ∈ (-2.13661042001, -2.13660892000)`;
- Certified Cramer/Schur construction of the slow left eigenvector `ℓ` (`ℓ_1 = 1`, 1-based `ℓ_2 = 1`),
  uniqueness up to scale, explicit right eigenvector `V_2` with `ℓᵀ V_2 = 1`, all 12-digit bounds
  on `b(β_h)`, `b(β_c)`, and `b(β_c) - b(β_h)`, and direct Mpemba ordering `|b(β_h)| < |b(β_c)|`;
- **Remark 2**: `ℓ_0 < 0 < ℓ_3 < ℓ_2 < ℓ_1 = 1` (non-monotone in energy) and `b(β) > 0` for all
  `0 ≤ β < β_b` (no strong Mpemba effect on `[0, β_b)`).
-/

namespace MpembaFourState

/-- Energy levels `E = U (0, 1, 2, 64)` of Theorem 1 (0-indexed). -/
def thm1Energies (U : ℝ) : Fin 4 → ℝ
  | 0 => 0
  | 1 => U
  | 2 => 2 * U
  | 3 => 64 * U

theorem thm1Energies_strictMono {U : ℝ} (hU : 0 < U) : StrictMono (thm1Energies U) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hij' : i < j := hij
  have hcases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
      (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [thm1Energies] <;> linarith

/-- Bath inverse temperature `β_b = ln(2) / U`. -/
noncomputable def thm1BetaB (U : ℝ) : ℝ := Real.log 2 / U

/-- Hot initial inverse temperature `β_h = ln(256/255) / U`. -/
noncomputable def thm1BetaH (U : ℝ) : ℝ := Real.log (256 / 255 : ℝ) / U

/-- Cold initial inverse temperature `β_c = ln(128/127) / U`. -/
noncomputable def thm1BetaC (U : ℝ) : ℝ := Real.log (128 / 127 : ℝ) / U

theorem thm1_beta_order {U : ℝ} (hU : 0 < U) :
    0 < thm1BetaH U ∧ thm1BetaH U < thm1BetaC U ∧ thm1BetaC U < thm1BetaB U := by
  have h1 : 0 < Real.log (256 / 255 : ℝ) := Real.log_pos (by norm_num)
  have h2 : Real.log (256 / 255 : ℝ) < Real.log (128 / 127 : ℝ) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have h3 : Real.log (128 / 127 : ℝ) < Real.log 2 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  refine ⟨div_pos h1 hU, ?_, ?_⟩
  · unfold thm1BetaH thm1BetaC
    rw [div_lt_iff₀ hU, div_mul_cancel₀ _ (ne_of_gt hU)]
    exact h2
  · unfold thm1BetaC thm1BetaB
    rw [div_lt_iff₀ hU, div_mul_cancel₀ _ (ne_of_gt hU)]
    exact h3

/-- Small bath Boltzmann weight `δ = 2⁻⁶⁴`. -/
noncomputable def thm1Delta : ℝ := 1 / (2 : ℝ) ^ 64

/-- Unnormalized bath Boltzmann weights `q = (1, 1/2, 1/4, δ)`. -/
noncomputable def thm1BathWeights : Fin 4 → ℝ
  | 0 => 1
  | 1 => 1 / 2
  | 2 => 1 / 4
  | 3 => thm1Delta

/-- Exact rational weights `(1, t, t^2, t^64)` for `t = exp(-β U)`. -/
def thm1PowerWeights (t : ℝ) : Fin 4 → ℝ
  | 0 => 1
  | 1 => t
  | 2 => t ^ 2
  | 3 => t ^ 64

private lemma exp_neg_log_ratio_mul {U r : ℝ} (hU : U ≠ 0) (hr : 0 < r) (n : ℕ) :
    Real.exp (-(Real.log r / U) * ((n : ℝ) * U)) = r⁻¹ ^ n := by
  have harg : -(Real.log r / U) * ((n : ℝ) * U) = (n : ℝ) * (-Real.log r) := by
    field_simp [hU] <;> ring
  rw [harg, DInt.exp_nat_mul_eq, Real.exp_neg, Real.exp_log hr]

theorem thm1_boltzmannWeight_eq_power {U β : ℝ} :
    boltzmannWeight (thm1Energies U) β = thm1PowerWeights (Real.exp (-β * U)) := by
  funext i
  rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
  · simp only [boltzmannWeight, thm1Energies, thm1PowerWeights, mul_zero, Real.exp_zero]
  · simp only [boltzmannWeight, thm1Energies, thm1PowerWeights]
  · have harg : -β * (2 * U) = ((2 : ℕ) : ℝ) * (-β * U) := by push_cast; ring
    simp only [boltzmannWeight, thm1Energies, thm1PowerWeights]
    rw [harg, DInt.exp_nat_mul_eq]
  · have harg : -β * (64 * U) = ((64 : ℕ) : ℝ) * (-β * U) := by push_cast; ring
    simp only [boltzmannWeight, thm1Energies, thm1PowerWeights]
    rw [harg, DInt.exp_nat_mul_eq]

theorem thm1_boltzmannWeight_b {U : ℝ} (hU : 0 < U) :
    boltzmannWeight (thm1Energies U) (thm1BetaB U) = thm1BathWeights := by
  have hU0 : U ≠ 0 := ne_of_gt hU
  have hexp : Real.exp (-thm1BetaB U * U) = (1 / 2 : ℝ) := by
    have h1 := exp_neg_log_ratio_mul hU0 (show (0 : ℝ) < 2 by norm_num) 1
    simpa only [thm1BetaB, Nat.cast_one, one_mul, pow_one, inv_eq_one_div] using h1
  rw [thm1_boltzmannWeight_eq_power, hexp]
  funext i
  rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
    simp only [thm1PowerWeights, thm1BathWeights, thm1Delta]
  · norm_num
  · rw [one_div_pow]

theorem thm1_boltzmannWeight_h {U : ℝ} (hU : 0 < U) :
    boltzmannWeight (thm1Energies U) (thm1BetaH U) = thm1PowerWeights (255 / 256 : ℝ) := by
  have hU0 : U ≠ 0 := ne_of_gt hU
  have hexp : Real.exp (-thm1BetaH U * U) = (255 / 256 : ℝ) := by
    have h1 := exp_neg_log_ratio_mul hU0 (show (0 : ℝ) < 256 / 255 by norm_num) 1
    simp only [Nat.cast_one, one_mul, pow_one] at h1
    unfold thm1BetaH
    rw [h1]
    norm_num
  rw [thm1_boltzmannWeight_eq_power, hexp]

theorem thm1_boltzmannWeight_c {U : ℝ} (hU : 0 < U) :
    boltzmannWeight (thm1Energies U) (thm1BetaC U) = thm1PowerWeights (127 / 128 : ℝ) := by
  have hU0 : U ≠ 0 := ne_of_gt hU
  have hexp : Real.exp (-thm1BetaC U * U) = (127 / 128 : ℝ) := by
    have h1 := exp_neg_log_ratio_mul hU0 (show (0 : ℝ) < 128 / 127 by norm_num) 1
    simp only [Nat.cast_one, one_mul, pow_one] at h1
    unfold thm1BetaC
    rw [h1]
    norm_num
  rw [thm1_boltzmannWeight_eq_power, hexp]

/-- Symmetric conductances `(1+ε, 5/3, 2, 102, 3, 3+ε)` of Theorem 1. -/
noncomputable def thm1Conductance (ε : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 1 => 1 + ε | 1, 0 => 1 + ε
  | 0, 2 => 5 / 3 | 2, 0 => 5 / 3
  | 0, 3 => 2     | 3, 0 => 2
  | 1, 2 => 102   | 2, 1 => 102
  | 1, 3 => 3     | 3, 1 => 3
  | 2, 3 => 3 + ε | 3, 2 => 3 + ε
  | _, _ => 0

theorem thm1Conductance_symm (ε : ℝ) (i j : Fin 4) :
    thm1Conductance ε i j = thm1Conductance ε j i := by
  rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;> rcases fin4_eq_cases j with rfl | rfl | rfl | rfl <;> rfl

theorem thm1Conductance_pos {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ i j : Fin 4, i ≠ j → 0 < thm1Conductance ε i j := by
  intro i j hij
  rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;> rcases fin4_eq_cases j with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hij
    | (simp only [thm1Conductance]; linarith)

/-- Continuous-time Markov generator `M_ε` of Theorem 1 with units `U, τ > 0`. -/
noncomputable def thm1Generator (U τ ε : ℝ) : Fin 4 → Fin 4 → ℝ :=
  reversibleGenerator (boltzmannWeight (thm1Energies U) (thm1BetaB U)) (thm1Conductance ε) τ

/-- Scaled generator `τ M_ε` (`τ = 1`) as an explicit matrix in `(ε, δ)`. -/
noncomputable def thm1SymbolicScaled (ε δ : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 0 => -11 / 12 - ε / 2 - 2 * δ
  | 0, 1 => 1 + ε
  | 0, 2 => 5 / 3
  | 0, 3 => 2
  | 1, 0 => (1 + ε) / 2
  | 1, 1 => -53 / 2 - ε - 3 * δ
  | 1, 2 => 51
  | 1, 3 => 3 / 2
  | 2, 0 => 5 / 12
  | 2, 1 => 51 / 2
  | 2, 2 => -158 / 3 - (3 + ε) * δ
  | 2, 3 => (3 + ε) / 4
  | 3, 0 => 2 * δ
  | 3, 1 => 3 * δ
  | 3, 2 => (3 + ε) * δ
  | 3, 3 => -17 / 4 - ε / 4

/-- `τ = 1` generator `τ M_ε` at `δ = 2⁻⁶⁴`. -/
noncomputable def thm1ScaledGenerator (ε : ℝ) : Fin 4 → Fin 4 → ℝ :=
  reversibleGenerator thm1BathWeights (thm1Conductance ε) 1

theorem thm1ScaledGenerator_eq_symbolic (ε : ℝ) :
    thm1ScaledGenerator ε = thm1SymbolicScaled ε thm1Delta := by
  funext i j
  rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;> rcases fin4_eq_cases j with rfl | rfl | rfl | rfl
  · simp only [thm1ScaledGenerator, reversibleGenerator, ite_true, div_one, sum_erase_fin4_0,
      thm1BathWeights, thm1Conductance, thm1SymbolicScaled]; ring
  · simp only [thm1ScaledGenerator, reversibleGenerator, if_neg (by decide : (0 : Fin 4) ≠ 1),
      div_one, thm1BathWeights, thm1Conductance, thm1SymbolicScaled]; ring
  · simp only [thm1ScaledGenerator, reversibleGenerator, if_neg (by decide : (0 : Fin 4) ≠ 2),
      div_one, thm1BathWeights, thm1Conductance, thm1SymbolicScaled]; ring
  · simp only [thm1ScaledGenerator, reversibleGenerator, if_neg (by decide : (0 : Fin 4) ≠ 3),
      div_one, thm1BathWeights, thm1Conductance, thm1SymbolicScaled]; ring
  · simp only [thm1ScaledGenerator, reversibleGenerator, if_neg (by decide : (1 : Fin 4) ≠ 0),
      div_one, thm1BathWeights, thm1Conductance, thm1SymbolicScaled]; ring
  · simp only [thm1ScaledGenerator, reversibleGenerator, ite_true, div_one, sum_erase_fin4_1,
      thm1BathWeights, thm1Conductance, thm1SymbolicScaled]; ring
  · simp only [thm1ScaledGenerator, reversibleGenerator, if_neg (by decide : (1 : Fin 4) ≠ 2),
      div_one, thm1BathWeights, thm1Conductance, thm1SymbolicScaled]; ring
  · simp only [thm1ScaledGenerator, reversibleGenerator, if_neg (by decide : (1 : Fin 4) ≠ 3),
      div_one, thm1BathWeights, thm1Conductance, thm1SymbolicScaled]; ring
  · simp only [thm1ScaledGenerator, reversibleGenerator, if_neg (by decide : (2 : Fin 4) ≠ 0),
      div_one, thm1BathWeights, thm1Conductance, thm1SymbolicScaled]; ring
  · simp only [thm1ScaledGenerator, reversibleGenerator, if_neg (by decide : (2 : Fin 4) ≠ 1),
      div_one, thm1BathWeights, thm1Conductance, thm1SymbolicScaled]; ring
  · simp only [thm1ScaledGenerator, reversibleGenerator, ite_true, div_one, sum_erase_fin4_2,
      thm1BathWeights, thm1Conductance, thm1SymbolicScaled]; ring
  · simp only [thm1ScaledGenerator, reversibleGenerator, if_neg (by decide : (2 : Fin 4) ≠ 3),
      div_one, thm1BathWeights, thm1Conductance, thm1SymbolicScaled]; ring
  · simp only [thm1ScaledGenerator, reversibleGenerator, if_neg (by decide : (3 : Fin 4) ≠ 0),
      div_one, thm1BathWeights, thm1Conductance, thm1SymbolicScaled]; ring
  · simp only [thm1ScaledGenerator, reversibleGenerator, if_neg (by decide : (3 : Fin 4) ≠ 1),
      div_one, thm1BathWeights, thm1Conductance, thm1SymbolicScaled]; ring
  · simp only [thm1ScaledGenerator, reversibleGenerator, if_neg (by decide : (3 : Fin 4) ≠ 2),
      div_one, thm1BathWeights, thm1Conductance, thm1SymbolicScaled]; ring
  · simp only [thm1ScaledGenerator, reversibleGenerator, ite_true, div_one, sum_erase_fin4_3,
      thm1BathWeights, thm1Conductance, thm1SymbolicScaled]; ring

theorem thm1Generator_eq_div_tau {U τ ε : ℝ} (hU : 0 < U) (i j : Fin 4) :
    thm1Generator U τ ε i j = thm1ScaledGenerator ε i j / τ := by
  unfold thm1Generator thm1ScaledGenerator
  rw [thm1_boltzmannWeight_b hU]
  exact reversibleGenerator_scale thm1BathWeights (thm1Conductance ε) τ i j

theorem thm1_generator_properties {U τ ε : ℝ} (hU : 0 < U) (hτ : 0 < τ) (hε : 0 ≤ ε) :
    IsColumnConservative (thm1Generator U τ ε) ∧
    HasPosOffDiag (thm1Generator U τ ε) ∧
    SatisfiesDetailedBalance (thm1Generator U τ ε) (boltzmannWeight (thm1Energies U) (thm1BetaB U)) ∧
    SatisfiesDetailedBalance (thm1Generator U τ ε) (thermalDist (thm1Energies U) (thm1BetaB U)) := by
  have hcons := reversibleGenerator_isColumnConservative
    (boltzmannWeight (thm1Energies U) (thm1BetaB U)) (thm1Conductance ε) τ
  have hpos := reversibleGenerator_hasPosOffDiag
    (boltzmannWeight (thm1Energies U) (thm1BetaB U)) (thm1Conductance ε) τ
    (fun i => boltzmannWeight_pos _ _ i) (thm1Conductance_pos hε) hτ
  have hdb := reversibleGenerator_detailedBalance
    (boltzmannWeight (thm1Energies U) (thm1BetaB U)) (thm1Conductance ε) (thm1Conductance_symm ε) τ
  have hdb_pi := detailedBalance_thermalDist_of_weights _ (thm1Energies U) (thm1BetaB U) hdb
  exact ⟨hcons, hpos, hdb, hdb_pi⟩

/-! ### Part (1): Exact symbolic verification that all four triplets fail strictly -/

theorem thm1_triplets_fail {U τ ε : ℝ} (hU : 0 < U) (hτ : 0 < τ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1000000) :
    ∀ i j k : Fin 4, i < j → j < k →
      TripletFailsStrictly (thm1Generator U τ ε) (thm1Energies U) (thm1BetaB U) i j k := by
  have hτ0 : τ ≠ 0 := ne_of_gt hτ
  have h1ε : 1 + ε ≠ 0 := by linarith
  have hδ : 0 < thm1Delta := by unfold thm1Delta; positivity
  have hbw := thm1_boltzmannWeight_b hU
  have hM : ∀ i j : Fin 4, thm1Generator U τ ε i j = thm1SymbolicScaled ε thm1Delta i j / τ := by
    intro i j
    rw [thm1Generator_eq_div_tau hU i j, thm1ScaledGenerator_eq_symbolic]
  refine forall_fin4_triple ?_ ?_ ?_ ?_
  · -- Triplet 123 (0, 1, 2): κ = 316 / (9 (1 + ε)) > 1, r1 = (-499/8 - ε/2) / τ < 0
    left
    constructor
    · unfold tripletKappa
      rw [tripletS_eq_ratio, hbw, hM 0 1, hM 0 2, hM 1 2]
      simp only [thm1BathWeights, thm1SymbolicScaled]
      have hk : (5 / 3 / τ + 51 / τ) / ((1 + ε) / τ * (1 + 1 / 2 / 1)) = 316 / (9 * (1 + ε)) := by
        norm_num; field_simp [hτ0, h1ε] <;> ring
      rw [hk, lt_div_iff₀ (by linarith : (0 : ℝ) < 9 * (1 + ε))]
      linarith
    · unfold tripletResidual1
      rw [tripletS_eq_ratio, tripletCpm_eq_ratio, tripletCp0_eq_ratio, hbw, hM 0 1, hM 0 2, hM 1 2]
      simp only [thm1BathWeights, thm1SymbolicScaled]
      have hr : 5 / 3 / τ * (1 + 1 / 4 / (2 * 1)) - 51 / τ * (1 + 1 / 4 / (2 * (1 / 2))) -
          (1 + ε) / τ * (1 - 1 / 2 / 1) = (-499 / 8 - ε / 2) / τ := by
        norm_num; field_simp [hτ0] <;> ring
      rw [hr, div_lt_iff₀ hτ]
      linarith
  · -- Triplet 124 (0, 1, 3): κ = 7 / (3 (1 + ε)) > 1, r1 = -(δ + ε) / (2 τ) < 0
    left
    constructor
    · unfold tripletKappa
      rw [tripletS_eq_ratio, hbw, hM 0 1, hM 0 3, hM 1 3]
      simp only [thm1BathWeights, thm1SymbolicScaled]
      have hk : (2 / τ + 3 / 2 / τ) / ((1 + ε) / τ * (1 + 1 / 2 / 1)) = 7 / (3 * (1 + ε)) := by
        norm_num; field_simp [hτ0, h1ε] <;> ring
      rw [hk, lt_div_iff₀ (by linarith : (0 : ℝ) < 3 * (1 + ε))]
      linarith
    · unfold tripletResidual1
      rw [tripletS_eq_ratio, tripletCpm_eq_ratio, tripletCp0_eq_ratio, hbw, hM 0 1, hM 0 3, hM 1 3]
      simp only [thm1BathWeights, thm1SymbolicScaled]
      have hr : 2 / τ * (1 + thm1Delta / (2 * 1)) - 3 / 2 / τ * (1 + thm1Delta / (2 * (1 / 2))) -
          (1 + ε) / τ * (1 - 1 / 2 / 1) = (-(thm1Delta + ε) / 2) / τ := by
        norm_num; field_simp [hτ0] <;> ring
      rw [hr, div_lt_iff₀ hτ]
      linarith
  · -- Triplet 134 (0, 2, 3): κ = 3 (11 + ε) / 25 > 1, r1 = (-δ/2 - (1/4 + δ/2) ε) / τ < 0
    left
    constructor
    · unfold tripletKappa
      rw [tripletS_eq_ratio, hbw, hM 0 2, hM 0 3, hM 2 3]
      simp only [thm1BathWeights, thm1SymbolicScaled]
      have hk : (2 / τ + (3 + ε) / 4 / τ) / (5 / 3 / τ * (1 + 1 / 4 / 1)) =
          3 * (11 + ε) / 25 := by
        norm_num; field_simp [hτ0] <;> ring
      rw [hk]
      linarith
    · unfold tripletResidual1
      rw [tripletS_eq_ratio, tripletCpm_eq_ratio, tripletCp0_eq_ratio, hbw, hM 0 2, hM 0 3, hM 2 3]
      simp only [thm1BathWeights, thm1SymbolicScaled]
      have hr : 2 / τ * (1 + thm1Delta / (2 * 1)) -
          (3 + ε) / 4 / τ * (1 + thm1Delta / (2 * (1 / 4))) -
          5 / 3 / τ * (1 - 1 / 4 / 1) = (-thm1Delta / 2 - (1 / 4 + thm1Delta / 2) * ε) / τ := by
        norm_num; field_simp [hτ0] <;> ring
      rw [hr, div_lt_iff₀ hτ]
      nlinarith
  · -- Triplet 234 (1, 2, 3): κ = (9 + ε) / 306 < 1, r2 = (-ε / 4) / τ < 0
    right
    constructor
    · unfold tripletKappa
      rw [tripletS_eq_ratio, hbw, hM 1 2, hM 1 3, hM 2 3]
      simp only [thm1BathWeights, thm1SymbolicScaled]
      have hk : (3 / 2 / τ + (3 + ε) / 4 / τ) / (51 / τ * (1 + 1 / 4 / (1 / 2))) =
          (9 + ε) / 306 := by
        norm_num; field_simp [hτ0] <;> ring
      rw [hk]
      linarith
    · unfold tripletResidual2
      rw [tripletS_eq_ratio, hbw, hM 1 3, hM 2 3]
      simp only [thm1BathWeights, thm1SymbolicScaled]
      have hr : 3 / 2 / τ * (1 / 4 / (1 / 2)) - (3 + ε) / 4 / τ = (-ε / 4) / τ := by
        norm_num; field_simp [hτ0] <;> ring
      rw [hr, div_lt_iff₀ hτ]
      linarith

/-! ### Part (2): Exact symbolic characteristic polynomial and spectral isolation -/

/-- `ε^0` cubic factor `f_0(δ, z)` (Section 3(ii) displayed formula). -/
noncomputable def thm1F0 (δ z : ℝ) : ℝ :=
  z ^ 3 + (24 * δ + 253) / 3 * z ^ 2 +
  (1008 * δ ^ 2 + 20380 * δ + 24331) / 48 * z +
  (4 * δ + 7) * (432 * δ ^ 2 + 11598 * δ + 9707) / 96

/-- `ε^1` coefficient polynomial `f_1(δ, z)` in `charCubic (τ M_ε) z`. -/
noncomputable def thm1F1 (δ z : ℝ) : ℝ :=
  (7 / 4 + δ) * z ^ 2 + (1897 / 16 + 241 / 6 * δ + 5 * δ ^ 2) * z +
  (13867 / 32 + 5817 / 16 * δ + 307 / 4 * δ ^ 2 + 6 * δ ^ 3)

/-- `ε^2` coefficient polynomial `f_2(δ, z)` in `charCubic (τ M_ε) z`. -/
noncomputable def thm1F2 (δ z : ℝ) : ℝ :=
  (3 / 8 + 3 / 2 * δ) * z + (553 / 24 + 463 / 24 * δ + 7 / 2 * δ ^ 2)

/-- Exact symbolic identity for the cubic factor `charCubic (τ M_ε) z` in `(z, ε, δ)`. -/
theorem thm1_charCubic_symbolic (ε δ z : ℝ) :
    charCubic (thm1SymbolicScaled ε δ) z =
    thm1F0 δ z + thm1F1 δ z * ε + thm1F2 δ z * ε ^ 2 := by
  simp only [charCubic, charCubicC2, charCubicC1, charCubicC0, minor3_eq, det3,
    skip4_00, skip4_01, skip4_02,
    skip4_10, skip4_11, skip4_12,
    skip4_20, skip4_21, skip4_22,
    skip4_30, skip4_31, skip4_32]
  simp only [thm1SymbolicScaled, thm1F0, thm1F1, thm1F2]
  ring

/-- Displayed `ε = 0` identity of Section 3(ii): `det(z I - τ M_0) = z f_0(δ, z)`. -/
theorem thm1_charPoly4_eps_zero_symbolic (δ z : ℝ) :
    charPoly4 (thm1SymbolicScaled 0 δ) z = z * thm1F0 δ z := by
  have hcons : IsColumnConservative (thm1SymbolicScaled 0 δ) := by
    intro j
    rw [Fin.sum_univ_four]
    rcases fin4_eq_cases j with rfl | rfl | rfl | rfl <;> simp only [thm1SymbolicScaled] <;> ring
  rw [charPoly4_eq_z_mul_charCubic _ hcons z, thm1_charCubic_symbolic]
  ring

private def thm1DeltaD : DInt := ⟨18446744073709551616, 18446744073709551616⟩

private theorem thm1DeltaD_mem : thm1DeltaD.Mem thm1Delta := by
  have h1 : (DInt.ofRat 1 18446744073709551616).Mem thm1Delta := by
    have h := DInt.mem_ofRat 1 18446744073709551616 (by decide)
    have heq : ((1 : ℤ) : ℝ) / ((18446744073709551616 : ℕ) : ℝ) = thm1Delta := by
      unfold thm1Delta; norm_num
    rwa [heq] at h
  exact DInt.mem_of_subset h1 (by decide)

private def thm1EpsD : DInt := DInt.ofRatInterval 0 1 1 1000000

private def thm1CharCubicEvalD (z : DInt) : DInt :=
  let d := thm1DeltaD
  let d2 := d.mul d
  let d3 := d2.mul d
  let z2 := z.mul z
  let z3 := z2.mul z
  let f0 :=
    ((z3.add (((DInt.ofRat 253 3).add ((DInt.ofInt 8).mul d)).mul z2)).add
      ((((DInt.ofRat 24331 48).add ((DInt.ofRat 5095 12).mul d)).add
        ((DInt.ofInt 21).mul d2)).mul z)).add
      ((((DInt.ofRat 67949 96).add ((DInt.ofRat 60007 48).mul d)).add
        ((DInt.ofRat 2059 4).mul d2)).add ((DInt.ofInt 18).mul d3))
  let f1 :=
    ((((DInt.ofRat 7 4).add d).mul z2).add
      ((((DInt.ofRat 1897 16).add ((DInt.ofRat 241 6).mul d)).add
        ((DInt.ofInt 5).mul d2)).mul z)).add
      ((((DInt.ofRat 13867 32).add ((DInt.ofRat 5817 16).mul d)).add
        ((DInt.ofRat 307 4).mul d2)).add ((DInt.ofInt 6).mul d3))
  let f2 :=
    (((DInt.ofRat 3 8).add ((DInt.ofRat 3 2).mul d)).mul z).add
      (((DInt.ofRat 553 24).add ((DInt.ofRat 463 24).mul d)).add ((DInt.ofRat 7 2).mul d2))
  (f0.add (f1.mul thm1EpsD)).add (f2.mul (thm1EpsD.mul thm1EpsD))

private theorem thm1CharCubicEvalD_mem {ε z : ℝ} {zD : DInt}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 1000000) (hz : zD.Mem z) :
    (thm1CharCubicEvalD zD).Mem (charCubic (thm1ScaledGenerator ε) z) := by
  rw [thm1ScaledGenerator_eq_symbolic, thm1_charCubic_symbolic]
  have hd : thm1DeltaD.Mem thm1Delta := thm1DeltaD_mem
  have hd2 : (thm1DeltaD.mul thm1DeltaD).Mem (thm1Delta ^ 2) := by
    simpa only [sq] using DInt.mem_mul hd hd
  have hd3 : ((thm1DeltaD.mul thm1DeltaD).mul thm1DeltaD).Mem (thm1Delta ^ 3) := by
    have h := DInt.mem_mul hd2 hd
    have hpow : thm1Delta ^ 2 * thm1Delta = thm1Delta ^ 3 := by ring
    rwa [hpow] at h
  have hz2 : (zD.mul zD).Mem (z ^ 2) := by simpa only [sq] using DInt.mem_mul hz hz
  have hz3 : ((zD.mul zD).mul zD).Mem (z ^ 3) := by
    have h := DInt.mem_mul hz2 hz
    have hpow : z ^ 2 * z = z ^ 3 := by ring
    rwa [hpow] at h
  have hεD : thm1EpsD.Mem ε :=
    DInt.mem_ofRatInterval (by decide) (by decide) (by norm_num; linarith) (by norm_num; linarith)
  have hε2D : (thm1EpsD.mul thm1EpsD).Mem (ε ^ 2) := by
    simpa only [sq] using DInt.mem_mul hεD hεD
  have hf0_eq :
      thm1F0 thm1Delta z =
      ((z ^ 3 + ((253 : ℝ) / 3 + 8 * thm1Delta) * z ^ 2) +
        (((24331 : ℝ) / 48 + (5095 : ℝ) / 12 * thm1Delta) + 21 * thm1Delta ^ 2) * z) +
        ((((67949 : ℝ) / 96 + (60007 : ℝ) / 48 * thm1Delta) + (2059 : ℝ) / 4 * thm1Delta ^ 2) +
          18 * thm1Delta ^ 3) := by
    unfold thm1F0; ring
  have hf1_eq :
      thm1F1 thm1Delta z =
      (((7 : ℝ) / 4 + thm1Delta) * z ^ 2 +
        (((1897 : ℝ) / 16 + (241 : ℝ) / 6 * thm1Delta) + 5 * thm1Delta ^ 2) * z) +
        ((((13867 : ℝ) / 32 + (5817 : ℝ) / 16 * thm1Delta) + (307 : ℝ) / 4 * thm1Delta ^ 2) +
          6 * thm1Delta ^ 3) := by
    unfold thm1F1; ring
  have hf2_eq :
      thm1F2 thm1Delta z =
      ((3 : ℝ) / 8 + (3 : ℝ) / 2 * thm1Delta) * z +
        (((553 : ℝ) / 24 + (463 : ℝ) / 24 * thm1Delta) + (7 : ℝ) / 2 * thm1Delta ^ 2) := by
    unfold thm1F2; ring
  have hf0M := DInt.mem_add
    (DInt.mem_add
      (DInt.mem_add hz3 (DInt.mem_mul
        (DInt.mem_add (DInt.mem_ofRat 253 3 (by decide)) (DInt.mem_mul (DInt.mem_ofInt 8) hd)) hz2))
      (DInt.mem_mul
        (DInt.mem_add
          (DInt.mem_add (DInt.mem_ofRat 24331 48 (by decide))
            (DInt.mem_mul (DInt.mem_ofRat 5095 12 (by decide)) hd))
          (DInt.mem_mul (DInt.mem_ofInt 21) hd2)) hz))
    (DInt.mem_add
      (DInt.mem_add
        (DInt.mem_add (DInt.mem_ofRat 67949 96 (by decide))
          (DInt.mem_mul (DInt.mem_ofRat 60007 48 (by decide)) hd))
        (DInt.mem_mul (DInt.mem_ofRat 2059 4 (by decide)) hd2))
      (DInt.mem_mul (DInt.mem_ofInt 18) hd3))
  have hf1M := DInt.mem_add
    (DInt.mem_add
      (DInt.mem_mul (DInt.mem_add (DInt.mem_ofRat 7 4 (by decide)) hd) hz2)
      (DInt.mem_mul
        (DInt.mem_add
          (DInt.mem_add (DInt.mem_ofRat 1897 16 (by decide))
            (DInt.mem_mul (DInt.mem_ofRat 241 6 (by decide)) hd))
          (DInt.mem_mul (DInt.mem_ofInt 5) hd2)) hz))
    (DInt.mem_add
      (DInt.mem_add
        (DInt.mem_add (DInt.mem_ofRat 13867 32 (by decide))
          (DInt.mem_mul (DInt.mem_ofRat 5817 16 (by decide)) hd))
        (DInt.mem_mul (DInt.mem_ofRat 307 4 (by decide)) hd2))
      (DInt.mem_mul (DInt.mem_ofInt 6) hd3))
  have hf2M := DInt.mem_add
    (DInt.mem_mul
      (DInt.mem_add (DInt.mem_ofRat 3 8 (by decide))
        (DInt.mem_mul (DInt.mem_ofRat 3 2 (by decide)) hd)) hz)
    (DInt.mem_add
      (DInt.mem_add (DInt.mem_ofRat 553 24 (by decide))
        (DInt.mem_mul (DInt.mem_ofRat 463 24 (by decide)) hd))
      (DInt.mem_mul (DInt.mem_ofRat 7 2 (by decide)) hd2))
  rw [hf0_eq, hf1_eq, hf2_eq]
  simpa only [thm1CharCubicEvalD, Int.cast_ofNat, Nat.cast_ofNat] using
    DInt.mem_add (DInt.mem_add hf0M (DInt.mem_mul hf1M hεD)) (DInt.mem_mul hf2M hε2D)

theorem thm1_scaled_spectrum {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 1000000) :
    ∃ μ2 μ3 μ4 : ℝ,
      ((-213661042001 : ℝ) / 100000000000 < μ2 ∧ μ2 < (-213660892000 : ℝ) / 100000000000) ∧
      ((-425000150001 : ℝ) / 100000000000 < μ3 ∧ μ3 < (-424999999999 : ℝ) / 100000000000) ∧
      ((-7794672591334 : ℝ) / 100000000000 < μ4 ∧ μ4 < (-7794672441332 : ℝ) / 100000000000) ∧
      (μ4 < μ3 ∧ μ3 < μ2 ∧ μ2 < 0) ∧
      (∀ z : ℝ, charPoly4 (thm1ScaledGenerator ε) z = z * (z - μ2) * (z - μ3) * (z - μ4)) ∧
      (∀ z : ℝ, charPoly4 (thm1ScaledGenerator ε) z = 0 ↔ z = 0 ∨ z = μ2 ∨ z = μ3 ∨ z = μ4) := by
  have hcons : IsColumnConservative (thm1ScaledGenerator ε) :=
    reversibleGenerator_isColumnConservative thm1BathWeights (thm1Conductance ε) 1
  have hfa2 : charCubic (thm1ScaledGenerator ε) ((-213661042001 : ℝ) / 100000000000) < 0 :=
    DInt.mem_neg_of_isNeg
      (thm1CharCubicEvalD_mem hε0 hε1
        (by simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using
          DInt.mem_ofRat (-213661042001) 100000000000 (by decide))) (by decide)
  have hfb2 : 0 < charCubic (thm1ScaledGenerator ε) ((-213660892000 : ℝ) / 100000000000) :=
    DInt.mem_pos
      (thm1CharCubicEvalD_mem hε0 hε1
        (by simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using
          DInt.mem_ofRat (-213660892000) 100000000000 (by decide))) (by decide)
  have hfa3 : 0 < charCubic (thm1ScaledGenerator ε) ((-425000150001 : ℝ) / 100000000000) :=
    DInt.mem_pos
      (thm1CharCubicEvalD_mem hε0 hε1
        (by simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using
          DInt.mem_ofRat (-425000150001) 100000000000 (by decide))) (by decide)
  have hfb3 : charCubic (thm1ScaledGenerator ε) ((-424999999999 : ℝ) / 100000000000) < 0 :=
    DInt.mem_neg_of_isNeg
      (thm1CharCubicEvalD_mem hε0 hε1
        (by simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using
          DInt.mem_ofRat (-424999999999) 100000000000 (by decide))) (by decide)
  have hfa4 : charCubic (thm1ScaledGenerator ε) ((-7794672591334 : ℝ) / 100000000000) < 0 :=
    DInt.mem_neg_of_isNeg
      (thm1CharCubicEvalD_mem hε0 hε1
        (by simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using
          DInt.mem_ofRat (-7794672591334) 100000000000 (by decide))) (by decide)
  have hfb4 : 0 < charCubic (thm1ScaledGenerator ε) ((-7794672441332 : ℝ) / 100000000000) :=
    DInt.mem_pos
      (thm1CharCubicEvalD_mem hε0 hε1
        (by simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using
          DInt.mem_ofRat (-7794672441332) 100000000000 (by decide))) (by decide)
  exact four_state_spectrum_of_brackets (thm1ScaledGenerator ε) hcons
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hfa2 hfb2 hfa3 hfb3 hfa4 hfb4

/-! ### Part (3): Certified Cramer eigenvector, amplitudes, and Remark 2 -/

private def thm1BathWeightsD : DVec4 :=
  DVec4.of4 (DInt.ofInt 1) (DInt.ofRat 1 2) (DInt.ofRat 1 4) thm1DeltaD

private def thm1CondD : DMat4 :=
  DMat4.ofRows
    (DVec4.of4 (DInt.ofInt 0) ((DInt.ofInt 1).add thm1EpsD) (DInt.ofRat 5 3) (DInt.ofInt 2))
    (DVec4.of4 ((DInt.ofInt 1).add thm1EpsD) (DInt.ofInt 0) (DInt.ofInt 102) (DInt.ofInt 3))
    (DVec4.of4 (DInt.ofRat 5 3) (DInt.ofInt 102) (DInt.ofInt 0) ((DInt.ofInt 3).add thm1EpsD))
    (DVec4.of4 (DInt.ofInt 2) (DInt.ofInt 3) ((DInt.ofInt 3).add thm1EpsD) (DInt.ofInt 0))

private def thm1MLit : DMat4 :=
  DMat4.ofRows
    (DVec4.of4 ⟨-311925673152043718680885276647177012952, -311925503010860258211653544959873297066⟩
               ⟨340282366920938463463374607431768211456, 340282707203305384401838070806375643225⟩
               ⟨567137278201564105772291012386280352426, 567137278201564105772291012386280352427⟩
               ⟨680564733841876926926749214863536422912, 680564733841876926926749214863536422912⟩)
    (DVec4.of4 ⟨170141183460469231731687303715884105728, 170141353601652692200919035403187821613⟩
               ⟨-9017483063687236202773230792537593690201, -9017482723404869281834767329162986258432⟩
               ⟨17354400712967861636632104979020178784256, 17354400712967861636632104979020178784256⟩
               ⟨510423550381407695195061911147652317184, 510423550381407695195061911147652317184⟩)
    (DVec4.of4 ⟨141784319550391026443072753096570088106, 141784319550391026443072753096570088107⟩
               ⟨8677200356483930818316052489510089392128, 8677200356483930818316052489510089392128⟩
               ⟨-17921537991169425742459736242074331865241, -17921537991169425742459736223627587791530⟩
               ⟨255211775190703847597530955573826158592, 255211860261295577832146821417478016535⟩)
    (DVec4.of4 ⟨36893488147419103232, 36893488147419103232⟩
               ⟨55340232221128654848, 55340232221128654848⟩
               ⟨55340232221128654848, 55340250667872728558⟩
               ⟨-1446200144484580199953957947428666756631, -1446200059413988469719342081585014898688⟩)

private def thm1Mu2D : DInt := DInt.ofRatInterval (-213661042001) 100000000000 (-213660892000) 100000000000

private def thm1BLit : DMat4 :=
  DMat4.ofRows
    (DVec4.of4 ⟨415124667329946337126055002893037239017, 415125347898083002672191314276885848630⟩
               ⟨170141183460469231731687303715884105728, 170141353601652692200919035403187821613⟩
               ⟨141784319550391026443072753096570088106, 141784319550391026443072753096570088107⟩
               ⟨36893488147419103232, 36893488147419103232⟩)
    (DVec4.of4 ⟨340282366920938463463374607431768211456, 340282707203305384401838070806375643225⟩
               ⟨-8290432723205246146966290512997379438232, -8290431872495926020950922469926227112736⟩
               ⟨8677200356483930818316052489510089392128, 8677200356483930818316052489510089392128⟩
               ⟨55340232221128654848, 55340232221128654848⟩)
    (DVec4.of4 ⟨567137278201564105772291012386280352426, 567137278201564105772291012386280352427⟩
               ⟨17354400712967861636632104979020178784256, 17354400712967861636632104979020178784256⟩
               ⟨-17194487650687435686652795962534117613272, -17194487140260482481575891364390828645834⟩
               ⟨55340232221128654848, 55340250667872728558⟩)
    (DVec4.of4 ⟨680564733841876926926749214863536422912, 680564733841876926926749214863536422912⟩
               ⟨510423550381407695195061911147652317184, 510423550381407695195061911147652317184⟩
               ⟨255211775190703847597530955573826158592, 255211860261295577832146821417478016535⟩
               ⟨-719149804002590144147017667888452504662, -719149208505045208835497222348255752992⟩)

private def thm1DenLit : DInt :=
  ⟨44830445513050113350492086878862775047033, 44830556628992938299595521365845769206869⟩

private def thm1EllLit : DVec4 :=
  DVec4.of4
    ⟨-253909697099298172259516425777072770822, -253908715506786463012339847492995702491⟩
    ⟨340282366920938463463374607431768211456, 340282366920938463463374607431768211456⟩
    ⟨335071388074850771112192204139859411959, 335073064904277242241903132578364276202⟩
    ⟨120142597171368530071924621749927907274, 120143667894400041758650305175733325800⟩

private def thm1ThBase : DInt :=
  ⟨338953138925153547590470800371487866880, 338953138925153547590470800371487866880⟩

private def thm1ThSq : DInt :=
  ⟨337629103226227166545195523807536742400, 337629103226227166545195523807536742400⟩

private def thm1ThChain : List DInt :=
  [ thm1ThSq,
    ⟨334996527668539756845113203973160960000, 334996527668539756845113203973160960000⟩,
    ⟨329792796980434334771171662233600000000, 329792796980434334771171662233600000000⟩,
    ⟨319626579315078487616775634918212890625, 319626579315078487616775634918212890625⟩,
    ⟨300224637347707118955778941481103115788, 300224637347707118955778941481103115789⟩,
    ⟨264882467129142401655421394886939322519, 264882467129142401655421394886939322522⟩ ]

private def thm1TcBase : DInt :=
  ⟨337623910929368631717566993311207522304, 337623910929368631717566993311207522304⟩

private def thm1TcSq : DInt :=
  ⟨334986224125232939282273501175963713536, 334986224125232939282273501175963713536⟩

private def thm1TcChain : List DInt :=
  [ thm1TcSq,
    ⟨329772510309807255718004718046088790016, 329772510309807255718004718046088790016⟩,
    ⟨319587257900139716707004363136015794176, 319587257900139716707004363136015794176⟩,
    ⟨300150772831143486965442740125182263296, 300150772831143486965442740125182263296⟩,
    ⟨264752144656571095732427635156409030559, 264752144656571095732427635156409030560⟩,
    ⟨205986865362728551492075509564946350614, 205986865362728551492075509564946350616⟩ ]

private def thm1PhLit : DVec4 :=
  DVec4.of4
    ⟨90339265356838859179183561759959693709, 90339265356838859179183561759959693710⟩
    ⟨89986377601538707385514875971834851155, 89986377601538707385514875971834851157⟩
    ⟨89634868314032696809790208487569871268, 89634868314032696809790208487569871270⟩
    ⟨70321855648528200088885961212403795320, 70321855648528200088885961212403795323⟩

private def thm1PcLit : DVec4 :=
  DVec4.of4
    ⟨94998809841352480906423560505348593023, 94998809841352480906423560505348593024⟩
    ⟨94256631639466914649342126438900557140, 94256631639466914649342126438900557141⟩
    ⟨93520251704783579378644141076096646537, 93520251704783579378644141076096646539⟩
    ⟨57506673735335488528964779411422414755, 57506673735335488528964779411422414757⟩

private theorem thm1MLit_mem {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 1000000) :
    thm1MLit.Mem (thm1ScaledGenerator ε) := by
  have hεD : thm1EpsD.Mem ε :=
    DInt.mem_ofRatInterval (by decide) (by decide) (by norm_num; linarith) (by norm_num; linarith)
  have hq : thm1BathWeightsD.Mem thm1BathWeights := by
    intro i
    rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
    · simpa only [thm1BathWeightsD, DVec4.of4, thm1BathWeights, Int.cast_one] using DInt.mem_ofInt 1
    · simpa only [thm1BathWeightsD, DVec4.of4, thm1BathWeights, Int.cast_one, Nat.cast_ofNat] using
        DInt.mem_ofRat 1 2 (by decide)
    · simpa only [thm1BathWeightsD, DVec4.of4, thm1BathWeights, Int.cast_one, Nat.cast_ofNat] using
        DInt.mem_ofRat 1 4 (by decide)
    · exact thm1DeltaD_mem
  have hd : thm1CondD.Mem (thm1Conductance ε) := by
    intro i j
    rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;> rcases fin4_eq_cases j with rfl | rfl | rfl | rfl <;>
      simp only [thm1CondD, DMat4.ofRows, DVec4.of4, thm1Conductance]
    all_goals first
      | (simpa only [Int.cast_zero] using DInt.mem_ofInt 0)
      | (simpa only [Int.cast_ofNat] using DInt.mem_ofInt 2)
      | (simpa only [Int.cast_ofNat] using DInt.mem_ofInt 3)
      | (simpa only [Int.cast_ofNat] using DInt.mem_ofInt 102)
      | (simpa only [Int.cast_ofNat, Nat.cast_ofNat] using DInt.mem_ofRat 5 3 (by decide))
      | (simpa only [Int.cast_one] using DInt.mem_add (DInt.mem_ofInt 1) hεD)
      | (simpa only [Int.cast_ofNat] using DInt.mem_add (DInt.mem_ofInt 3) hεD)
  have hM0 := DMat4.mem_fromConductances hq hd
  exact DMat4.mem_of_subset hM0 (by decide)

private theorem thm1PhLit_mem {U : ℝ} (hU : 0 < U) :
    thm1PhLit.Mem (thermalDist (thm1Energies U) (thm1BetaH U)) := by
  have hth0 : thm1ThBase.Mem (255 / 256 : ℝ) :=
    DInt.mem_of_subset
      (by simpa only [Int.cast_ofNat, Nat.cast_ofNat] using DInt.mem_ofRat 255 256 (by decide))
      (by decide)
  have hth2 : thm1ThSq.Mem ((255 / 256 : ℝ) ^ 2) :=
    DInt.mem_of_subset (by simpa only [sq] using DInt.mem_mul hth0 hth0) (by decide)
  have hth64 : (DInt.chainLast thm1ThBase thm1ThChain).Mem ((255 / 256 : ℝ) ^ 64) :=
    DInt.mem_of_checkSqChain thm1ThChain thm1ThBase (255 / 256 : ℝ) hth0 (by decide)
  let whD : DVec4 :=
    DVec4.of4 (DInt.ofInt 1) thm1ThBase thm1ThSq (DInt.chainLast thm1ThBase thm1ThChain)
  have hwh : whD.Mem (boltzmannWeight (thm1Energies U) (thm1BetaH U)) := by
    rw [thm1_boltzmannWeight_h hU]
    intro i
    rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
    · simpa only [whD, DVec4.of4, thm1PowerWeights, Int.cast_one] using DInt.mem_ofInt 1
    · exact hth0
    · exact hth2
    · exact hth64
  have hZ : whD.sum4.Mem (partitionFn (thm1Energies U) (thm1BetaH U)) := DVec4.mem_sum4 hwh
  have hZpos : 0 < whD.sum4.lo := by decide
  exact DVec4.mem_of_subset (DVec4.mem_thermal hwh hZ hZpos) (by decide)

private theorem thm1PcLit_mem {U : ℝ} (hU : 0 < U) :
    thm1PcLit.Mem (thermalDist (thm1Energies U) (thm1BetaC U)) := by
  have htc0 : thm1TcBase.Mem (127 / 128 : ℝ) :=
    DInt.mem_of_subset
      (by simpa only [Int.cast_ofNat, Nat.cast_ofNat] using DInt.mem_ofRat 127 128 (by decide))
      (by decide)
  have htc2 : thm1TcSq.Mem ((127 / 128 : ℝ) ^ 2) :=
    DInt.mem_of_subset (by simpa only [sq] using DInt.mem_mul htc0 htc0) (by decide)
  have htc64 : (DInt.chainLast thm1TcBase thm1TcChain).Mem ((127 / 128 : ℝ) ^ 64) :=
    DInt.mem_of_checkSqChain thm1TcChain thm1TcBase (127 / 128 : ℝ) htc0 (by decide)
  let wcD : DVec4 :=
    DVec4.of4 (DInt.ofInt 1) thm1TcBase thm1TcSq (DInt.chainLast thm1TcBase thm1TcChain)
  have hwc : wcD.Mem (boltzmannWeight (thm1Energies U) (thm1BetaC U)) := by
    rw [thm1_boltzmannWeight_c hU]
    intro i
    rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
    · simpa only [wcD, DVec4.of4, thm1PowerWeights, Int.cast_one] using DInt.mem_ofInt 1
    · exact htc0
    · exact htc2
    · exact htc64
  have hZ : wcD.sum4.Mem (partitionFn (thm1Energies U) (thm1BetaC U)) := DVec4.mem_sum4 hwc
  have hZpos : 0 < wcD.sum4.lo := by decide
  exact DVec4.mem_of_subset (DVec4.mem_thermal hwc hZ hZpos) (by decide)

/-- **Theorem 1** (`thm:main`) of the manuscript: for every `U > 0`, `τ > 0`, and
`0 < ε ≤ 10⁻⁶`, all four triplets strictly fail the AFG tests Eqs. (1)–(2), the nonzero
eigenvalues of `M_ε` are simple with slowest eigenvalue `λ_2 = μ_2 / τ` in
`(-2.13661042001 / τ, -2.13660892000 / τ)`, and with the unique slow left eigenvector `ℓ`
normalized by `ℓ_1 = 1` (1-based `ℓ_2 = 1`) and normalized right eigenvector `V_2` (`ℓᵀ V_2 = 1`),
the hot and cold amplitudes satisfy all 12-digit bounds of Theorem 1 and `|b(β_h)| < |b(β_c)|`
(for `ℓ` and hence for every nonzero left eigenvector `ℓ'` of `λ_2`). -/
theorem theorem1_main {U τ ε : ℝ} (hU : 0 < U) (hτ : 0 < τ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1000000) :
    let E := thm1Energies U
    let β_b := thm1BetaB U
    let β_h := thm1BetaH U
    let β_c := thm1BetaC U
    let M := thm1Generator U τ ε
    -- (0) Generator validity and temperature ordering
    (0 < β_h ∧ β_h < β_c ∧ β_c < β_b) ∧
    IsColumnConservative M ∧ HasPosOffDiag M ∧
    SatisfiesDetailedBalance M (boltzmannWeight E β_b) ∧
    -- (1) All four triplets fail strictly
    (∀ i j k : Fin 4, i < j → j < k → TripletFailsStrictly M E β_b i j k) ∧
    -- (2)-(3) Simple nonzero spectrum, slow mode, and exact amplitude bounds
    ∃ μ2 μ3 μ4 : ℝ,
      ((-213661042001 : ℝ) / 100000000000 < μ2 ∧ μ2 < (-213660892000 : ℝ) / 100000000000) ∧
      ((-425000150001 : ℝ) / 100000000000 < μ3 ∧ μ3 < (-424999999999 : ℝ) / 100000000000) ∧
      ((-7794672591334 : ℝ) / 100000000000 < μ4 ∧ μ4 < (-7794672441332 : ℝ) / 100000000000) ∧
      (∀ z : ℝ, charPoly4 M z = z * (z - μ2 / τ) * (z - μ3 / τ) * (z - μ4 / τ)) ∧
      ∃ ell V2 : Fin 4 → ℝ,
        IsLeftEigenvector M (μ2 / τ) ell ∧ ell 1 = 1 ∧
        IsRightEigenvector M (μ2 / τ) V2 ∧ dot ell V2 = 1 ∧
        ((398692971890 : ℝ) / 1000000000000 ≤ modeAmplitude E ell β_h ∧
          modeAmplitude E ell β_h ≤ (398695686013 : ℝ) / 1000000000000) ∧
        ((398971230884 : ℝ) / 1000000000000 ≤ modeAmplitude E ell β_c ∧
          modeAmplitude E ell β_c ≤ (398973922273 : ℝ) / 1000000000000) ∧
        ((278140493 : ℝ) / 1000000000000 ≤ modeAmplitude E ell β_c - modeAmplitude E ell β_h ∧
          modeAmplitude E ell β_c - modeAmplitude E ell β_h ≤ (278354761 : ℝ) / 1000000000000) ∧
        (0 < modeAmplitude E ell β_h ∧ modeAmplitude E ell β_h < modeAmplitude E ell β_c) ∧
        (|modeAmplitude E ell β_h| < |modeAmplitude E ell β_c|) ∧
        (∀ ell' : Fin 4 → ℝ, IsLeftEigenvector M (μ2 / τ) ell' →
          |modeAmplitude E ell' β_h| < |modeAmplitude E ell' β_c|) := by
  dsimp only
  have hτ0 : τ ≠ 0 := ne_of_gt hτ
  have hprops := thm1_generator_properties hU hτ (le_of_lt hε0)
  have htrip := thm1_triplets_fail hU hτ hε0 hε1
  obtain ⟨μ2, μ3, μ4, hμ2, hμ3, hμ4, hord, hfac_sc, _⟩ :=
    thm1_scaled_spectrum (le_of_lt hε0) hε1
  have hM_eq : thm1Generator U τ ε = fun i j => thm1ScaledGenerator ε i j / τ := by
    funext i j; exact thm1Generator_eq_div_tau hU i j
  have hfac : ∀ z : ℝ,
      charPoly4 (thm1Generator U τ ε) z = z * (z - μ2 / τ) * (z - μ3 / τ) * (z - μ4 / τ) := by
    intro z
    rw [hM_eq, charPoly4_div_scale _ τ z hτ0, hfac_sc (τ * z)]
    field_simp [hτ0] <;> ring
  have hchar_sc : charPoly4 (thm1ScaledGenerator ε) μ2 = 0 := by
    rw [hfac_sc μ2]; ring
  have hM_mem := thm1MLit_mem (le_of_lt hε0) hε1
  have hμ2_mem : thm1Mu2D.Mem μ2 :=
    DInt.mem_ofRatInterval (by decide) (by decide)
      (by simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using le_of_lt hμ2.1)
      (by simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using le_of_lt hμ2.2)
  have hB_mem : thm1BLit.Mem (leftEigenMatrix (thm1ScaledGenerator ε) μ2) :=
    DMat4.mem_of_subset (DMat4.mem_leftEigen hM_mem hμ2_mem) (by decide)
  have hden_mem : thm1DenLit.Mem (minor3 (leftEigenMatrix (thm1ScaledGenerator ε) μ2) 1 1) :=
    DInt.mem_of_subset (DMat4.mem_minor3 hB_mem 1 1) (by decide)
  have hden_pos_val : 0 < minor3 (leftEigenMatrix (thm1ScaledGenerator ε) μ2) 1 1 :=
    DInt.mem_pos hden_mem (by decide)
  have hden_ne : minor3 (leftEigenMatrix (thm1ScaledGenerator ε) μ2) 1 1 ≠ 0 :=
    ne_of_gt hden_pos_val
  obtain ⟨hell_sc, hell1, huniq_sc⟩ :=
    leftEigenvector_cramer1 (thm1ScaledGenerator ε) μ2 hchar_sc hden_ne
  let ell := cramerSolve1 (leftEigenMatrix (thm1ScaledGenerator ε) μ2)
  change ell 1 = 1 at hell1
  have hell_M : IsLeftEigenvector (thm1Generator U τ ε) (μ2 / τ) ell := by
    refine ⟨hell_sc.1, fun j => ?_⟩
    calc ∑ i : Fin 4, thm1Generator U τ ε i j * ell i
        = ∑ i : Fin 4, (thm1ScaledGenerator ε i j * ell i) / τ := by
          apply Finset.sum_congr rfl; intro i _; rw [thm1Generator_eq_div_tau hU i j]; ring
      _ = (∑ i : Fin 4, thm1ScaledGenerator ε i j * ell i) / τ := by rw [← Finset.sum_div]
      _ = (μ2 * ell j) / τ := by rw [hell_sc.2 j]
      _ = (μ2 / τ) * ell j := by ring
  obtain ⟨V2, hV2, hdot1⟩ :=
    rightEigenvector_of_leftEigenvector (thm1Generator U τ ε)
      (thermalDist (thm1Energies U) (thm1BetaB U)) ell (μ2 / τ)
      (fun i => thermalDist_pos (by decide) _ _ i) hprops.2.2.2 hell_M
  have hell_mem : thm1EllLit.Mem ell :=
    DVec4.mem_of_subset (DMat4.mem_cramer1 hB_mem hden_mem (by decide)) (by decide)
  have hph_mem := thm1PhLit_mem hU
  have hpc_mem := thm1PcLit_mem hU
  have hbh_mem : (thm1EllLit.dot thm1PhLit).Mem (modeAmplitude (thm1Energies U) ell (thm1BetaH U)) :=
    DVec4.mem_dot hell_mem hph_mem
  have hbc_mem : (thm1EllLit.dot thm1PcLit).Mem (modeAmplitude (thm1Energies U) ell (thm1BetaC U)) :=
    DVec4.mem_dot hell_mem hpc_mem
  have hgap_eq : modeAmplitude (thm1Energies U) ell (thm1BetaC U) -
      modeAmplitude (thm1Energies U) ell (thm1BetaH U) =
      dot ell (fun i => thermalDist (thm1Energies U) (thm1BetaC U) i -
        thermalDist (thm1Energies U) (thm1BetaH U) i) := by
    unfold modeAmplitude dot
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  have hgap_mem : (thm1EllLit.dot (thm1PcLit.sub thm1PhLit)).Mem
      (modeAmplitude (thm1Energies U) ell (thm1BetaC U) -
       modeAmplitude (thm1Energies U) ell (thm1BetaH U)) := by
    rw [hgap_eq]
    exact DVec4.mem_dot hell_mem (DVec4.mem_sub hpc_mem hph_mem)
  have hbh_lo : (398692971890 : ℝ) / 1000000000000 ≤ modeAmplitude (thm1Energies U) ell (thm1BetaH U) := by
    simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
      DInt.mem_geRat hbh_mem (by decide) (by decide : (thm1EllLit.dot thm1PhLit).geRat 398692971890 1000000000000 = true)
  have hbh_hi : modeAmplitude (thm1Energies U) ell (thm1BetaH U) ≤ (398695686013 : ℝ) / 1000000000000 := by
    simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
      DInt.mem_leRat hbh_mem (by decide) (by decide : (thm1EllLit.dot thm1PhLit).leRat 398695686013 1000000000000 = true)
  have hbc_lo : (398971230884 : ℝ) / 1000000000000 ≤ modeAmplitude (thm1Energies U) ell (thm1BetaC U) := by
    simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
      DInt.mem_geRat hbc_mem (by decide) (by decide : (thm1EllLit.dot thm1PcLit).geRat 398971230884 1000000000000 = true)
  have hbc_hi : modeAmplitude (thm1Energies U) ell (thm1BetaC U) ≤ (398973922273 : ℝ) / 1000000000000 := by
    simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
      DInt.mem_leRat hbc_mem (by decide) (by decide : (thm1EllLit.dot thm1PcLit).leRat 398973922273 1000000000000 = true)
  have hgap_lo : (278140493 : ℝ) / 1000000000000 ≤
      modeAmplitude (thm1Energies U) ell (thm1BetaC U) - modeAmplitude (thm1Energies U) ell (thm1BetaH U) := by
    simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
      DInt.mem_geRat hgap_mem (by decide)
        (by decide : (thm1EllLit.dot (thm1PcLit.sub thm1PhLit)).geRat 278140493 1000000000000 = true)
  have hgap_hi :
      modeAmplitude (thm1Energies U) ell (thm1BetaC U) - modeAmplitude (thm1Energies U) ell (thm1BetaH U) ≤
      (278354761 : ℝ) / 1000000000000 := by
    simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
      DInt.mem_leRat hgap_mem (by decide)
        (by decide : (thm1EllLit.dot (thm1PcLit.sub thm1PhLit)).leRat 278354761 1000000000000 = true)
  have hbh_pos : 0 < modeAmplitude (thm1Energies U) ell (thm1BetaH U) := by linarith
  have hlt : modeAmplitude (thm1Energies U) ell (thm1BetaH U) <
      modeAmplitude (thm1Energies U) ell (thm1BetaC U) := by linarith
  have habs_lt : |modeAmplitude (thm1Energies U) ell (thm1BetaH U)| <
      |modeAmplitude (thm1Energies U) ell (thm1BetaC U)| := by
    rw [abs_of_pos hbh_pos, abs_of_pos (lt_trans hbh_pos hlt)]
    exact hlt
  refine ⟨thm1_beta_order hU, hprops.1, hprops.2.1, hprops.2.2.1, htrip,
    μ2, μ3, μ4, hμ2, hμ3, hμ4, hfac, ell, V2, hell_M, hell1, hV2, hdot1,
    ⟨hbh_lo, hbh_hi⟩, ⟨hbc_lo, hbc_hi⟩, ⟨hgap_lo, hgap_hi⟩, ⟨hbh_pos, hlt⟩, habs_lt, ?_⟩
  intro ell' hell'
  have hell'_sc : IsLeftEigenvector (thm1ScaledGenerator ε) μ2 ell' := by
    refine ⟨hell'.1, fun j => ?_⟩
    have hj := hell'.2 j
    have hsum : ∑ i : Fin 4, thm1ScaledGenerator ε i j * ell' i =
        τ * ∑ i : Fin 4, thm1Generator U τ ε i j * ell' i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [thm1Generator_eq_div_tau hU i j]
      field_simp [hτ0] <;> ring
    rw [hsum, hj]
    field_simp [hτ0] <;> ring
  obtain ⟨hc_ne, hscale⟩ := huniq_sc ell' hell'_sc
  exact directMpemba_of_scale (thm1Energies U) ell ell' (ell' 1)
    (thm1BetaH U) (thm1BetaC U) hc_ne hscale habs_lt

private lemma pow_lt_pow_of_lt_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ {n : ℕ}, 0 < n → a ^ n < b ^ n
  | 0, hn => absurd hn (Nat.lt_irrefl 0)
  | 1, _ => by simp only [pow_one]; exact hab
  | n + 2, _ => by
    have ih : a ^ (n + 1) < b ^ (n + 1) := pow_lt_pow_of_lt_pos ha hab (Nat.succ_pos n)
    have hap : 0 < a ^ (n + 1) := pow_pos ha (n + 1)
    have hbp : 0 < b := lt_trans ha hab
    rw [pow_succ a (n + 1), pow_succ b (n + 1)]
    nlinarith

/-- **Remark 2** (Sign of `b`) of the manuscript: for every `U > 0`, `τ > 0`, `0 < ε ≤ 10⁻⁶`,
and the slow left eigenvector `ℓ` of Theorem 1 normalized by `ℓ_1 = 1` (1-based `ℓ_2 = 1`),
we have `ℓ_0 < 0 < ℓ_3 < ℓ_2 < ℓ_1 = 1` (so `ℓ` is not monotone in energy) and `b(β) > 0`
for all `0 ≤ β < β_b` (no strong Mpemba zero on `[0, β_b)`). -/
theorem remark2_sign_and_nonmonotone {U τ ε : ℝ} (hU : 0 < U) (hτ : 0 < τ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1000000) :
    ∃ μ2 : ℝ, ∃ ell : Fin 4 → ℝ,
      IsLeftEigenvector (thm1Generator U τ ε) (μ2 / τ) ell ∧ ell 1 = 1 ∧
      (ell 0 < 0 ∧ 0 < ell 3 ∧ ell 3 < ell 2 ∧ ell 2 < ell 1) ∧
      (¬ Monotone ell ∧ ¬ Antitone ell) ∧
      (∀ β : ℝ, 0 ≤ β → β < thm1BetaB U → 0 < modeAmplitude (thm1Energies U) ell β) := by
  have hprops := thm1_generator_properties hU hτ (le_of_lt hε0)
  obtain ⟨μ2, _, _, hμ2, _, _, hord, hfac_sc, _⟩ := thm1_scaled_spectrum (le_of_lt hε0) hε1
  have hchar_sc : charPoly4 (thm1ScaledGenerator ε) μ2 = 0 := by rw [hfac_sc μ2]; ring
  have hM_mem := thm1MLit_mem (le_of_lt hε0) hε1
  have hμ2_mem : thm1Mu2D.Mem μ2 :=
    DInt.mem_ofRatInterval (by decide) (by decide)
      (by simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using le_of_lt hμ2.1)
      (by simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using le_of_lt hμ2.2)
  have hB_mem : thm1BLit.Mem (leftEigenMatrix (thm1ScaledGenerator ε) μ2) :=
    DMat4.mem_of_subset (DMat4.mem_leftEigen hM_mem hμ2_mem) (by decide)
  have hden_mem : thm1DenLit.Mem (minor3 (leftEigenMatrix (thm1ScaledGenerator ε) μ2) 1 1) :=
    DInt.mem_of_subset (DMat4.mem_minor3 hB_mem 1 1) (by decide)
  have hden_ne : minor3 (leftEigenMatrix (thm1ScaledGenerator ε) μ2) 1 1 ≠ 0 :=
    ne_of_gt (DInt.mem_pos hden_mem (by decide))
  obtain ⟨hell_sc, hell1, _⟩ :=
    leftEigenvector_cramer1 (thm1ScaledGenerator ε) μ2 hchar_sc hden_ne
  let ell := cramerSolve1 (leftEigenMatrix (thm1ScaledGenerator ε) μ2)
  change ell 1 = 1 at hell1
  have hell_M : IsLeftEigenvector (thm1Generator U τ ε) (μ2 / τ) ell := by
    refine ⟨hell_sc.1, fun j => ?_⟩
    calc ∑ i : Fin 4, thm1Generator U τ ε i j * ell i
        = ∑ i : Fin 4, (thm1ScaledGenerator ε i j * ell i) / τ := by
          apply Finset.sum_congr rfl; intro i _; rw [thm1Generator_eq_div_tau hU i j]; ring
      _ = (∑ i : Fin 4, thm1ScaledGenerator ε i j * ell i) / τ := by rw [← Finset.sum_div]
      _ = (μ2 * ell j) / τ := by rw [hell_sc.2 j]
      _ = (μ2 / τ) * ell j := by ring
  have hell_mem : thm1EllLit.Mem ell :=
    DVec4.mem_of_subset (DMat4.mem_cramer1 hB_mem hden_mem (by decide)) (by decide)
  have h0_lt : ell 0 < 0 := DInt.mem_neg_of_isNeg (hell_mem 0) (by decide)
  have h3_pos : 0 < ell 3 := DInt.mem_pos (hell_mem 3) (by decide)
  have h3_hi : ell 3 < (36 : ℝ) / 100 := by
    simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
      DInt.mem_ltRat (hell_mem 3) (by decide) (by decide : (thm1EllLit 3).ltRat 36 100 = true)
  have h2_lo : (98 : ℝ) / 100 < ell 2 := by
    simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
      DInt.mem_gtRat (hell_mem 2) (by decide) (by decide : (thm1EllLit 2).gtRat 98 100 = true)
  have h2_hi : ell 2 < (99 : ℝ) / 100 := by
    simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
      DInt.mem_ltRat (hell_mem 2) (by decide) (by decide : (thm1EllLit 2).ltRat 99 100 = true)
  have h32 : ell 3 < ell 2 := by linarith
  have h21 : ell 2 < ell 1 := by rw [hell1]; linarith
  have hnot_mono : ¬ Monotone ell := fun hm => by
    have hle : ell 2 ≤ ell 3 := hm (by decide : (2 : Fin 4) ≤ 3)
    linarith
  have hnot_anti : ¬ Antitone ell := fun ha => by
    have hle : ell 1 ≤ ell 0 := ha (by decide : (0 : Fin 4) ≤ 1)
    linarith
  have hstat := stationary_of_detailedBalance (thm1Generator U τ ε)
    (thermalDist (thm1Energies U) (thm1BetaB U)) hprops.1 hprops.2.2.2
  have hlam_ne : μ2 / τ ≠ 0 := div_ne_zero (ne_of_lt hord.2.2) (ne_of_gt hτ)
  have horth : modeAmplitude (thm1Energies U) ell (thm1BetaB U) = 0 :=
    leftEigenvector_orthog_stationary _ _ ell (μ2 / τ) hstat hell_M.2 hlam_ne
  refine ⟨μ2, ell, hell_M, hell1, ⟨h0_lt, h3_pos, h32, h21⟩, ⟨hnot_mono, hnot_anti⟩, ?_⟩
  intro β _ hβ
  have hZb_pos : 0 < partitionFn (thm1Energies U) (thm1BetaB U) :=
    partitionFn_pos (by decide) _ _
  have hZ_pos : 0 < partitionFn (thm1Energies U) β :=
    partitionFn_pos (by decide) _ _
  have hNb_zero : dot ell (boltzmannWeight (thm1Energies U) (thm1BetaB U)) = 0 := by
    rw [modeAmplitude_eq_dot_div] at horth
    rcases div_eq_zero_iff.1 horth with h | h
    · exact h
    · exact absurd h (ne_of_gt hZb_pos)
  let t : ℝ := Real.exp (-β * U)
  have ht_gt : (1 / 2 : ℝ) < t := by
    have hlt_arg : -Real.log 2 < -β * U := by
      unfold thm1BetaB at hβ
      have h1 : β * U < Real.log 2 := (lt_div_iff₀ hU).1 hβ
      linarith
    have hexp_half : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num), inv_eq_one_div]
    rw [← hexp_half]
    exact Real.exp_lt_exp.2 hlt_arg
  have h2_lt : (1 / 2 : ℝ) ^ 2 < t ^ 2 := pow_lt_pow_of_lt_pos (by norm_num) ht_gt (by decide)
  have h64_lt : (1 / 2 : ℝ) ^ 64 < t ^ 64 := pow_lt_pow_of_lt_pos (by norm_num) ht_gt (by decide)
  have hNb_exp : dot ell (boltzmannWeight (thm1Energies U) (thm1BetaB U)) =
      ell 0 + ell 1 * (1 / 2) + ell 2 * (1 / 2) ^ 2 + ell 3 * (1 / 2) ^ 64 := by
    rw [thm1_boltzmannWeight_b hU]
    unfold dot
    rw [Fin.sum_univ_four]
    simp only [thm1BathWeights, thm1Delta]
    rw [one_div_pow]
    ring
  have hN_exp : dot ell (boltzmannWeight (thm1Energies U) β) =
      ell 0 + ell 1 * t + ell 2 * t ^ 2 + ell 3 * t ^ 64 := by
    rw [thm1_boltzmannWeight_eq_power]
    unfold dot
    rw [Fin.sum_univ_four]
    simp only [thm1PowerWeights, t]
    ring
  have hN_pos : 0 < dot ell (boltzmannWeight (thm1Energies U) β) := by
    rw [hN_exp]
    have h1pos : 0 < ell 1 := by rw [hell1]; norm_num
    have h2pos : 0 < ell 2 := lt_trans h3_pos h32
    have hm1 : ell 1 * (1 / 2) < ell 1 * t := mul_lt_mul_of_pos_left ht_gt h1pos
    have hm2 : ell 2 * (1 / 2) ^ 2 < ell 2 * t ^ 2 := mul_lt_mul_of_pos_left h2_lt h2pos
    have hm3 : ell 3 * (1 / 2) ^ 64 < ell 3 * t ^ 64 := mul_lt_mul_of_pos_left h64_lt h3_pos
    linarith [hNb_zero, hNb_exp, hm1, hm2, hm3]
  rw [modeAmplitude_eq_dot_div]
  exact div_pos hN_pos hZ_pos

end MpembaFourState
