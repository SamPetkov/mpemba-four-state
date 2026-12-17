/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under CC BY 4.0 / MIT compatible terms as part of `SamPetkov/mpemba-four-state`.
Author: Samuil Petkov
-/
import MpembaFourState.MarkovChain

/-!
# Mechanism lemmas (Section 6: Lemmas 5 and 6)

This module formalizes the two general `N`-level lemmas of Section 6 of the manuscript:
- **Lemma 5** (`lemma5_monotone_no_mpemba`): if the slow left eigenvector `ℓ` is monotone in
  the energy (`ℓ_0 ≤ ⋯ ≤ ℓ_{N-1}` or `ℓ_0 ≥ ⋯ ≥ ℓ_{N-1}`), then `|b(β)|` is strictly decreasing
  on `(-∞, β_b]` (and in particular on `[0, β_b]`), excluding any direct Mpemba effect.
- **Lemma 6** (`lemma6_elimination_identity`, `lemma6_elimination_detailed_balance`): exact
  elimination of a level `m` from the eigen-equation `Mᵀ ℓ = λ ℓ` when `γ_m + λ ≠ 0`,
  producing the `λ`-dependent effective couplings `ã_{ji} = a_{ji} + a_{jm} a_{mi} / (γ_m + λ)`
  and preserving detailed balance with respect to `π(β_b)`.
-/

namespace MpembaFourState

private lemma exists_strict_step_of_monotone_orthog {N : ℕ} (hN : 0 < N)
    (E : Fin N → ℝ) (β_b : ℝ) (ell : Fin N → ℝ)
    (hell_ne : ell ≠ 0) (horth : modeAmplitude E ell β_b = 0)
    (hmono : Monotone ell) :
    ∃ i0 j0 : Fin N, i0 < j0 ∧ ell i0 < ell j0 := by
  by_contra hno
  have hconst : ∀ i : Fin N, ell i = ell ⟨0, hN⟩ := by
    intro i
    have h0le : (⟨0, hN⟩ : Fin N) ≤ i := Nat.zero_le i.val
    rcases eq_or_lt_of_le h0le with hEq | hLt
    · rw [← hEq]
    · have hle : ell ⟨0, hN⟩ ≤ ell i := hmono (le_of_lt hLt)
      have hnotlt : ¬ (ell ⟨0, hN⟩ < ell i) := fun hlt => hno ⟨⟨0, hN⟩, i, hLt, hlt⟩
      linarith
  have hval0 : ell ⟨0, hN⟩ = 0 := by
    have hsum : modeAmplitude E ell β_b = ell ⟨0, hN⟩ * ∑ i : Fin N, thermalDist E β_b i := by
      unfold modeAmplitude dot
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hconst i]
    rw [horth, sum_thermalDist hN E β_b, mul_one] at hsum
    exact hsum.symm
  apply hell_ne
  funext i
  rw [hconst i, hval0]
  rfl

private lemma modeAmplitude_diff_identity {N : ℕ} (hN : 0 < N)
    (E : Fin N → ℝ) (ell : Fin N → ℝ) (β1 β2 : ℝ) :
    (modeAmplitude E ell β1 - modeAmplitude E ell β2) *
      (2 * partitionFn E β1 * partitionFn E β2) =
    ∑ i : Fin N, ∑ j : Fin N,
      (boltzmannWeight E β1 i * boltzmannWeight E β2 j -
       boltzmannWeight E β1 j * boltzmannWeight E β2 i) * (ell i - ell j) := by
  have hZ1 : partitionFn E β1 ≠ 0 := ne_of_gt (partitionFn_pos hN E β1)
  have hZ2 : partitionFn E β2 ≠ 0 := ne_of_gt (partitionFn_pos hN E β2)
  let w1 := boltzmannWeight E β1
  let w2 := boltzmannWeight E β2
  have hnum1 : modeAmplitude E ell β1 = (∑ i : Fin N, ell i * w1 i) / partitionFn E β1 :=
    modeAmplitude_eq_dot_div E ell β1
  have hnum2 : modeAmplitude E ell β2 = (∑ i : Fin N, ell i * w2 i) / partitionFn E β2 :=
    modeAmplitude_eq_dot_div E ell β2
  have hlhs :
      (modeAmplitude E ell β1 - modeAmplitude E ell β2) *
        (2 * partitionFn E β1 * partitionFn E β2) =
      2 * (∑ i : Fin N, ell i * w1 i) * partitionFn E β2 -
      2 * (∑ i : Fin N, ell i * w2 i) * partitionFn E β1 := by
    rw [hnum1, hnum2]
    field_simp [hZ1, hZ2] <;> ring
  have hT1 :
      ∑ i : Fin N, ∑ j : Fin N, w1 i * w2 j * ell i =
      (∑ i : Fin N, ell i * w1 i) * partitionFn E β2 := by
    unfold partitionFn
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change w1 i * w2 j * ell i = ell i * w1 i * w2 j
    ring
  have hT2 :
      ∑ i : Fin N, ∑ j : Fin N, w1 i * w2 j * ell j =
      (∑ j : Fin N, ell j * w2 j) * partitionFn E β1 := by
    rw [Finset.sum_comm]
    unfold partitionFn
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change w1 i * w2 j * ell j = ell j * w2 j * w1 i
    ring
  have hT3 :
      ∑ i : Fin N, ∑ j : Fin N, w1 j * w2 i * ell i =
      (∑ i : Fin N, ell i * w2 i) * partitionFn E β1 := by
    unfold partitionFn
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change w1 j * w2 i * ell i = ell i * w2 i * w1 j
    ring
  have hT4 :
      ∑ i : Fin N, ∑ j : Fin N, w1 j * w2 i * ell j =
      (∑ j : Fin N, ell j * w1 j) * partitionFn E β2 := by
    rw [Finset.sum_comm]
    unfold partitionFn
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change w1 j * w2 i * ell j = ell j * w1 j * w2 i
    ring
  have hrhs :
      ∑ i : Fin N, ∑ j : Fin N, (w1 i * w2 j - w1 j * w2 i) * (ell i - ell j) =
      (∑ i : Fin N, ∑ j : Fin N, w1 i * w2 j * ell i) -
      (∑ i : Fin N, ∑ j : Fin N, w1 i * w2 j * ell j) -
      (∑ i : Fin N, ∑ j : Fin N, w1 j * w2 i * ell i) +
      (∑ i : Fin N, ∑ j : Fin N, w1 j * w2 i * ell j) := by
    have hsplit : ∀ i j : Fin N,
        (w1 i * w2 j - w1 j * w2 i) * (ell i - ell j) =
        w1 i * w2 j * ell i - w1 i * w2 j * ell j - w1 j * w2 i * ell i + w1 j * w2 i * ell j := by
      intro i j; ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hlhs, hrhs, hT1, hT2, hT3, hT4]
  ring

private lemma pair_weight_diff_neg {N : ℕ}
    (E : Fin N → ℝ) (hE : StrictMono E) {β1 β2 : ℝ} (hβ : β1 < β2)
    {i j : Fin N} (hij : i < j) :
    boltzmannWeight E β1 i * boltzmannWeight E β2 j -
      boltzmannWeight E β1 j * boltzmannWeight E β2 i < 0 := by
  unfold boltzmannWeight
  rw [← Real.exp_add, ← Real.exp_add]
  have hEij : E i < E j := hE hij
  have hexp : -β1 * E i + -β2 * E j < -β1 * E j + -β2 * E i := by nlinarith
  linarith [Real.exp_lt_exp.2 hexp]

private lemma strictAnti_modeAmplitude_of_monotone {N : ℕ} (hN : 0 < N)
    (E : Fin N → ℝ) (hE : StrictMono E) (β_b : ℝ) (ell : Fin N → ℝ)
    (hell_ne : ell ≠ 0) (horth : modeAmplitude E ell β_b = 0)
    (hmono : Monotone ell) :
    ∀ {β1 β2 : ℝ}, β1 < β2 → modeAmplitude E ell β2 < modeAmplitude E ell β1 := by
  intro β1 β2 hβ
  obtain ⟨i0, j0, hij0, hell0⟩ :=
    exists_strict_step_of_monotone_orthog hN E β_b ell hell_ne horth hmono
  let term : Fin N → Fin N → ℝ := fun i j =>
    (boltzmannWeight E β1 i * boltzmannWeight E β2 j -
     boltzmannWeight E β1 j * boltzmannWeight E β2 i) * (ell i - ell j)
  have hterm_nonneg : ∀ i j : Fin N, 0 ≤ term i j := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · have h1 := pair_weight_diff_neg E hE hβ hij
      have h2 : ell i ≤ ell j := hmono (le_of_lt hij)
      dsimp only [term]
      nlinarith
    · dsimp only [term]
      ring_nf
      exact le_refl 0
    · have h1 := pair_weight_diff_neg E hE hβ hji
      have h2 : ell j ≤ ell i := hmono (le_of_lt hji)
      dsimp only [term]
      nlinarith
  have hterm_pos : 0 < term i0 j0 := by
    have h1 := pair_weight_diff_neg E hE hβ hij0
    dsimp only [term]
    nlinarith
  have hrow_pos : 0 < ∑ j : Fin N, term i0 j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
    have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase j0, term i0 j :=
      Finset.sum_nonneg (fun j _ => hterm_nonneg i0 j)
    linarith
  have hsum_pos : 0 < ∑ i : Fin N, ∑ j : Fin N, term i j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase i0, ∑ j : Fin N, term i j :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hterm_nonneg i j))
    linarith
  have hid := modeAmplitude_diff_identity hN E ell β1 β2
  have hZpos : 0 < 2 * partitionFn E β1 * partitionFn E β2 := by
    have h1 := partitionFn_pos hN E β1
    have h2 := partitionFn_pos hN E β2
    positivity
  have hprod_pos :
      0 < (modeAmplitude E ell β1 - modeAmplitude E ell β2) *
        (2 * partitionFn E β1 * partitionFn E β2) := by
    rw [hid]
    exact hsum_pos
  nlinarith

/-- **Lemma 5** (`lem:monotone`) of the manuscript: if `ell ≠ 0` is orthogonal to `π(β_b)`
and monotone (increasing or decreasing) in the strictly increasing energies `E`, then `|b(β)|`
is strictly decreasing on `(-∞, β_b]` (hence on `[0, β_b]`). In particular, no direct Mpemba
effect can occur. -/
theorem lemma5_monotone_no_mpemba {N : ℕ} (hN : 0 < N)
    (E : Fin N → ℝ) (hE : StrictMono E)
    (β_b : ℝ) (ell : Fin N → ℝ)
    (hell_ne : ell ≠ 0) (horth : modeAmplitude E ell β_b = 0)
    (hmono : Monotone ell ∨ Antitone ell) :
    ∀ {β_h β_c : ℝ}, β_h < β_c → β_c ≤ β_b →
      |modeAmplitude E ell β_c| < |modeAmplitude E ell β_h| := by
  rcases hmono with hinc | hdec
  · intro β_h β_c hhc hcb
    have hlt : modeAmplitude E ell β_c < modeAmplitude E ell β_h :=
      strictAnti_modeAmplitude_of_monotone hN E hE β_b ell hell_ne horth hinc hhc
    have hc_nonneg : 0 ≤ modeAmplitude E ell β_c := by
      rcases eq_or_lt_of_le hcb with rfl | hlt_cb
      · rw [horth]
      · have h := strictAnti_modeAmplitude_of_monotone hN E hE β_b ell hell_ne horth hinc hlt_cb
        linarith
    have hh_nonneg : 0 ≤ modeAmplitude E ell β_h := le_of_lt (lt_of_le_of_lt hc_nonneg hlt)
    rw [abs_of_nonneg hc_nonneg, abs_of_nonneg hh_nonneg]
    exact hlt
  · intro β_h β_c hhc hcb
    let ell' : Fin N → ℝ := fun i => -ell i
    have hell'_ne : ell' ≠ 0 := by
      intro h0
      apply hell_ne
      funext i
      have hi : -ell i = 0 := congr_fun h0 i
      change ell i = 0
      linarith
    have hneg_amp : ∀ β : ℝ, modeAmplitude E ell' β = -modeAmplitude E ell β := by
      intro β
      have h := modeAmplitude_scale E ell (-1) β
      have heq : ell' = fun i => (-1 : ℝ) * ell i := by
        funext i
        dsimp only [ell']
        ring
      rw [heq, h]
      ring
    have horth' : modeAmplitude E ell' β_b = 0 := by
      rw [hneg_amp, horth, neg_zero]
    have hinc' : Monotone ell' := fun i j hij => neg_le_neg (hdec hij)
    have hlt : modeAmplitude E ell' β_c < modeAmplitude E ell' β_h :=
      strictAnti_modeAmplitude_of_monotone hN E hE β_b ell' hell'_ne horth' hinc' hhc
    have hc_nonneg : 0 ≤ modeAmplitude E ell' β_c := by
      rcases eq_or_lt_of_le hcb with rfl | hlt_cb
      · rw [horth']
      · have h := strictAnti_modeAmplitude_of_monotone hN E hE β_b ell' hell'_ne horth' hinc' hlt_cb
        linarith
    have hh_nonneg : 0 ≤ modeAmplitude E ell' β_h := le_of_lt (lt_of_le_of_lt hc_nonneg hlt)
    have habs_c : |modeAmplitude E ell β_c| = modeAmplitude E ell' β_c := by
      rw [← abs_neg, ← hneg_amp, abs_of_nonneg hc_nonneg]
    have habs_h : |modeAmplitude E ell β_h| = modeAmplitude E ell' β_h := by
      rw [← abs_neg, ← hneg_amp, abs_of_nonneg hh_nonneg]
    rw [habs_c, habs_h]
    exact hlt

/-- Corollary of Lemma 5 directly in terms of a reversible generator `M` and a nonzero eigenvalue
`lam ≠ 0` with left eigenvector `ell`. -/
theorem lemma5_monotone_no_mpemba_of_generator {N : ℕ} (hN : 0 < N)
    (E : Fin N → ℝ) (hE : StrictMono E) (β_b : ℝ)
    (M : Fin N → Fin N → ℝ) (hcons : IsColumnConservative M)
    (hdb : SatisfiesDetailedBalance M (boltzmannWeight E β_b))
    (lam : ℝ) (hlam : lam ≠ 0) (ell : Fin N → ℝ) (hell : IsLeftEigenvector M lam ell)
    (hmono : Monotone ell ∨ Antitone ell) :
    ∀ {β_h β_c : ℝ}, β_h < β_c → β_c ≤ β_b →
      |modeAmplitude E ell β_c| < |modeAmplitude E ell β_h| := by
  have hdb_pi := detailedBalance_thermalDist_of_weights M E β_b hdb
  have hstat := stationary_of_detailedBalance M (thermalDist E β_b) hcons hdb_pi
  have horth : modeAmplitude E ell β_b = 0 :=
    leftEigenvector_orthog_stationary M (thermalDist E β_b) ell lam hstat hell.2 hlam
  intro β_h β_c
  exact lemma5_monotone_no_mpemba hN E hE β_b ell hell.1 horth hmono

/-! ### Exact elimination of a level (Section 6, Lemma 6) -/

/-- Escape rate `γ_m = ∑_{j ≠ m} a_{jm}` of level `m`. -/
def escapeRate {N : ℕ} (M : Fin N → Fin N → ℝ) (m : Fin N) : ℝ :=
  ∑ j ∈ Finset.univ.erase m, M j m

theorem escapeRate_eq_neg_diag {N : ℕ} (M : Fin N → Fin N → ℝ)
    (hcons : IsColumnConservative M) (m : Fin N) :
    escapeRate M m = -M m m := by
  have h := hcons m
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)] at h
  unfold escapeRate
  linarith

/-- Effective coupling `ã_{ji} = a_{ji} + a_{jm} a_{mi} / (γ_m + λ)` after eliminating level `m`. -/
noncomputable def effectiveRate {N : ℕ} (M : Fin N → Fin N → ℝ) (lam : ℝ) (m j i : Fin N) : ℝ :=
  M j i + M j m * M m i / (escapeRate M m + lam)

private lemma row_diff_form {N : ℕ} (M : Fin N → Fin N → ℝ)
    (hcons : IsColumnConservative M) (lam : ℝ) (ell : Fin N → ℝ)
    (heig : ∀ k : Fin N, ∑ j : Fin N, M j k * ell j = lam * ell k) (k : Fin N) :
    ∑ j ∈ Finset.univ.erase k, M j k * (ell j - ell k) = lam * ell k := by
  have hdiag : M k k = -(∑ j ∈ Finset.univ.erase k, M j k) := by
    have hc := hcons k
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hc
    linarith
  have hk := heig k
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hdiag] at hk
  calc ∑ j ∈ Finset.univ.erase k, M j k * (ell j - ell k)
      = ∑ j ∈ Finset.univ.erase k, (M j k * ell j - M j k * ell k) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ = (∑ j ∈ Finset.univ.erase k, M j k * ell j) -
        (∑ j ∈ Finset.univ.erase k, M j k * ell k) := Finset.sum_sub_distrib _ _
    _ = (∑ j ∈ Finset.univ.erase k, M j k * ell j) -
        (∑ j ∈ Finset.univ.erase k, M j k) * ell k := by rw [Finset.sum_mul]
    _ = -(∑ j ∈ Finset.univ.erase k, M j k) * ell k +
        ∑ j ∈ Finset.univ.erase k, M j k * ell j := by ring
    _ = lam * ell k := hk

private lemma erase_comm_univ {N : ℕ} (m i : Fin N) :
    (Finset.univ.erase i).erase m = (Finset.univ.erase m).erase i := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  exact and_comm

/-- **Lemma 6** (`lem:elim`, eigen-equation) of the manuscript: eliminating level `m` with
`γ_m + λ ≠ 0` from `Mᵀ ℓ = λ ℓ` gives for every `i ≠ m`,
`∑_{j ≠ i, m} ã_{ji} (ℓ_j - ℓ_i) = λ (1 + a_{mi} / (γ_m + λ)) ℓ_i`. -/
theorem lemma6_elimination_identity {N : ℕ}
    (M : Fin N → Fin N → ℝ) (hcons : IsColumnConservative M)
    (lam : ℝ) (ell : Fin N → ℝ)
    (heig : ∀ k : Fin N, ∑ j : Fin N, M j k * ell j = lam * ell k)
    (m : Fin N) (hden : escapeRate M m + lam ≠ 0)
    (i : Fin N) (him : i ≠ m) :
    ∑ j ∈ (Finset.univ.erase m).erase i,
      effectiveRate M lam m j i * (ell j - ell i) =
    lam * (1 + M m i / (escapeRate M m + lam)) * ell i := by
  let S : Finset (Fin N) := (Finset.univ.erase m).erase i
  let D : ℝ := escapeRate M m + lam
  have hm_in : m ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨him.symm, Finset.mem_univ m⟩
  have hi_in : i ∈ Finset.univ.erase m := Finset.mem_erase.2 ⟨him, Finset.mem_univ i⟩
  have hrow_i :
      ∑ j ∈ S, M j i * (ell j - ell i) + M m i * (ell m - ell i) = lam * ell i := by
    have h := row_diff_form M hcons lam ell heig i
    rw [← Finset.sum_erase_add _ _ hm_in, erase_comm_univ m i] at h
    exact h
  have hrow_m :
      D * (ell m - ell i) = ∑ j ∈ S, M j m * (ell j - ell i) - lam * ell i := by
    have hm_eig := heig m
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)] at hm_eig
    have hdiag_m : M m m = -escapeRate M m := by
      have := escapeRate_eq_neg_diag M hcons m
      linarith
    rw [hdiag_m] at hm_eig
    have hm1 : D * ell m = ∑ j ∈ Finset.univ.erase m, M j m * ell j := by
      dsimp only [D]
      linarith
    have hm2 :
        D * (ell m - ell i) =
        ∑ j ∈ Finset.univ.erase m, M j m * (ell j - ell i) - lam * ell i := by
      have hsub :
          ∑ j ∈ Finset.univ.erase m, M j m * (ell j - ell i) =
          (∑ j ∈ Finset.univ.erase m, M j m * ell j) - escapeRate M m * ell i := by
        calc ∑ j ∈ Finset.univ.erase m, M j m * (ell j - ell i)
            = ∑ j ∈ Finset.univ.erase m, (M j m * ell j - M j m * ell i) := by
              apply Finset.sum_congr rfl
              intro j _
              ring
          _ = (∑ j ∈ Finset.univ.erase m, M j m * ell j) -
              (∑ j ∈ Finset.univ.erase m, M j m * ell i) := Finset.sum_sub_distrib _ _
          _ = (∑ j ∈ Finset.univ.erase m, M j m * ell j) -
              escapeRate M m * ell i := by rw [← Finset.sum_mul]; rfl
      rw [hsub]
      dsimp only [D] at hm1 ⊢
      linarith
    rw [← Finset.sum_erase_add _ _ hi_in] at hm2
    have hzero : M i m * (ell i - ell i) = 0 := by ring
    rw [hzero, add_zero] at hm2
    exact hm2
  have hmul :
      D * (∑ j ∈ S, effectiveRate M lam m j i * (ell j - ell i)) =
      D * (lam * (1 + M m i / D) * ell i) := by
    have hD_ne : D ≠ 0 := hden
    have hlhs :
        D * (∑ j ∈ S, effectiveRate M lam m j i * (ell j - ell i)) =
        D * (∑ j ∈ S, M j i * (ell j - ell i)) +
        M m i * (∑ j ∈ S, M j m * (ell j - ell i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      unfold effectiveRate
      change D * ((M j i + M j m * M m i / D) * (ell j - ell i)) =
        D * (M j i * (ell j - ell i)) + M m i * (M j m * (ell j - ell i))
      field_simp [hD_ne] <;> ring
    have hrhs : D * (lam * (1 + M m i / D) * ell i) = lam * (D + M m i) * ell i := by
      field_simp [hD_ne] <;> ring
    have hsi : ∑ j ∈ S, M j i * (ell j - ell i) = lam * ell i - M m i * (ell m - ell i) := by
      linarith [hrow_i]
    have hsm : ∑ j ∈ S, M j m * (ell j - ell i) = D * (ell m - ell i) + lam * ell i := by
      linarith [hrow_m]
    rw [hlhs, hrhs, hsi, hsm]
    ring
  exact mul_left_cancel₀ hden hmul

/-- **Lemma 6** (`lem:elim`, detailed balance) of the manuscript: the effective couplings `ã_{ji}`
satisfy detailed balance with respect to `q` (and hence with respect to `π(β_b)` restricted to
levels `≠ m`). -/
theorem lemma6_elimination_detailed_balance {N : ℕ}
    (M : Fin N → Fin N → ℝ) (q : Fin N → ℝ)
    (hdb : SatisfiesDetailedBalance M q) (lam : ℝ) (m : Fin N) :
    SatisfiesDetailedBalance (fun j i => effectiveRate M lam m j i) q := by
  intro j i
  unfold effectiveRate
  have hprod : M j m * M m i * q i = M i m * M m j * q j := by
    have h1 : M m i * q i = M i m * q m := hdb m i
    have h2 : M j m * q m = M m j * q j := hdb j m
    calc M j m * M m i * q i
        = M j m * (M m i * q i) := by ring
      _ = M j m * (M i m * q m) := by rw [h1]
      _ = M i m * (M j m * q m) := by ring
      _ = M i m * (M m j * q j) := by rw [h2]
      _ = M i m * M m j * q j := by ring
  calc (M j i + M j m * M m i / (escapeRate M m + lam)) * q i
      = M j i * q i + (M j m * M m i * q i) / (escapeRate M m + lam) := by ring
    _ = M i j * q j + (M i m * M m j * q j) / (escapeRate M m + lam) := by rw [hdb j i, hprod]
    _ = (M i j + M i m * M m j / (escapeRate M m + lam)) * q j := by ring

end MpembaFourState
