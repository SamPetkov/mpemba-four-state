/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under CC BY 4.0 / MIT compatible terms as part of `SamPetkov/mpemba-four-state`.
Author: Samuil Petkov
-/
import MpembaFourState.MarkovChain
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Tactic.NormNum

/-!
# Four-state linear algebra, Cramer/Schur eigensolver, and cubic root isolation

This module provides the exact finite-dimensional spectral machinery used in Sections 3 and 5:
- explicit `3 × 3` and `4 × 4` determinants `det3`, `minor3`, `det4`, proved equal to Mathlib's
  `Matrix.det` (`det4_eq_matrix_det`), together with transpose invariance, scaling, and exact
  equivalence between `charPoly4 M lam = 0` and existence of right/left eigenvectors;
- principal-minor expansion `charPoly4 M z = z * charCubic M z + det4 M` and vanishing of
  `det4 M` for column-conservative generators;
- explicit `3 × 3` Cramer solvers `cramerSolve0` (fixing `ℓ_0 = 1`, for Theorem 3 and
  Proposition 4) and `cramerSolve1` (fixing `ℓ_1 = 1`, for Theorem 1), with algebraic Schur
  complement discharge of the omitted row and 1-dimensional eigenspace uniqueness;
- IVT root isolation and Vieta complete factorization for monic cubics, yielding simplicity,
  strict ordering, and completeness of the four eigenvalues `0 > λ_2 > λ_3 > λ_4`.
-/

namespace MpembaFourState

/-- Explicit `3 × 3` determinant. -/
def det3 (a b c d e f g h i : ℝ) : ℝ :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

/-- Order-preserving index skip map `Fin 3 → Fin 4` omitting `k`. -/
def skip4 : Fin 4 → Fin 3 → Fin 4
  | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3
  | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 3
  | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 3
  | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 2

/-- `3 × 3` minor obtained by deleting row `r` and column `c` from a `4 × 4` matrix. -/
def minor3 (A : Fin 4 → Fin 4 → ℝ) (r c : Fin 4) : ℝ :=
  let r0 := skip4 r 0; let r1 := skip4 r 1; let r2 := skip4 r 2
  let c0 := skip4 c 0; let c1 := skip4 c 1; let c2 := skip4 c 2
  det3 (A r0 c0) (A r0 c1) (A r0 c2)
       (A r1 c0) (A r1 c1) (A r1 c2)
       (A r2 c0) (A r2 c1) (A r2 c2)

/-- Explicit `4 × 4` determinant by Laplace expansion along row `0`. -/
def det4 (A : Fin 4 → Fin 4 → ℝ) : ℝ :=
  A 0 0 * minor3 A 0 0 - A 0 1 * minor3 A 0 1 + A 0 2 * minor3 A 0 2 - A 0 3 * minor3 A 0 3

theorem skip4_00 : skip4 0 0 = 1 := rfl
theorem skip4_01 : skip4 0 1 = 2 := rfl
theorem skip4_02 : skip4 0 2 = 3 := rfl
theorem skip4_10 : skip4 1 0 = 0 := rfl
theorem skip4_11 : skip4 1 1 = 2 := rfl
theorem skip4_12 : skip4 1 2 = 3 := rfl
theorem skip4_20 : skip4 2 0 = 0 := rfl
theorem skip4_21 : skip4 2 1 = 1 := rfl
theorem skip4_22 : skip4 2 2 = 3 := rfl
theorem skip4_30 : skip4 3 0 = 0 := rfl
theorem skip4_31 : skip4 3 1 = 1 := rfl
theorem skip4_32 : skip4 3 2 = 2 := rfl

theorem minor3_eq (A : Fin 4 → Fin 4 → ℝ) (r c : Fin 4) :
    minor3 A r c =
      det3 (A (skip4 r 0) (skip4 c 0)) (A (skip4 r 0) (skip4 c 1)) (A (skip4 r 0) (skip4 c 2))
           (A (skip4 r 1) (skip4 c 0)) (A (skip4 r 1) (skip4 c 1)) (A (skip4 r 1) (skip4 c 2))
           (A (skip4 r 2) (skip4 c 0)) (A (skip4 r 2) (skip4 c 1)) (A (skip4 r 2) (skip4 c 2)) := rfl

private lemma fin4_succ_0 : Fin.succ (0 : Fin 3) = (1 : Fin 4) := by decide
private lemma fin4_succ_1 : Fin.succ (1 : Fin 3) = (2 : Fin 4) := by decide
private lemma fin4_succ_2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := by decide
private lemma fin4_sa_00 : (0 : Fin 4).succAbove 0 = 1 := by decide
private lemma fin4_sa_01 : (0 : Fin 4).succAbove 1 = 2 := by decide
private lemma fin4_sa_02 : (0 : Fin 4).succAbove 2 = 3 := by decide
private lemma fin4_sa_10 : (1 : Fin 4).succAbove 0 = 0 := by decide
private lemma fin4_sa_11 : (1 : Fin 4).succAbove 1 = 2 := by decide
private lemma fin4_sa_12 : (1 : Fin 4).succAbove 2 = 3 := by decide
private lemma fin4_sa_20 : (2 : Fin 4).succAbove 0 = 0 := by decide
private lemma fin4_sa_21 : (2 : Fin 4).succAbove 1 = 1 := by decide
private lemma fin4_sa_22 : (2 : Fin 4).succAbove 2 = 3 := by decide
private lemma fin4_sa_30 : (3 : Fin 4).succAbove 0 = 0 := by decide
private lemma fin4_sa_31 : (3 : Fin 4).succAbove 1 = 1 := by decide
private lemma fin4_sa_32 : (3 : Fin 4).succAbove 2 = 2 := by decide
private lemma fin4_val_0 : ((0 : Fin 4) : ℕ) = 0 := rfl
private lemma fin4_val_1 : ((1 : Fin 4) : ℕ) = 1 := rfl
private lemma fin4_val_2 : ((2 : Fin 4) : ℕ) = 2 := rfl
private lemma fin4_val_3 : ((3 : Fin 4) : ℕ) = 3 := rfl

private lemma if_fin4_01 (a b : ℝ) : (if (0 : Fin 4) = 1 then a else b) = b := if_neg (by decide)
private lemma if_fin4_02 (a b : ℝ) : (if (0 : Fin 4) = 2 then a else b) = b := if_neg (by decide)
private lemma if_fin4_03 (a b : ℝ) : (if (0 : Fin 4) = 3 then a else b) = b := if_neg (by decide)
private lemma if_fin4_10 (a b : ℝ) : (if (1 : Fin 4) = 0 then a else b) = b := if_neg (by decide)
private lemma if_fin4_12 (a b : ℝ) : (if (1 : Fin 4) = 2 then a else b) = b := if_neg (by decide)
private lemma if_fin4_13 (a b : ℝ) : (if (1 : Fin 4) = 3 then a else b) = b := if_neg (by decide)
private lemma if_fin4_20 (a b : ℝ) : (if (2 : Fin 4) = 0 then a else b) = b := if_neg (by decide)
private lemma if_fin4_21 (a b : ℝ) : (if (2 : Fin 4) = 1 then a else b) = b := if_neg (by decide)
private lemma if_fin4_23 (a b : ℝ) : (if (2 : Fin 4) = 3 then a else b) = b := if_neg (by decide)
private lemma if_fin4_30 (a b : ℝ) : (if (3 : Fin 4) = 0 then a else b) = b := if_neg (by decide)
private lemma if_fin4_31 (a b : ℝ) : (if (3 : Fin 4) = 1 then a else b) = b := if_neg (by decide)
private lemma if_fin4_32 (a b : ℝ) : (if (3 : Fin 4) = 2 then a else b) = b := if_neg (by decide)

/-- `det4` agrees identically with Mathlib's `Matrix.det` on `Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem det4_eq_matrix_det (A : Matrix (Fin 4) (Fin 4) ℝ) : det4 A = A.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, det4, minor3, skip4, det3,
    fin4_succ_0, fin4_succ_1, fin4_succ_2,
    fin4_sa_00, fin4_sa_01, fin4_sa_02,
    fin4_sa_10, fin4_sa_11, fin4_sa_12,
    fin4_sa_20, fin4_sa_21, fin4_sa_22,
    fin4_sa_30, fin4_sa_31, fin4_sa_32,
    fin4_val_0, fin4_val_1, fin4_val_2, fin4_val_3]
  norm_num
  ring

theorem det4_transpose (A : Fin 4 → Fin 4 → ℝ) : det4 (fun i j => A j i) = det4 A := by
  simp only [det4, minor3, skip4, det3]
  ring

theorem det4_scale (c : ℝ) (A : Fin 4 → Fin 4 → ℝ) :
    det4 (fun i j => c * A i j) = c ^ 4 * det4 A := by
  simp only [det4, minor3, skip4, det3]
  ring

theorem det4_neg (A : Fin 4 → Fin 4 → ℝ) : det4 (fun i j => -A i j) = det4 A := by
  simp only [det4, minor3, skip4, det3]
  ring

theorem det4_eq_zero_of_col_sum_zero (M : Fin 4 → Fin 4 → ℝ) (h : IsColumnConservative M) :
    det4 M = 0 := by
  have h0 : M 0 0 = -(M 1 0 + M 2 0 + M 3 0) := by
    have hc := h 0; rw [Fin.sum_univ_four] at hc; linarith
  have h1 : M 0 1 = -(M 1 1 + M 2 1 + M 3 1) := by
    have hc := h 1; rw [Fin.sum_univ_four] at hc; linarith
  have h2 : M 0 2 = -(M 1 2 + M 2 2 + M 3 2) := by
    have hc := h 2; rw [Fin.sum_univ_four] at hc; linarith
  have h3 : M 0 3 = -(M 1 3 + M 2 3 + M 3 3) := by
    have hc := h 3; rw [Fin.sum_univ_four] at hc; linarith
  simp only [det4, minor3, skip4, det3, h0, h1, h2, h3]
  ring

/-- Characteristic matrix `z I - M`. -/
def charMatrix4 (M : Fin 4 → Fin 4 → ℝ) (z : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fun i j => (if i = j then z else 0) - M i j

/-- Characteristic polynomial `det(z I - M)` of a `4 × 4` real matrix. -/
def charPoly4 (M : Fin 4 → Fin 4 → ℝ) (z : ℝ) : ℝ :=
  det4 (charMatrix4 M z)

/-- Coefficient of `z^2` in the cubic factor `f(z)` of `det(z I - M) = z f(z)`. -/
def charCubicC2 (M : Fin 4 → Fin 4 → ℝ) : ℝ :=
  -(M 0 0 + M 1 1 + M 2 2 + M 3 3)

/-- Coefficient of `z` in the cubic factor `f(z)` of `det(z I - M) = z f(z)`. -/
def charCubicC1 (M : Fin 4 → Fin 4 → ℝ) : ℝ :=
  (M 0 0 * M 1 1 - M 0 1 * M 1 0) +
  (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
  (M 0 0 * M 3 3 - M 0 3 * M 3 0) +
  (M 1 1 * M 2 2 - M 1 2 * M 2 1) +
  (M 1 1 * M 3 3 - M 1 3 * M 3 1) +
  (M 2 2 * M 3 3 - M 2 3 * M 3 2)

/-- Constant term of the cubic factor `f(z)` of `det(z I - M) = z f(z)`. -/
def charCubicC0 (M : Fin 4 → Fin 4 → ℝ) : ℝ :=
  -(minor3 M 0 0 + minor3 M 1 1 + minor3 M 2 2 + minor3 M 3 3)

/-- Monic cubic polynomial `f_M(z) = z^3 + c2 z^2 + c1 z + c0` with `det(z I - M) = z f_M(z) + det M`. -/
def charCubic (M : Fin 4 → Fin 4 → ℝ) (z : ℝ) : ℝ :=
  z ^ 3 + charCubicC2 M * z ^ 2 + charCubicC1 M * z + charCubicC0 M

theorem charPoly4_eq_cubic_add_det4 (M : Fin 4 → Fin 4 → ℝ) (z : ℝ) :
    charPoly4 M z = z * charCubic M z + det4 M := by
  simp only [charPoly4, charCubic, charCubicC2, charCubicC1, charCubicC0,
    det4, minor3_eq, det3,
    skip4_00, skip4_01, skip4_02,
    skip4_10, skip4_11, skip4_12,
    skip4_20, skip4_21, skip4_22,
    skip4_30, skip4_31, skip4_32]
  simp only [charMatrix4,
    ite_true, if_fin4_01, if_fin4_02, if_fin4_03,
    if_fin4_10, if_fin4_12, if_fin4_13,
    if_fin4_20, if_fin4_21, if_fin4_23,
    if_fin4_30, if_fin4_31, if_fin4_32]
  ring

theorem charPoly4_eq_z_mul_charCubic (M : Fin 4 → Fin 4 → ℝ) (h : IsColumnConservative M) (z : ℝ) :
    charPoly4 M z = z * charCubic M z := by
  rw [charPoly4_eq_cubic_add_det4, det4_eq_zero_of_col_sum_zero M h, add_zero]

/-- Exhaustive 4-way case split on `Fin 4` without requiring extra tactic imports. -/
theorem fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := by
  intro ⟨i, hi⟩
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Disjunctive 4-way case split on `Fin 4` suitable for `rcases`. -/
theorem fin4_eq_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  rcases i with ⟨i, hi⟩
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem charPoly4_div_scale (M : Fin 4 → Fin 4 → ℝ) (τ z : ℝ) (hτ : τ ≠ 0) :
    charPoly4 (fun i j => M i j / τ) z = charPoly4 M (τ * z) / τ ^ 4 := by
  have hmat :
      charMatrix4 (fun i j => M i j / τ) z = fun i j => τ⁻¹ * charMatrix4 M (τ * z) i j := by
    funext i j
    unfold charMatrix4
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      field_simp [hτ] <;> ring
    · simp only [if_neg hij]
      field_simp [hτ] <;> ring
  unfold charPoly4
  rw [hmat, det4_scale]
  field_simp [hτ] <;> ring

/-- Exact characterization of singular `4 × 4` matrices via right kernels. -/
theorem det4_eq_zero_iff_exists_right_kernel (B : Matrix (Fin 4) (Fin 4) ℝ) :
    det4 B = 0 ↔ ∃ v : Fin 4 → ℝ, v ≠ 0 ∧ ∀ i : Fin 4, ∑ j : Fin 4, B i j * v j = 0 := by
  rw [det4_eq_matrix_det, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v, hv, hmv⟩
    refine ⟨v, hv, fun i => ?_⟩
    have hi := congr_fun hmv i
    simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply] using hi
  · rintro ⟨v, hv, hmv⟩
    refine ⟨v, hv, ?_⟩
    funext i
    simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply] using hmv i

/-- Exact characterization of singular `4 × 4` matrices via left kernels. -/
theorem det4_eq_zero_iff_exists_left_kernel (B : Fin 4 → Fin 4 → ℝ) :
    det4 B = 0 ↔ ∃ ell : Fin 4 → ℝ, ell ≠ 0 ∧ ∀ j : Fin 4, ∑ i : Fin 4, B i j * ell i = 0 := by
  rw [← det4_transpose B]
  exact det4_eq_zero_iff_exists_right_kernel (fun i j => B j i)

private lemma charMatrix4_mul_vec_eq (M : Fin 4 → Fin 4 → ℝ) (lam : ℝ) (v : Fin 4 → ℝ) (i : Fin 4) :
    ∑ j : Fin 4, charMatrix4 M lam i j * v j = lam * v i - ∑ j : Fin 4, M i j * v j := by
  rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
    (rw [Fin.sum_univ_four, Fin.sum_univ_four]
     simp only [charMatrix4,
       ite_true, if_fin4_01, if_fin4_02, if_fin4_03,
       if_fin4_10, if_fin4_12, if_fin4_13,
       if_fin4_20, if_fin4_21, if_fin4_23,
       if_fin4_30, if_fin4_31, if_fin4_32]
     ring)

private lemma charMatrix4_vec_mul_eq (M : Fin 4 → Fin 4 → ℝ) (lam : ℝ) (ell : Fin 4 → ℝ) (j : Fin 4) :
    ∑ i : Fin 4, charMatrix4 M lam i j * ell i = lam * ell j - ∑ i : Fin 4, M i j * ell i := by
  rcases fin4_eq_cases j with rfl | rfl | rfl | rfl <;>
    (rw [Fin.sum_univ_four, Fin.sum_univ_four]
     simp only [charMatrix4,
       ite_true, if_fin4_01, if_fin4_02, if_fin4_03,
       if_fin4_10, if_fin4_12, if_fin4_13,
       if_fin4_20, if_fin4_21, if_fin4_23,
       if_fin4_30, if_fin4_31, if_fin4_32]
     ring)

theorem exists_rightEigenvector_iff_charPoly4 (M : Fin 4 → Fin 4 → ℝ) (lam : ℝ) :
    (∃ v : Fin 4 → ℝ, IsRightEigenvector M lam v) ↔ charPoly4 M lam = 0 := by
  unfold charPoly4 IsRightEigenvector
  rw [det4_eq_zero_iff_exists_right_kernel]
  constructor <;> rintro ⟨v, hv, h⟩ <;> refine ⟨v, hv, fun i => ?_⟩
  · rw [charMatrix4_mul_vec_eq, h i, sub_self]
  · have hi := h i
    rw [charMatrix4_mul_vec_eq] at hi
    linarith

theorem exists_leftEigenvector_iff_charPoly4 (M : Fin 4 → Fin 4 → ℝ) (lam : ℝ) :
    (∃ ell : Fin 4 → ℝ, IsLeftEigenvector M lam ell) ↔ charPoly4 M lam = 0 := by
  unfold charPoly4 IsLeftEigenvector
  rw [det4_eq_zero_iff_exists_left_kernel]
  constructor <;> rintro ⟨ell, hell, h⟩ <;> refine ⟨ell, hell, fun j => ?_⟩
  · rw [charMatrix4_vec_mul_eq, h j, sub_self]
  · have hj := h j
    rw [charMatrix4_vec_mul_eq] at hj
    linarith

/-! ### `3 × 3` Cramer's rule and `4 × 4` Schur-complement eigensolvers -/

/-- Uniqueness of solutions to a nonsingular `3 × 3` linear system via explicit cofactors. -/
theorem cramer3_unique
    {a00 a01 a02 a10 a11 a12 a20 a21 a22 y0 y1 y2 x0 x1 x2 : ℝ}
    (hd : det3 a00 a01 a02 a10 a11 a12 a20 a21 a22 ≠ 0)
    (h0 : a00 * x0 + a01 * x1 + a02 * x2 = y0)
    (h1 : a10 * x0 + a11 * x1 + a12 * x2 = y1)
    (h2 : a20 * x0 + a21 * x1 + a22 * x2 = y2) :
    x0 = det3 y0 a01 a02 y1 a11 a12 y2 a21 a22 / det3 a00 a01 a02 a10 a11 a12 a20 a21 a22 ∧
    x1 = det3 a00 y0 a02 a10 y1 a12 a20 y2 a22 / det3 a00 a01 a02 a10 a11 a12 a20 a21 a22 ∧
    x2 = det3 a00 a01 y0 a10 a11 y1 a20 a21 y2 / det3 a00 a01 a02 a10 a11 a12 a20 a21 a22 := by
  set d := det3 a00 a01 a02 a10 a11 a12 a20 a21 a22
  have hr0 : a00 * x0 + a01 * x1 + a02 * x2 - y0 = 0 := sub_eq_zero.2 h0
  have hr1 : a10 * x0 + a11 * x1 + a12 * x2 - y1 = 0 := sub_eq_zero.2 h1
  have hr2 : a20 * x0 + a21 * x1 + a22 * x2 - y2 = 0 := sub_eq_zero.2 h2
  have hx0 : d * x0 = det3 y0 a01 a02 y1 a11 a12 y2 a21 a22 := by
    have hcomb : d * x0 - det3 y0 a01 a02 y1 a11 a12 y2 a21 a22 =
        (a11 * a22 - a12 * a21) * (a00 * x0 + a01 * x1 + a02 * x2 - y0) -
        (a01 * a22 - a02 * a21) * (a10 * x0 + a11 * x1 + a12 * x2 - y1) +
        (a01 * a12 - a02 * a11) * (a20 * x0 + a21 * x1 + a22 * x2 - y2) := by
      simp only [d, det3]; ring
    rw [hr0, hr1, hr2] at hcomb
    linarith
  have hx1 : d * x1 = det3 a00 y0 a02 a10 y1 a12 a20 y2 a22 := by
    have hcomb : d * x1 - det3 a00 y0 a02 a10 y1 a12 a20 y2 a22 =
        -(a10 * a22 - a12 * a20) * (a00 * x0 + a01 * x1 + a02 * x2 - y0) +
        (a00 * a22 - a02 * a20) * (a10 * x0 + a11 * x1 + a12 * x2 - y1) -
        (a00 * a12 - a02 * a10) * (a20 * x0 + a21 * x1 + a22 * x2 - y2) := by
      simp only [d, det3]; ring
    rw [hr0, hr1, hr2] at hcomb
    linarith
  have hx2 : d * x2 = det3 a00 a01 y0 a10 a11 y1 a20 a21 y2 := by
    have hcomb : d * x2 - det3 a00 a01 y0 a10 a11 y1 a20 a21 y2 =
        (a10 * a21 - a11 * a20) * (a00 * x0 + a01 * x1 + a02 * x2 - y0) -
        (a00 * a21 - a01 * a20) * (a10 * x0 + a11 * x1 + a12 * x2 - y1) +
        (a00 * a11 - a01 * a10) * (a20 * x0 + a21 * x1 + a22 * x2 - y2) := by
      simp only [d, det3]; ring
    rw [hr0, hr1, hr2] at hcomb
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_div_iff hd]; linarith
  · rw [eq_div_iff hd]; linarith
  · rw [eq_div_iff hd]; linarith

/-- Cramer solver for `B x = 0` normalized by `x 0 = 1` (deleting row/column `0`). -/
noncomputable def cramerSolve0 (B : Fin 4 → Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => 1
  | 1 => det3 (-B 1 0) (B 1 2) (B 1 3) (-B 2 0) (B 2 2) (B 2 3) (-B 3 0) (B 3 2) (B 3 3) /
          minor3 B 0 0
  | 2 => det3 (B 1 1) (-B 1 0) (B 1 3) (B 2 1) (-B 2 0) (B 2 3) (B 3 1) (-B 3 0) (B 3 3) /
          minor3 B 0 0
  | 3 => det3 (B 1 1) (B 1 2) (-B 1 0) (B 2 1) (B 2 2) (-B 2 0) (B 3 1) (B 3 2) (-B 3 0) /
          minor3 B 0 0

/-- Cramer solver for `B x = 0` normalized by `x 1 = 1` (deleting row/column `1`). -/
noncomputable def cramerSolve1 (B : Fin 4 → Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => det3 (-B 0 1) (B 0 2) (B 0 3) (-B 2 1) (B 2 2) (B 2 3) (-B 3 1) (B 3 2) (B 3 3) /
          minor3 B 1 1
  | 1 => 1
  | 2 => det3 (B 0 0) (-B 0 1) (B 0 3) (B 2 0) (-B 2 1) (B 2 3) (B 3 0) (-B 3 1) (B 3 3) /
          minor3 B 1 1
  | 3 => det3 (B 0 0) (B 0 2) (-B 0 1) (B 2 0) (B 2 2) (-B 2 1) (B 3 0) (B 3 2) (-B 3 1) /
          minor3 B 1 1

theorem cramerSolve0_solves (B : Fin 4 → Fin 4 → ℝ)
    (hdet : det4 B = 0) (hd : minor3 B 0 0 ≠ 0) :
    ∀ i : Fin 4, ∑ j : Fin 4, B i j * cramerSolve0 B j = 0 := by
  intro i
  rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
  · rw [Fin.sum_univ_four]
    have hschur : minor3 B 0 0 *
        (B 0 0 * cramerSolve0 B 0 + B 0 1 * cramerSolve0 B 1 +
         B 0 2 * cramerSolve0 B 2 + B 0 3 * cramerSolve0 B 3) = det4 B := by
      simp only [cramerSolve0]
      field_simp [hd]
      simp +zeta only [det4, minor3, skip4, det3]
      ring
    rw [hdet] at hschur
    rcases mul_eq_zero.1 hschur with h | h
    · exact absurd h hd
    · exact h
  · rw [Fin.sum_univ_four]
    simp only [cramerSolve0]
    field_simp [hd]
    simp +zeta only [minor3, skip4, det3]
    ring
  · rw [Fin.sum_univ_four]
    simp only [cramerSolve0]
    field_simp [hd]
    simp +zeta only [minor3, skip4, det3]
    ring
  · rw [Fin.sum_univ_four]
    simp only [cramerSolve0]
    field_simp [hd]
    simp +zeta only [minor3, skip4, det3]
    ring

theorem cramerSolve0_unique (B : Fin 4 → Fin 4 → ℝ) (hd : minor3 B 0 0 ≠ 0)
    (v : Fin 4 → ℝ) (hv : ∀ i : Fin 4, ∑ j : Fin 4, B i j * v j = 0) :
    ∀ j : Fin 4, v j = v 0 * cramerSolve0 B j := by
  have h1 : B 1 1 * v 1 + B 1 2 * v 2 + B 1 3 * v 3 = -B 1 0 * v 0 := by
    have h := hv 1; rw [Fin.sum_univ_four] at h; rw [neg_mul]; linarith
  have h2 : B 2 1 * v 1 + B 2 2 * v 2 + B 2 3 * v 3 = -B 2 0 * v 0 := by
    have h := hv 2; rw [Fin.sum_univ_four] at h; rw [neg_mul]; linarith
  have h3 : B 3 1 * v 1 + B 3 2 * v 2 + B 3 3 * v 3 = -B 3 0 * v 0 := by
    have h := hv 3; rw [Fin.sum_univ_four] at h; rw [neg_mul]; linarith
  have hd' : det3 (B 1 1) (B 1 2) (B 1 3) (B 2 1) (B 2 2) (B 2 3) (B 3 1) (B 3 2) (B 3 3) ≠ 0 := by
    simpa only [minor3, skip4] using hd
  obtain ⟨hv1, hv2, hv3⟩ := cramer3_unique hd' h1 h2 h3
  intro j
  rcases fin4_eq_cases j with rfl | rfl | rfl | rfl
  · simp only [cramerSolve0, mul_one]
  · rw [hv1]
    simp +zeta only [cramerSolve0, minor3, skip4]
    field_simp [hd']
    simp only [det3]
    ring
  · rw [hv2]
    simp +zeta only [cramerSolve0, minor3, skip4]
    field_simp [hd']
    simp only [det3]
    ring
  · rw [hv3]
    simp +zeta only [cramerSolve0, minor3, skip4]
    field_simp [hd']
    simp only [det3]
    ring

theorem cramerSolve1_solves (B : Fin 4 → Fin 4 → ℝ)
    (hdet : det4 B = 0) (hd : minor3 B 1 1 ≠ 0) :
    ∀ i : Fin 4, ∑ j : Fin 4, B i j * cramerSolve1 B j = 0 := by
  intro i
  rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
  · rw [Fin.sum_univ_four]
    simp only [cramerSolve1]
    field_simp [hd]
    simp +zeta only [minor3, skip4, det3]
    ring
  · rw [Fin.sum_univ_four]
    have hschur : minor3 B 1 1 *
        (B 1 0 * cramerSolve1 B 0 + B 1 1 * cramerSolve1 B 1 +
         B 1 2 * cramerSolve1 B 2 + B 1 3 * cramerSolve1 B 3) = det4 B := by
      simp only [cramerSolve1]
      field_simp [hd]
      simp +zeta only [det4, minor3, skip4, det3]
      ring
    rw [hdet] at hschur
    rcases mul_eq_zero.1 hschur with h | h
    · exact absurd h hd
    · exact h
  · rw [Fin.sum_univ_four]
    simp only [cramerSolve1]
    field_simp [hd]
    simp +zeta only [minor3, skip4, det3]
    ring
  · rw [Fin.sum_univ_four]
    simp only [cramerSolve1]
    field_simp [hd]
    simp +zeta only [minor3, skip4, det3]
    ring

theorem cramerSolve1_unique (B : Fin 4 → Fin 4 → ℝ) (hd : minor3 B 1 1 ≠ 0)
    (v : Fin 4 → ℝ) (hv : ∀ i : Fin 4, ∑ j : Fin 4, B i j * v j = 0) :
    ∀ j : Fin 4, v j = v 1 * cramerSolve1 B j := by
  have h0 : B 0 0 * v 0 + B 0 2 * v 2 + B 0 3 * v 3 = -B 0 1 * v 1 := by
    have h := hv 0; rw [Fin.sum_univ_four] at h; rw [neg_mul]; linarith
  have h2 : B 2 0 * v 0 + B 2 2 * v 2 + B 2 3 * v 3 = -B 2 1 * v 1 := by
    have h := hv 2; rw [Fin.sum_univ_four] at h; rw [neg_mul]; linarith
  have h3 : B 3 0 * v 0 + B 3 2 * v 2 + B 3 3 * v 3 = -B 3 1 * v 1 := by
    have h := hv 3; rw [Fin.sum_univ_four] at h; rw [neg_mul]; linarith
  have hd' : det3 (B 0 0) (B 0 2) (B 0 3) (B 2 0) (B 2 2) (B 2 3) (B 3 0) (B 3 2) (B 3 3) ≠ 0 := by
    simpa only [minor3, skip4] using hd
  obtain ⟨hv0, hv2, hv3⟩ := cramer3_unique hd' h0 h2 h3
  intro j
  rcases fin4_eq_cases j with rfl | rfl | rfl | rfl
  · rw [hv0]
    simp +zeta only [cramerSolve1, minor3, skip4]
    field_simp [hd']
    simp only [det3]
    ring
  · simp only [cramerSolve1, mul_one]
  · rw [hv2]
    simp +zeta only [cramerSolve1, minor3, skip4]
    field_simp [hd']
    simp only [det3]
    ring
  · rw [hv3]
    simp +zeta only [cramerSolve1, minor3, skip4]
    field_simp [hd']
    simp only [det3]
    ring

/-- Left eigenmatrix `B = Mᵀ - μ I` whose right kernel is the left eigenspace of `M` at `μ`. -/
def leftEigenMatrix (M : Fin 4 → Fin 4 → ℝ) (μ : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fun i j => M j i - (if i = j then μ else 0)

theorem det4_leftEigenMatrix (M : Fin 4 → Fin 4 → ℝ) (μ : ℝ) :
    det4 (leftEigenMatrix M μ) = charPoly4 M μ := by
  have hneg : leftEigenMatrix M μ = fun i j => -(charMatrix4 M μ j i) := by
    funext i j
    unfold leftEigenMatrix charMatrix4
    by_cases hij : i = j
    · subst hij; simp only [ite_true]; ring
    · have hji : j ≠ i := Ne.symm hij
      simp only [if_neg hij, if_neg hji]; ring
  rw [hneg, det4_neg, det4_transpose]
  rfl

private lemma leftEigenMatrix_row_sum (M : Fin 4 → Fin 4 → ℝ) (μ : ℝ) (ell : Fin 4 → ℝ) (i : Fin 4) :
    ∑ j : Fin 4, leftEigenMatrix M μ i j * ell j = (∑ j : Fin 4, M j i * ell j) - μ * ell i := by
  rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
    (rw [Fin.sum_univ_four, Fin.sum_univ_four]
     simp only [leftEigenMatrix,
       ite_true, if_fin4_01, if_fin4_02, if_fin4_03,
       if_fin4_10, if_fin4_12, if_fin4_13,
       if_fin4_20, if_fin4_21, if_fin4_23,
       if_fin4_30, if_fin4_31, if_fin4_32]
     ring)

private lemma leftEigenMatrix_kernel_iff (M : Fin 4 → Fin 4 → ℝ) (μ : ℝ) (ell : Fin 4 → ℝ) :
    (∀ i : Fin 4, ∑ j : Fin 4, leftEigenMatrix M μ i j * ell j = 0) ↔
    (∀ i : Fin 4, ∑ j : Fin 4, M j i * ell j = μ * ell i) := by
  constructor <;> intro h i
  · have hi := h i; rw [leftEigenMatrix_row_sum] at hi; linarith
  · rw [leftEigenMatrix_row_sum, h i, sub_self]

theorem leftEigenvector_cramer0 (M : Fin 4 → Fin 4 → ℝ) (μ : ℝ)
    (hchar : charPoly4 M μ = 0) (hd : minor3 (leftEigenMatrix M μ) 0 0 ≠ 0) :
    IsLeftEigenvector M μ (cramerSolve0 (leftEigenMatrix M μ)) ∧
    cramerSolve0 (leftEigenMatrix M μ) 0 = 1 ∧
    ∀ ell' : Fin 4 → ℝ, IsLeftEigenvector M μ ell' →
      ell' 0 ≠ 0 ∧ ∀ j : Fin 4, ell' j = ell' 0 * cramerSolve0 (leftEigenMatrix M μ) j := by
  let B := leftEigenMatrix M μ
  have hdet : det4 B = 0 := by rw [det4_leftEigenMatrix]; exact hchar
  have hsol := cramerSolve0_solves B hdet hd
  have hne : cramerSolve0 B ≠ 0 := by
    intro h0
    have h00 : cramerSolve0 B 0 = 0 := congr_fun h0 0
    simp only [cramerSolve0] at h00
    norm_num at h00
  refine ⟨⟨hne, (leftEigenMatrix_kernel_iff M μ _).1 hsol⟩, rfl, ?_⟩
  intro ell' hell'
  have hker := (leftEigenMatrix_kernel_iff M μ ell').2 hell'.2
  have huniq := cramerSolve0_unique B hd ell' hker
  refine ⟨?_, huniq⟩
  intro h0
  apply hell'.1
  funext j
  rw [huniq j, h0, zero_mul]
  rfl

theorem leftEigenvector_cramer1 (M : Fin 4 → Fin 4 → ℝ) (μ : ℝ)
    (hchar : charPoly4 M μ = 0) (hd : minor3 (leftEigenMatrix M μ) 1 1 ≠ 0) :
    IsLeftEigenvector M μ (cramerSolve1 (leftEigenMatrix M μ)) ∧
    cramerSolve1 (leftEigenMatrix M μ) 1 = 1 ∧
    ∀ ell' : Fin 4 → ℝ, IsLeftEigenvector M μ ell' →
      ell' 1 ≠ 0 ∧ ∀ j : Fin 4, ell' j = ell' 1 * cramerSolve1 (leftEigenMatrix M μ) j := by
  let B := leftEigenMatrix M μ
  have hdet : det4 B = 0 := by rw [det4_leftEigenMatrix]; exact hchar
  have hsol := cramerSolve1_solves B hdet hd
  have hne : cramerSolve1 B ≠ 0 := by
    intro h0
    have h01 : cramerSolve1 B 1 = 0 := congr_fun h0 1
    simp only [cramerSolve1] at h01
    norm_num at h01
  refine ⟨⟨hne, (leftEigenMatrix_kernel_iff M μ _).1 hsol⟩, rfl, ?_⟩
  intro ell' hell'
  have hker := (leftEigenMatrix_kernel_iff M μ ell').2 hell'.2
  have huniq := cramerSolve1_unique B hd ell' hker
  refine ⟨?_, huniq⟩
  intro h1
  apply hell'.1
  funext j
  rw [huniq j, h1, zero_mul]
  rfl

/-! ### Monic cubic IVT root isolation and Vieta complete factorization -/

theorem continuous_monic_cubic (c2 c1 c0 : ℝ) :
    Continuous (fun z : ℝ => z ^ 3 + c2 * z ^ 2 + c1 * z + c0) := by
  have h1 : Continuous (fun z : ℝ => z ^ 3) := continuous_pow 3
  have h2 : Continuous (fun z : ℝ => c2 * z ^ 2) := continuous_const.mul (continuous_pow 2)
  have h3 : Continuous (fun z : ℝ => c1 * z) := continuous_const.mul continuous_id
  exact ((h1.add h2).add h3).add continuous_const

theorem exists_root_of_sign_change_neg_pos {f : ℝ → ℝ} (hf : Continuous f)
    {a b : ℝ} (hab : a ≤ b) (ha : f a < 0) (hb : 0 < f b) :
    ∃ r : ℝ, a < r ∧ r < b ∧ f r = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (f a) (f b) := ⟨le_of_lt ha, le_of_lt hb⟩
  obtain ⟨r, hr_icc, hfr⟩ := intermediate_value_Icc hab hf.continuousOn hmem
  have hra : r ≠ a := fun h => by rw [h] at hfr; linarith
  have hrb : r ≠ b := fun h => by rw [h] at hfr; linarith
  exact ⟨r, lt_of_le_of_ne hr_icc.1 (Ne.symm hra), lt_of_le_of_ne hr_icc.2 hrb, hfr⟩

theorem exists_root_of_sign_change_pos_neg {f : ℝ → ℝ} (hf : Continuous f)
    {a b : ℝ} (hab : a ≤ b) (ha : 0 < f a) (hb : f b < 0) :
    ∃ r : ℝ, a < r ∧ r < b ∧ f r = 0 := by
  have hneg : Continuous (fun x => -f x) := hf.neg
  obtain ⟨r, h1, h2, h3⟩ :=
    exists_root_of_sign_change_neg_pos hneg hab (neg_lt_zero.2 ha) (neg_pos.2 hb)
  exact ⟨r, h1, h2, neg_eq_zero.1 h3⟩

/-- Vieta complete factorization of a monic cubic with three distinct real roots. -/
theorem monic_cubic_factor_of_three_roots {c2 c1 c0 r1 r2 r3 : ℝ}
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h23 : r2 ≠ r3)
    (hr1 : r1 ^ 3 + c2 * r1 ^ 2 + c1 * r1 + c0 = 0)
    (hr2 : r2 ^ 3 + c2 * r2 ^ 2 + c1 * r2 + c0 = 0)
    (hr3 : r3 ^ 3 + c2 * r3 ^ 2 + c1 * r3 + c0 = 0) :
    ∀ z : ℝ, z ^ 3 + c2 * z ^ 2 + c1 * z + c0 = (z - r1) * (z - r2) * (z - r3) := by
  let a : ℝ := c2 + r1 + r2 + r3
  let b : ℝ := c1 - (r1 * r2 + r1 * r3 + r2 * r3)
  let c : ℝ := c0 + r1 * r2 * r3
  have hdiff : ∀ z : ℝ,
      z ^ 3 + c2 * z ^ 2 + c1 * z + c0 - (z - r1) * (z - r2) * (z - r3) =
      a * z ^ 2 + b * z + c := by
    intro z; dsimp only [a, b, c]; ring
  have hq1 : a * r1 ^ 2 + b * r1 + c = 0 := by
    have := hdiff r1; rw [hr1] at this; linarith
  have hq2 : a * r2 ^ 2 + b * r2 + c = 0 := by
    have := hdiff r2; rw [hr2] at this; linarith
  have hq3 : a * r3 ^ 2 + b * r3 + c = 0 := by
    have := hdiff r3; rw [hr3] at this; linarith
  have h12' : a * (r2 + r1) + b = 0 := by
    have hsub : (r2 - r1) * (a * (r2 + r1) + b) = 0 := by
      have : (r2 - r1) * (a * (r2 + r1) + b) = (a * r2 ^ 2 + b * r2 + c) - (a * r1 ^ 2 + b * r1 + c) := by ring
      rw [this, hq2, hq1, sub_self]
    rcases mul_eq_zero.1 hsub with h | h
    · exact absurd (sub_eq_zero.1 h).symm h12
    · exact h
  have h13' : a * (r3 + r1) + b = 0 := by
    have hsub : (r3 - r1) * (a * (r3 + r1) + b) = 0 := by
      have : (r3 - r1) * (a * (r3 + r1) + b) = (a * r3 ^ 2 + b * r3 + c) - (a * r1 ^ 2 + b * r1 + c) := by ring
      rw [this, hq3, hq1, sub_self]
    rcases mul_eq_zero.1 hsub with h | h
    · exact absurd (sub_eq_zero.1 h).symm h13
    · exact h
  have ha : a = 0 := by
    have hsub : a * (r3 - r2) = 0 := by
      have : a * (r3 - r2) = (a * (r3 + r1) + b) - (a * (r2 + r1) + b) := by ring
      rw [this, h13', h12', sub_self]
    rcases mul_eq_zero.1 hsub with h | h
    · exact h
    · exact absurd (sub_eq_zero.1 h).symm h23
  have hb : b = 0 := by rw [ha, zero_mul, zero_add] at h12'; exact h12'
  have hc : c = 0 := by rw [ha, hb] at hq1; simp only [zero_mul, zero_add] at hq1; exact hq1
  intro z
  have hz := hdiff z
  rw [ha, hb, hc] at hz
  linarith

/-- Full 4-state spectral isolation from three disjoint negative sign-change brackets for
`charCubic M`: proves existence, uniqueness, strict ordering, algebraic simplicity
(`charPoly4 M z = z (z - λ_2) (z - λ_3) (z - λ_4)`), and completeness of all eigenvalues. -/
theorem four_state_spectrum_of_brackets (M : Fin 4 → Fin 4 → ℝ)
    (hcons : IsColumnConservative M)
    {a2 b2 a3 b3 a4 b4 : ℝ}
    (ha4b4 : a4 < b4) (hb4a3 : b4 < a3) (ha3b3 : a3 < b3)
    (hb3a2 : b3 < a2) (ha2b2 : a2 < b2) (hb20 : b2 < 0)
    (hfa2 : charCubic M a2 < 0) (hfb2 : 0 < charCubic M b2)
    (hfa3 : 0 < charCubic M a3) (hfb3 : charCubic M b3 < 0)
    (hfa4 : charCubic M a4 < 0) (hfb4 : 0 < charCubic M b4) :
    ∃ lam2 lam3 lam4 : ℝ,
      (a2 < lam2 ∧ lam2 < b2) ∧
      (a3 < lam3 ∧ lam3 < b3) ∧
      (a4 < lam4 ∧ lam4 < b4) ∧
      (lam4 < lam3 ∧ lam3 < lam2 ∧ lam2 < 0) ∧
      (∀ z : ℝ, charPoly4 M z = z * (z - lam2) * (z - lam3) * (z - lam4)) ∧
      (∀ z : ℝ, charPoly4 M z = 0 ↔ z = 0 ∨ z = lam2 ∨ z = lam3 ∨ z = lam4) := by
  have hcont : Continuous (charCubic M) := continuous_monic_cubic _ _ _
  obtain ⟨lam2, h2lo, h2hi, h2root⟩ :=
    exists_root_of_sign_change_neg_pos hcont (le_of_lt ha2b2) hfa2 hfb2
  obtain ⟨lam3, h3lo, h3hi, h3root⟩ :=
    exists_root_of_sign_change_pos_neg hcont (le_of_lt ha3b3) hfa3 hfb3
  obtain ⟨lam4, h4lo, h4hi, h4root⟩ :=
    exists_root_of_sign_change_neg_pos hcont (le_of_lt ha4b4) hfa4 hfb4
  have h43 : lam4 < lam3 := by linarith
  have h32 : lam3 < lam2 := by linarith
  have h20 : lam2 < 0 := by linarith
  have hfac_cubic : ∀ z : ℝ, charCubic M z = (z - lam2) * (z - lam3) * (z - lam4) :=
    monic_cubic_factor_of_three_roots
      (ne_of_gt h32) (ne_of_gt (lt_trans h43 h32)) (ne_of_gt h43)
      h2root h3root h4root
  have hfac : ∀ z : ℝ, charPoly4 M z = z * (z - lam2) * (z - lam3) * (z - lam4) := by
    intro z
    rw [charPoly4_eq_z_mul_charCubic M hcons z, hfac_cubic z]
    ring
  refine ⟨lam2, lam3, lam4, ⟨h2lo, h2hi⟩, ⟨h3lo, h3hi⟩, ⟨h4lo, h4hi⟩, ⟨h43, h32, h20⟩, hfac, ?_⟩
  intro z
  rw [hfac z]
  constructor
  · intro hz
    rcases mul_eq_zero.1 hz with h123 | h4
    · rcases mul_eq_zero.1 h123 with h12 | h3
      · rcases mul_eq_zero.1 h12 with h0 | h2
        · exact Or.inl h0
        · exact Or.inr (Or.inl (sub_eq_zero.1 h2))
      · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.1 h3)))
    · exact Or.inr (Or.inr (Or.inr (sub_eq_zero.1 h4)))
  · rintro (rfl | rfl | rfl | rfl) <;> ring

end MpembaFourState
