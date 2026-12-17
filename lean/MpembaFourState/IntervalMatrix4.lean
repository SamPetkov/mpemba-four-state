/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under CC BY 4.0 / MIT compatible terms as part of `SamPetkov/mpemba-four-state`.
Author: Samuil Petkov
-/
import MpembaFourState.Interval
import MpembaFourState.MarkovChain
import MpembaFourState.LinearAlgebra4

/-!
# Four-state interval vectors, matrices, Cramer solvers, and triplet checkers

This module lifts the 128-bit integer interval arithmetic (`DInt`) to `Fin 4` vectors (`DVec4`)
and `4 × 4` matrices (`DMat4`), providing sound interval enclosures for:
- reversible 4-state generators from Boltzmann weight and conductance enclosures;
- the cubic factor `charCubic M` of `det(z I - M)`;
- the left eigenmatrix `Mᵀ - μ I` and Cramer solvers `cramerSolve0`, `cramerSolve1`;
- thermal distributions, slow-mode amplitudes `b(β) = ℓᵀ π(β)`, and amplitude differences;
- the AFG triplet test branch ratios `κ`, residuals, strict failures, and relative margins.
-/

namespace MpembaFourState

/-- Four-component vector of `DInt` intervals. -/
abbrev DVec4 := Fin 4 → DInt

/-- `4 × 4` matrix of `DInt` intervals. -/
abbrev DMat4 := Fin 4 → Fin 4 → DInt

/-- Componentwise membership of `v : Fin 4 → ℝ` in `u : DVec4`. -/
def DVec4.Mem (u : DVec4) (v : Fin 4 → ℝ) : Prop :=
  ∀ i : Fin 4, (u i).Mem (v i)

/-- Entrywise membership of `M : Fin 4 → Fin 4 → ℝ` in `A : DMat4`. -/
def DMat4.Mem (A : DMat4) (M : Fin 4 → Fin 4 → ℝ) : Prop :=
  ∀ i j : Fin 4, (A i j).Mem (M i j)

/-- Construct a `DVec4` from four explicit intervals. -/
def DVec4.of4 (v0 v1 v2 v3 : DInt) : DVec4
  | 0 => v0
  | 1 => v1
  | 2 => v2
  | 3 => v3

/-- Construct a `DMat4` from four explicit rows. -/
def DMat4.ofRows (r0 r1 r2 r3 : DVec4) : DMat4
  | 0 => r0
  | 1 => r1
  | 2 => r2
  | 3 => r3

/-- Boolean containment check `u ⊆ v` for `DVec4`. -/
def DVec4.subset (u v : DVec4) : Bool :=
  (u 0).subset (v 0) && (u 1).subset (v 1) && (u 2).subset (v 2) && (u 3).subset (v 3)

theorem DVec4.mem_of_subset {u v : DVec4} {x : Fin 4 → ℝ}
    (hu : u.Mem x) (h : u.subset v = true) : v.Mem x := by
  simp only [DVec4.subset, Bool.and_eq_true, and_assoc] at h
  rcases h with ⟨h0, h1, h2, h3⟩
  intro i
  rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
  · exact DInt.mem_of_subset (hu 0) h0
  · exact DInt.mem_of_subset (hu 1) h1
  · exact DInt.mem_of_subset (hu 2) h2
  · exact DInt.mem_of_subset (hu 3) h3

/-- Boolean containment check `A ⊆ B` for `DMat4`. -/
def DMat4.subset (A B : DMat4) : Bool :=
  DVec4.subset (A 0) (B 0) && DVec4.subset (A 1) (B 1) &&
  DVec4.subset (A 2) (B 2) && DVec4.subset (A 3) (B 3)

theorem DMat4.mem_of_subset {A B : DMat4} {M : Fin 4 → Fin 4 → ℝ}
    (hA : A.Mem M) (h : A.subset B = true) : B.Mem M := by
  simp only [DMat4.subset, Bool.and_eq_true, and_assoc] at h
  rcases h with ⟨h0, h1, h2, h3⟩
  intro i
  rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
  · exact DVec4.mem_of_subset (hA 0) h0
  · exact DVec4.mem_of_subset (hA 1) h1
  · exact DVec4.mem_of_subset (hA 2) h2
  · exact DVec4.mem_of_subset (hA 3) h3

/-- Sum of the four entries of a `DVec4`. -/
def DVec4.sum4 (u : DVec4) : DInt :=
  (((u 0).add (u 1)).add (u 2)).add (u 3)

theorem DVec4.mem_sum4 {u : DVec4} {x : Fin 4 → ℝ} (hu : u.Mem x) :
    u.sum4.Mem (∑ i : Fin 4, x i) := by
  rw [Fin.sum_univ_four]
  exact DInt.mem_add (DInt.mem_add (DInt.mem_add (hu 0) (hu 1)) (hu 2)) (hu 3)

/-- Componentwise subtraction of `DVec4`. -/
def DVec4.sub (u v : DVec4) : DVec4 :=
  fun i => (u i).sub (v i)

theorem DVec4.mem_sub {u v : DVec4} {x y : Fin 4 → ℝ} (hu : u.Mem x) (hv : v.Mem y) :
    (u.sub v).Mem (fun i => x i - y i) :=
  fun i => DInt.mem_sub (hu i) (hv i)

/-- Dot product of two `DVec4` intervals. -/
def DVec4.dot (u v : DVec4) : DInt :=
  ((((u 0).mul (v 0)).add ((u 1).mul (v 1))).add ((u 2).mul (v 2))).add ((u 3).mul (v 3))

theorem DVec4.mem_dot {u v : DVec4} {x y : Fin 4 → ℝ} (hu : u.Mem x) (hv : v.Mem y) :
    (u.dot v).Mem (MpembaFourState.dot x y) := by
  unfold MpembaFourState.dot
  rw [Fin.sum_univ_four]
  exact DInt.mem_add
    (DInt.mem_add
      (DInt.mem_add (DInt.mem_mul (hu 0) (hv 0)) (DInt.mem_mul (hu 1) (hv 1)))
      (DInt.mem_mul (hu 2) (hv 2)))
    (DInt.mem_mul (hu 3) (hv 3))

/-- Thermal distribution enclosure `w_i / Z` given positive `Z`. -/
def DVec4.thermal (w : DVec4) (Z : DInt) : DVec4 :=
  fun i => (w i).div Z

theorem DVec4.mem_thermal {w : DVec4} {Z : DInt} {E : Fin 4 → ℝ} {β : ℝ}
    (hw : w.Mem (boltzmannWeight E β)) (hZ : Z.Mem (partitionFn E β)) (hZpos : 0 < Z.lo) :
    (w.thermal Z).Mem (thermalDist E β) :=
  fun i => DInt.mem_div_pos (hw i) hZ hZpos

theorem sum_erase_fin4_0 (f : Fin 4 → ℝ) :
    ∑ k ∈ Finset.univ.erase (0 : Fin 4), f k = f 1 + f 2 + f 3 := by
  have h := Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : Fin 4))
  rw [Fin.sum_univ_four] at h
  linarith

theorem sum_erase_fin4_1 (f : Fin 4 → ℝ) :
    ∑ k ∈ Finset.univ.erase (1 : Fin 4), f k = f 0 + f 2 + f 3 := by
  have h := Finset.add_sum_erase Finset.univ f (Finset.mem_univ (1 : Fin 4))
  rw [Fin.sum_univ_four] at h
  linarith

theorem sum_erase_fin4_2 (f : Fin 4 → ℝ) :
    ∑ k ∈ Finset.univ.erase (2 : Fin 4), f k = f 0 + f 1 + f 3 := by
  have h := Finset.add_sum_erase Finset.univ f (Finset.mem_univ (2 : Fin 4))
  rw [Fin.sum_univ_four] at h
  linarith

theorem sum_erase_fin4_3 (f : Fin 4 → ℝ) :
    ∑ k ∈ Finset.univ.erase (3 : Fin 4), f k = f 0 + f 1 + f 2 := by
  have h := Finset.add_sum_erase Finset.univ f (Finset.mem_univ (3 : Fin 4))
  rw [Fin.sum_univ_four] at h
  linarith

/-- Reversible 4-state generator enclosure (`τ = 1`) from weight and conductance enclosures. -/
def DMat4.fromConductances (q : DVec4) (d : DMat4) : DMat4 :=
  fun i j =>
    if i = j then
      let k0 := skip4 j 0
      let k1 := skip4 j 1
      let k2 := skip4 j 2
      ((((q k0).mul (d k0 j)).add ((q k1).mul (d k1 j))).add ((q k2).mul (d k2 j))).neg
    else
      (q i).mul (d i j)

theorem DMat4.mem_fromConductances {q : DVec4} {d : DMat4}
    {rq : Fin 4 → ℝ} {rd : Fin 4 → Fin 4 → ℝ}
    (hq : q.Mem rq) (hd : d.Mem rd) :
    (DMat4.fromConductances q d).Mem (reversibleGenerator rq rd 1) := by
  intro i j
  by_cases hij : i = j
  · subst hij
    simp only [DMat4.fromConductances, reversibleGenerator, ite_true, div_one]
    rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
    · rw [sum_erase_fin4_0]
      exact DInt.mem_neg (DInt.mem_add (DInt.mem_add
        (DInt.mem_mul (hq 1) (hd 1 0)) (DInt.mem_mul (hq 2) (hd 2 0))) (DInt.mem_mul (hq 3) (hd 3 0)))
    · rw [sum_erase_fin4_1]
      exact DInt.mem_neg (DInt.mem_add (DInt.mem_add
        (DInt.mem_mul (hq 0) (hd 0 1)) (DInt.mem_mul (hq 2) (hd 2 1))) (DInt.mem_mul (hq 3) (hd 3 1)))
    · rw [sum_erase_fin4_2]
      exact DInt.mem_neg (DInt.mem_add (DInt.mem_add
        (DInt.mem_mul (hq 0) (hd 0 2)) (DInt.mem_mul (hq 1) (hd 1 2))) (DInt.mem_mul (hq 3) (hd 3 2)))
    · rw [sum_erase_fin4_3]
      exact DInt.mem_neg (DInt.mem_add (DInt.mem_add
        (DInt.mem_mul (hq 0) (hd 0 3)) (DInt.mem_mul (hq 1) (hd 1 3))) (DInt.mem_mul (hq 2) (hd 2 3)))
  · simp only [DMat4.fromConductances, reversibleGenerator, if_neg hij, div_one]
    exact DInt.mem_mul (hq i) (hd i j)

/-- `3 × 3` minor in `DMat4`. -/
def DMat4.minor3 (A : DMat4) (r c : Fin 4) : DInt :=
  let r0 := skip4 r 0; let r1 := skip4 r 1; let r2 := skip4 r 2
  let c0 := skip4 c 0; let c1 := skip4 c 1; let c2 := skip4 c 2
  DInt.det3 (A r0 c0) (A r0 c1) (A r0 c2)
            (A r1 c0) (A r1 c1) (A r1 c2)
            (A r2 c0) (A r2 c1) (A r2 c2)

theorem DMat4.mem_minor3 {A : DMat4} {M : Fin 4 → Fin 4 → ℝ}
    (hA : A.Mem M) (r c : Fin 4) :
    (A.minor3 r c).Mem (MpembaFourState.minor3 M r c) :=
  DInt.mem_det3
    (hA (skip4 r 0) (skip4 c 0)) (hA (skip4 r 0) (skip4 c 1)) (hA (skip4 r 0) (skip4 c 2))
    (hA (skip4 r 1) (skip4 c 0)) (hA (skip4 r 1) (skip4 c 1)) (hA (skip4 r 1) (skip4 c 2))
    (hA (skip4 r 2) (skip4 c 0)) (hA (skip4 r 2) (skip4 c 1)) (hA (skip4 r 2) (skip4 c 2))

/-- Interval enclosures of the three coefficients `(c2, c1, c0)` of `charCubic M`. -/
def DMat4.charCubicC2 (A : DMat4) : DInt :=
  ((((A 0 0).add (A 1 1)).add (A 2 2)).add (A 3 3)).neg

def DMat4.charCubicC1 (A : DMat4) : DInt :=
  let m01 := ((A 0 0).mul (A 1 1)).sub ((A 0 1).mul (A 1 0))
  let m02 := ((A 0 0).mul (A 2 2)).sub ((A 0 2).mul (A 2 0))
  let m03 := ((A 0 0).mul (A 3 3)).sub ((A 0 3).mul (A 3 0))
  let m12 := ((A 1 1).mul (A 2 2)).sub ((A 1 2).mul (A 2 1))
  let m13 := ((A 1 1).mul (A 3 3)).sub ((A 1 3).mul (A 3 1))
  let m23 := ((A 2 2).mul (A 3 3)).sub ((A 2 3).mul (A 3 2))
  ((((m01.add m02).add m03).add m12).add m13).add m23

def DMat4.charCubicC0 (A : DMat4) : DInt :=
  ((((A.minor3 0 0).add (A.minor3 1 1)).add (A.minor3 2 2)).add (A.minor3 3 3)).neg

theorem DMat4.mem_charCubicC2 {A : DMat4} {M : Fin 4 → Fin 4 → ℝ} (hA : A.Mem M) :
    A.charCubicC2.Mem (MpembaFourState.charCubicC2 M) :=
  DInt.mem_neg (DInt.mem_add (DInt.mem_add (DInt.mem_add (hA 0 0) (hA 1 1)) (hA 2 2)) (hA 3 3))

theorem DMat4.mem_charCubicC1 {A : DMat4} {M : Fin 4 → Fin 4 → ℝ} (hA : A.Mem M) :
    A.charCubicC1.Mem (MpembaFourState.charCubicC1 M) :=
  DInt.mem_add
    (DInt.mem_add
      (DInt.mem_add
        (DInt.mem_add
          (DInt.mem_add
            (DInt.mem_sub (DInt.mem_mul (hA 0 0) (hA 1 1)) (DInt.mem_mul (hA 0 1) (hA 1 0)))
            (DInt.mem_sub (DInt.mem_mul (hA 0 0) (hA 2 2)) (DInt.mem_mul (hA 0 2) (hA 2 0))))
          (DInt.mem_sub (DInt.mem_mul (hA 0 0) (hA 3 3)) (DInt.mem_mul (hA 0 3) (hA 3 0))))
        (DInt.mem_sub (DInt.mem_mul (hA 1 1) (hA 2 2)) (DInt.mem_mul (hA 1 2) (hA 2 1))))
      (DInt.mem_sub (DInt.mem_mul (hA 1 1) (hA 3 3)) (DInt.mem_mul (hA 1 3) (hA 3 1))))
    (DInt.mem_sub (DInt.mem_mul (hA 2 2) (hA 3 3)) (DInt.mem_mul (hA 2 3) (hA 3 2)))

theorem DMat4.mem_charCubicC0 {A : DMat4} {M : Fin 4 → Fin 4 → ℝ} (hA : A.Mem M) :
    A.charCubicC0.Mem (MpembaFourState.charCubicC0 M) :=
  DInt.mem_neg (DInt.mem_add (DInt.mem_add (DInt.mem_add
    (DMat4.mem_minor3 hA 0 0) (DMat4.mem_minor3 hA 1 1))
    (DMat4.mem_minor3 hA 2 2)) (DMat4.mem_minor3 hA 3 3))

/-- Interval enclosure of `leftEigenMatrix M μ = Mᵀ - μ I`. -/
def DMat4.leftEigen (A : DMat4) (μ : DInt) : DMat4 :=
  fun i j => if i = j then (A j i).sub μ else A j i

theorem DMat4.mem_leftEigen {A : DMat4} {M : Fin 4 → Fin 4 → ℝ} {μ : DInt} {rμ : ℝ}
    (hA : A.Mem M) (hμ : μ.Mem rμ) :
    (A.leftEigen μ).Mem (leftEigenMatrix M rμ) := by
  intro i j
  by_cases hij : i = j
  · subst hij
    simp only [DMat4.leftEigen, leftEigenMatrix, ite_true]
    exact DInt.mem_sub (hA i i) hμ
  · simp only [DMat4.leftEigen, leftEigenMatrix, if_neg hij, sub_zero]
    exact hA j i

/-- Interval enclosure of `cramerSolve0` given a pre-checkpointed denominator enclosure `den`. -/
def DMat4.cramer0 (B : DMat4) (den : DInt) : DVec4
  | 0 => DInt.ofInt 1
  | 1 => (DInt.det3 (B 1 0).neg (B 1 2) (B 1 3)
                    (B 2 0).neg (B 2 2) (B 2 3)
                    (B 3 0).neg (B 3 2) (B 3 3)).div den
  | 2 => (DInt.det3 (B 1 1) (B 1 0).neg (B 1 3)
                    (B 2 1) (B 2 0).neg (B 2 3)
                    (B 3 1) (B 3 0).neg (B 3 3)).div den
  | 3 => (DInt.det3 (B 1 1) (B 1 2) (B 1 0).neg
                    (B 2 1) (B 2 2) (B 2 0).neg
                    (B 3 1) (B 3 2) (B 3 0).neg).div den

theorem DMat4.mem_cramer0 {B : DMat4} {den : DInt} {M : Fin 4 → Fin 4 → ℝ}
    (hB : B.Mem M) (hden : den.Mem (MpembaFourState.minor3 M 0 0)) (hpos : 0 < den.lo) :
    (B.cramer0 den).Mem (cramerSolve0 M) := by
  intro i
  rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
  · simpa only [DMat4.cramer0, cramerSolve0, Int.cast_one] using DInt.mem_ofInt 1
  · exact DInt.mem_div_pos
      (DInt.mem_det3 (DInt.mem_neg (hB 1 0)) (hB 1 2) (hB 1 3)
                     (DInt.mem_neg (hB 2 0)) (hB 2 2) (hB 2 3)
                     (DInt.mem_neg (hB 3 0)) (hB 3 2) (hB 3 3)) hden hpos
  · exact DInt.mem_div_pos
      (DInt.mem_det3 (hB 1 1) (DInt.mem_neg (hB 1 0)) (hB 1 3)
                     (hB 2 1) (DInt.mem_neg (hB 2 0)) (hB 2 3)
                     (hB 3 1) (DInt.mem_neg (hB 3 0)) (hB 3 3)) hden hpos
  · exact DInt.mem_div_pos
      (DInt.mem_det3 (hB 1 1) (hB 1 2) (DInt.mem_neg (hB 1 0))
                     (hB 2 1) (hB 2 2) (DInt.mem_neg (hB 2 0))
                     (hB 3 1) (hB 3 2) (DInt.mem_neg (hB 3 0))) hden hpos

/-- Interval enclosure of `cramerSolve1` given a pre-checkpointed denominator enclosure `den`. -/
def DMat4.cramer1 (B : DMat4) (den : DInt) : DVec4
  | 0 => (DInt.det3 (B 0 1).neg (B 0 2) (B 0 3)
                    (B 2 1).neg (B 2 2) (B 2 3)
                    (B 3 1).neg (B 3 2) (B 3 3)).div den
  | 1 => DInt.ofInt 1
  | 2 => (DInt.det3 (B 0 0) (B 0 1).neg (B 0 3)
                    (B 2 0) (B 2 1).neg (B 2 3)
                    (B 3 0) (B 3 1).neg (B 3 3)).div den
  | 3 => (DInt.det3 (B 0 0) (B 0 2) (B 0 1).neg
                    (B 2 0) (B 2 2) (B 2 1).neg
                    (B 3 0) (B 3 2) (B 3 1).neg).div den

theorem DMat4.mem_cramer1 {B : DMat4} {den : DInt} {M : Fin 4 → Fin 4 → ℝ}
    (hB : B.Mem M) (hden : den.Mem (MpembaFourState.minor3 M 1 1)) (hpos : 0 < den.lo) :
    (B.cramer1 den).Mem (cramerSolve1 M) := by
  intro i
  rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
  · exact DInt.mem_div_pos
      (DInt.mem_det3 (DInt.mem_neg (hB 0 1)) (hB 0 2) (hB 0 3)
                     (DInt.mem_neg (hB 2 1)) (hB 2 2) (hB 2 3)
                     (DInt.mem_neg (hB 3 1)) (hB 3 2) (hB 3 3)) hden hpos
  · simpa only [DMat4.cramer1, cramerSolve1, Int.cast_one] using DInt.mem_ofInt 1
  · exact DInt.mem_div_pos
      (DInt.mem_det3 (hB 0 0) (DInt.mem_neg (hB 0 1)) (hB 0 3)
                     (hB 2 0) (DInt.mem_neg (hB 2 1)) (hB 2 3)
                     (hB 3 0) (DInt.mem_neg (hB 3 1)) (hB 3 3)) hden hpos
  · exact DInt.mem_div_pos
      (DInt.mem_det3 (hB 0 0) (hB 0 2) (DInt.mem_neg (hB 0 1))
                     (hB 2 0) (hB 2 2) (DInt.mem_neg (hB 2 1))
                     (hB 3 0) (hB 3 2) (DInt.mem_neg (hB 3 1))) hden hpos

/-! ### Interval triplet test verifiers -/

/-- Interval enclosure of `κ`, residual 1, residual 2, and max rate for triplet `(i, j, k)`. -/
def tripletKappaD (M : DMat4) (q : DVec4) (i j k : Fin 4) : DInt :=
  let s := (q j).div (q i)
  ((M i k).add (M j k)).div ((M i j).mul ((DInt.ofInt 1).add s))

def tripletRes1D (M : DMat4) (q : DVec4) (i j k : Fin 4) : DInt :=
  let s := (q j).div (q i)
  let cpm := (DInt.ofInt 1).add ((q k).div ((DInt.ofInt 2).mul (q i)))
  let cp0 := (DInt.ofInt 1).add ((q k).div ((DInt.ofInt 2).mul (q j)))
  (((M i k).mul cpm).sub ((M j k).mul cp0)).sub ((M i j).mul ((DInt.ofInt 1).sub s))

def tripletRes2D (M : DMat4) (q : DVec4) (i j k : Fin 4) : DInt :=
  let s := (q j).div (q i)
  ((M i k).mul s).sub (M j k)

def tripletMaxRateD (M : DMat4) (i j k : Fin 4) : DInt :=
  DInt.max3 (M i j) (M i k) (M j k)

theorem mem_tripletKappaD {MD : DMat4} {qD : DVec4}
    {M : Fin 4 → Fin 4 → ℝ} {E : Fin 4 → ℝ} {β_b : ℝ} {i j k : Fin 4}
    (hM : MD.Mem M) (hq : qD.Mem (boltzmannWeight E β_b))
    (hqi : 0 < (qD i).lo)
    (hden : 0 < ((MD i j).mul ((DInt.ofInt 1).add ((qD j).div (qD i)))).lo) :
    (tripletKappaD MD qD i j k).Mem (tripletKappa M E β_b i j k) := by
  unfold tripletKappaD tripletKappa
  rw [tripletS_eq_ratio]
  have hs : ((qD j).div (qD i)).Mem (boltzmannWeight E β_b j / boltzmannWeight E β_b i) :=
    DInt.mem_div_pos (hq j) (hq i) hqi
  have h1s : ((DInt.ofInt 1).add ((qD j).div (qD i))).Mem
      (1 + boltzmannWeight E β_b j / boltzmannWeight E β_b i) := by
    simpa only [Int.cast_one] using DInt.mem_add (DInt.mem_ofInt 1) hs
  exact DInt.mem_div_pos (DInt.mem_add (hM i k) (hM j k)) (DInt.mem_mul (hM i j) h1s) hden

theorem mem_tripletRes1D {MD : DMat4} {qD : DVec4}
    {M : Fin 4 → Fin 4 → ℝ} {E : Fin 4 → ℝ} {β_b : ℝ} {i j k : Fin 4}
    (hM : MD.Mem M) (hq : qD.Mem (boltzmannWeight E β_b))
    (hqi : 0 < (qD i).lo)
    (h2qi : 0 < ((DInt.ofInt 2).mul (qD i)).lo)
    (h2qj : 0 < ((DInt.ofInt 2).mul (qD j)).lo) :
    (tripletRes1D MD qD i j k).Mem (tripletResidual1 M E β_b i j k) := by
  unfold tripletRes1D tripletResidual1
  rw [tripletS_eq_ratio, tripletCpm_eq_ratio, tripletCp0_eq_ratio]
  have hs : ((qD j).div (qD i)).Mem (boltzmannWeight E β_b j / boltzmannWeight E β_b i) :=
    DInt.mem_div_pos (hq j) (hq i) hqi
  have h2i : ((DInt.ofInt 2).mul (qD i)).Mem (2 * boltzmannWeight E β_b i) := by
    simpa only [Int.cast_ofNat] using DInt.mem_mul (DInt.mem_ofInt 2) (hq i)
  have h2j : ((DInt.ofInt 2).mul (qD j)).Mem (2 * boltzmannWeight E β_b j) := by
    simpa only [Int.cast_ofNat] using DInt.mem_mul (DInt.mem_ofInt 2) (hq j)
  have hcpm : ((DInt.ofInt 1).add ((qD k).div ((DInt.ofInt 2).mul (qD i)))).Mem
      (1 + boltzmannWeight E β_b k / (2 * boltzmannWeight E β_b i)) := by
    simpa only [Int.cast_one] using DInt.mem_add (DInt.mem_ofInt 1) (DInt.mem_div_pos (hq k) h2i h2qi)
  have hcp0 : ((DInt.ofInt 1).add ((qD k).div ((DInt.ofInt 2).mul (qD j)))).Mem
      (1 + boltzmannWeight E β_b k / (2 * boltzmannWeight E β_b j)) := by
    simpa only [Int.cast_one] using DInt.mem_add (DInt.mem_ofInt 1) (DInt.mem_div_pos (hq k) h2j h2qj)
  have h1s : ((DInt.ofInt 1).sub ((qD j).div (qD i))).Mem
      (1 - boltzmannWeight E β_b j / boltzmannWeight E β_b i) := by
    simpa only [Int.cast_one] using DInt.mem_sub (DInt.mem_ofInt 1) hs
  exact DInt.mem_sub
    (DInt.mem_sub (DInt.mem_mul (hM i k) hcpm) (DInt.mem_mul (hM j k) hcp0))
    (DInt.mem_mul (hM i j) h1s)

theorem mem_tripletRes2D {MD : DMat4} {qD : DVec4}
    {M : Fin 4 → Fin 4 → ℝ} {E : Fin 4 → ℝ} {β_b : ℝ} {i j k : Fin 4}
    (hM : MD.Mem M) (hq : qD.Mem (boltzmannWeight E β_b))
    (hqi : 0 < (qD i).lo) :
    (tripletRes2D MD qD i j k).Mem (tripletResidual2 M E β_b i j k) := by
  unfold tripletRes2D tripletResidual2
  rw [tripletS_eq_ratio]
  have hs : ((qD j).div (qD i)).Mem (boltzmannWeight E β_b j / boltzmannWeight E β_b i) :=
    DInt.mem_div_pos (hq j) (hq i) hqi
  exact DInt.mem_sub (DInt.mem_mul (hM i k) hs) (hM j k)

/-- Combined certificate for a triplet failing on branch `(1)` (`κ > 1`, `r1 < 0`) with certified
relative margin `≥ mp / mq`. -/
def checkTripletFail1 (MD : DMat4) (qD : DVec4) (i j k : Fin 4) (mp : ℤ) (mq : ℕ) : Bool :=
  let s := (qD j).div (qD i)
  let kden := (MD i j).mul ((DInt.ofInt 1).add s)
  let d2i := (DInt.ofInt 2).mul (qD i)
  let d2j := (DInt.ofInt 2).mul (qD j)
  let kap := tripletKappaD MD qD i j k
  let r1 := tripletRes1D MD qD i j k
  let sc := tripletMaxRateD MD i j k
  (qD i).isPos && kden.isPos && d2i.isPos && d2j.isPos && sc.isPos &&
  kap.gtRat 1 1 && r1.isNeg && (r1.neg.div sc).geRat mp mq

theorem triplet_fails_branch1_of_check {MD : DMat4} {qD : DVec4}
    {M : Fin 4 → Fin 4 → ℝ} {E : Fin 4 → ℝ} {β_b : ℝ} {i j k : Fin 4} {mp : ℤ} {mq : ℕ}
    (hM : MD.Mem M) (hq : qD.Mem (boltzmannWeight E β_b)) (hmq : 0 < mq)
    (hchk : checkTripletFail1 MD qD i j k mp mq = true) :
    1 < tripletKappa M E β_b i j k ∧
    tripletResidual1 M E β_b i j k < 0 ∧
    TripletFailsStrictly M E β_b i j k ∧
    (mp : ℝ) / (mq : ℝ) ≤ tripletRelativeMargin M E β_b i j k := by
  simp only [checkTripletFail1, Bool.and_eq_true, and_assoc] at hchk
  rcases hchk with ⟨hqi, hkden, hd2i, hd2j, hsc, hkap, hr1, hmar⟩
  have hkapM := mem_tripletKappaD (k := k) hM hq (DInt.lo_pos_of_isPos hqi) (DInt.lo_pos_of_isPos hkden)
  have hr1M := mem_tripletRes1D (k := k) hM hq (DInt.lo_pos_of_isPos hqi)
    (DInt.lo_pos_of_isPos hd2i) (DInt.lo_pos_of_isPos hd2j)
  have hscM : (tripletMaxRateD MD i j k).Mem (max (M i j) (max (M i k) (M j k))) :=
    DInt.mem_max3 (hM i j) (hM i k) (hM j k)
  have hkap_gt : 1 < tripletKappa M E β_b i j k := by
    have := DInt.mem_gtRat hkapM (by decide) hkap
    simpa only [Int.cast_one, Nat.cast_one, div_one] using this
  have hr1_lt : tripletResidual1 M E β_b i j k < 0 := DInt.mem_neg_of_isNeg hr1M hr1
  have hmarM :
      ((tripletRes1D MD qD i j k).neg.div (tripletMaxRateD MD i j k)).Mem
      (tripletRelativeMargin M E β_b i j k) := by
    unfold tripletRelativeMargin
    rw [if_pos (le_of_lt hkap_gt)]
    exact DInt.mem_div_pos (DInt.mem_neg hr1M) hscM (DInt.lo_pos_of_isPos hsc)
  exact ⟨hkap_gt, hr1_lt, Or.inl ⟨hkap_gt, hr1_lt⟩, DInt.mem_geRat hmarM hmq hmar⟩

/-- Combined certificate for a triplet failing on branch `(2)` (`κ < 1`, `r2 < 0`) with certified
relative margin `≥ mp / mq`. -/
def checkTripletFail2 (MD : DMat4) (qD : DVec4) (i j k : Fin 4) (mp : ℤ) (mq : ℕ) : Bool :=
  let s := (qD j).div (qD i)
  let kden := (MD i j).mul ((DInt.ofInt 1).add s)
  let kap := tripletKappaD MD qD i j k
  let r2 := tripletRes2D MD qD i j k
  let sc := tripletMaxRateD MD i j k
  (qD i).isPos && kden.isPos && sc.isPos &&
  kap.ltRat 1 1 && r2.isNeg && (r2.neg.div sc).geRat mp mq

theorem triplet_fails_branch2_of_check {MD : DMat4} {qD : DVec4}
    {M : Fin 4 → Fin 4 → ℝ} {E : Fin 4 → ℝ} {β_b : ℝ} {i j k : Fin 4} {mp : ℤ} {mq : ℕ}
    (hM : MD.Mem M) (hq : qD.Mem (boltzmannWeight E β_b)) (hmq : 0 < mq)
    (hchk : checkTripletFail2 MD qD i j k mp mq = true) :
    tripletKappa M E β_b i j k < 1 ∧
    tripletResidual2 M E β_b i j k < 0 ∧
    TripletFailsStrictly M E β_b i j k ∧
    (mp : ℝ) / (mq : ℝ) ≤ tripletRelativeMargin M E β_b i j k := by
  simp only [checkTripletFail2, Bool.and_eq_true, and_assoc] at hchk
  rcases hchk with ⟨hqi, hkden, hsc, hkap, hr2, hmar⟩
  have hkapM := mem_tripletKappaD (k := k) hM hq (DInt.lo_pos_of_isPos hqi) (DInt.lo_pos_of_isPos hkden)
  have hr2M := mem_tripletRes2D (j := j) (k := k) hM hq (DInt.lo_pos_of_isPos hqi)
  have hscM : (tripletMaxRateD MD i j k).Mem (max (M i j) (max (M i k) (M j k))) :=
    DInt.mem_max3 (hM i j) (hM i k) (hM j k)
  have hkap_lt : tripletKappa M E β_b i j k < 1 := by
    have := DInt.mem_ltRat hkapM (by decide) hkap
    simpa only [Int.cast_one, Nat.cast_one, div_one] using this
  have hr2_lt : tripletResidual2 M E β_b i j k < 0 := DInt.mem_neg_of_isNeg hr2M hr2
  have hmarM :
      ((tripletRes2D MD qD i j k).neg.div (tripletMaxRateD MD i j k)).Mem
      (tripletRelativeMargin M E β_b i j k) := by
    unfold tripletRelativeMargin
    rw [if_neg (not_le_of_gt hkap_lt)]
    exact DInt.mem_div_pos (DInt.mem_neg hr2M) hscM (DInt.lo_pos_of_isPos hsc)
  exact ⟨hkap_lt, hr2_lt, Or.inr ⟨hkap_lt, hr2_lt⟩, DInt.mem_geRat hmarM hmq hmar⟩

end MpembaFourState
