/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under CC BY 4.0 / MIT compatible terms as part of `SamPetkov/mpemba-four-state`.
Author: Samuil Petkov
-/
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-scale 128-bit integer interval arithmetic

This module provides a self-contained, computable fixed-scale interval arithmetic over `ℤ`
with scale `S = 2^128` (`DInt`), together with soundness theorems into `ℝ` and rigorous
enclosures of `Real.exp (-num / den)` via `Real.exp_bound` and certified squaring chains.

All interval operations avoid `ℚ` normalization overhead (`Nat.gcd`) and rely only on
kernel-accelerated `ℤ` operations (`+`, `-`, `*`, `Int.ediv`, `min`, `max`), enabling fast
kernel verification via `decide` with explicit literal checkpoints (`subset` and `checkSqChain`).
-/

namespace MpembaFourState

/-- Fixed dyadic scale `2^128` stored as a normalized integer literal. -/
def scaleInt : ℤ := 340282366920938463463374607431768211456

/-- Square of `scaleInt`, equal to `2^256`, stored as a normalized integer literal. -/
def scaleSq : ℤ :=
  115792089237316195423570985008687907853269984665640564039457584007913129639936

theorem scaleInt_pos : (0 : ℤ) < scaleInt := by decide

theorem scaleSq_eq : scaleSq = scaleInt * scaleInt := by decide

theorem scaleReal_pos : (0 : ℝ) < (scaleInt : ℝ) := by
  exact_mod_cast scaleInt_pos

/-- Floor division of `a` by positive `b` (matches `Int.ediv` for `0 < b`). -/
def edivDown (a b : ℤ) : ℤ := a / b

/-- Ceiling division of `a` by positive `b` via Euclidean division. -/
def edivUp (a b : ℤ) : ℤ := (a + b - 1) / b

theorem edivDown_mul_le (a b : ℤ) (hb : 0 < b) : edivDown a b * b ≤ a := by
  unfold edivDown
  have h1 := Int.ediv_add_emod a b
  have h2 : 0 ≤ a % b := Int.emod_nonneg a (ne_of_gt hb)
  have hmul : a / b * b = b * (a / b) := mul_comm _ _
  linarith

theorem le_edivUp_mul (a b : ℤ) (hb : 0 < b) : a ≤ edivUp a b * b := by
  unfold edivUp
  have h1 := Int.ediv_add_emod (a + b - 1) b
  have h2 : (a + b - 1) % b < b := Int.emod_lt_of_pos (a + b - 1) hb
  have hmul : (a + b - 1) / b * b = b * ((a + b - 1) / b) := mul_comm _ _
  linarith

/-- A closed real interval `[lo / 2^128, hi / 2^128]` represented by two integers. -/
structure DInt where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Repr

namespace DInt

/-- Membership of a real number `r` in the interval `[x.lo / 2^128, x.hi / 2^128]`. -/
def Mem (x : DInt) (r : ℝ) : Prop :=
  (x.lo : ℝ) / (scaleInt : ℝ) ≤ r ∧ r ≤ (x.hi : ℝ) / (scaleInt : ℝ)

/-- Boolean containment check `x ⊆ y` (`y.lo ≤ x.lo ∧ x.hi ≤ y.hi`). -/
def subset (x y : DInt) : Bool :=
  decide (y.lo ≤ x.lo ∧ x.hi ≤ y.hi)

theorem mem_of_subset {x y : DInt} {r : ℝ} (hx : x.Mem r) (h : x.subset y = true) :
    y.Mem r := by
  have hxy : y.lo ≤ x.lo ∧ x.hi ≤ y.hi := of_decide_eq_true h
  have hS : (0 : ℝ) < (scaleInt : ℝ) := scaleReal_pos
  have hlo : (y.lo : ℝ) / (scaleInt : ℝ) ≤ (x.lo : ℝ) / (scaleInt : ℝ) := by
    rw [div_le_iff₀ hS, div_mul_cancel₀ _ (ne_of_gt hS)]
    exact_mod_cast hxy.1
  have hhi : (x.hi : ℝ) / (scaleInt : ℝ) ≤ (y.hi : ℝ) / (scaleInt : ℝ) := by
    rw [div_le_iff₀ hS, div_mul_cancel₀ _ (ne_of_gt hS)]
    exact_mod_cast hxy.2
  exact ⟨le_trans hlo hx.1, le_trans hx.2 hhi⟩

/-- Exact point interval for an integer `n`. -/
def ofInt (n : ℤ) : DInt :=
  ⟨n * scaleInt, n * scaleInt⟩

theorem mem_ofInt (n : ℤ) : (ofInt n).Mem (n : ℝ) := by
  have hS : (scaleInt : ℝ) ≠ 0 := ne_of_gt scaleReal_pos
  constructor <;> simp only [ofInt, Int.cast_mul, mul_div_cancel_right₀ _ hS, le_refl]

/-- Outward-rounded interval enclosing `p / q` for `p : ℤ`, `q : ℕ`, `0 < q`. -/
def ofRat (p : ℤ) (q : ℕ) : DInt :=
  ⟨edivDown (p * scaleInt) (q : ℤ), edivUp (p * scaleInt) (q : ℤ)⟩

theorem mem_ofRat (p : ℤ) (q : ℕ) (hq : 0 < q) :
    (ofRat p q).Mem ((p : ℝ) / (q : ℝ)) := by
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hSR : (0 : ℝ) < (scaleInt : ℝ) := scaleReal_pos
  have hloZ : edivDown (p * scaleInt) (q : ℤ) * (q : ℤ) ≤ p * scaleInt :=
    edivDown_mul_le (p * scaleInt) (q : ℤ) hqZ
  have hhiZ : p * scaleInt ≤ edivUp (p * scaleInt) (q : ℤ) * (q : ℤ) :=
    le_edivUp_mul (p * scaleInt) (q : ℤ) hqZ
  have hloR : (edivDown (p * scaleInt) (q : ℤ) : ℝ) * (q : ℝ) ≤ (p : ℝ) * (scaleInt : ℝ) := by
    exact_mod_cast hloZ
  have hhiR : (p : ℝ) * (scaleInt : ℝ) ≤ (edivUp (p * scaleInt) (q : ℤ) : ℝ) * (q : ℝ) := by
    exact_mod_cast hhiZ
  constructor
  · dsimp only [ofRat]
    rw [div_le_iff₀ hSR, div_mul_eq_mul_div, le_div_iff₀ hqR]
    linarith
  · dsimp only [ofRat]
    rw [le_div_iff₀ hSR, div_mul_eq_mul_div, div_le_iff₀ hqR]
    linarith

/-- Outward-rounded interval enclosing `[p1 / q1, p2 / q2]`. -/
def ofRatInterval (p1 : ℤ) (q1 : ℕ) (p2 : ℤ) (q2 : ℕ) : DInt :=
  ⟨edivDown (p1 * scaleInt) (q1 : ℤ), edivUp (p2 * scaleInt) (q2 : ℤ)⟩

theorem mem_ofRatInterval {p1 p2 : ℤ} {q1 q2 : ℕ} {r : ℝ}
    (hq1 : 0 < q1) (hq2 : 0 < q2)
    (hlo : (p1 : ℝ) / (q1 : ℝ) ≤ r) (hhi : r ≤ (p2 : ℝ) / (q2 : ℝ)) :
    (ofRatInterval p1 q1 p2 q2).Mem r := by
  have h1 := (mem_ofRat p1 q1 hq1).1
  have h2 := (mem_ofRat p2 q2 hq2).2
  exact ⟨le_trans h1 hlo, le_trans hhi h2⟩

/-- Interval addition (exact). -/
def add (x y : DInt) : DInt :=
  ⟨x.lo + y.lo, x.hi + y.hi⟩

theorem mem_add {x y : DInt} {r s : ℝ} (hx : x.Mem r) (hy : y.Mem s) :
    (add x y).Mem (r + s) := by
  constructor
  · simp only [add, Int.cast_add, add_div]
    linarith [hx.1, hy.1]
  · simp only [add, Int.cast_add, add_div]
    linarith [hx.2, hy.2]

/-- Interval negation (exact). -/
def neg (x : DInt) : DInt :=
  ⟨-x.hi, -x.lo⟩

theorem mem_neg {x : DInt} {r : ℝ} (hx : x.Mem r) :
    (neg x).Mem (-r) := by
  constructor
  · simp only [neg, Int.cast_neg, neg_div]
    linarith [hx.2]
  · simp only [neg, Int.cast_neg, neg_div]
    linarith [hx.1]

/-- Interval subtraction (exact). -/
def sub (x y : DInt) : DInt :=
  ⟨x.lo - y.hi, x.hi - y.lo⟩

theorem mem_sub {x y : DInt} {r s : ℝ} (hx : x.Mem r) (hy : y.Mem s) :
    (sub x y).Mem (r - s) := by
  constructor
  · simp only [sub, Int.cast_sub, sub_div]
    linarith [hx.1, hy.2]
  · simp only [sub, Int.cast_sub, sub_div]
    linarith [hx.2, hy.1]

private lemma int_cast_min (p q : ℤ) : ((min p q : ℤ) : ℝ) = min (p : ℝ) (q : ℝ) := by
  by_cases h : p ≤ q
  · have h' : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast h
    rw [min_eq_left h, min_eq_left h']
  · have h1 : q ≤ p := le_of_not_ge h
    have h1' : (q : ℝ) ≤ (p : ℝ) := by exact_mod_cast h1
    rw [min_eq_right h1, min_eq_right h1']

private lemma int_cast_max (p q : ℤ) : ((max p q : ℤ) : ℝ) = max (p : ℝ) (q : ℝ) := by
  by_cases h : p ≤ q
  · have h' : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast h
    rw [max_eq_right h, max_eq_right h']
  · have h1 : q ≤ p := le_of_not_ge h
    have h1' : (q : ℝ) ≤ (p : ℝ) := by exact_mod_cast h1
    rw [max_eq_left h1, max_eq_left h1']

private lemma mul_mem_corners {a b c d u v : ℝ}
    (hau : a ≤ u) (hub : u ≤ b) (hcv : c ≤ v) (hvd : v ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ u * v ∧
    u * v ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have hlow : min (u * c) (u * d) ≤ u * v := by
    by_cases hu : 0 ≤ u
    · exact le_trans (min_le_left _ _) (by nlinarith)
    · exact le_trans (min_le_right _ _) (by nlinarith)
  have hhigh : u * v ≤ max (u * c) (u * d) := by
    by_cases hu : 0 ≤ u
    · exact le_trans (by nlinarith) (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)
  have huc_lo : min (a * c) (b * c) ≤ u * c := by
    by_cases hc : 0 ≤ c
    · exact le_trans (min_le_left _ _) (by nlinarith)
    · exact le_trans (min_le_right _ _) (by nlinarith)
  have hud_lo : min (a * d) (b * d) ≤ u * d := by
    by_cases hd : 0 ≤ d
    · exact le_trans (min_le_left _ _) (by nlinarith)
    · exact le_trans (min_le_right _ _) (by nlinarith)
  have huc_hi : u * c ≤ max (a * c) (b * c) := by
    by_cases hc : 0 ≤ c
    · exact le_trans (by nlinarith) (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)
  have hud_hi : u * d ≤ max (a * d) (b * d) := by
    by_cases hd : 0 ≤ d
    · exact le_trans (by nlinarith) (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)
  constructor
  · exact le_trans (le_min
      (le_trans (le_min (min_le_of_left_le (min_le_left _ _))
        (min_le_of_right_le (min_le_left _ _))) huc_lo)
      (le_trans (le_min (min_le_of_left_le (min_le_right _ _))
        (min_le_of_right_le (min_le_right _ _))) hud_lo)) hlow
  · exact le_trans hhigh (max_le
      (le_trans huc_hi (max_le (le_max_of_le_left (le_max_left _ _))
        (le_max_of_le_right (le_max_left _ _))))
      (le_trans hud_hi (max_le (le_max_of_le_left (le_max_right _ _))
        (le_max_of_le_right (le_max_right _ _)))))

/-- Outward-rounded interval multiplication. -/
def mul (x y : DInt) : DInt :=
  let p1 := x.lo * y.lo
  let p2 := x.lo * y.hi
  let p3 := x.hi * y.lo
  let p4 := x.hi * y.hi
  ⟨edivDown (min (min p1 p2) (min p3 p4)) scaleInt,
   edivUp (max (max p1 p2) (max p3 p4)) scaleInt⟩

theorem mem_mul {x y : DInt} {r s : ℝ} (hx : x.Mem r) (hy : y.Mem s) :
    (mul x y).Mem (r * s) := by
  have hSR : (0 : ℝ) < (scaleInt : ℝ) := scaleReal_pos
  have hau : (x.lo : ℝ) ≤ r * (scaleInt : ℝ) := (div_le_iff₀ hSR).1 hx.1
  have hub : r * (scaleInt : ℝ) ≤ (x.hi : ℝ) := (le_div_iff₀ hSR).1 hx.2
  have hcv : (y.lo : ℝ) ≤ s * (scaleInt : ℝ) := (div_le_iff₀ hSR).1 hy.1
  have hvd : s * (scaleInt : ℝ) ≤ (y.hi : ℝ) := (le_div_iff₀ hSR).1 hy.2
  have hcorn := mul_mem_corners hau hub hcv hvd
  set mMin : ℤ := min (min (x.lo * y.lo) (x.lo * y.hi)) (min (x.hi * y.lo) (x.hi * y.hi))
  set mMax : ℤ := max (max (x.lo * y.lo) (x.lo * y.hi)) (max (x.hi * y.lo) (x.hi * y.hi))
  have hmMinR : (mMin : ℝ) ≤ (r * (scaleInt : ℝ)) * (s * (scaleInt : ℝ)) := by
    simpa only [mMin, int_cast_min, Int.cast_mul] using hcorn.1
  have hmMaxR : (r * (scaleInt : ℝ)) * (s * (scaleInt : ℝ)) ≤ (mMax : ℝ) := by
    simpa only [mMax, int_cast_max, Int.cast_mul] using hcorn.2
  have hloR : (edivDown mMin scaleInt : ℝ) * (scaleInt : ℝ) ≤ (mMin : ℝ) := by
    exact_mod_cast edivDown_mul_le mMin scaleInt scaleInt_pos
  have hhiR : (mMax : ℝ) ≤ (edivUp mMax scaleInt : ℝ) * (scaleInt : ℝ) := by
    exact_mod_cast le_edivUp_mul mMax scaleInt scaleInt_pos
  constructor
  · change (edivDown mMin scaleInt : ℝ) / (scaleInt : ℝ) ≤ r * s
    rw [div_le_iff₀ hSR]
    nlinarith
  · change r * s ≤ (edivUp mMax scaleInt : ℝ) / (scaleInt : ℝ)
    rw [le_div_iff₀ hSR]
    nlinarith

/-- Outward-rounded interval reciprocal (valid when `0 < x.lo` or `x.hi < 0`). -/
def inv (x : DInt) : DInt :=
  if 0 < x.lo then
    ⟨edivDown scaleSq x.hi, edivUp scaleSq x.lo⟩
  else if x.hi < 0 then
    neg ⟨edivDown scaleSq (-x.lo), edivUp scaleSq (-x.hi)⟩
  else
    ⟨0, 0⟩

theorem mem_inv_pos {x : DInt} {r : ℝ} (hx : x.Mem r) (hpos : 0 < x.lo) :
    (inv x).Mem r⁻¹ := by
  have hSR : (0 : ℝ) < (scaleInt : ℝ) := scaleReal_pos
  have hloR : (0 : ℝ) < (x.lo : ℝ) := by exact_mod_cast hpos
  have hlo_le : (x.lo : ℝ) ≤ r * (scaleInt : ℝ) := (div_le_iff₀ hSR).1 hx.1
  have hhi_le : r * (scaleInt : ℝ) ≤ (x.hi : ℝ) := (le_div_iff₀ hSR).1 hx.2
  have hr_pos : 0 < r := by nlinarith
  have hhiZ : 0 < x.hi := by
    have : (x.lo : ℝ) ≤ (x.hi : ℝ) := le_trans hlo_le hhi_le
    have hle : x.lo ≤ x.hi := by exact_mod_cast this
    omega
  have hSqR : (scaleSq : ℝ) = (scaleInt : ℝ) * (scaleInt : ℝ) := by
    exact_mod_cast scaleSq_eq
  have hdownR : (edivDown scaleSq x.hi : ℝ) * (x.hi : ℝ) ≤ (scaleInt : ℝ) * (scaleInt : ℝ) := by
    rw [← hSqR]
    exact_mod_cast edivDown_mul_le scaleSq x.hi hhiZ
  have hupR : (scaleInt : ℝ) * (scaleInt : ℝ) ≤ (edivUp scaleSq x.lo : ℝ) * (x.lo : ℝ) := by
    rw [← hSqR]
    exact_mod_cast le_edivUp_mul scaleSq x.lo hpos
  have hup_pos : 0 < (edivUp scaleSq x.lo : ℝ) := by nlinarith
  have hdown_nonneg : 0 ≤ (edivDown scaleSq x.hi : ℝ) := by
    have hsq_nonneg : (0 : ℤ) ≤ scaleSq := by decide
    have hd_nonneg : (0 : ℤ) ≤ edivDown scaleSq x.hi := Int.ediv_nonneg hsq_nonneg (le_of_lt hhiZ)
    exact_mod_cast hd_nonneg
  have hinv_eq : inv x = ⟨edivDown scaleSq x.hi, edivUp scaleSq x.lo⟩ := by
    simp only [inv, if_pos hpos]
  rw [hinv_eq]
  constructor
  · change (edivDown scaleSq x.hi : ℝ) / (scaleInt : ℝ) ≤ r⁻¹
    rw [inv_eq_one_div, div_le_iff₀ hSR, div_mul_eq_mul_div, le_div_iff₀ hr_pos]
    nlinarith
  · change r⁻¹ ≤ (edivUp scaleSq x.lo : ℝ) / (scaleInt : ℝ)
    rw [inv_eq_one_div, le_div_iff₀ hSR, div_mul_eq_mul_div, div_le_iff₀ hr_pos]
    nlinarith

theorem mem_inv_neg {x : DInt} {r : ℝ} (hx : x.Mem r) (hneg : x.hi < 0) :
    (inv x).Mem r⁻¹ := by
  have hSR : (0 : ℝ) < (scaleInt : ℝ) := scaleReal_pos
  have hlo_le : (x.lo : ℝ) ≤ (x.hi : ℝ) := by
    have h1 := (div_le_iff₀ hSR).1 hx.1
    have h2 := (le_div_iff₀ hSR).1 hx.2
    linarith
  have hlo_le_Z : x.lo ≤ x.hi := by exact_mod_cast hlo_le
  have hnotpos : ¬ (0 < x.lo) := by omega
  have hneg_pos : 0 < (neg x).lo := by
    simp only [neg]
    omega
  have hneg_pos' : 0 < -x.hi := by omega
  have hmem_neg : (neg x).Mem (-r) := mem_neg hx
  have hinv_neg := mem_inv_pos hmem_neg hneg_pos
  have hmem_double := mem_neg hinv_neg
  have hinv_eq : inv x = neg (inv (neg x)) := by
    simp only [inv, neg, if_neg hnotpos, if_pos hneg, if_pos hneg_pos']
  rw [hinv_eq]
  simpa only [inv_neg, neg_neg] using hmem_double

/-- Outward-rounded interval division `x / y`. -/
def div (x y : DInt) : DInt :=
  mul x (inv y)

theorem mem_div_pos {x y : DInt} {r s : ℝ} (hx : x.Mem r) (hy : y.Mem s) (hpos : 0 < y.lo) :
    (div x y).Mem (r / s) := by
  rw [div_eq_mul_inv]
  exact mem_mul hx (mem_inv_pos hy hpos)

theorem mem_div_neg {x y : DInt} {r s : ℝ} (hx : x.Mem r) (hy : y.Mem s) (hneg : y.hi < 0) :
    (div x y).Mem (r / s) := by
  rw [div_eq_mul_inv]
  exact mem_mul hx (mem_inv_neg hy hneg)

/-- Interval maximum of two intervals (sound for `max r s`). -/
def max2 (x y : DInt) : DInt :=
  ⟨max x.lo y.lo, max x.hi y.hi⟩

theorem mem_max2 {x y : DInt} {r s : ℝ} (hx : x.Mem r) (hy : y.Mem s) :
    (max2 x y).Mem (max r s) := by
  have hSR : (0 : ℝ) < (scaleInt : ℝ) := scaleReal_pos
  constructor
  · change ((max x.lo y.lo : ℤ) : ℝ) / (scaleInt : ℝ) ≤ max r s
    rw [int_cast_max, div_le_iff₀ hSR]
    exact max_le (le_trans ((div_le_iff₀ hSR).1 hx.1) (by nlinarith [le_max_left r s]))
      (le_trans ((div_le_iff₀ hSR).1 hy.1) (by nlinarith [le_max_right r s]))
  · change max r s ≤ ((max x.hi y.hi : ℤ) : ℝ) / (scaleInt : ℝ)
    rw [int_cast_max, le_div_iff₀ hSR]
    have h1 := (le_div_iff₀ hSR).1 hx.2
    have h2 := (le_div_iff₀ hSR).1 hy.2
    by_cases hrs : r ≤ s
    · rw [max_eq_right hrs]
      exact le_trans h2 (le_max_right _ _)
    · rw [max_eq_left (le_of_not_ge hrs)]
      exact le_trans h1 (le_max_left _ _)

/-- Interval maximum of three intervals `max a (max b c)`. -/
def max3 (a b c : DInt) : DInt :=
  max2 a (max2 b c)

theorem mem_max3 {a b c : DInt} {x y z : ℝ} (ha : a.Mem x) (hb : b.Mem y) (hc : c.Mem z) :
    (max3 a b c).Mem (max x (max y z)) :=
  mem_max2 ha (mem_max2 hb hc)

/-- Boolean check `p / q ≤ x` (all points of `x` are `≥ p / q`). -/
def geRat (x : DInt) (p : ℤ) (q : ℕ) : Bool :=
  decide (p * scaleInt ≤ x.lo * (q : ℤ))

/-- Boolean check `x ≤ p / q` (all points of `x` are `≤ p / q`). -/
def leRat (x : DInt) (p : ℤ) (q : ℕ) : Bool :=
  decide (x.hi * (q : ℤ) ≤ p * scaleInt)

/-- Boolean check `p / q < x` (all points of `x` are `> p / q`). -/
def gtRat (x : DInt) (p : ℤ) (q : ℕ) : Bool :=
  decide (p * scaleInt < x.lo * (q : ℤ))

/-- Boolean check `x < p / q` (all points of `x` are `< p / q`). -/
def ltRat (x : DInt) (p : ℤ) (q : ℕ) : Bool :=
  decide (x.hi * (q : ℤ) < p * scaleInt)

/-- Boolean check `0 < x`. -/
def isPos (x : DInt) : Bool :=
  decide (0 < x.lo)

/-- Boolean check `x < 0`. -/
def isNeg (x : DInt) : Bool :=
  decide (x.hi < 0)

theorem mem_geRat {x : DInt} {r : ℝ} {p : ℤ} {q : ℕ}
    (hx : x.Mem r) (hq : 0 < q) (h : x.geRat p q = true) :
    (p : ℝ) / (q : ℝ) ≤ r := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hSR : (0 : ℝ) < (scaleInt : ℝ) := scaleReal_pos
  have hle : p * scaleInt ≤ x.lo * (q : ℤ) := of_decide_eq_true h
  have hleR : (p : ℝ) * (scaleInt : ℝ) ≤ (x.lo : ℝ) * (q : ℝ) := by exact_mod_cast hle
  have hxr : (x.lo : ℝ) ≤ r * (scaleInt : ℝ) := (div_le_iff₀ hSR).1 hx.1
  rw [div_le_iff₀ hqR]
  nlinarith

theorem mem_leRat {x : DInt} {r : ℝ} {p : ℤ} {q : ℕ}
    (hx : x.Mem r) (hq : 0 < q) (h : x.leRat p q = true) :
    r ≤ (p : ℝ) / (q : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hSR : (0 : ℝ) < (scaleInt : ℝ) := scaleReal_pos
  have hle : x.hi * (q : ℤ) ≤ p * scaleInt := of_decide_eq_true h
  have hleR : (x.hi : ℝ) * (q : ℝ) ≤ (p : ℝ) * (scaleInt : ℝ) := by exact_mod_cast hle
  have hxr : r * (scaleInt : ℝ) ≤ (x.hi : ℝ) := (le_div_iff₀ hSR).1 hx.2
  rw [le_div_iff₀ hqR]
  nlinarith

theorem mem_gtRat {x : DInt} {r : ℝ} {p : ℤ} {q : ℕ}
    (hx : x.Mem r) (hq : 0 < q) (h : x.gtRat p q = true) :
    (p : ℝ) / (q : ℝ) < r := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hSR : (0 : ℝ) < (scaleInt : ℝ) := scaleReal_pos
  have hlt : p * scaleInt < x.lo * (q : ℤ) := of_decide_eq_true h
  have hltR : (p : ℝ) * (scaleInt : ℝ) < (x.lo : ℝ) * (q : ℝ) := by exact_mod_cast hlt
  have hxr : (x.lo : ℝ) ≤ r * (scaleInt : ℝ) := (div_le_iff₀ hSR).1 hx.1
  rw [div_lt_iff₀ hqR]
  nlinarith

theorem mem_ltRat {x : DInt} {r : ℝ} {p : ℤ} {q : ℕ}
    (hx : x.Mem r) (hq : 0 < q) (h : x.ltRat p q = true) :
    r < (p : ℝ) / (q : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hSR : (0 : ℝ) < (scaleInt : ℝ) := scaleReal_pos
  have hlt : x.hi * (q : ℤ) < p * scaleInt := of_decide_eq_true h
  have hltR : (x.hi : ℝ) * (q : ℝ) < (p : ℝ) * (scaleInt : ℝ) := by exact_mod_cast hlt
  have hxr : r * (scaleInt : ℝ) ≤ (x.hi : ℝ) := (le_div_iff₀ hSR).1 hx.2
  rw [lt_div_iff₀ hqR]
  nlinarith

theorem mem_pos {x : DInt} {r : ℝ} (hx : x.Mem r) (h : x.isPos = true) : 0 < r := by
  have hSR : (0 : ℝ) < (scaleInt : ℝ) := scaleReal_pos
  have hlo : (0 : ℤ) < x.lo := of_decide_eq_true h
  have hloR : (0 : ℝ) < (x.lo : ℝ) := by exact_mod_cast hlo
  have hxr : (x.lo : ℝ) ≤ r * (scaleInt : ℝ) := (div_le_iff₀ hSR).1 hx.1
  nlinarith

theorem mem_neg_of_isNeg {x : DInt} {r : ℝ} (hx : x.Mem r) (h : x.isNeg = true) : r < 0 := by
  have hSR : (0 : ℝ) < (scaleInt : ℝ) := scaleReal_pos
  have hhi : x.hi < (0 : ℤ) := of_decide_eq_true h
  have hhiR : (x.hi : ℝ) < (0 : ℝ) := by exact_mod_cast hhi
  have hxr : r * (scaleInt : ℝ) ≤ (x.hi : ℝ) := (le_div_iff₀ hSR).1 hx.2
  nlinarith

theorem lo_pos_of_isPos {x : DInt} (h : x.isPos = true) : 0 < x.lo :=
  of_decide_eq_true h

theorem hi_neg_of_isNeg {x : DInt} (h : x.isNeg = true) : x.hi < 0 :=
  of_decide_eq_true h

/-- Last element of a checkpoint chain starting at `cur`. -/
def chainLast : DInt → List DInt → DInt
  | cur, [] => cur
  | _, nxt :: rest => chainLast nxt rest

/-- Check that each step in `xs` encloses the square of the previous interval. -/
def checkSqChain : DInt → List DInt → Bool
  | _, [] => true
  | cur, nxt :: rest => (mul cur cur).subset nxt && checkSqChain nxt rest

theorem mem_of_checkSqChain :
    ∀ (xs : List DInt) (cur : DInt) (r : ℝ),
      cur.Mem r → checkSqChain cur xs = true →
      (chainLast cur xs).Mem (r ^ (2 ^ xs.length))
  | [], cur, r, hcur, _ => by
    simpa only [chainLast, List.length_nil, pow_zero, pow_one] using hcur
  | nxt :: rest, cur, r, hcur, h => by
    simp only [checkSqChain, Bool.and_eq_true] at h
    have hsq : (mul cur cur).Mem (r * r) := mem_mul hcur hcur
    have hnxt : nxt.Mem (r * r) := mem_of_subset hsq h.1
    have ih := mem_of_checkSqChain rest nxt (r * r) hnxt h.2
    have hpow : (r * r) ^ (2 ^ rest.length) = r ^ (2 ^ (nxt :: rest).length) := by
      rw [← sq, ← pow_mul]
      congr 1
      rw [List.length_cons]
      ring
    simpa only [chainLast, hpow] using ih

/-- Helper: `Real.exp ((n : ℝ) * x) = Real.exp x ^ n`. -/
theorem exp_nat_mul_eq (n : ℕ) (x : ℝ) : Real.exp ((n : ℝ) * x) = Real.exp x ^ n := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, Real.exp_zero, pow_zero]
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, Real.exp_add, ih, pow_succ]

/-- Single Taylor term `(-num / z_den)^m / m!` enclosed in `DInt`. -/
def taylorTermD (num z_den m : ℕ) : DInt :=
  ofRat ((-(num : ℤ)) ^ m) (z_den ^ m * m.factorial)

/-- Partial sum `∑_{m=0}^{n-1} (-num / z_den)^m / m!` enclosed in `DInt`. -/
def taylorSumD (num z_den : ℕ) : ℕ → DInt
  | 0 => ofInt 0
  | n + 1 => add (taylorSumD num z_den n) (taylorTermD num z_den n)

/-- Error bound `(num / z_den)^n * (n + 1) / (n! * n)` enclosed in `DInt`. -/
def expErrD (num z_den n : ℕ) : DInt :=
  ofRat ((num : ℤ) ^ n * (n.succ : ℤ)) (z_den ^ n * n.factorial * n)

/-- Rigorous `DInt` enclosure of `Real.exp (-num / z_den)` for `num ≤ z_den`, `0 < z_den`, `0 < n`. -/
def expBase (num z_den n : ℕ) : DInt :=
  let s := taylorSumD num z_den n
  let e := expErrD num z_den n
  ⟨s.lo - e.hi, s.hi + e.hi⟩

private theorem mem_taylorTermD (num z_den m : ℕ) (hz : 0 < z_den) :
    (taylorTermD num z_den m).Mem
      ((-((num : ℝ) / (z_den : ℝ))) ^ m / (m.factorial : ℝ)) := by
  have hden : 0 < z_den ^ m * m.factorial := Nat.mul_pos (Nat.pow_pos hz) (Nat.factorial_pos m)
  have hmem := mem_ofRat ((-(num : ℤ)) ^ m) (z_den ^ m * m.factorial) hden
  have heq : (-((num : ℝ) / (z_den : ℝ))) ^ m / (m.factorial : ℝ) =
      ((((-(num : ℤ)) ^ m : ℤ) : ℝ) / ((z_den ^ m * m.factorial : ℕ) : ℝ)) := by
    push_cast
    rw [← neg_div, div_pow, div_div]
  rw [heq]
  exact hmem

private theorem mem_taylorSumD (num z_den : ℕ) (hz : 0 < z_den) :
    ∀ n : ℕ, (taylorSumD num z_den n).Mem
      (∑ m ∈ Finset.range n, (-((num : ℝ) / (z_den : ℝ))) ^ m / (m.factorial : ℝ))
  | 0 => by
    simpa only [taylorSumD, Finset.sum_range_zero, Int.cast_zero] using mem_ofInt 0
  | n + 1 => by
    rw [Finset.sum_range_succ]
    exact mem_add (mem_taylorSumD num z_den hz n) (mem_taylorTermD num z_den n hz)

theorem mem_expBase (num z_den n : ℕ) (hz : 0 < z_den) (hle : num ≤ z_den) (hn : 0 < n) :
    (expBase num z_den n).Mem (Real.exp (-((num : ℝ) / (z_den : ℝ)))) := by
  have hzdR : (0 : ℝ) < (z_den : ℝ) := by exact_mod_cast hz
  have hnum_nonneg : (0 : ℝ) ≤ (num : ℝ) := by positivity
  have hz_nonneg : (0 : ℝ) ≤ (num : ℝ) / (z_den : ℝ) := div_nonneg hnum_nonneg (le_of_lt hzdR)
  have habs_eq : |-((num : ℝ) / (z_den : ℝ))| = (num : ℝ) / (z_den : ℝ) := by
    rw [abs_neg, abs_of_nonneg hz_nonneg]
  have hx1 : |-((num : ℝ) / (z_den : ℝ))| ≤ 1 := by
    rw [habs_eq, div_le_one hzdR]
    exact_mod_cast hle
  have hbound := Real.exp_bound hx1 hn
  rw [habs_eq] at hbound
  have habs := abs_le.1 hbound
  have hs := mem_taylorSumD num z_den hz n
  have hden_err : 0 < z_den ^ n * n.factorial * n :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hz) (Nat.factorial_pos n)) hn
  have herr_mem := mem_ofRat ((num : ℤ) ^ n * (n.succ : ℤ)) (z_den ^ n * n.factorial * n) hden_err
  have herr_eq :
      ((num : ℝ) / (z_den : ℝ)) ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * (n : ℝ))) =
      ((((num : ℤ) ^ n * (n.succ : ℤ) : ℤ) : ℝ) / ((z_den ^ n * n.factorial * n : ℕ) : ℝ)) := by
    push_cast
    rw [div_pow, div_mul_div_comm, ← mul_assoc]
  have herr_le :
      ((num : ℝ) / (z_den : ℝ)) ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * (n : ℝ))) ≤
      ((expErrD num z_den n).hi : ℝ) / (scaleInt : ℝ) := by
    rw [herr_eq]
    exact herr_mem.2
  constructor
  · change (((taylorSumD num z_den n).lo - (expErrD num z_den n).hi : ℤ) : ℝ) / (scaleInt : ℝ) ≤
      Real.exp (-((num : ℝ) / (z_den : ℝ)))
    rw [Int.cast_sub, sub_div]
    linarith [hs.1, habs.1, herr_le]
  · change Real.exp (-((num : ℝ) / (z_den : ℝ))) ≤
      (((taylorSumD num z_den n).hi + (expErrD num z_den n).hi : ℤ) : ℝ) / (scaleInt : ℝ)
    rw [Int.cast_add, add_div]
    linarith [hs.2, habs.2, herr_le]

/-- Certified enclosure of `Real.exp (-num / den)` via `expBase` at `den * 2^k` and a squaring
checkpoint chain `xs` of length `k`. -/
theorem mem_exp_of_sqChain (num den n : ℕ) (base : DInt) (xs : List DInt)
    (hden : 0 < den) (hn : 0 < n) (hle : num ≤ den * 2 ^ xs.length)
    (hbase : (expBase num (den * 2 ^ xs.length) n).subset base = true)
    (hchain : checkSqChain base xs = true) :
    (chainLast base xs).Mem (Real.exp (-((num : ℝ) / (den : ℝ)))) := by
  have hz : 0 < den * 2 ^ xs.length := Nat.mul_pos hden (Nat.pow_pos (by decide))
  have hb0 := mem_expBase num (den * 2 ^ xs.length) n hz hle hn
  have hb1 : base.Mem (Real.exp (-((num : ℝ) / ((den * 2 ^ xs.length : ℕ) : ℝ)))) :=
    mem_of_subset hb0 hbase
  have hfin := mem_of_checkSqChain xs base _ hb1 hchain
  have hexp :
      (Real.exp (-((num : ℝ) / ((den * 2 ^ xs.length : ℕ) : ℝ)))) ^ (2 ^ xs.length) =
      Real.exp (-((num : ℝ) / (den : ℝ))) := by
    rw [← exp_nat_mul_eq]
    congr 1
    have hden0 : (den : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hden
    have h2k0 : ((2 : ℝ) ^ xs.length) ≠ 0 := pow_ne_zero _ (by norm_num)
    push_cast
    field_simp [hden0, h2k0] <;> ring
  rwa [hexp] at hfin

/-- `3 × 3` determinant in `DInt` interval arithmetic. -/
def det3 (a b c d e f g h i : DInt) : DInt :=
  add (sub (mul a (sub (mul e i) (mul f h)))
           (mul b (sub (mul d i) (mul f g))))
      (mul c (sub (mul d h) (mul e g)))

theorem mem_det3
    {a b c d e f g h i : DInt} {ra rb rc rd re rf rg rh ri : ℝ}
    (ha : a.Mem ra) (hb : b.Mem rb) (hc : c.Mem rc)
    (hd : d.Mem rd) (he : e.Mem re) (hf : f.Mem rf)
    (hg : g.Mem rg) (hh : h.Mem rh) (hi : i.Mem ri) :
    (det3 a b c d e f g h i).Mem
      (ra * (re * ri - rf * rh) - rb * (rd * ri - rf * rg) + rc * (rd * rh - re * rg)) :=
  mem_add
    (mem_sub (mem_mul ha (mem_sub (mem_mul he hi) (mem_mul hf hh)))
             (mem_mul hb (mem_sub (mem_mul hd hi) (mem_mul hf hg))))
    (mem_mul hc (mem_sub (mem_mul hd hh) (mem_mul he hg)))

/-- Evaluation of monic cubic `z^3 + c2 * z^2 + c1 * z + c0` in Horner form `((z + c2) * z + c1) * z + c0`. -/
def evalMonicCubic (c2 c1 c0 z : DInt) : DInt :=
  add (mul (add (mul (add z c2) z) c1) z) c0

theorem mem_evalMonicCubic {c2 c1 c0 z : DInt} {rc2 rc1 rc0 rz : ℝ}
    (h2 : c2.Mem rc2) (h1 : c1.Mem rc1) (h0 : c0.Mem rc0) (hz : z.Mem rz) :
    (evalMonicCubic c2 c1 c0 z).Mem (rz ^ 3 + rc2 * rz ^ 2 + rc1 * rz + rc0) := by
  have heq : rz ^ 3 + rc2 * rz ^ 2 + rc1 * rz + rc0 = ((rz + rc2) * rz + rc1) * rz + rc0 := by
    ring
  rw [heq]
  exact mem_add (mem_mul (mem_add (mem_mul (mem_add hz h2) hz) h1) hz) h0

end DInt

end MpembaFourState
