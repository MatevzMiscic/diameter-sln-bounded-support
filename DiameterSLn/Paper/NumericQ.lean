import DiameterSLn.External.Statements.BoundedRankQ
import DiameterSLn.Paper.DsqAsymp
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical estimates for Proposition 6.11

The real-number bookkeeping showing that `36 s² n^{2D} ·` (bounded rank bound for `N = 3 s`)
is at most
`n^{2D} 2^{2^{c' s² log s}} (log q)^{c' s² log s}`.
-/

open Real

theorem le_two_mul_two_rpow (y : ℝ) (hy : 0 ≤ y) : y ≤ 2 * (2 : ℝ) ^ y := by
  have h1 : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
  have h2 : (⌈y⌉₊ : ℝ) < (2 : ℝ) ^ ⌈y⌉₊ := by exact_mod_cast Nat.lt_two_pow_self
  have h3 : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one hy
  have h4 : (2 : ℝ) ^ (⌈y⌉₊ : ℝ) ≤ (2 : ℝ) ^ (y + 1) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h3.le
  rw [Real.rpow_natCast] at h4
  rw [Real.rpow_add (by norm_num), Real.rpow_one] at h4
  nlinarith

theorem poly_le_two_rpow {y : ℝ} (hy : 4 ≤ y) : 162 * y ^ 2 + 8 * y ≤ (2 : ℝ) ^ (27 * y) := by
  set t : ℝ := (2 : ℝ) ^ y with ht
  have hy2 := le_two_mul_two_rpow y (by linarith)
  have ht2 : 2 ≤ t := by linarith
  have h27 : (2 : ℝ) ^ (27 * y) = t ^ 27 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  rw [h27]
  have h25 : (2 : ℝ) ^ 25 ≤ t ^ 25 := pow_le_pow_left₀ (by norm_num) ht2 25
  have hy0 : 0 ≤ y := by linarith
  have h1 : y ^ 2 ≤ 4 * t ^ 2 := by nlinarith
  have h2 : y ≤ 2 * t := hy2
  have h3 : 162 * y ^ 2 + 8 * y ≤ 664 * t ^ 2 := by nlinarith
  calc 162 * y ^ 2 + 8 * y ≤ 664 * t ^ 2 := h3
    _ ≤ (2 : ℝ) ^ 25 * t ^ 2 := by nlinarith [sq_nonneg t]
    _ ≤ t ^ 25 * t ^ 2 := by gcongr
    _ = t ^ 27 := by ring

theorem logb_two_le_of_le_pow {x : ℝ} {k : ℕ} (hx : 0 < x) (h : x ≤ 2 ^ k) : logb 2 x ≤ k := by
  calc logb 2 x ≤ logb 2 ((2 : ℝ) ^ k) := Real.logb_le_logb_of_le one_lt_two hx h
    _ = k := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; ring

theorem rpow_two_logb {a : ℝ} (ha : 0 < a) : (2 : ℝ) ^ logb 2 a = a :=
  Real.rpow_logb (by norm_num) (by norm_num) ha

theorem rpow_eq_two_rpow_logb {a : ℝ} (ha : 0 < a) (r : ℝ) : a ^ r = 2 ^ (logb 2 a * r) := by
  rw [Real.rpow_mul (by norm_num), rpow_two_logb ha]

theorem key_estimate {c : ℝ} (hc : 1 ≤ c) {s : ℕ} (hs : 2 ≤ s) :
    36 * (s : ℝ) ^ 2 * (10 * (s : ℝ) ^ 2) ^ (27 * c * ((s : ℝ) ^ 2 * logb 2 s)) *
      (2 : ℝ) ^ ((2 : ℝ) ^ (27 * c * ((s : ℝ) ^ 2 * logb 2 s))) ≤
    (2 : ℝ) ^ ((2 : ℝ) ^ ((27 * c + 1) * ((s : ℝ) ^ 2 * logb 2 s))) := by
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  have hls : 1 ≤ logb 2 (s : ℝ) := by
    have := Real.logb_le_logb_of_le (b := 2) one_lt_two (by norm_num) hs2
    rwa [Real.logb_self_eq_one one_lt_two] at this
  set ls := logb 2 (s : ℝ) with hlsdef
  set X : ℝ := (s : ℝ) ^ 2 * ls with hX
  have hs4 : (4 : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith
  have hX4 : 4 ≤ X := by rw [hX]; nlinarith
  have hlsX : ls ≤ X := by rw [hX]; nlinarith
  set y := c * X with hy
  have hy4 : 4 ≤ y := by rw [hy]; nlinarith
  have hXy : X ≤ y := by rw [hy]; nlinarith
  have hE : 27 * c * X = 27 * y := by rw [hy]; ring
  rw [hE]
  have hL1 : logb 2 (10 * (s : ℝ) ^ 2) ≤ 6 * X := by
    have h10 : logb 2 (10 * (s : ℝ) ^ 2) = logb 2 10 + 2 * ls := by
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow]
      push_cast
      ring
    have : logb 2 (10 : ℝ) ≤ 4 := by
      have := logb_two_le_of_le_pow (x := 10) (k := 4) (by norm_num) (by norm_num)
      simpa using this
    rw [h10]
    linarith
  have hL2 : logb 2 (36 * (s : ℝ) ^ 2) ≤ 8 * X := by
    have h36 : logb 2 (36 * (s : ℝ) ^ 2) = logb 2 36 + 2 * ls := by
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow]
      push_cast
      ring
    have : logb 2 (36 : ℝ) ≤ 6 := by
      have := logb_two_le_of_le_pow (x := 36) (k := 6) (by norm_num) (by norm_num)
      simpa using this
    rw [h36]
    linarith
  have h36pos : (0 : ℝ) < 36 * (s : ℝ) ^ 2 := by positivity
  have h10pos : (0 : ℝ) < 10 * (s : ℝ) ^ 2 := by positivity
  have hrew : 36 * (s : ℝ) ^ 2 * (10 * (s : ℝ) ^ 2) ^ (27 * y) * (2 : ℝ) ^ ((2 : ℝ) ^ (27 * y)) =
      (2 : ℝ) ^ (logb 2 (36 * (s : ℝ) ^ 2) + logb 2 (10 * (s : ℝ) ^ 2) * (27 * y) +
        (2 : ℝ) ^ (27 * y)) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), rpow_two_logb h36pos,
      ← rpow_eq_two_rpow_logb h10pos]
  rw [hrew]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hp : (162 * y ^ 2 + 8 * y) ≤ (2 : ℝ) ^ (27 * y) := poly_le_two_rpow hy4
  have h2E : 2 * (2 : ℝ) ^ (27 * y) ≤ (2 : ℝ) ^ ((27 * c + 1) * X) := by
    have : (2 : ℝ) * (2 : ℝ) ^ (27 * y) = (2 : ℝ) ^ (27 * y + 1) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
      ring
    rw [this]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (27 * c + 1) * X = 27 * y + X := by rw [hy]; ring
    rw [this]
    linarith
  have hL1' : logb 2 (10 * (s : ℝ) ^ 2) * (27 * y) ≤ 6 * X * (27 * y) :=
    mul_le_mul_of_nonneg_right hL1 (by linarith)
  have hq : 6 * X * (27 * y) ≤ 162 * y ^ 2 := by nlinarith
  linarith

/-- The final estimate of Proposition 6.11: `36 s² P` times the bounded-rank bound for `N = 3 s` is
at most `P 2 ^ (2 ^ (c' X)) Q ^ (c' X)`, with `X = s² log s`. -/
theorem exists_numeric_q {c : ℝ} (hc : 1 ≤ c) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ s : ℕ, 2 ≤ s → ∀ (P Q : ℝ) (q' : ℕ), 1 ≤ P → 1 ≤ Q → 2 ≤ q' →
      logb 2 q' ≤ 10 * (s : ℝ) ^ 2 * Q →
      36 * (s : ℝ) ^ 2 * P * boundedRankBound c (3 * s) q' ≤
        P * (2 : ℝ) ^ ((2 : ℝ) ^ (c' * ((s : ℝ) ^ 2 * logb 2 s))) *
          Q ^ (c' * ((s : ℝ) ^ 2 * logb 2 s)) := by
  refine ⟨27 * c + 1, by positivity, fun s hs P Q q' hP hQ hq' hlq => ?_⟩
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hls : 1 ≤ logb 2 (s : ℝ) := one_le_logb_two hs
  set X : ℝ := (s : ℝ) ^ 2 * logb 2 s with hX
  have hs4 : (4 : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith
  have hX4 : 4 ≤ X := by rw [hX]; nlinarith
  have hE1 : c * (((3 * s : ℕ) : ℝ) ^ 2 * logb 2 ((3 * s : ℕ) : ℝ)) ≤ 27 * c * X := by
    have h1 := logb_three_mul_le hs
    have h2 : ((3 * s : ℕ) : ℝ) ^ 2 = 9 * (s : ℝ) ^ 2 := by push_cast; ring
    rw [h2]
    have : 9 * (s : ℝ) ^ 2 * logb 2 ((3 * s : ℕ) : ℝ) ≤ 27 * X := by
      rw [hX]
      nlinarith [sq_nonneg (s : ℝ)]
    nlinarith
  have hE0 : 0 ≤ 27 * c * X := by positivity
  have hlq1 : 1 ≤ logb 2 (q' : ℝ) := one_le_logb_two hq'
  unfold boundedRankBound
  set E1 := c * (((3 * s : ℕ) : ℝ) ^ 2 * logb 2 ((3 * s : ℕ) : ℝ)) with hE1def
  set E : ℝ := 27 * c * X with hEdef
  have hQ0 : 0 < Q := by linarith
  have hs0 : (0 : ℝ) < 10 * (s : ℝ) ^ 2 := by positivity
  have hA : (2 : ℝ) ^ ((2 : ℝ) ^ E1) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ E) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hE1)
  have hB : (logb 2 (q' : ℝ)) ^ E1 ≤ (10 * (s : ℝ) ^ 2) ^ E * Q ^ E := by
    calc (logb 2 (q' : ℝ)) ^ E1 ≤ (logb 2 (q' : ℝ)) ^ E :=
          Real.rpow_le_rpow_of_exponent_le hlq1 hE1
      _ ≤ (10 * (s : ℝ) ^ 2 * Q) ^ E := Real.rpow_le_rpow (by linarith) hlq hE0
      _ = (10 * (s : ℝ) ^ 2) ^ E * Q ^ E := Real.mul_rpow hs0.le hQ0.le
  have hQE : Q ^ E ≤ Q ^ ((27 * c + 1) * X) :=
    Real.rpow_le_rpow_of_exponent_le hQ (by rw [hEdef]; nlinarith)
  have hkey := key_estimate hc hs
  have hP0 : 0 ≤ P := by linarith
  have h36 : (0 : ℝ) ≤ 36 * (s : ℝ) ^ 2 := by positivity
  calc 36 * (s : ℝ) ^ 2 * P * ((2 : ℝ) ^ ((2 : ℝ) ^ E1) * (logb 2 (q' : ℝ)) ^ E1)
      ≤ 36 * (s : ℝ) ^ 2 * P * ((2 : ℝ) ^ ((2 : ℝ) ^ E) *
          ((10 * (s : ℝ) ^ 2) ^ E * Q ^ E)) := by
        gcongr
    _ = P * Q ^ E * (36 * (s : ℝ) ^ 2 * (10 * (s : ℝ) ^ 2) ^ E * (2 : ℝ) ^ ((2 : ℝ) ^ E)) := by
        ring
    _ ≤ P * Q ^ ((27 * c + 1) * X) * (2 : ℝ) ^ ((2 : ℝ) ^ ((27 * c + 1) * X)) := by
        gcongr
    _ = P * (2 : ℝ) ^ ((2 : ℝ) ^ ((27 * c + 1) * X)) * Q ^ ((27 * c + 1) * X) := by ring
