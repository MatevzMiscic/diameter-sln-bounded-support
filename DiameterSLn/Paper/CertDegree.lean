import DiameterSLn.Paper.Jordan
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Int.Star
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The size of the degree `D(s)` (§5.3)

## Main results

* `exists_jordanConst_le`: `J(N) = O((N + 1)!)`, assuming Collins's theorem.
* `exists_certDegree_le`: `D(s) = exp(O(s log s))` (`lem:Ds-asymp`), assuming Collins's theorem.
-/

/-- `J(N)` is at most a constant times `(N + 1)!`, by Collins's theorem for `N ≥ 71` and by Jordan's
theorem for the finitely many other `N`. -/
theorem exists_jordanConst_le (hCollins : CollinsThm) :
    ∃ k : ℕ, ∀ N, jordanConst N ≤ 5 ^ k * (N + 1).factorial := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ N < 71, 2 * N ^ 2 ≤ k :=
    ⟨2 * 71 ^ 2, fun N hN => Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hN.le 2)⟩
  refine ⟨k, fun N => ?_⟩
  rcases lt_or_ge N 71 with hN | hN
  · exact (jordanConst_le N).trans ((Nat.pow_le_pow_right (by norm_num) (hk N hN)).trans
      (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)))
  · rw [hCollins N hN]
    exact Nat.le_mul_of_pos_left _ (by positivity)

theorem exists_certDegree_le_pow (hCollins : CollinsThm) :
    ∃ c : ℕ, ∀ s : ℕ, 2 ≤ s → certDegree s ≤ s ^ (c * s) := by
  obtain ⟨k, hk⟩ := exists_jordanConst_le hCollins
  refine ⟨46 + 9 * k, fun s hs => ?_⟩
  have hs1 : 1 ≤ s := by omega
  have hs3 : 4 * s ≤ s ^ 3 := by nlinarith [Nat.mul_le_mul hs hs]
  have h5 : 5 ≤ s ^ 3 := by omega
  have hfact : (3 * s + 1).factorial ≤ s ^ (12 * s) := by
    calc (3 * s + 1).factorial ≤ (4 * s).factorial := Nat.factorial_le (by omega)
      _ ≤ (4 * s) ^ (4 * s) := Nat.factorial_le_pow _
      _ ≤ (s ^ 3) ^ (4 * s) := Nat.pow_le_pow_left hs3 _
      _ = s ^ (12 * s) := by rw [← pow_mul]; ring_nf
  have hJ : 3 * s * jordanConst (3 * s) ≤ s ^ ((15 + 3 * k) * s) := by
    calc 3 * s * jordanConst (3 * s) ≤ s ^ 3 * ((s ^ 3) ^ k * s ^ (12 * s)) := by
          refine Nat.mul_le_mul (by omega) ((hk _).trans ?_)
          exact Nat.mul_le_mul (Nat.pow_le_pow_left h5 k) hfact
      _ = s ^ (3 + (3 * k + 12 * s)) := by rw [← pow_mul, ← pow_add, ← pow_add]
      _ ≤ s ^ ((15 + 3 * k) * s) := by
          refine Nat.pow_le_pow_right hs1 ?_
          nlinarith [Nat.le_mul_of_pos_right (3 * k) hs1]
  have hJ3 : (3 * s * jordanConst (3 * s)) ^ 3 ≤ s ^ ((45 + 9 * k) * s) := by
    refine (Nat.pow_le_pow_left hJ 3).trans (le_of_eq ?_)
    rw [← pow_mul]
    ring_nf
  have h0 : certDegreeZero s ≤ s ^ ((45 + 9 * k) * s) := by
    calc certDegreeZero s ≤ 13124 * s ^ 8 := certDegreeZero_le s
      _ ≤ s ^ 14 * s ^ 8 := by
          refine Nat.mul_le_mul_right _ (le_trans ?_ (Nat.pow_le_pow_left hs 14))
          norm_num
      _ = s ^ 22 := by rw [← pow_add]
      _ ≤ s ^ ((45 + 9 * k) * s) := by
          refine Nat.pow_le_pow_right hs1 ?_
          nlinarith [Nat.zero_le (k * s)]
  calc certDegree s ≤ 2 * s ^ ((45 + 9 * k) * s) := by
        rw [certDegree]
        omega
    _ ≤ s ^ s * s ^ ((45 + 9 * k) * s) :=
        Nat.mul_le_mul_right _ (hs.trans (Nat.le_self_pow (by omega) s))
    _ = s ^ ((46 + 9 * k) * s) := by
        rw [← pow_add]
        ring_nf

/-- **Equation (9)** (`lem:Ds-asymp`): `D(s) = exp(O(s log s))` for `s ≥ 2`. -/
theorem exists_certDegree_le (hCollins : CollinsThm) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, 2 ≤ s →
      (certDegree s : ℝ) ≤ Real.exp (c * (s * Real.logb 2 s)) := by
  obtain ⟨k, hk⟩ := exists_certDegree_le_pow hCollins
  refine ⟨k + 1, by positivity, fun s hs => ?_⟩
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hlog : 0 ≤ Real.log s := Real.log_natCast_nonneg s
  have hlog2 : Real.log s ≤ Real.logb 2 s := by
    rw [Real.logb, le_div_iff₀ (Real.log_pos one_lt_two)]
    exact mul_le_of_le_one_right hlog (by linarith [Real.log_two_lt_d9])
  calc (certDegree s : ℝ) ≤ (s : ℝ) ^ (k * s) := by exact_mod_cast hk s hs
    _ = Real.exp (k * (s * Real.log s)) := by
        rw [← Real.exp_log (pow_pos hs0 (k * s)), Real.log_pow]
        push_cast
        ring_nf
    _ ≤ Real.exp ((k + 1) * (s * Real.logb 2 s)) := by
        refine Real.exp_le_exp.2 ?_
        have h1 : (s : ℝ) * Real.log s ≤ s * Real.logb 2 s :=
          mul_le_mul_of_nonneg_left hlog2 hs0.le
        have h2 : 0 ≤ (s : ℝ) * Real.log s := mul_nonneg hs0.le hlog
        nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
