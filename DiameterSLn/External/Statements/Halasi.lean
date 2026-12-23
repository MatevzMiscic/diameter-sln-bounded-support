import DiameterSLn.Paper.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Cited result: generating sets containing a transvection (Theorem 1.2)

This file only contains the statement; the proof is in `External/Halasi`.
-/

universe u

/-- **Theorem 1.2** (`thm:halasi`; Halasi, Garonzi-Halasi-Somlai, Eberhard), a cited result used as
a hypothesis: there is an absolute constant `C` such that `diam(SL_n(F_q), A) ≤ (n log q) ^ C` for
all `n ≥ 2`, all prime powers `q` and all symmetric generating sets `A` of `SL_n(F_q)` containing a
transvection. The logarithm has base `2`. -/
def HalasiThm : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ), 2 ≤ n → ∀ (F : Type u) [Field F] [Finite F]
    (A : Set (Matrix.SpecialLinearGroup (Fin n) F)), IsSymmGen A →
    (∃ t ∈ A, t.IsTransvection) →
    (cayleyDiam (Matrix.SpecialLinearGroup (Fin n) F) A : ℝ) ≤
      (n * Real.logb 2 (Nat.card F)) ^ C
