import DiameterSLn.Paper.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Cited result: diameter in bounded rank over prime fields

This file only contains the statement; the proof is in `External/BoundedRankPrime`. Matrices are indexed by an
arbitrary finite type `n`, and `d` is its number of elements.
-/

/-- **Theorem 5.17** (`thm:boundedrank`; Bajpai-Dona-Helfgott), a cited result used as a hypothesis:
there is an absolute constant `c` such that for `d ≥ 2` and every prime `p > 2 d`, every symmetric
generating set `S` of `SL_d(F_p)` satisfies
`diam(SL_d(F_p), S) ≤ d ^ (c d ^ 4) (log p) ^ (c d ^ 2)`. -/
def BoundedRankThm : Prop :=
  ∃ c : ℝ, ∀ (n : Type) [Fintype n] [DecidableEq n], 2 ≤ Fintype.card n →
    ∀ (p : ℕ) [Fact p.Prime], 2 * Fintype.card n < p →
    ∀ S : Set (Matrix.SpecialLinearGroup n (ZMod p)), IsSymmGen S →
      (cayleyDiam (Matrix.SpecialLinearGroup n (ZMod p)) S : ℝ) ≤
        (Fintype.card n : ℝ) ^ (c * Fintype.card n ^ 4) *
          Real.logb 2 p ^ (c * Fintype.card n ^ 2)
