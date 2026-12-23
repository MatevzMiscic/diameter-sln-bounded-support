import DiameterSLn.Paper.Basic
import DiameterSLn.Paper.Perfect
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Cited result: diameter in bounded rank over all finite fields

Theorem 6.10 of the paper (`thm:boundedrankq`; Bajpai, Dona and Helfgott), in two parts. This file
only contains the statements; the proofs are in `External/BoundedRank`.

* `BoundedRankSLThm`: `SL_d(F_q)`.
* `BoundedRankSUThm`: `SU_d(q)`.
-/

open Matrix.SpecialLinearGroup

/-- The bound `2 ^ (2 ^ (c d² log d)) (log q) ^ (c d² log d)`. -/
noncomputable def boundedRankBound (c : ℝ) (d q : ℕ) : ℝ :=
  (2 : ℝ) ^ ((2 : ℝ) ^ (c * (d ^ 2 * Real.logb 2 d))) *
    Real.logb 2 q ^ (c * (d ^ 2 * Real.logb 2 d))

/-- **Theorem 6.10** (`thm:boundedrankq`) for `SL_d(F_q)`, `d ≥ 2`, a cited result used as a
hypothesis. -/
def BoundedRankSLThm : Prop :=
  ∃ c : ℝ, ∀ (n : Type) [Fintype n] [DecidableEq n], 2 ≤ Fintype.card n →
    ∀ (F : Type) [Field F] [Finite F],
    ∀ S : Set (Matrix.SpecialLinearGroup n F), IsSymmGen S →
      (cayleyDiam (Matrix.SpecialLinearGroup n F) S : ℝ) ≤
        boundedRankBound c (Fintype.card n) (Nat.card F)

/-- **Theorem 6.10** (`thm:boundedrankq`) for `SU_d(q)`, `q = p ^ e`, `d ≥ 2`, a cited result used
as a hypothesis. -/
def BoundedRankSUThm : Prop :=
  ∃ c : ℝ, ∀ (n : Type) [Fintype n] [DecidableEq n], 2 ≤ Fintype.card n →
    ∀ (p : ℕ) [Fact p.Prime] (e : ℕ), 1 ≤ e →
    ∀ S : Set (unitary (iterateFrobenius (AlgebraicClosure (ZMod p)) p e) :
        Subgroup (Matrix.SpecialLinearGroup n (AlgebraicClosure (ZMod p)))), IsSymmGen S →
      (cayleyDiam (unitary (iterateFrobenius (AlgebraicClosure (ZMod p)) p e) :
        Subgroup (Matrix.SpecialLinearGroup n (AlgebraicClosure (ZMod p)))) S : ℝ) ≤
        boundedRankBound c (Fintype.card n) (p ^ e)
