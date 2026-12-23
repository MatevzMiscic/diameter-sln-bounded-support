import DiameterSLn.Paper.ProjectiveLinear
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Cited results on finite subgroups of `PGL_N` (§6.1)

* `BajpaiDonaThm`: Theorem 6.1 (`thm:bajpaidona`; Larsen and Pink, in the explicit version of Bajpai
  and Dona).
* `SteinbergThm`: the fixed points of the Steinberg endomorphisms of `PGL_N` (`thm:steinberg`).

This file only contains the statements; the proofs are in `External/BajpaiDona` and
`External/Steinberg`.
-/

open Matrix MvPolynomial

/-- The two hypotheses of Theorem 6.1 on `H ≤ SL_N(F)`, with the constants `B = B(N)`, `K = K(N)`:
`|Ad(H)| > K` and `Ad(H)` is not contained in a proper algebraic subgroup of `PGL_N(F)` of degree at
most `B`. -/
structure IsSufficientlyGeneral {n F : Type*} [Fintype n] [DecidableEq n] [Field F] (B K : ℕ)
    (o : n) (H : Subgroup (SpecialLinearGroup n F)) : Prop where
  lt_card : K < Nat.card (H.map (adSL o))
  eq_of_le : ∀ H' : Subgroup (GL (SlIndex o) F), IsAlgebraicSubgroupPGL o H' →
    varietyDegree (entrySet H') ≤ B → H.map (adSL o) ≤ H' → H' = PGL F o

/-- **Theorem 6.1** (`thm:bajpaidona`; Bajpai and Dona, after Larsen and Pink), a cited result used
as a hypothesis. The constants `B N` and `K N` depend on `N` only. This is the form used
in Corollary 6.3: `N ≥ 4`, and the simplicity of `[G^σ, G^σ]` is not part of the statement. -/
def BajpaiDonaThm (B K : ℕ → ℕ) : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → (B N : ℝ) ≤ Real.exp (c * (N ^ 6 * Real.logb 2 N))) ∧
  (∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N →
    (K N : ℝ) ≤ Real.exp (Real.exp (c * (N ^ 10 * Real.logb 2 N)))) ∧
  ∀ (p : ℕ) [Fact p.Prime] (n : Type) [Fintype n] [DecidableEq n] (o : n), 4 ≤ Fintype.card n →
    ∀ H : Subgroup (SpecialLinearGroup n (AlgebraicClosure (ZMod p))), Finite H →
      IsSufficientlyGeneral (B (Fintype.card n)) (K (Fintype.card n)) o H →
      ∃ σ : PGL (AlgebraicClosure (ZMod p)) o →* PGL (AlgebraicClosure (ZMod p)) o,
        IsSteinberg p o σ ∧
        ⁅fixedPGL o σ, fixedPGL o σ⁆ ≤ H.map (adSL o) ∧ H.map (adSL o) ≤ fixedPGL o σ

/-- **The Steinberg classification and the Lang–Steinberg theorem** (`thm:steinberg`), a cited
result used as a hypothesis: for `N ≥ 4` the fixed points of a Steinberg endomorphism of
`PGL_N(F̄_p)` are
`Ad(g⁻¹ M g)` with `g ∈ SL_N(F̄_p)` and `M = GL_N(q')` or `M = GU_N(q')`, `q' = p ^ e`. -/
def SteinbergThm : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : Type) [Fintype n] [DecidableEq n] (o : n), 4 ≤ Fintype.card n →
    ∀ σ : PGL (AlgebraicClosure (ZMod p)) o →* PGL (AlgebraicClosure (ZMod p)) o,
      IsSteinberg p o σ →
      ∃ (g : SpecialLinearGroup n (AlgebraicClosure (ZMod p))) (e : ℕ)
        (M : Subgroup (GL n (AlgebraicClosure (ZMod p)))), 1 ≤ e ∧
        (M = glFixed (iterateFrobenius _ p e) ∨ M = guFixed (iterateFrobenius _ p e)) ∧
        fixedPGL o σ =
          (M.map (MulAut.conj (SpecialLinearGroup.toGL g)⁻¹).toMonoidHom).map (adGL o)
