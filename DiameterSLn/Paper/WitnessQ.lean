import DiameterSLn.Paper.DsqAsymp
import DiameterSLn.Paper.GerhardtWitnessQ
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# A strongly full triple of short conjugates (§6.3, Proposition 6.9)

## Main results

* `exists_uncountable_algClosed_of_field`: every field embeds into an uncountable algebraically
  closed field.
* `exists_isWitness_mem_pow_isStronglyFull`: Proposition 6.9 (`prop:witnessq`).
-/

open Module Matrix Matrix.SpecialLinearGroup
open scoped Pointwise

universe u

/-- An uncountable algebraically closed field containing a given field. -/
theorem exists_uncountable_algClosed_of_field (F : Type) [Field F] :
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K), IsAlgClosed K ∧ Uncountable K := by
  let R := MvPolynomial ℝ F
  let K := AlgebraicClosure (FractionRing R)
  refine ⟨K, inferInstance, inferInstance, inferInstance, ?_⟩
  have h1 : Function.Injective (fun r : ℝ => (algebraMap (FractionRing R) K)
      (algebraMap R (FractionRing R) (MvPolynomial.X r))) := by
    intro a b hab
    have h2 := (algebraMap (FractionRing R) K).injective hab
    have h3 := IsFractionRing.injective R (FractionRing R) h2
    exact MvPolynomial.X_injective h3
  exact h1.uncountable

/-- **Proposition 6.9** (`prop:witnessq`). Let `s ≥ 1`, `n ≥ N = 3 s`, `A` a symmetric generating
set of `SL_n(F_q)`, and `h` of support `s` with a rank factorization `φ`. If
`q > 3 (N + 1) (D(s) + 1)`, with `D(s) = Dsq B K s o` of eq. (12), then there are
`x₁, x₂, x₃ ∈ A ^ k` with `k < n ^ (2 D(s))` such that the triple `x_i h x_i⁻¹` is strongly full
(for `B(N)`, `K(N)`). -/
theorem exists_isWitness_mem_pow_isStronglyFull (B K : ℕ → ℕ) {s : ℕ}
    (hs : 1 ≤ s) (o : Fin 3 × Fin s) {p : ℕ} (F : Type) [Field F] [Finite F] [CharP F p]
    (hq : 3 * (3 * s + 1) * (Dsq B K s o + 1) < Nat.card F) {n : Type} [Fintype n]
    [DecidableEq n] (hn : 3 * s ≤ Fintype.card n) {A : Set (SpecialLinearGroup n F)}
    (hA : IsSymmGen A) {h : SpecialLinearGroup n F}
    (φ : RankFactorization ((toGLin h : End F (n → F)) - 1) s) :
    ∃ k < Fintype.card n ^ (2 * Dsq B K s o), ∃ x : Fin 3 → SpecialLinearGroup n F,
      (∀ i, x i ∈ A ^ k) ∧
        IsWitness (fun _ _ Γ => IsStronglyFull (B (3 * s)) (K (3 * s)) o Γ) φ x := by
  refine exists_isWitness_mem_pow hs
    (isUniformlyCertified_isStronglyFull.{0} p s (B (3 * s)) (K (3 * s)) o)
    (fieldIndependent_isStronglyFull.{0} p s (B (3 * s)) (K (3 * s)) o) hq (fun h φ => ?_) hn hA φ
  obtain ⟨K', _, _, hK1, hK2⟩ := exists_uncountable_algClosed_of_field F
  have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero F p).resolve_right
    (CharP.char_ne_zero_of_finite F p)⟩
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap F K').injective p
  exact ⟨K', inferInstance, inferInstance,
    exists_isWitness_isStronglyFull _ _ K' hs o (Fintype.card_fin _) (φ.baseChange K')⟩
