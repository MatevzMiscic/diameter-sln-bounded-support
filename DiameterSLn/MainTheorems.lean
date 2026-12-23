import DiameterSLn.Paper.Main
import DiameterSLn.Paper.Eigenspace
import DiameterSLn.External.Nori.TheoremC
import DiameterSLn.External.LieDim
import DiameterSLn.External.BoundedRankPrime.Main
import DiameterSLn.External.BoundedRank.SLFinal
import DiameterSLn.External.BoundedRank.SUFinal
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.Heintz
import DiameterSLn.External.Halasi.Seed.Main
import DiameterSLn.External.Steinberg.Final
import DiameterSLn.External.BajpaiDona.LChain

/-!
# The main theorems

This file states the main theorems of the paper. Each one follows from a theorem in `Paper/`, which
takes the results from the literature as hypotheses, and from the proofs of those results in
`External/`.

Two results from the literature are not proved here. Theorems that depend on them have them as
explicit hypotheses:

* `CollinsThm`: Collins's theorem on the constant in Jordan's theorem;
* `GuralnickThm`: Guralnick's version of a theorem of Nori.

Both are stated in `External/Statements/Nori.lean`.

## Notation

The following are defined in `Paper/Basic.lean`.

* `IsSymmGen A`: `A` is a symmetric generating set, that is, `1 ∈ A`, `A⁻¹ = A` and `A` generates.
* `cayleyDiam G A`: the diameter of `G` with respect to `A`, the smallest `k` such that every element
  of `G` is a product of at most `k` elements of `A`.
* `h.val.supp`: the support of `h`, the rank of `h - 1`.

`Real.logb 2` is the logarithm to base `2`, and `Nat.card F` is the number `q` of elements of `F`.
-/

open Matrix

universe u

namespace DiameterSLn

/-- **Theorem 1.3**, all finite fields: if `s ≥ 2` and `A` is a symmetric generating set of
`SL_n(F_q)` containing a nonidentity element of support at most `s`, then
`diam(SL_n(F_q), A) ≤ (n log q) ^ C(s)`, where `C(s) = exp(exp(O(s^10 log s)))`. -/
theorem main_theorem :
    ∃ C : ℕ → ℝ, (∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, 2 ≤ s →
        C s ≤ Real.exp (Real.exp (c * ((s : ℝ) ^ 10 * Real.logb 2 s)))) ∧
      ∀ s : ℕ, 2 ≤ s → ∀ (n : ℕ) (F : Type) [Field F] [Finite F]
      (A : Set (SpecialLinearGroup (Fin n) F)), IsSymmGen A →
      (∃ h ∈ A, h ≠ 1 ∧ h.val.supp ≤ s) →
      (cayleyDiam (SpecialLinearGroup (Fin n) F) A : ℝ) ≤
        ((n : ℝ) * Real.logb 2 (Nat.card F)) ^ C s :=
  cayleyDiam_le_of_general Cited.Halasi.halasiThm Cited.BajpaiDona.exists_bajpaiDonaThm
    Cited.Steinberg.steinbergThm BDH.heintzThm BDH.boundedRankSLThm BDH.boundedRankSUThm

/-- **Theorem 1.3**, prime fields: for `q = p` prime, the same holds with
`C(s) = exp(O(s log s))`. -/
theorem main_theorem_prime (hCollins : CollinsThm) (hGuralnick : GuralnickThm) :
    ∃ C : ℕ → ℝ, (∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, 2 ≤ s → C s ≤ Real.exp (c * (s * Real.logb 2 s))) ∧
      ∀ s : ℕ, 2 ≤ s → ∀ (n p : ℕ) [Fact p.Prime]
      (A : Set (SpecialLinearGroup (Fin n) (ZMod p))), IsSymmGen A →
      (∃ h ∈ A, h ≠ 1 ∧ h.val.supp ≤ s) →
      (cayleyDiam (SpecialLinearGroup (Fin n) (ZMod p)) A : ℝ) ≤
        ((n : ℝ) * Real.logb 2 p) ^ C s :=
  cayleyDiam_le_of_prime hCollins Cited.noriThmC hGuralnick Cited.lieDimThm BDH21.boundedRankThm
    Cited.Halasi.halasiThm

/-- **Theorem 1.4**, small fields: if `s ≥ 1` and `A` is a symmetric generating set of `SL_n(F_q)`
containing a nonidentity element of support at most `s`, then
`diam(SL_n(F_q), A) ≤ n ^ (C q s^2)` for an absolute constant `C`. -/
theorem small_fields :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 1 ≤ s → ∀ (n : ℕ) (F : Type u) [Field F] [Finite F]
      (A : Set (Matrix.SpecialLinearGroup (Fin n) F)), IsSymmGen A →
      (∃ h ∈ A, h ≠ 1 ∧ h.val.supp ≤ s) →
      (cayleyDiam (Matrix.SpecialLinearGroup (Fin n) F) A : ℝ) ≤
        (n : ℝ) ^ (C * Nat.card F * s ^ 2) :=
  cayleyDiam_le_of_small_field Cited.Halasi.halasiThm

/-- **Theorem 1.5**, all large finite fields: the bound of Theorem 1.3 for `q > C(s)`, where
`C(s) = exp(exp(O(s^10 log s)))`. -/
theorem large_fields :
    ∃ C : ℕ → ℝ, (∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, 2 ≤ s →
        C s ≤ Real.exp (Real.exp (c * ((s : ℝ) ^ 10 * Real.logb 2 s)))) ∧
      ∀ s : ℕ, 2 ≤ s → ∀ (n : ℕ) (F : Type) [Field F] [Finite F], C s < Nat.card F →
      ∀ A : Set (SpecialLinearGroup (Fin n) F), IsSymmGen A →
      (∃ h ∈ A, h ≠ 1 ∧ h.val.supp ≤ s) →
      (cayleyDiam (SpecialLinearGroup (Fin n) F) A : ℝ) ≤
        ((n : ℝ) * Real.logb 2 (Nat.card F)) ^ C s :=
  cayleyDiam_le_of_large_field Cited.Halasi.halasiThm Cited.BajpaiDona.exists_bajpaiDonaThm
    Cited.Steinberg.steinbergThm BDH.heintzThm BDH.boundedRankSLThm BDH.boundedRankSUThm

/-- **Theorem 1.5**, large prime fields: for `q = p` prime, the same holds with
`C(s) = exp(O(s log s))`. -/
theorem large_fields_prime (hCollins : CollinsThm) (hGuralnick : GuralnickThm) :
    ∃ C : ℕ → ℝ, (∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, 2 ≤ s → C s ≤ Real.exp (c * (s * Real.logb 2 s))) ∧
      ∀ s : ℕ, 2 ≤ s → ∀ (n p : ℕ) [Fact p.Prime], C s < p →
      ∀ A : Set (SpecialLinearGroup (Fin n) (ZMod p)), IsSymmGen A →
      (∃ h ∈ A, h ≠ 1 ∧ h.val.supp ≤ s) →
      (cayleyDiam (SpecialLinearGroup (Fin n) (ZMod p)) A : ℝ) ≤
        ((n : ℝ) * Real.logb 2 p) ^ C s :=
  cayleyDiam_le_of_large_prime hCollins Cited.noriThmC hGuralnick Cited.lieDimThm
    BDH21.boundedRankThm Cited.Halasi.halasiThm

/-- **Theorem 1.6**: if `p` is prime, `s ≥ 1` and `A` is a symmetric generating set of `SL_n(F_p)`
containing an element of support at most `s` whose order is divisible by `p`, then
`diam(SL_n(F_p), A) ≤ n ^ (c s^11) (log p) ^ (c s^2)` for an absolute constant `c`. -/
theorem order_divisible_by_p (hGuralnick : GuralnickThm) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, 1 ≤ s → ∀ (n p : ℕ) [Fact p.Prime]
      (A : Set (SpecialLinearGroup (Fin n) (ZMod p))), IsSymmGen A →
      (∃ h ∈ A, h.val.supp ≤ s ∧ p ∣ orderOf h) →
      (cayleyDiam (SpecialLinearGroup (Fin n) (ZMod p)) A : ℝ) ≤
        (n : ℝ) ^ (c * (s : ℝ) ^ 11) * Real.logb 2 p ^ (c * (s : ℝ) ^ 2) :=
  cayleyDiam_le_of_dvd_orderOf Cited.noriThmC hGuralnick Cited.lieDimThm BDH21.boundedRankThm
    Cited.Halasi.halasiThm

/-- **Remark 6.12**, all finite fields: Theorem 1.3 for the notion of support defined by
eigenspaces. If `A` contains a nonscalar element `g` such that `g - λ` has rank at most `s` for some
`λ` in the algebraic closure, then `diam(SL_n(F_q), A) ≤ (n log q) ^ (C(2 s) + 4)`. -/
theorem main_theorem_eigenspace :
    ∃ C : ℕ → ℝ, (∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, 2 ≤ s →
        C s ≤ Real.exp (Real.exp (c * ((s : ℝ) ^ 10 * Real.logb 2 s)))) ∧
      ∀ s : ℕ, 1 ≤ s → ∀ (n : ℕ) (F : Type) [Field F] [Finite F]
      (A : Set (SpecialLinearGroup (Fin n) F)), IsSymmGen A →
      (∃ g ∈ A, (∀ c : F, g.val ≠ c • 1) ∧ ∃ lam : AlgebraicClosure F,
        (g.val.map (algebraMap F (AlgebraicClosure F)) - lam • 1).rank ≤ s) →
      (cayleyDiam (SpecialLinearGroup (Fin n) F) A : ℝ) ≤
        ((n : ℝ) * Real.logb 2 (Nat.card F)) ^ (C (2 * s) + 4) := by
  obtain ⟨C, hgr, hmain⟩ := main_theorem
  refine ⟨C, hgr, fun s hs n F _ _ A hA hex => ?_⟩
  exact cayleyDiam_le_of_eigenspace
    (fun s' hs' n' A' hA' hex' => hmain s' hs' n' F A' hA' hex') hs hA hex

/-- **Remark 6.12**, prime fields: for `q = p` prime, the same holds with
`C(s) = exp(O(s log s))`. -/
theorem main_theorem_eigenspace_prime (hCollins : CollinsThm) (hGuralnick : GuralnickThm) :
    ∃ C : ℕ → ℝ, (∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, 2 ≤ s → C s ≤ Real.exp (c * (s * Real.logb 2 s))) ∧
      ∀ s : ℕ, 1 ≤ s → ∀ (n p : ℕ) [Fact p.Prime]
      (A : Set (SpecialLinearGroup (Fin n) (ZMod p))), IsSymmGen A →
      (∃ g ∈ A, (∀ c : ZMod p, g.val ≠ c • 1) ∧ ∃ lam : AlgebraicClosure (ZMod p),
        (g.val.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) - lam • 1).rank ≤ s) →
      (cayleyDiam (SpecialLinearGroup (Fin n) (ZMod p)) A : ℝ) ≤
        ((n : ℝ) * Real.logb 2 p) ^ (C (2 * s) + 4) :=
  (cayleyDiam_le_main_eigenspace Cited.Halasi.halasiThm hCollins Cited.noriThmC hGuralnick
    Cited.lieDimThm BDH21.boundedRankThm Cited.BajpaiDona.exists_bajpaiDonaThm
    Cited.Steinberg.steinbergThm BDH.heintzThm BDH.boundedRankSLThm BDH.boundedRankSUThm).2

end DiameterSLn
