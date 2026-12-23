import DiameterSLn.Paper.Basic
import DiameterSLn.External.Statements.BoundedRankQ
import Mathlib

/-!
# Section 5 of Bajpai–Dona–Helfgott for `SL_n(F_q)`: definitions and the interface

Notions used in the proof of the growth theorem (BDH, Theorem 5.6) and of the diameter bound
(BDH, Theorem 5.7) for `SL_n(F_q)` in its usual embedding, and the statement `DimEstimateSL` of
the two instances of the dimensional estimate (BDH, Theorem 4.5) that Section 5 uses.

Everything here is about the finite group `SL_n(F_q)`; no algebraic geometry appears.
-/

open scoped Pointwise

namespace BDH

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

/-- A matrix is *regular semisimple* if its characteristic polynomial is separable, that is, if
it has `n` distinct eigenvalues over an algebraic closure (BDH, §5.1). -/
def IsRegSS (g : Matrix n n F) : Prop := g.charpoly.Separable

/-- The centraliser `C(g)` in `SL_n(F)`. For `g` regular semisimple this is the group of
`F`-points of the unique maximal torus containing `g` (BDH, proof of Theorem 5.6). -/
def torus (g : SpecialLinearGroup n F) : Subgroup (SpecialLinearGroup n F) :=
  Subgroup.centralizer {g}

/-- The set `𝔅 ∩ C(g)` of elements of `C(g)` that are not regular semisimple
(BDH, Proposition 5.3). -/
def torusNonRegSS (g : SpecialLinearGroup n F) : Set (SpecialLinearGroup n F) :=
  {x | x ∈ torus g ∧ ¬ IsRegSS x.val}

/-- The set of elements of `SL_n(F)` with characteristic polynomial `χ`. For `χ` separable this
is the set of `F`-points of the conjugacy class `Cl(g)` of a regular semisimple `g`
(BDH, Proposition 5.4(i)). -/
def charpolyFibre (χ : Polynomial F) : Set (SpecialLinearGroup n F) :=
  {y | y.val.charpoly = χ}

/-- The tori `C(h g h⁻¹)`, `h ∈ SL_n(F)` (BDH, Lemma 5.1). -/
def conjTori (g : SpecialLinearGroup n F) : Set (Subgroup (SpecialLinearGroup n F)) :=
  Set.range fun h : SpecialLinearGroup n F => torus (h * g * h⁻¹)

/-- The doubly exponential bound `2 ^ (2 ^ (c n² log₂ n))` allowed for the constants. -/
noncomputable def dexp (c : ℝ) (N : ℕ) : ℝ :=
  (2 : ℝ) ^ ((2 : ℝ) ^ (c * (N ^ 2 * Real.logb 2 N)))

/-- **The dimensional estimate as used in Section 5** (BDH, Theorem 4.5 applied to
`V = Cl(g)` and to `V = T ∩ W`, display (5.1)). There are constants `C₁`, `C₁'`, `a`, `b`, `Q₀`
depending on `N` only, of controlled size, such that for `q > Q₀`, every symmetric generating set
`A` of `SL_N(F_q)` and every `m ≥ 1`:

* `|A ^ m ∩ {y : χ_y = χ}| ≤ C₁ |A ^ (a m + b)| ^ (N / (N + 1))` for every separable `χ`
  (here `dim Cl(g) / dim G = (N² - N) / (N² - 1)`);
* `|A ^ m ∩ C(g) ∩ 𝔅| ≤ C₁' |A ^ (a m + b)| ^ ((N - 2) / (N² - 1))` for every regular
  semisimple `g`. -/
def DimEstimateSL : Prop :=
  ∃ (c₀ : ℝ) (C₁ C₁' : ℕ → ℝ) (a b Q₀ : ℕ → ℕ),
    (∀ N : ℕ, 2 ≤ N → 1 ≤ C₁ N ∧ C₁ N ≤ dexp c₀ N ∧ 1 ≤ C₁' N ∧ C₁' N ≤ dexp c₀ N ∧
      1 ≤ a N ∧ (a N : ℝ) ≤ (N : ℝ) ^ c₀ ∧ (b N : ℝ) ≤ dexp c₀ N ∧ (Q₀ N : ℝ) ≤ dexp c₀ N) ∧
    ∀ (n : Type) [Fintype n] [DecidableEq n], 2 ≤ Fintype.card n →
    ∀ (F : Type) [Field F] [Finite F], Q₀ (Fintype.card n) < Nat.card F →
    ∀ A : Set (SpecialLinearGroup n F), IsSymmGen A → ∀ m : ℕ, 1 ≤ m →
      (∀ χ : Polynomial F, χ.Separable →
        ((A ^ m ∩ charpolyFibre χ).ncard : ℝ) ≤ C₁ (Fintype.card n) *
          ((A ^ (a (Fintype.card n) * m + b (Fintype.card n))).ncard : ℝ) ^
            ((Fintype.card n : ℝ) / (Fintype.card n + 1))) ∧
      (∀ g : SpecialLinearGroup n F, IsRegSS g.val →
        ((A ^ m ∩ torusNonRegSS g).ncard : ℝ) ≤ C₁' (Fintype.card n) *
          ((A ^ (a (Fintype.card n) * m + b (Fintype.card n))).ncard : ℝ) ^
            (((Fintype.card n : ℝ) - 2) / ((Fintype.card n : ℝ) ^ 2 - 1)))

end BDH
