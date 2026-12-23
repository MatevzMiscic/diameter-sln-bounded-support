import DiameterSLn.Paper.AlgebraicGroup
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Lie.Classical
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.PGroup

/-!
# Cited results on finite linear groups (Jordan, Nori, Guralnick) and algebraic groups

This file only contains the statements. `NoriThmC` and `LieDimThm` are proved in `External/Nori` and
`External/LieDim.lean`. `CollinsThm` and `GuralnickThm` are not proved in this project: they are the
two hypotheses of the main theorems. Matrices are indexed by an arbitrary finite type `n`, and `N` is
its number of elements.
-/

open Matrix LieAlgebra.SpecialLinear

/-- **Collins's theorem** (`thm:collins`), a cited result used as a hypothesis:
`J(N) = (N + 1)!` for `N ≥ 71`. -/
def CollinsThm : Prop := ∀ N : ℕ, 71 ≤ N → jordanConst N = (N + 1).factorial

/-- **Theorem 5.1** (`thm:noriC`; Nori, Theorem C), a cited result used as a hypothesis: for
`p > N`, every `H ≤ GL_N(F_p)` has an abelian subgroup `Λ` such that `Λ H⁺` is normal in `H` and
`|H : Λ H⁺| ≤ J(N)`. (`H⁺` is normal in `H`, so `Λ H⁺` is the join.) -/
def NoriThmC : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (p : ℕ) [Fact p.Prime], Fintype.card n < p →
    ∀ H : Subgroup (GL n (ZMod p)),
    ∃ Λ ≤ H, (∀ x ∈ Λ, ∀ y ∈ Λ, x * y = y * x) ∧ ((Λ ⊔ H.plus p).subgroupOf H).Normal ∧
      (Λ ⊔ H.plus p).relIndex H ≤ jordanConst (Fintype.card n)

/-- **Theorem 5.3** (`thm:guralnick`; Nori, Theorem B, in Guralnick's version, Theorem D), a cited
result used as a hypothesis: let `p ≥ N + 3`, excluding `p = 11` with `N = 7, 8` and `p = 7` with
`N = 4` (these do not occur for `N = 3 s`), and let `H ≤ GL_N(F_p)` have no nontrivial normal `p`-subgroup. Then `H⁺ = 𝐇(F_p)⁺`. -/
def GuralnickThm : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (p : ℕ) [Fact p.Prime], Fintype.card n + 3 ≤ p →
    ¬(p = 11 ∧ (Fintype.card n = 7 ∨ Fintype.card n = 8)) → ¬(p = 7 ∧ Fintype.card n = 4) →
    ∀ H : Subgroup (GL n (ZMod p)),
      (∀ P : Subgroup H, P.Normal → IsPGroup p P → P = ⊥) →
      H.plus p = ((noriGroup p H).comap
        (GeneralLinearGroup.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))).plus p

/-- A standard fact on algebraic groups (`thm:lie-dim`), used in the proof of Lemma 5.4: for `p > N`, a connected algebraic subgroup of `SL_N` over an algebraic
closure of `F_p` whose one-parameter subgroups `t ↦ exp (t X)`, `X` nilpotent, have tangent vectors
`X` spanning `sl_N` is `SL_N`. -/
def LieDimThm : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (p : ℕ) [Fact p.Prime], Fintype.card n < p →
    ∀ H : Subgroup (SpecialLinearGroup n (AlgebraicClosure (ZMod p))),
      IsAlgebraicSubgroup (H.map SpecialLinearGroup.toGL) →
      IsConnectedSubgroup (H.map SpecialLinearGroup.toGL) →
      (∀ Z : Matrix n n (AlgebraicClosure (ZMod p)), Z.trace = 0 →
        Z ∈ Submodule.span (AlgebraicClosure (ZMod p))
          {X | IsNilpotent X ∧ ∀ t : AlgebraicClosure (ZMod p), ∃ g ∈ H,
            g.val = truncExp (t • X)}) →
      H = ⊤
