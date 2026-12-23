import DiameterSLn.Paper.Variety
import Mathlib

/-!
# Affine varieties: the notions used in Sections 3–4 of Bajpai–Dona–Helfgott

Conventions (as in `Paper/Variety.lean`): a *variety* is a Zariski closed set of points of `ι → K`
(`MvPolynomial.IsZariskiClosed`), with `ι` a finite index type and `K` a field, algebraically closed
wherever dimension or degree is used. Varieties are reduced: everything is defined through the
vanishing ideal `vanishingIdeal K S`, which is radical. Points are `K`-points. The degree is
Heintz's degree `MvPolynomial.varietyDegree` (sum over the irreducible components), which is BDH's
cumulative degree (BDH).

## Main definitions

* `BDH.zcl S`: the Zariski closure.
* `BDH.vdim S`: the dimension, the Krull dimension of the coordinate ring of the closure of `S`;
  `⊥` for `S = ∅`.
* `BDH.IsIrredComponent C W`: `C` is an irreducible component of `W`.
* `BDH.PolyMap`, `BDH.PolyMap.eval`, `BDH.PolyMap.mdeg`, `BDH.fib`: polynomial maps `𝔸^ι → 𝔸^κ`,
  their evaluation, BDH's `mdeg`, fibres over a subset.
* `BDH.zeroSet`, `BDH.hyperplane`.
* `BDH.prodSet X Y ⊆ (ι ⊕ κ → K)` and `BDH.powSet ℓ V ⊆ (Fin ℓ × ι → K)`: products.
* `BDH.tangentSpace X p`: the Zariski tangent space at `p` (used for `(★)` only).
* Matrices: `BDH.toMat`, `BDH.matPt` (`Mat_n(K)` as points of `n × n → K`), `BDH.SLvar`
  (`SL_n` as a variety), `BDH.slSet`, `BDH.sgSet`, `BDH.slMap` and `BDH.slPt` (the points of
  `SL_n(F)` inside
  `SL_n(L)` for a field extension `L / F`), `BDH.ptsIn S V` (the elements of `S ⊆ SL_n(F)` lying on
  `V`, i.e. BDH's `S ∩ V(K̄)`), `BDH.mulSet V₁ g V₂` (the set `V₁ g V₂`), `BDH.slDim n = n² - 1`.
-/

open MvPolynomial

namespace BDH

section Varieties

variable {K : Type*} [Field K] {ι κ : Type*}

/-- The Zariski closure of a set of points: the common zeros of the polynomials vanishing on it. -/
def zcl (S : Set (ι → K)) : Set (ι → K) := zeroLocus K (vanishingIdeal K S)

/-- The dimension of (the Zariski closure of) `S`: the Krull dimension of its coordinate ring
`K[x_i : i ∈ ι] / I(S)`. Equal to `⊥` for `S = ∅` (the zero ring) and to a natural number
otherwise (Noether). For `K` algebraically closed this is the dimension of BDH: the supremum
of lengths of chains of irreducible closed subsets (Nullstellensatz). -/
noncomputable def vdim (S : Set (ι → K)) : WithBot ℕ∞ :=
  ringKrullDim (MvPolynomial ι K ⧸ vanishingIdeal K S)

/-- `C` is an *irreducible component* of `W`: a maximal irreducible closed subset of `W`. -/
def IsIrredComponent (C W : Set (ι → K)) : Prop :=
  IsIrreducibleVariety C ∧ C ⊆ W ∧
    ∀ C' : Set (ι → K), IsIrreducibleVariety C' → C ⊆ C' → C' ⊆ W → C' = C

/-- The zero set of one polynomial. -/
def zeroSet (P : MvPolynomial ι K) : Set (ι → K) := {x | eval x P = 0}

/-- The affine hyperplane `{x : ∑ aᵢ xᵢ = b}` (all of `𝔸^ι` or `∅` if `a = 0`). -/
def hyperplane [Fintype ι] (a : ι → K) (b : K) : Set (ι → K) := {x | ∑ i, a i * x i = b}

variable (K ι κ) in
/-- A polynomial map `𝔸^ι → 𝔸^κ`, given by its coordinate polynomials. A morphism `X → 𝔸^κ` of
a closed `X ⊆ 𝔸^ι` is the restriction of such a map. -/
abbrev PolyMap := κ → MvPolynomial ι K

/-- Evaluation of a polynomial map at a point. -/
def PolyMap.eval (f : PolyMap K ι κ) (x : ι → K) : κ → K := fun j => MvPolynomial.eval x (f j)

/-- `mdeg f`: the maximum of the total degrees of the coordinates (BDH). It is `0` for a
constant map. -/
def PolyMap.mdeg [Fintype κ] (f : PolyMap K ι κ) : ℕ := Finset.univ.sup fun j => (f j).totalDegree

/-- The fibre `X ∩ f⁻¹(y)`. -/
def fib (X : Set (ι → K)) (f : PolyMap K ι κ) (y : κ → K) : Set (ι → K) := {x ∈ X | f.eval x = y}

/-- The product `X × Y`, as a set of points of `ι ⊕ κ → K`. -/
def prodSet (X : Set (ι → K)) (Y : Set (κ → K)) : Set (ι ⊕ κ → K) :=
  {z | (fun i => z (Sum.inl i)) ∈ X ∧ (fun j => z (Sum.inr j)) ∈ Y}

/-- The `ℓ`-th Cartesian power `V^ℓ = V × ⋯ × V`, as a set of points of `Fin ℓ × ι → K`; the
`i`-th factor is `fun j => z (i, j)`. -/
def powSet (ℓ : ℕ) (V : Set (ι → K)) : Set (Fin ℓ × ι → K) :=
  {z | ∀ i : Fin ℓ, (fun j => z (i, j)) ∈ V}

/-- The differential at `p` of a polynomial `f`, the linear form `v ↦ ∑ᵢ ∂ᵢf(p) vᵢ`. -/
noncomputable def differential [Fintype ι] (f : MvPolynomial ι K) (p : ι → K) :
    (ι → K) →ₗ[K] K :=
  ∑ i, MvPolynomial.eval p (pderiv i f) • (LinearMap.proj i : (ι → K) →ₗ[K] K)

/-- The Zariski tangent space of (the closure of) `X` at `p`: the common kernel of the
differentials at `p` of all polynomials vanishing on `X`. -/
noncomputable def tangentSpace [Fintype ι] (X : Set (ι → K)) (p : ι → K) : Submodule K (ι → K) :=
  ⨅ f ∈ vanishingIdeal K X, LinearMap.ker (differential f p)

end Varieties

section Matrices

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A point of `n × n → K` as a matrix. -/
def toMat {K : Type*} (x : n × n → K) : Matrix n n K := Matrix.of fun i j => x (i, j)

/-- A matrix as a point of `n × n → K`. -/
def matPt {K : Type*} (M : Matrix n n K) : n × n → K := fun p => M p.1 p.2

variable (n) in
/-- `δ = dim SL_n = n² - 1`. -/
def slDim : ℕ := Fintype.card n ^ 2 - 1

variable (n) in
/-- `SL_n` as a variety in `Mat_n = 𝔸^(n × n)` (the usual embedding). -/
def SLvar (K : Type*) [Field K] : Set (n × n → K) := {x | (toMat x).det = 1}

/-- A set of elements of `SL_n(K)` as a set of points of `n × n → K`. -/
def slSet {K : Type*} [Field K] (S : Set (Matrix.SpecialLinearGroup n K)) : Set (n × n → K) :=
  (fun g : Matrix.SpecialLinearGroup n K => matPt (g : Matrix n n K)) '' S

/-- A subgroup of `SL_n(K)` as a set of points of `n × n → K`. -/
def sgSet {K : Type*} [Field K] (H : Subgroup (Matrix.SpecialLinearGroup n K)) :
    Set (n × n → K) :=
  slSet (H : Set (Matrix.SpecialLinearGroup n K))

variable (n) in
/-- The inclusion `SL_n(F) → SL_n(L)` for a field extension `L / F`. -/
noncomputable def slMap (F L : Type*) [Field F] [Field L] [Algebra F L] :
    Matrix.SpecialLinearGroup n F →* Matrix.SpecialLinearGroup n L :=
  Matrix.SpecialLinearGroup.map (algebraMap F L)

variable (L : Type*) [Field L] in
/-- An element of `SL_n(F)` as a point of `SL_n(L) ⊆ n × n → L`. -/
noncomputable def slPt {F : Type*} [Field F] [Algebra F L] (g : Matrix.SpecialLinearGroup n F) :
    n × n → L :=
  matPt ((slMap n F L g : Matrix.SpecialLinearGroup n L) : Matrix n n L)

variable (L : Type*) [Field L] in
/-- The elements of `S ⊆ SL_n(F)` that lie on `V ⊆ n × n → L`: BDH's `S ∩ V(K̄)`. -/
noncomputable def ptsIn {F : Type*} [Field F] [Algebra F L]
    (S : Set (Matrix.SpecialLinearGroup n F)) (V : Set (n × n → L)) :
    Set (Matrix.SpecialLinearGroup n F) :=
  {g ∈ S | slPt L g ∈ V}

/-- The set `V₁ g V₂ = {a g b : a ∈ V₁, b ∈ V₂}` of matrix products. -/
def mulSet {K : Type*} [Field K] (V₁ : Set (n × n → K)) (g : Matrix n n K)
    (V₂ : Set (n × n → K)) : Set (n × n → K) :=
  {x | ∃ a ∈ V₁, ∃ b ∈ V₂, x = matPt (toMat a * g * toMat b)}

end Matrices

end BDH
