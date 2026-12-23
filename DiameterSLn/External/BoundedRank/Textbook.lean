import DiameterSLn.External.BoundedRank.DimEst.VarDefs

/-!
# Textbook facts on varieties and linear algebraic groups

Each fact is a `def … : Prop`, quantified over all algebraically closed fields `K : Type` and all
finite index types. `TextbookFacts` is their conjunction; Heintz's Proposition 3 is the separate
statement `HeintzThm` (`Paper/Variety.lean`), used for BDH Lemma 2.6.

Conventions: dimensions are compared additively (`vdim X ≤ vdim C + vdim Y` for `dim C ≥ dim X - dim
Y`), so that the empty set (`vdim = ⊥`) needs no special case.
-/

open MvPolynomial

namespace BDH

/-- **(I1) Fibre dimension, lower bound** (BDH Theorem 2.1, first sentence; Mumford, Red Book,
I.8 Thm 2; Shafarevich, Basic Algebraic Geometry 1, Ch. I §6.3). For `X` irreducible, a
polynomial map `f` and `x ∈ X`, every irreducible component `C` of the fibre `X ∩ f⁻¹(f x)` has
`dim C ≥ dim X - dim (closure f(X))`.
Used by: Prop 3.2' (Step 1, the claim `Γ_a = Y' × 𝔸¹`), Lemma 4.2' (ii), Prop 5.4 (dimension of
the characteristic-polynomial fibre, via finite fibres). -/
def FibreDimLowerThm : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (ι κ : Type) [Fintype ι] [Fintype κ]
    (X : Set (ι → K)) (f : PolyMap K ι κ), IsIrreducibleVariety X → ∀ x ∈ X,
    ∀ C, IsIrredComponent C (fib X f (f.eval x)) → vdim X ≤ vdim C + vdim (zcl (f.eval '' X))

/-- **(I2) Generic fibres** (BDH Theorem 2.2(i); Mumford, Red Book, I.8 Cor. 1 of Thm 3;
Shafarevich, Basic Algebraic Geometry 1, Ch. I §6.3). For `X` irreducible and a polynomial map
`f`, with `Y = closure f(X)`, there is a nonempty open subset `Y \ Z'` of `Y` over which the fibres
are nonempty and every component has dimension `dim X - dim Y`.
Used by: Prop 3.2' (Steps 1 and 2), `dim (closure f(X)) ≤ dim X` (derived), Claim A, Prop 4.4'. -/
def GenericFibreThm : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (ι κ : Type) [Fintype ι] [Fintype κ]
    (X : Set (ι → K)) (f : PolyMap K ι κ), IsIrreducibleVariety X →
    ∃ Z' : Set (κ → K), IsZariskiClosed Z' ∧ ¬ zcl (f.eval '' X) ⊆ Z' ∧
      ∀ y ∈ zcl (f.eval '' X), y ∉ Z' → (fib X f y).Nonempty ∧
        ∀ C, IsIrredComponent C (fib X f y) → vdim C + vdim (zcl (f.eval '' X)) = vdim X

/-- **(I3) Hyperplane sections** (Krull's principal ideal theorem for a linear form;
Shafarevich, Basic Algebraic Geometry 1, Ch. I §6.2; Hartshorne, Algebraic Geometry, I.1.11A
with I.1.8A). If `X` is irreducible and not contained in the
affine hyperplane `H`, every irreducible component of `X ∩ H` has dimension `dim X - 1`. (For
`a = 0` the hypothesis forces `H = ∅`.)
Used by: Prop 3.2' (Steps 1 and 3). -/
def HyperplaneSectionThm : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (ι : Type) [Fintype ι] (X : Set (ι → K)) (a : ι → K)
    (b : K), IsIrreducibleVariety X → ¬ X ⊆ hyperplane a b →
    ∀ C, IsIrredComponent C (X ∩ hyperplane a b) → vdim C + 1 = vdim X

/-- **(I4a) Bézout with a hypersurface** (BDH (2.2); Heintz 1983, Thm 1 with Remark 2; Fulton,
Intersection Theory, Ex. 8.4.6). For `V` closed and a polynomial `P`, `deg (V ∩ {P = 0}) ≤ deg V ·
max(1, deg P)`. (`P = 0` gives `V`; a nonzero constant gives `∅`.) Used by: Prop 3.2' (Step 3,
hyperplanes, `P` of degree 1), Lemma 4.3 (slices), Prop 4.4' (with `P = g ∘ f`), Prop 5.4 (both
degree bounds). -/
def DegreeHypersurfaceThm : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (ι : Type) [Fintype ι] (V : Set (ι → K))
    (P : MvPolynomial ι K), IsZariskiClosed V →
    varietyDegree (V ∩ zeroSet P) ≤ varietyDegree V * (max 1 P.totalDegree : ℕ)

/-- **(I4b) Degree of an image** (`mdeg⁺`). For `V` closed, a polynomial map `f` and `e ≥ dim
(closure f(V))`: `deg (closure f(V)) ≤ deg V · max(1, mdeg f)^e`. (For `V ≠ ∅` and `f`
constant it gives `1 ≤ deg V`.) Used by: Prop 3.2' (Step 4), Lemma 4.3 (slices: coordinate
projections), Prop 4.4' (`D_j`, `F_i`). -/
def DegreeImageThm : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (ι κ : Type) [Fintype ι] [Fintype κ]
    (V : Set (ι → K)) (f : PolyMap K ι κ), IsZariskiClosed V → ∀ e : ℕ,
    vdim (zcl (f.eval '' V)) ≤ e →
      varietyDegree (zcl (f.eval '' V)) ≤ varietyDegree V * (max 1 f.mdeg : ℕ) ^ e

/-- **(I4c) Degree of a fibre** (BDH Lemma 2.4 for `W` a point, the only case used). For `V`
closed, a polynomial map `f`, a point `y` and `e ≥ dim (closure f(V))`: `deg (V ∩ f⁻¹(y)) ≤
deg V · max(1, mdeg f)^e`. Used by: Prop 4.4' (`deg F_i ≤ deg f_i⁻¹(y_i)`). -/
def DegreeFibreThm : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (ι κ : Type) [Fintype ι] [Fintype κ]
    (V : Set (ι → K)) (f : PolyMap K ι κ) (y : κ → K), IsZariskiClosed V → ∀ e : ℕ,
    vdim (zcl (f.eval '' V)) ≤ e →
      varietyDegree (fib V f y) ≤ varietyDegree V * (max 1 f.mdeg : ℕ) ^ e

/-- **(I4d) Degree of a product** (Heintz 1983, Prop. 2; BDH uses it at). `deg (X × Y) ≤ deg X ·
deg Y` for closed `X`, `Y`. Used by: Prop 4.4' (`deg V^j ≤ D^j`, `deg (V_i × V) ≤ D_i D`). -/
def DegreeProdThm : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (ι κ : Type) [Fintype ι] [Fintype κ]
    (X : Set (ι → K)) (Y : Set (κ → K)), IsZariskiClosed X → IsZariskiClosed Y →
    varietyDegree (prodSet X Y) ≤ varietyDegree X * varietyDegree Y

/-- **Dimension of a product** (Hartshorne, Algebraic Geometry, Ex. I.3.15(d); Shafarevich, Basic
Algebraic Geometry 1, Ch. I §6.1; `tb:dim-basic`). `dim (X × Y) = dim X + dim Y` for closed
`X`, `Y` (both sides are `⊥` if one factor is empty).
Used by: Prop 3.2' (Step 1, `Y' × 𝔸¹`), Prop 4.4' (`u_i = d_i + d - d_{i+1}`, `∑ dim F_i`). -/
def DimProdThm : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (ι κ : Type) [Fintype ι] [Fintype κ]
    (X : Set (ι → K)) (Y : Set (κ → K)), IsZariskiClosed X → IsZariskiClosed Y →
    vdim (prodSet X Y) = vdim X + vdim Y

/-- **Products of irreducible varieties are irreducible** over an algebraically closed field
(Hartshorne, Algebraic Geometry, Ex. I.3.15(a); Shafarevich, Basic
Algebraic Geometry 1, Ch. I §3.1).
Used by: Prop 3.2' (`Y' × 𝔸¹`), Lemma 4.3 (`V^ℓ`), Claim A (`V_* × V`), Prop 4.4' (`V^ℓ`,
`V_i × V`). -/
def IrredProdThm : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (ι κ : Type) [Fintype ι] [Fintype κ]
    (X : Set (ι → K)) (Y : Set (κ → K)), IsIrreducibleVariety X → IsIrreducibleVariety Y →
    IsIrreducibleVariety (prodSet X Y)

/-- **`SL_n` is an irreducible variety of dimension `n² - 1`** (Humphreys, Linear Algebraic
Groups, §7 (SL_n connected; `det - 1` is irreducible) and Krull's principal ideal theorem;
Borel, Linear Algebraic Groups, Ch. I; `tb:dim-basic`). True also for
`n ≤ 1` (a point, dimension `0 = n² - 1` in `ℕ`).
Used by: Claim A (`dim V_* < δ`, `V_ℓ = G`), Prop 4.4', Theorem 4.5', Prop 5.4. -/
def SLIrredDimThm : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (n : Type) [Fintype n] [DecidableEq n],
    IsIrreducibleVariety (SLvar n K) ∧ vdim (SLvar n K) = (slDim n : WithBot ℕ∞)

/-- **(I5a) Identity component** (Humphreys, Linear Algebraic Groups, §7.3 Prop.; Borel, I.1.2).
A closed subgroup `H` of `SL_n(K)` has a closed subgroup `H° ≤ H` which is irreducible and
contains every irreducible closed subset of `H` through `1` (so `H°` is the irreducible component
of `H` through `1`).
Used by: (★), Claim A (`X ⊆ N_k°`, `N_{k+1}° ⊆ a⁻¹ N_k° a`). -/
def IdentityComponentThm : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (n : Type) [Fintype n] [DecidableEq n]
    (H : Subgroup (Matrix.SpecialLinearGroup n K)), IsZariskiClosed (sgSet H) →
    ∃ H₀ : Subgroup (Matrix.SpecialLinearGroup n K), H₀ ≤ H ∧
      IsIrreducibleVariety (sgSet H₀) ∧
      ∀ C : Set (n × n → K), IsIrreducibleVariety C → C ⊆ sgSet H →
        matPt (1 : Matrix n n K) ∈ C → C ⊆ sgSet H₀

/-- **(I5b) Closed subgroups are smooth** (Humphreys, Linear Algebraic Groups, Ch. II
(algebraic groups are nonsingular varieties; the reduced structure is used); Borel, Linear
Algebraic Groups, Ch. I §1; `tb:tangent-dim`).
For a closed subgroup `H` of `SL_n(K)`, the Zariski tangent space at `1` of the (reduced) variety
`H` has dimension `dim H`.
Used by: (★) (`dim H = dim 𝔥`). -/
def TangentDimThm : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (n : Type) [Fintype n] [DecidableEq n]
    (H : Subgroup (Matrix.SpecialLinearGroup n K)), IsZariskiClosed (sgSet H) →
    (Module.finrank K (tangentSpace (sgSet H) (matPt (1 : Matrix n n K))) : WithBot ℕ∞) =
      vdim (sgSet H)

/-- **The textbook facts**, all at once. -/
def TextbookFacts : Prop :=
  FibreDimLowerThm ∧ GenericFibreThm ∧ HyperplaneSectionThm ∧ DegreeHypersurfaceThm ∧
    DegreeImageThm ∧ DegreeFibreThm ∧ DegreeProdThm ∧ DimProdThm ∧ IrredProdThm ∧
    SLIrredDimThm ∧ IdentityComponentThm ∧ TangentDimThm

end BDH
