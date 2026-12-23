import Mathlib.Algebra.Torsor.Basic
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Push

/-!
# The degree of an affine variety (§6.1)

Varieties are Zariski closed sets of points of `ι → K`, with `K` algebraically closed. The degree
is that of Heintz (Definability and fast quantifier elimination in algebraically closed fields,
Def. 1).

## Main definitions and results

* `MvPolynomial.IsZariskiClosed`, `MvPolynomial.IsIrreducibleVariety`.
* `MvPolynomial.irredDegree`: the degree of an irreducible variety `V`, the largest finite number of
  points in which `V` meets an affine subspace of complementary dimension.
* `MvPolynomial.varietyDegree`: the sum of the degrees of the irreducible components.
* `HeintzThm`: Heintz's Proposition 3 (`thm:heintz`), a cited result.
* `MvPolynomial.exists_eval_ne_zero_of_varietyDegree_le`: a variety of degree at most `B` is cut out
  by polynomials of degree at most `B`.
-/

open Module

namespace MvPolynomial

variable {ι K : Type*} [Field K]

/-- `V` is the set of common zeros of the polynomials vanishing on it. -/
def IsZariskiClosed (V : Set (ι → K)) : Prop := zeroLocus K (vanishingIdeal K V) = V

/-- An irreducible closed subvariety of affine space. -/
def IsIrreducibleVariety (V : Set (ι → K)) : Prop :=
  IsZariskiClosed V ∧ (vanishingIdeal K V).IsPrime

/-- A set is closed if it is defined by any set of polynomials. -/
theorem isZariskiClosed_iff {V : Set (ι → K)} :
    IsZariskiClosed V ↔ ∃ P : Set (MvPolynomial ι K), ∀ x, x ∈ V ↔ ∀ f ∈ P, eval x f = 0 := by
  constructor
  · intro h
    refine ⟨vanishingIdeal K V, fun x => ?_⟩
    conv_lhs => rw [← h]
    simp [mem_zeroLocus_iff, aeval_eq_eval]
  · rintro ⟨P, hP⟩
    refine Set.Subset.antisymm (fun x hx => (hP x).2 fun f hf => ?_)
      (zeroLocus_vanishingIdeal_le V)
    have h1 : f ∈ vanishingIdeal K V := mem_vanishingIdeal_iff.2 fun y hy => by
      rw [aeval_eq_eval]
      exact (hP y).1 hy f hf
    have h2 := mem_zeroLocus_iff.1 hx f h1
    rwa [aeval_eq_eval] at h2

section Degree

variable [Fintype ι]

/-- The degree of an irreducible variety `V` of dimension `r` in the affine space of dimension `m`:
the supremum of the numbers `|V ∩ E|`, for the affine subspaces `E` of dimension `m - r` for which
`V ∩ E` is finite (Heintz, Def. 1). -/
noncomputable def irredDegree (V : Set (ι → K)) : ℕ∞ :=
  ⨆ (E : AffineSubspace K (ι → K))
    (_ : ringKrullDim (MvPolynomial ι K ⧸ vanishingIdeal K V) + (finrank K E.direction : ℕ) =
      (Fintype.card ι : ℕ))
    (_ : (V ∩ E).Finite), (V ∩ E).encard

omit [Fintype ι] in
theorem finite_minimalPrimes_vanishingIdeal [Finite ι] (V : Set (ι → K)) :
    (vanishingIdeal K V).minimalPrimes.Finite :=
  Ideal.finite_minimalPrimes_of_isNoetherianRing _ _

/-- The degree of a variety: the sum of the degrees of its irreducible components, which are the
zero sets of the minimal primes over its ideal. -/
noncomputable def varietyDegree (V : Set (ι → K)) : ℕ∞ :=
  ∑ P ∈ (finite_minimalPrimes_vanishingIdeal V).toFinset, irredDegree (zeroLocus K P)

/-- A point has degree `1`. -/
theorem irredDegree_singleton (x : ι → K) : irredDegree ({x} : Set (ι → K)) = 1 := by
  refine le_antisymm (iSup_le fun E => iSup_le fun _ => iSup_le fun _ => ?_) ?_
  · exact (Set.encard_le_encard Set.inter_subset_left).trans (Set.encard_singleton x).le
  · have h0 : ringKrullDim (MvPolynomial ι K ⧸ vanishingIdeal K ({x} : Set (ι → K))) = 0 := by
      let _ := Ideal.Quotient.field (vanishingIdeal K ({x} : Set (ι → K)))
      exact ringKrullDim_eq_zero_of_field _
    refine le_iSup_of_le ⊤ (le_iSup_of_le ?_ (le_iSup_of_le ?_ ?_))
    · rw [h0, zero_add, AffineSubspace.direction_top, finrank_top, finrank_fintype_fun_eq_card]
    · exact (Set.finite_singleton x).inter_of_left _
    · rw [AffineSubspace.top_coe, Set.inter_univ, Set.encard_singleton]

end Degree

end MvPolynomial

open MvPolynomial

/-- **Heintz's Proposition 3** (`thm:heintz`), a cited result used as a hypothesis: an irreducible
closed subvariety of affine space over an algebraically closed field is the set of common zeros of
polynomials of degree at most its degree. -/
def HeintzThm : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (ι : Type) [Fintype ι] (V : Set (ι → K)),
    IsIrreducibleVariety V → ∀ x, x ∈ V ↔
      ∀ f : MvPolynomial ι K, (f.totalDegree : ℕ∞) ≤ irredDegree V →
        (∀ y ∈ V, eval y f = 0) → eval x f = 0

/-- A variety of degree at most `B` is cut out by polynomials of degree at most `B`
(proof of Lemma 6.4). -/
theorem MvPolynomial.exists_eval_ne_zero_of_varietyDegree_le (hHeintz : HeintzThm) {K ι : Type}
    [Field K] [IsAlgClosed K] [Fintype ι] {V : Set (ι → K)} (hV : IsZariskiClosed V) {B : ℕ}
    (hB : varietyDegree V ≤ B) {x : ι → K} (hx : x ∉ V) :
    ∃ f : MvPolynomial ι K, f.totalDegree ≤ B ∧ (∀ y ∈ V, eval y f = 0) ∧ eval x f ≠ 0 := by
  classical
  set T := (finite_minimalPrimes_vanishingIdeal V).toFinset with hT
  have hprime : ∀ P ∈ T, P.IsPrime ∧ vanishingIdeal K V ≤ P := fun P hP =>
    ((Set.Finite.mem_toFinset _).1 hP).1
  have hmem : ∀ P ∈ T, ∃ f : MvPolynomial ι K, (f.totalDegree : ℕ∞) ≤ irredDegree (zeroLocus K P) ∧
      f ∈ P ∧ eval x f ≠ 0 := by
    intro P hP
    obtain ⟨hPp, hVP⟩ := hprime P hP
    have hid : vanishingIdeal K (zeroLocus K P) = P := IsPrime.vanishingIdeal_zeroLocus P
    have hirr : IsIrreducibleVariety (zeroLocus K P) :=
      ⟨by rw [IsZariskiClosed, hid], by rwa [hid]⟩
    have hxP : x ∉ zeroLocus K P := fun h => hx (hV ▸ zeroLocus_anti_mono hVP h)
    rw [hHeintz K ι _ hirr x] at hxP
    push Not at hxP
    obtain ⟨f, hf, hfP, hfx⟩ := hxP
    refine ⟨f, hf, ?_, hfx⟩
    rw [← hid]
    exact mem_vanishingIdeal_iff.2 fun y hy => by
      rw [aeval_eq_eval]
      exact hfP y hy
  choose! f hfdeg hfP hfx using hmem
  refine ⟨∏ P ∈ T, f P, ?_, fun y hy => ?_, ?_⟩
  · have h1 : ((∏ P ∈ T, f P).totalDegree : ℕ∞) ≤ B := by
      refine le_trans ?_ ((Finset.sum_le_sum hfdeg).trans hB)
      exact_mod_cast totalDegree_finsetProd T f
    exact_mod_cast h1
  · have h1 : ∏ P ∈ T, f P ∈ (vanishingIdeal K V).radical := by
      rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
      intro P hP
      have hPT : P ∈ T := (Set.Finite.mem_toFinset _).2 hP
      exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem f hPT) (hfP P hPT)
    obtain ⟨k, hk⟩ := h1
    have h2 := mem_vanishingIdeal_iff.1 hk y hy
    rw [aeval_eq_eval] at h2
    exact eq_zero_of_pow_eq_zero ((map_pow (eval y) _ k).symm.trans h2)
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 hfx
