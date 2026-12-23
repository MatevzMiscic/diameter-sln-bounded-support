import DiameterSLn.External.Statements.BoundedRankQ
import DiameterSLn.Paper.DiagSL
import DiameterSLn.Paper.DiamTransport
import DiameterSLn.Paper.ProjectiveLinear
import Mathlib.Algebra.Field.ZMod
import Mathlib.Basic.Real.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# The group `SL_N(F_{q'})` inside `SL_N(F̄_p)` (§6.4)

The fixed points `slFixed (Frob ^ e)` of a power of the Frobenius are `SL_N` over the fixed field
`F_{p^e}`, so that Theorem 6.10 for `SL_d(F_q)` applies to them.
-/

open Matrix Matrix.SpecialLinearGroup

namespace SlFixedQ

variable (p : ℕ) [Fact p.Prime] (e : ℕ)

/-- The fixed field of `Frob ^ e` in `F̄_p`. -/
noncomputable def fixedField : Subfield (AlgebraicClosure (ZMod p)) :=
  (iterateFrobenius (AlgebraicClosure (ZMod p)) p e).eqLocusField (RingHom.id _)

theorem mem_fixedField {x : AlgebraicClosure (ZMod p)} :
    x ∈ fixedField p e ↔ x ^ p ^ e = x := Iff.rfl

theorem finite_fixedField (he : 1 ≤ e) : Finite (fixedField p e) := by
  have hp := (Fact.out : p.Prime).one_lt
  have hq : 1 < p ^ e := Nat.one_lt_pow (by omega) hp
  have hne : (Polynomial.X ^ p ^ e - Polynomial.X :
      Polynomial (AlgebraicClosure (ZMod p))) ≠ 0 := by
    intro h
    have := congrArg (fun f => f.coeff (p ^ e)) h
    simp [Polynomial.coeff_X, hq.ne] at this
  have hfin := Polynomial.finite_setOfPred_isRoot hne
  have := hfin.to_subtype
  refine Finite.of_injective (fun x : fixedField p e => (⟨(x : AlgebraicClosure (ZMod p)), ?_⟩ :
    {x : AlgebraicClosure (ZMod p) | (Polynomial.X ^ p ^ e - Polynomial.X :
      Polynomial (AlgebraicClosure (ZMod p))).IsRoot x})) ?_
  · have := x.2
    simp [Polynomial.IsRoot, sub_eq_zero, (mem_fixedField p e).1 this]
  · intro a b h
    have h2 := congrArg Subtype.val h
    exact Subtype.ext h2


variable {n : Type} [Fintype n] [DecidableEq n]

/-- `SL_n` over the fixed field, as a subgroup of `SL_n(F̄_p)`. -/
noncomputable def incl : SpecialLinearGroup n (fixedField p e) →* SpecialLinearGroup n
    (AlgebraicClosure (ZMod p)) := SpecialLinearGroup.map (fixedField p e).subtype

theorem incl_injective : Function.Injective (incl p e (n := n)) := fun x y h => by
  ext i j
  have := congrArg (fun g => g.val i j) h
  exact this

theorem range_incl : (incl p e (n := n)).range =
    slFixed (n := n) (iterateFrobenius (AlgebraicClosure (ZMod p)) p e) := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    rw [mem_slFixed]
    ext i j
    simp only [Matrix.map_apply]
    exact (mem_fixedField p e).1 (x.val i j).2
  · intro hg
    rw [mem_slFixed] at hg
    have hent : ∀ i j, g.val i j ∈ fixedField p e := fun i j => by
      have := congrFun (congrFun hg i) j
      exact this
    let M : Matrix n n (fixedField p e) := Matrix.of fun i j => ⟨g.val i j, hent i j⟩
    have hM : M.map (fixedField p e).subtype = g.val := by
      ext i j
      rfl
    refine ⟨⟨M, ?_⟩, ?_⟩
    · apply (fixedField p e).subtype.injective
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hM, g.prop, map_one]
    · ext i j
      rfl


/-- `SL_n(F_{p^e})` is isomorphic to the fixed points of `Frob ^ e` in `SL_n(F̄_p)`. -/
noncomputable def mulEquivSlFixed : SpecialLinearGroup n (fixedField p e) ≃*
    slFixed (n := n) (iterateFrobenius (AlgebraicClosure (ZMod p)) p e) :=
  (MonoidHom.ofInjective (incl_injective p e (n := n))).trans
    (MulEquiv.subgroupCongr (range_incl p e))

/-- **Theorem 6.10 for the fixed points of `Frob ^ e` in `SL_d(F̄_p)`.** -/
theorem exists_diam_slFixed_le (hBR : BoundedRankSLThm) :
    ∃ c : ℝ, ∀ (n : Type) [Fintype n] [DecidableEq n], 2 ≤ Fintype.card n → ∀ (p : ℕ) [Fact p.Prime]
      (e : ℕ), 1 ≤ e → ∃ q' : ℕ, 2 ≤ q' ∧
      q' ≤ Nat.card (slFixed (n := n) (iterateFrobenius (AlgebraicClosure (ZMod p)) p e)) + 1 ∧
      ∀ T : Set (slFixed (n := n) (iterateFrobenius (AlgebraicClosure (ZMod p)) p e)), IsSymmGen T →
        (cayleyDiam _ T : ℝ) ≤ boundedRankBound c (Fintype.card n) q' := by
  obtain ⟨c, hc⟩ := hBR
  refine ⟨c, fun n _ _ hn p _ e he => ?_⟩
  have := finite_fixedField p e he
  have : Finite (SpecialLinearGroup n (fixedField p e)) := inferInstance
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card n)
  have hcard : Nat.card (fixedField p e) - 1 ≤
      Nat.card (slFixed (n := n) (iterateFrobenius (AlgebraicClosure (ZMod p)) p e)) := by
    rw [← Nat.card_congr (mulEquivSlFixed p e (n := n)).toEquiv, ← Nat.card_units]
    exact Nat.card_le_card_of_injective (diagSL (k := fixedField p e) hab)
      (diagSL_injective hab)
  refine ⟨Nat.card (fixedField p e), Nat.one_lt_iff_ne_zero_and_ne_one.2
    ⟨Nat.card_pos.ne', ?_⟩, by omega, fun T hT => ?_⟩
  · intro h
    have := Finite.one_lt_card (α := fixedField p e)
    omega
  · have h1 := hT.image_mulEquiv (mulEquivSlFixed p e (n := n)).symm
    have h2 := cayleyDiam_image_mulEquiv (mulEquivSlFixed p e (n := n)).symm T
    rw [← h2]
    exact hc n hn (fixedField p e) ((mulEquivSlFixed p e (n := n)).symm '' T) h1

end SlFixedQ
