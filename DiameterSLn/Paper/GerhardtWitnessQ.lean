import DiameterSLn.Paper.GerhardtWitness
import DiameterSLn.Paper.StronglyFull
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The witness for strong fullness (§6.3, Lemma 6.8)

## Main results

* `exists_isWitness_isStronglyFull`: Lemma 6.8 (`lem:gerhardtwitnessq`).
-/

open Module MvPolynomial Matrix Matrix.SpecialLinearGroup

universe u

/-- A Zariski dense subgroup of `SL_N(F)` satisfies (F2′): `Ad` is Zariski continuous. -/
theorem isPolyAdDense_of_isZariskiDense {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    (o : ι) (B : ℕ) {H : Subgroup (SpecialLinearGroup ι F)} (hH : IsZariskiDense H) :
    IsPolyAdDense o B H := by
  intro f _ hf g
  have key : ∀ g : SpecialLinearGroup ι F,
      eval (fun p => g.val p.1 p.2) (pullPoly o f) = eval (adPoint o g) f := fun g => by
    rw [adPoint_eq]
    exact eval_pullPoly o f g.val
  rw [← key]
  exact hH _ (fun g' hg' => by rw [key]; exact hf g' hg') g

/-- **Lemma 6.8** (`lem:gerhardtwitnessq`). Let `F` be an uncountable algebraically closed field
of characteristic `p`, and let `h ∈ SL_N(F)` have support `s ≥ 1`, `N = 3 s`. Then some triple of
`SL_N(F)`-conjugates of `h` is strongly full (for any `B`, `K`). -/
theorem exists_isWitness_isStronglyFull (B K : ℕ) {p : ℕ} [Fact p.Prime] (F : Type) [Field F]
    [IsAlgClosed F] [Uncountable F] [CharP F p] {s : ℕ} (hs : 1 ≤ s) (o : Fin 3 × Fin s) {n : Type}
    [Fintype n] [DecidableEq n] (hn : Fintype.card n = 3 * s) {h : SpecialLinearGroup n F}
    (φ : RankFactorization ((toGLin h : End F (n → F)) - 1) s) :
    ∃ z, IsWitness (fun _ _ Γ => IsStronglyFull B K o Γ) φ z := by
  obtain ⟨z, hΓ, hdH⟩ := exists_isUnit_isZariskiDense p F hs hn φ
  refine ⟨z, hΓ, ?_, ?_⟩
  · exact (isPolyAdDense_map_iff o (algebraMap F (AlgebraicClosure F)) B _).2
      (isPolyAdDense_of_isZariskiDense o B hdH)
  · have hnt : Nontrivial (Fin 3 × Fin s) := by
      refine Fintype.one_lt_card_iff_nontrivial.1 ?_
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      omega
    have : Infinite (blockGroup (gram φ fun i => toGLin (z i))) := hdH.infinite
    rw [ENat.card_eq_top_of_infinite]
    exact ENat.natCast_lt_top _
