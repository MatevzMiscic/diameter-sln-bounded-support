import DiameterSLn.External.BoundedRankPrime.Defs

/-!
# [BDH21] Proposition 5.1: linear independence for the canonical subtorus

BDH, for `SL_N` = [Hel11, Lemma 5.12] with `i₀ = a`. `𝔱' = {diag σ : Σσ = 0, σ_a = σ_c}`; the
nilpotents are `Y₀ = Σ_{j≠a} E_{aj}` (`rowNil a`) and `Y_j = Σ_{i≠j} E_{ij}` (`colNil j`), `j ∈ n`:
`N + 1` of them.

Proof by comparing entries. With `D₀ = diag σ₀`, `D' = diag σ'`, `D_j = diag τ_j`:
`[Y₀, D'] = Σ_{k≠a} (σ'_k - σ'_a) E_{ak}` and `[Y_j, D_j] = Σ_{i≠j} (τ_{j,j} - τ_{j,i}) E_{ij}`
are off-diagonal, so the diagonal gives `σ₀ = 0`. Entry `(i, k)` with `i ∉ {a, k}` gives
`τ_{k,i} = τ_{k,k}`; with `τ_{k,a} = τ_{k,c}` (`c ≠ a`) the vector `τ_k` is constant, and
`Σ τ_k = 0`, `N ≠ 0` force `τ_k = 0`. Entry `(a, k)`, `k ≠ a`, then gives `σ'_k = σ'_a`, so
`σ' = 0` likewise.
-/

namespace BDH21

open BDH Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {K : Type} [Field K]

omit [DecidableEq n] in
/-- A vector with zero sum that is constant is zero, if `N ≠ 0` in `K`. -/
theorem eq_zero_of_const_of_sum (hchar : (Fintype.card n : K) ≠ 0) {σ : n → K}
    (hs : ∑ i, σ i = 0) {k : n} (hk : ∀ i, σ i = σ k) : σ = 0 := by
  have : (Fintype.card n : K) * σ k = 0 := by
    rw [← hs, Finset.sum_congr rfl fun i _ => hk i]
    simp
  have hk0 : σ k = 0 := (mul_eq_zero.mp this).resolve_left hchar
  funext i
  rw [hk i, hk0]
  rfl

/-- **Proposition 5.1** (BDH), for `SL_N`. If `a ≠ c` and `N ≠ 0` in `K`, the spaces `𝔱', [Y₀, 𝔱'],
[Y_j, 𝔱']` (`j ∈ n`) are linearly independent and each `D ↦ [Y, D]` is injective on `𝔱'`: a
vanishing sum `D₀ + [Y₀, D'] + Σ_j [Y_j, D_j]` with all terms' arguments in `𝔱'` is trivial. -/
theorem torusLie_indep (hchar : (Fintype.card n : K) ≠ 0) {a c : n} (hac : a ≠ c)
    {D₀ D' : Matrix n n K} {D : n → Matrix n n K} (h₀ : D₀ ∈ subtorusLie 1 a c)
    (h' : D' ∈ subtorusLie 1 a c) (hD : ∀ j, D j ∈ subtorusLie 1 a c)
    (hsum : D₀ + (rowNil a * D' - D' * rowNil a) +
      (∑ j, (colNil j * D j - D j * colNil j)) = 0) :
    D₀ = 0 ∧ D' = 0 ∧ ∀ j, D j = 0 := by
  obtain ⟨σ₀, -, -, rfl⟩ := h₀
  obtain ⟨σ', hs', -, rfl⟩ := h'
  choose τ hτs hτac hτ using hD
  simp only [inv_one, Matrix.mul_one, Matrix.one_mul] at hτ hsum ⊢
  simp only [hτ] at hsum ⊢
  -- the entries of the vanishing sum
  have key : ∀ i k, (if i = k then σ₀ i else 0) +
      (if i = a ∧ k ≠ a then σ' k - σ' a else 0) +
      (if i ≠ k then τ k k - τ k i else 0) = 0 := by
    intro i k
    have := congrFun₂ hsum i k
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, mul_diagonal, diagonal_mul,
      diagonal_apply, Matrix.zero_apply] at this
    convert this using 2
    · simp only [rowNil]
      by_cases hi : i = a <;> by_cases hk : k = a <;> simp [hi, hk]
    · rw [Finset.sum_eq_single k]
      · simp only [colNil, of_apply]
        by_cases hik : i = k <;> simp [hik]
      · intro j _ hj
        simp [colNil, Ne.symm hj]
      · simp
  -- τ_k = 0
  have hτ0 : ∀ k, τ k = 0 := by
    intro k
    have hne : ∀ i, i ≠ a → τ k i = τ k k := by
      intro i hia
      by_cases hik : i = k
      · rw [hik]
      have := key i k
      simp only [hik, hia, false_and, ite_false, ne_eq, not_false_eq_true, ite_true,
        zero_add] at this
      exact (sub_eq_zero.mp this).symm
    refine eq_zero_of_const_of_sum hchar (hτs k) (k := k) fun i => ?_
    by_cases hia : i = a
    · rw [hia, hτac k]
      exact hne c (Ne.symm hac)
    · exact hne i hia
  -- σ' = 0
  have hσ' : σ' = 0 := by
    refine eq_zero_of_const_of_sum hchar hs' (k := a) fun k => ?_
    by_cases hka : k = a
    · rw [hka]
    have := key a k
    simp only [Ne.symm hka, hka, true_and, ne_eq, not_false_eq_true, ite_true, ite_false,
      zero_add, hτ0, Pi.zero_apply, sub_self, add_zero] at this
    exact sub_eq_zero.mp this
  -- σ₀ = 0
  have hσ₀ : σ₀ = 0 := by
    funext i
    have := key i i
    simpa using this
  exact ⟨by rw [hσ₀]; exact diagonal_zero, by rw [hσ']; exact diagonal_zero, fun j => by
    rw [hτ0]; exact diagonal_zero⟩

end BDH21
