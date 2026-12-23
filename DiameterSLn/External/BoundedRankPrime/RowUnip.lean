import DiameterSLn.External.BoundedRankPrime.Defs

/-!
# [BDH21] helper H4: the diagonal algebra and its row-unipotent conjugates span `gl_N`

With `Y_r = Σ_{j≠r} E_{rj}` (`rowNil r`): `Y_r² = 0`, `Y_r D Y_r = 0`, hence `Ad_{1+Y_r} D = D +
[Y_r, D]`, and `[Y_r, diag σ] = Σ_{j≠r} (σ_j - σ_r) E_{rj}`.

Explicit decomposition: for `M`, take `d r j = M r j` (`j ≠ r`), `d r r = 0`, and
`d₀ i = M i i - Σ_{r ≠ i} M r i`.
-/

namespace BDH21

open BDH Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {K : Type} [Field K]

omit [Fintype n] in
theorem rowNil_apply (r i j : n) :
    (rowNil r : Matrix n n K) i j = if i = r ∧ j ≠ r then 1 else 0 := rfl

theorem rowNil_mul_rowNil (r : n) : (rowNil r : Matrix n n K) * rowNil r = 0 := by
  ext i k
  simp only [mul_apply, rowNil_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j = r <;> simp [hj]

theorem rowNil_mul_diagonal_mul_rowNil (r : n) (σ : n → K) :
    (rowNil r : Matrix n n K) * diagonal σ * rowNil r = 0 := by
  ext i k
  rw [mul_apply]
  simp only [mul_diagonal, rowNil_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j = r <;> simp [hj]

theorem inv_one_add_rowNil (r : n) :
    (1 + rowNil r : Matrix n n K)⁻¹ = 1 - rowNil r := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, rowNil_mul_rowNil, Matrix.one_mul,
    Matrix.mul_one, Matrix.one_mul]
  abel

theorem det_one_add_rowNil (r : n) : (1 + rowNil r : Matrix n n K).det = 1 := by
  have h : (rowNil r : Matrix n n K) =
      replicateCol Unit (Pi.single r (1 : K)) *
        replicateRow Unit (fun j => if j ≠ r then (1 : K) else 0) := by
    ext i j
    simp only [rowNil_apply, mul_apply, replicateCol_apply, replicateRow_apply,
      Finset.univ_unique, Finset.sum_singleton, Pi.single_apply]
    by_cases hi : i = r <;> by_cases hj : j = r <;> simp [hi, hj]
  rw [h, det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, Pi.single_apply]

/-- The conjugate `Ad_{1+Y_r} (diag σ)` entrywise. -/
theorem conj_rowNil_diagonal_apply (r : n) (σ : n → K) (i j : n) :
    ((1 + rowNil r) * diagonal σ * (1 + rowNil r)⁻¹ : Matrix n n K) i j =
      (if i = j then σ i else 0) + (if i = r ∧ j ≠ r then σ j - σ r else 0) := by
  have h : (1 + rowNil r) * diagonal σ * (1 + rowNil r : Matrix n n K)⁻¹ =
      diagonal σ + (rowNil r * diagonal σ - diagonal σ * rowNil r) := by
    have h0 := rowNil_mul_diagonal_mul_rowNil r σ
    rw [inv_one_add_rowNil]
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, h0]
    abel
  rw [h]
  simp only [Matrix.add_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, rowNil_apply,
    diagonal_apply]
  by_cases hi : i = r
  · subst hi
    by_cases hj : j = i <;> simp [hj]
  · simp [hi]

/-- **H4**. The unipotents `u_r = 1 + Σ_{j≠r} E_{rj}` lie in `SL_N`, and
`𝔡 + Σ_r Ad_{u_r} 𝔡 = gl_N` for the diagonal matrices `𝔡` (every field). -/
theorem rowUnip_spec :
    (∀ r : n, (1 + rowNil r : Matrix n n K).det = 1) ∧
      ∀ M : Matrix n n K, ∃ (d₀ : n → K) (d : n → n → K),
        M = diagonal d₀ +
          ∑ r, (1 + rowNil r) * diagonal (d r) * (1 + rowNil r : Matrix n n K)⁻¹ := by
  refine ⟨det_one_add_rowNil, fun M => ?_⟩
  refine ⟨fun i => M i i - ∑ r, (if i = r then 0 else M r i),
    fun r j => if j = r then 0 else M r j, ?_⟩
  ext i j
  simp only [Matrix.add_apply, diagonal_apply, Matrix.sum_apply, conj_rowNil_diagonal_apply]
  rw [Finset.sum_add_distrib]
  by_cases hij : i = j
  · subst hij
    simp
  · simp only [hij, ite_false, zero_add, Finset.sum_const_zero]
    rw [Finset.sum_eq_single i]
    · simp [Ne.symm hij]
    · intro r _ hr
      simp [Ne.symm hr]
    · simp

end BDH21
