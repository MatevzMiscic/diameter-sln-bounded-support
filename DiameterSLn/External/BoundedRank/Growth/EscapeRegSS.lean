import DiameterSLn.External.BoundedRank.Growth.ExistsRegSS
import DiameterSLn.Paper.Escape

/-!
# Escape into the regular semisimple elements (BDH, Proposition 5.3)

A matrix `g` is regular semisimple iff `Res(χ_g, χ_g')` (Sylvester sizes `N`, `N - 1`) is nonzero.
This resultant is the value at the entries of `g` of the polynomial `discPoly`, the resultant of the
universal characteristic polynomial and its derivative, which has total degree at most `N (2N - 1)`:
it is the determinant of a `(2N - 1) × (2N - 1)` matrix whose entries are coefficients of the
universal characteristic polynomial (or multiples of them), of degree at most `N`. The escape lemma
`exists_mem_pow_eval_ne_zero`, applied to the action of `SL_n(F)` on `Mat_n(F)` by left
multiplication and to the vector `1`, together with the existence of a regular semisimple element
(`exists_isRegSS`), gives the result. No algebraic geometry is needed.
-/

open scoped Pointwise

namespace BDH

open Matrix Polynomial

variable {n : Type} [Fintype n] [DecidableEq n] {F : Type} [Field F]

section Degree

variable {σ : Type}

theorem totalDegree_det_le {k : Type} [Fintype k] [DecidableEq k]
    (M : Matrix k k (MvPolynomial σ F)) (D : ℕ) (h : ∀ i j, (M i j).totalDegree ≤ D) :
    (M.det).totalDegree ≤ Fintype.card k * D := by
  rw [det_apply']
  apply MvPolynomial.totalDegree_finsetSum_le
  intro τ _
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : (((Equiv.Perm.sign τ : ℤ) : MvPolynomial σ F)).totalDegree = 0 := by
    rw [show ((Equiv.Perm.sign τ : ℤ) : MvPolynomial σ F) =
      MvPolynomial.C ((Equiv.Perm.sign τ : ℤ) : F) from (map_intCast _ _).symm]
    exact MvPolynomial.totalDegree_C _
  rw [h1, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i, (M (τ i) i).totalDegree ≤ ∑ _i : k, D := Finset.sum_le_sum fun i _ => h _ _
    _ = Fintype.card k * D := by simp

theorem totalDegree_sylvester_le (f g : (MvPolynomial σ F)[X]) (m k D : ℕ)
    (hf : ∀ i, (f.coeff i).totalDegree ≤ D) (hg : ∀ i, (g.coeff i).totalDegree ≤ D)
    (i j : Fin (m + k)) : (sylvester f g m k i j).totalDegree ≤ D := by
  induction j using Fin.addCases with
  | left j₁ =>
    simp only [sylvester, of_apply, Fin.addCases_left]
    split_ifs
    · exact hg _
    · simp
  | right j₁ =>
    simp only [sylvester, of_apply, Fin.addCases_right]
    split_ifs
    · exact hf _
    · simp

end Degree

variable (n F) in
/-- The resultant of the universal characteristic polynomial of `N × N` matrices and of its
derivative, with Sylvester sizes `N` and `N - 1`: a polynomial in the `N²` entries. -/
noncomputable def discPoly : MvPolynomial (n × n) F :=
  (charpoly.univ F n).resultant (derivative (charpoly.univ F n)) (Fintype.card n)
    (Fintype.card n - 1)

theorem totalDegree_discPoly_le :
    (discPoly n F).totalDegree ≤ Fintype.card n * (2 * Fintype.card n - 1) := by
  set N := Fintype.card n
  have hU : ∀ k, ((charpoly.univ F n).coeff k).totalDegree ≤ N := by
    intro k
    by_cases hk : k ≤ N
    · exact (charpoly.univ_coeff_isHomogeneous F n k (N - k) (by omega)).totalDegree_le.trans
        (by omega)
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [charpoly.univ_natDegree]; omega)]
      simp
  have hU' : ∀ k, ((derivative (charpoly.univ F n)).coeff k).totalDegree ≤ N := by
    intro k
    rw [coeff_derivative]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have : ((k : MvPolynomial (n × n) F) + 1) = MvPolynomial.C ((k : F) + 1) := by simp
    rw [this, MvPolynomial.totalDegree_C, add_zero]
    exact hU _
  refine (totalDegree_det_le _ N fun i j => totalDegree_sylvester_le _ _ _ _ N hU hU' i j).trans ?_
  rw [Fintype.card_fin, show N + (N - 1) = 2 * N - 1 by omega, mul_comm]

theorem eval_discPoly (M : Matrix n n F) :
    MvPolynomial.eval (fun p : n × n => M p.1 p.2) (discPoly n F) =
      M.charpoly.resultant (derivative M.charpoly) (Fintype.card n) (Fintype.card n - 1) := by
  have hU : (charpoly.univ F n).map (MvPolynomial.eval fun p : n × n => M p.1 p.2) =
      M.charpoly := charpoly.univ_map_eval₂Hom n (RingHom.id F) _
  rw [discPoly, ← resultant_map_map, ← derivative_map, hU]

/-- A monic `χ` of degree `N` is separable iff `Res(χ, χ')`, with Sylvester sizes `N` and
`N - 1`, is nonzero. -/
theorem resultant_derivative_ne_zero_iff {χ : F[X]} (hm : χ.Monic) {N : ℕ} (hN : χ.natDegree = N) :
    χ.resultant (derivative χ) N (N - 1) ≠ 0 ↔ χ.Separable := by
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0
    obtain rfl : χ = 1 := eq_one_of_monic_natDegree_zero hm hN
    simp
  · have hd : (derivative χ).natDegree ≤ N - 1 := hN ▸ natDegree_derivative_le χ
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hd
    rw [hk, resultant_add_right_deg (k := k) (hg := le_rfl), ← hN, hm.coeff_natDegree, one_pow,
      one_mul, Ne, resultant_eq_zero_iff]
    simp [hm.ne_zero, Separable]

/-- `IsRegSS g` iff `discPoly` does not vanish at the entries of `g`. -/
theorem eval_discPoly_ne_zero_iff (M : Matrix n n F) :
    MvPolynomial.eval (fun p : n × n => M p.1 p.2) (discPoly n F) ≠ 0 ↔ IsRegSS M := by
  rw [eval_discPoly]
  exact resultant_derivative_ne_zero_iff (charpoly_monic M) (charpoly_natDegree_eq_dim M)

theorem stdBasis_repr_apply (M : Matrix n n F) (p : n × n) :
    (stdBasis F n n).repr M p = M p.1 p.2 := by
  simp [stdBasis]

variable (n F) in
/-- `SL_n(F)` acting on `Mat_n(F)` by left multiplication. -/
noncomputable def leftMulRep : Representation F (SpecialLinearGroup n F) (Matrix n n F) :=
  (Algebra.lmul F (Matrix n n F)).toMonoidHom.comp SpecialLinearGroup.coeMonoidHom

theorem leftMulRep_apply_one (x : SpecialLinearGroup n F) : leftMulRep n F x 1 = x.val := by
  simp [leftMulRep, SpecialLinearGroup.coeMonoidHom_apply]

theorem eval_repr_leftMulRep (x : SpecialLinearGroup n F) :
    MvPolynomial.eval ((stdBasis F n n).repr (leftMulRep n F x 1)) (discPoly n F) =
      MvPolynomial.eval (fun p : n × n => x.val p.1 p.2) (discPoly n F) := by
  have h : ⇑((stdBasis F n n).repr (leftMulRep n F x 1)) = fun p : n × n => x.val p.1 p.2 := by
    funext p
    rw [stdBasis_repr_apply, leftMulRep_apply_one]
  rw [h]

/-- **Proposition 5.3** (BDH, `pr:nonrs`) for a group `G` with a homomorphism
`ρ : G →* SL_n(F)` whose image contains a regular semisimple element: a symmetric generating set
of `G` reaches an element with regular semisimple image in a bounded number of steps. -/
theorem exists_mem_pow_isRegSS_G {G : Type*} [Group G] (ρ : G →* SpecialLinearGroup n F)
    {A : Set G} (hA : IsSymmGen A) (hreg : ∃ g : G, IsRegSS (ρ g).val) :
    ∃ k < (Fintype.card n ^ 2 + 1) ^ (Fintype.card n * (2 * Fintype.card n - 1)),
      ∃ g ∈ A ^ k, IsRegSS (ρ g).val := by
  obtain ⟨y, hy⟩ := hreg
  obtain ⟨m, hm, x, hx, hne⟩ := exists_mem_pow_eval_ne_zero (stdBasis F n n)
    ((leftMulRep n F).comp ρ) hA (1 : Matrix n n F) totalDegree_discPoly_le (y := y)
    (by
      rw [MonoidHom.comp_apply, eval_repr_leftMulRep, eval_discPoly_ne_zero_iff]
      exact hy)
  refine ⟨m, ?_, x, hx, ?_⟩
  · rwa [Module.finrank_matrix, Module.finrank_self, mul_one, ← sq] at hm
  · rwa [MonoidHom.comp_apply, eval_repr_leftMulRep, eval_discPoly_ne_zero_iff] at hne

/-- **Proposition 5.3** (BDH, `pr:nonrs`) for `SL_n(F_q)`: a symmetric generating set reaches a
regular semisimple element in a bounded number of steps. -/
theorem exists_mem_pow_isRegSS [Finite F] {A : Set (SpecialLinearGroup n F)} (hA : IsSymmGen A) :
    ∃ k < (Fintype.card n ^ 2 + 1) ^ (Fintype.card n * (2 * Fintype.card n - 1)),
      ∃ g ∈ A ^ k, IsRegSS g.val :=
  exists_mem_pow_isRegSS_G (MonoidHom.id _) hA exists_isRegSS

end BDH
