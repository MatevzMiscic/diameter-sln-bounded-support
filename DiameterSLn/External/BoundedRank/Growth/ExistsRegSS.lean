import DiameterSLn.External.BoundedRank.Growth.Defs

/-!
# Regular semisimple elements of `SL_n(F_q)` exist (BDH, Proposition 5.2)

Let `E / F_q` be the extension of degree `N`, `γ` a generator of `E^×` and `ζ = γ ^ (q - 1)`. Then
`ζ` has norm `N_{E/F_q}(γ) ^ (q - 1) = 1`, and `F_q(ζ) = E`: if `ζ` lay in a subfield with `q ^ d`
elements, `d < N`, then `q ^ N - 1 = ord γ` would divide `(q - 1)(q ^ d - 1) < q ^ N - 1`. The
matrix of multiplication by `ζ` in an `F_q`-basis of `E` has determinant `N(ζ) = 1` and
characteristic polynomial the minimal polynomial of `ζ`, which is separable because finite fields
are perfect. No restriction on `n` or `q`.
-/

open scoped Pointwise

namespace BDH

open Matrix Polynomial

variable {n : Type} [Fintype n] [DecidableEq n] {F : Type} [Field F]

/-- In an extension `E / F_q` of degree `N` there is an element of norm `1` whose minimal
polynomial has degree `N`. -/
theorem exists_norm_eq_one_natDegree_minpoly [Finite F] {E : Type} [Field E] [Algebra F E]
    [Finite E] {N : ℕ} (hN : Module.finrank F E = N) :
    ∃ ζ : E, Algebra.norm F ζ = 1 ∧ (minpoly F ζ).natDegree = N := by
  classical
  have := Fintype.ofFinite F
  have := Fintype.ofFinite E
  set q := Nat.card F with hq
  have hq2 : 2 ≤ q := Finite.one_lt_card
  have hE : Nat.card E = q ^ N := by rw [Module.natCard_eq_pow_finrank (K := F), hN]
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hord : orderOf γ = q ^ N - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hγ, Nat.card_units, hE]
  set ζ : E := ((γ ^ (q - 1) : Eˣ) : E) with hζ
  refine ⟨ζ, ?_, ?_⟩
  · -- `N(ζ) = N(γ) ^ (q - 1) = 1`
    rw [hζ, Units.val_pow_eq_pow_val, map_pow]
    have h0 : Algebra.norm F (γ : E) ≠ 0 := Algebra.norm_ne_zero_iff.2 γ.ne_zero
    have := FiniteField.pow_card_sub_one_eq_one _ h0
    rwa [Fintype.card_eq_nat_card] at this
  · apply le_antisymm (hN ▸ minpoly.natDegree_le ζ)
    by_contra! hlt
    -- `ζ` lies in the subfield `F(ζ)` with `q ^ d` elements, `d < N`
    set K := IntermediateField.adjoin F ({ζ} : Set E)
    have hint : IsIntegral F ζ := .of_finite F ζ
    have hd : Module.finrank F K = (minpoly F ζ).natDegree := IntermediateField.adjoin.finrank hint
    set d := (minpoly F ζ).natDegree
    have hd1 : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
    have := Fintype.ofFinite K
    have hK : Fintype.card K = q ^ d := by
      rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := F), hd]
    have hζK : (⟨ζ, IntermediateField.mem_adjoin_simple_self F ζ⟩ : K) ≠ 0 := by
      intro h
      have : ζ = 0 := congrArg Subtype.val h
      exact (γ ^ (q - 1)).ne_zero this
    have hpow := FiniteField.pow_card_sub_one_eq_one _ hζK
    rw [hK] at hpow
    have hpow' : γ ^ ((q - 1) * (q ^ d - 1)) = 1 := by
      ext
      rw [pow_mul, Units.val_pow_eq_pow_val, Units.val_one]
      exact congrArg Subtype.val hpow
    have hdvd := orderOf_dvd_of_pow_eq_one hpow'
    rw [hord] at hdvd
    have hpos : 0 < (q - 1) * (q ^ d - 1) := by
      apply Nat.mul_pos (by omega)
      have : 2 ≤ q ^ d := le_trans hq2 (Nat.le_self_pow (by omega) q)
      omega
    have hle := Nat.le_of_dvd hpos hdvd
    -- but `(q - 1)(q ^ d - 1) < q ^ N - 1`
    have hdN : q ^ d ≤ q ^ (N - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hqN : q ^ N = q * q ^ (N - 1) := by rw [← pow_succ']; congr 1; omega
    have h1 : 1 ≤ q ^ d := Nat.one_le_pow _ _ (by omega)
    rw [hqN] at hle
    zify [h1, (by omega : 1 ≤ q), (by nlinarith : 1 ≤ q * q ^ (N - 1))] at hle
    have : (q : ℤ) ^ d ≤ (q : ℤ) ^ (N - 1) := by exact_mod_cast hdN
    nlinarith

/-- **Proposition 5.2** (BDH, `pr:existrs`) for `SL_n(F_q)`: there is a regular semisimple
element, for every `n` and every `q`. -/
theorem exists_isRegSS [Finite F] : ∃ g : SpecialLinearGroup n F, IsRegSS g.val := by
  classical
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨1, by simp [IsRegSS, charpoly_isEmpty]⟩
  obtain ⟨p, hchar⟩ := CharP.exists F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  set N := Fintype.card n
  have : NeZero N := ⟨Fintype.card_ne_zero⟩
  let E := FiniteField.Extension F p N
  have hEN : Module.finrank F E = N := FiniteField.finrank_extension F p N
  obtain ⟨ζ, hnorm, hdeg⟩ := exists_norm_eq_one_natDegree_minpoly hEN
  let b : Module.Basis n F E := (Module.finBasisOfFinrankEq F E hEN).reindex (Fintype.equivFin n).symm
  let M := Algebra.leftMulMatrix b ζ
  have hdet : M.det = 1 := by rw [← Algebra.norm_eq_matrix_det b]; exact hnorm
  refine ⟨⟨M, hdet⟩, ?_⟩
  have hcp : M.charpoly = minpoly F ζ := by
    have hdvd : minpoly F ζ ∣ M.charpoly := by
      apply minpoly.dvd
      apply Algebra.leftMulMatrix_injective b
      rw [map_zero, ← Polynomial.aeval_algHom_apply, aeval_self_charpoly]
    exact eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (.of_finite F ζ)) (charpoly_monic M)
      hdvd (by rw [charpoly_natDegree_eq_dim, hdeg])
  show M.charpoly.Separable
  rw [hcp]
  exact Algebra.IsSeparable.isSeparable F ζ

end BDH
