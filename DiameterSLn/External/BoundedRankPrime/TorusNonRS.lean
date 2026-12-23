import DiameterSLn.External.BoundedRankPrime.TorusBound

/-!
# [BDH21] Corollary 5.6: non-regular-semisimple elements of a maximal torus

BDH. `L = AlgebraicClosure F`, `b` from `exists_units_conj_diagonal_of_isRegSS`; every
non-regular-semisimple element of `C(g)` lies in some `T'_{ac}`, `a ≠ c` (at most `N²` of them;
union bound). `N = 2`: the set is contained in `{±1}`.

Proof. Let `U⁻¹ g U = diag d` with `d` injective (`exists_units_conj_diagonal_of_isRegSS`) and
`b = U`. An `x ∈ C(g)` commutes with `g`, so `b⁻¹ x b = diag σ` (`conj_eq_diagonal_of_commute`);
since `χ_x = ∏ (X - σ_i)` over `F̄` and `x` is not regular semisimple (`χ_x` not separable,
`separable_map`), `σ` is not injective: `σ_a = σ_c` for some `a ≠ c`, i.e. `x ∈ T'_{ac}`
(`mem_subtorus`). For `N ≥ 3`: the union bound over the `N(N - 1) ≤ N²` pairs and Theorem 5.5'
(`ncard_pow_inter_subtorus_le`) for each. For `N = 2` (Theorem 5.5' needs `N ≥ 3`): both
diagonal entries are equal, so `x = s · 1` with `s² = det x = 1` (`eq_diagonal_const_of_card_two`),
at most `2` elements, and `2 ≤ 4 · toC₁ · |A^M|^{1/4} = torC₁ · …` once `A^t ∩ C(g) ∩ 𝔅 ≠ ∅`
(then `A ≠ ∅`, `|A^M| ≥ 1`, `toC₁ ≥ 1`).
-/

open scoped Pointwise

namespace BDH21

open BDH Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

namespace TorusNonRSAux

variable {F : Type} [Field F]

local notation "Lc" => AlgebraicClosure F

/-- A non-regular-semisimple element `x` of `C(g)` becomes, in an eigenbasis `U` of `g`, a
diagonal matrix with two equal diagonal entries. -/
theorem exists_conj_diag_eq {g : SpecialLinearGroup n F} {U : (Matrix n n Lc)ˣ} {d : n → Lc}
    (hd : Function.Injective d)
    (hU : (U⁻¹).val * (g : Matrix n n F).map (algebraMap F Lc) * U = diagonal d)
    {x : SpecialLinearGroup n F} (hx : x ∈ torusNonRegSS g) :
    ∃ a c, a ≠ c ∧
      (U⁻¹).val * (x : Matrix n n F).map (algebraMap F Lc) * U =
        diagonal ((U⁻¹).val * (x : Matrix n n F).map (algebraMap F Lc) * U).diag ∧
      ((U⁻¹).val * (x : Matrix n n F).map (algebraMap F Lc) * U) a a =
        ((U⁻¹).val * (x : Matrix n n F).map (algebraMap F Lc) * U) c c := by
  obtain ⟨hxT, hxR⟩ := hx
  have hc : (x : Matrix n n F) * g = g * x := by
    have := Subgroup.mem_centralizer_singleton_iff.1 hxT
    exact congrArg Subtype.val this
  have hconj := conj_eq_diagonal_of_commute hd hU (map_commute hc)
  set D := ((U⁻¹).val * (x : Matrix n n F).map (algebraMap F Lc) * U).diag
  have hnot : ¬ Function.Injective D := by
    intro hD
    apply hxR
    have h1 := (Polynomial.separable_prod_X_sub_C_iff (f := D)).2 hD
    rw [← charpoly_diagonal, ← hconj, Matrix.coe_units_inv, charpoly_units_conj',
      charpoly_map] at h1
    exact (Polynomial.separable_map _).1 h1
  simp only [Function.Injective, not_forall] at hnot
  obtain ⟨a, c, hac, hne⟩ := hnot
  exact ⟨a, c, hne, hconj, hac⟩

theorem toMat_slPt (x : SpecialLinearGroup n F) :
    toMat (slPt Lc x) = (x : Matrix n n F).map (algebraMap F Lc) := by
  simp [slPt, toMat_matPt, slMap, SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply]

theorem mem_subtorus {g : SpecialLinearGroup n F} {U : (Matrix n n Lc)ˣ} {d : n → Lc}
    (hd : Function.Injective d)
    (hU : (U⁻¹).val * (g : Matrix n n F).map (algebraMap F Lc) * U = diagonal d)
    {x : SpecialLinearGroup n F} (hx : x ∈ torusNonRegSS g) :
    ∃ p ∈ (Finset.univ : Finset n).offDiag, slPt Lc x ∈ subtorus U.val p.1 p.2 := by
  obtain ⟨a, c, hac, hdiag, heq⟩ := exists_conj_diag_eq hd hU hx
  refine ⟨(a, c), by simpa using hac, ?_, ?_, ?_⟩
  · change (toMat (slPt Lc x)).det = 1
    rw [toMat_slPt, ← RingHom.mapMatrix_apply, ← RingHom.map_det, x.2, map_one]
  · intro i j hij
    rw [toMat_slPt, ← Matrix.coe_units_inv, hdiag, diagonal_apply_ne _ hij]
  · rw [toMat_slPt, ← Matrix.coe_units_inv]
    exact heq

/-- `N = 2`: a non-regular-semisimple element of `C(g)` is a scalar matrix `s · 1`, `s² = 1`. -/
theorem eq_diagonal_const_of_card_two (hn : Fintype.card n = 2) {g : SpecialLinearGroup n F}
    {U : (Matrix n n Lc)ˣ} {d : n → Lc} (hd : Function.Injective d)
    (hU : (U⁻¹).val * (g : Matrix n n F).map (algebraMap F Lc) * U = diagonal d)
    {x : SpecialLinearGroup n F} (hx : x ∈ torusNonRegSS g) :
    ∃ s : F, s ^ 2 = 1 ∧ (x : Matrix n n F) = diagonal fun _ => s := by
  classical
  obtain ⟨a, c, hac, hdiag, heq⟩ := exists_conj_diag_eq hd hU hx
  set f := algebraMap F Lc
  set D := ((U⁻¹).val * (x : Matrix n n F).map f * U).diag
  have hall : ∀ i, i = a ∨ i = c := by
    intro i
    by_contra h
    push Not at h
    have h3 : ({a, c, i} : Finset n).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hac, h.1.symm]),
        Finset.card_pair (Ne.symm h.2)]
    have := Finset.card_le_univ ({a, c, i} : Finset n)
    omega
  have hconst : D = fun _ => D a := by
    funext i
    rcases hall i with rfl | rfl
    · rfl
    · exact heq.symm
  have hxL : (x : Matrix n n F).map f = diagonal fun _ => D a := by
    have h1 : (x : Matrix n n F).map f =
        U.val * ((U⁻¹).val * (x : Matrix n n F).map f * U) * (U⁻¹).val := by
      simp [mul_assoc]
    rw [h1, hdiag, hconst, ← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul,
      mul_one, Units.mul_inv, smul_one_eq_diagonal]
  have hentry : ∀ i j, (x : Matrix n n F) i j = if i = j then (x : Matrix n n F) a a else 0 := by
    intro i j
    apply f.injective
    have h1 := congrFun (congrFun hxL i) j
    have h2 := congrFun (congrFun hxL a) a
    simp only [Matrix.map_apply, diagonal_apply_eq] at h1 h2
    rw [h1, diagonal_apply]
    split_ifs <;> simp [h2]
  have hxd : (x : Matrix n n F) = diagonal fun _ => (x : Matrix n n F) a a := by
    ext i j
    rw [hentry i j, diagonal_apply]
  refine ⟨(x : Matrix n n F) a a, ?_, hxd⟩
  have := x.2
  rw [hxd, det_diagonal, Finset.prod_const, Finset.card_univ, hn] at this
  exact this

end TorusNonRSAux

open TorusNonRSAux in
/-- **Corollary 5.6** (BDH). Let `N ≥ 2`, `q > N⁷`, `N ≠ 0` in `F_q`, `A` a symmetric generating
set of `SL_N(F_q)`, `g` regular semisimple. For `t ≥ 1`: `|A^t ∩ C(g) ∩ 𝔅| ≤ N² toC₁ ·
|A^{(N+2)t + 2(N+1) toM}|^{1/(N+2)}`. -/
theorem ncard_pow_inter_torusNonRegSS_le {F : Type} [Field F] [Fintype F]
    (hn : 2 ≤ Fintype.card n) (hq : qMin (Fintype.card n) < Fintype.card F)
    (hchar : ((Fintype.card n : ℕ) : F) ≠ 0) {A : Set (SpecialLinearGroup n F)}
    (hA : IsSymmGen A) {g : SpecialLinearGroup n F} (hg : IsRegSS (g : Matrix n n F))
    {t : ℕ} (ht : 1 ≤ t) :
    ((A ^ t ∩ torusNonRegSS g).ncard : ℝ) ≤ torC₁ (Fintype.card n) *
      ((A ^ ((Fintype.card n + 2) * t + torB (Fintype.card n))).ncard : ℝ) ^
        ((1 : ℝ) / (Fintype.card n + 2)) := by
  classical
  set N := Fintype.card n with hN
  obtain ⟨U, d, hd, hU⟩ := exists_units_conj_diagonal_of_isRegSS hg
  set M := (N + 2) * t + torB N with hM
  set X : ℝ := ((A ^ M).ncard : ℝ) ^ ((1 : ℝ) / (N + 2)) with hXdef
  have hX0 : 0 ≤ X := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have htoC : 1 ≤ toC₁ N := by
    unfold toC₁
    apply Real.one_le_rpow _ (by positivity)
    have : 0 < (toM N + 1) ^ (N + 1) * toFib N := by
      unfold toFib; positivity
    exact_mod_cast this
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hn
  rcases (A ^ t ∩ torusNonRegSS g).eq_empty_or_nonempty with he | hne
  · rw [he, Set.ncard_empty, Nat.cast_zero]
    unfold torC₁
    exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) hX0
  rcases Nat.lt_or_ge N 3 with h2 | h3
  · -- `N = 2`: the set is contained in `{±1}`.
    have hn2 : N = 2 := by omega
    have hAne : A.Nonempty := by
      by_contra hA0
      rw [Set.not_nonempty_iff_eq_empty] at hA0
      obtain ⟨x, hx, -⟩ := hne
      rw [hA0, Set.empty_pow (by omega)] at hx
      exact hx
    have hX1 : 1 ≤ X := by
      apply Real.one_le_rpow _ (by positivity)
      have : 0 < (A ^ M).ncard := (Set.ncard_pos (Set.toFinite _)).2 (hAne.pow)
      exact_mod_cast this
    have hcard : (A ^ t ∩ torusNonRegSS g).ncard ≤ 2 := by
      have hni : Nonempty n := Fintype.card_pos_iff.1 (by omega)
      let a₀ : n := Classical.arbitrary n
      have hsc : ∀ x ∈ A ^ t ∩ torusNonRegSS g, (x : Matrix n n F) a₀ a₀ ^ 2 = 1 ∧
          (x : Matrix n n F) = diagonal fun _ => (x : Matrix n n F) a₀ a₀ := by
        intro x hx
        obtain ⟨s, hs, hxs⟩ := eq_diagonal_const_of_card_two hn2 hd hU hx.2
        have : (x : Matrix n n F) a₀ a₀ = s := by rw [hxs, diagonal_apply_eq]
        rw [this]
        exact ⟨hs, hxs⟩
      calc (A ^ t ∩ torusNonRegSS g).ncard ≤ ({1, -1} : Set F).ncard := by
            refine Set.ncard_le_ncard_of_injOn (fun x => (x : Matrix n n F) a₀ a₀) ?_ ?_
            · intro x hx
              rcases sq_eq_one_iff.1 (hsc x hx).1 with h | h <;> simp [h]
            · intro x hx y hy hxy
              apply Subtype.ext
              rw [(hsc x hx).2, (hsc y hy).2]
              simp only at hxy
              rw [hxy]
        _ ≤ 2 := by
            refine (Set.ncard_insert_le _ _).trans ?_
            rw [Set.ncard_singleton]
    have hc2 : ((A ^ t ∩ torusNonRegSS g).ncard : ℝ) ≤ 2 := by exact_mod_cast hcard
    have : (4 : ℝ) ≤ torC₁ N := by
      unfold torC₁
      have h4 : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      nlinarith
    nlinarith
  · -- `N ≥ 3`: union bound over the subtori `T'_{ac}`, `a ≠ c`, and Theorem 5.5'.
    set P := (Finset.univ : Finset n).offDiag
    set S : n × n → Set (SpecialLinearGroup n F) := fun p =>
      ptsIn (AlgebraicClosure F) (A ^ t) (subtorus U.val p.1 p.2)
    have hsub : A ^ t ∩ torusNonRegSS g ⊆ ⋃ p ∈ (P : Set (n × n)), S p := by
      intro x hx
      obtain ⟨p, hp, hxp⟩ := mem_subtorus hd hU hx.2
      exact Set.mem_biUnion (Finset.mem_coe.2 hp) ⟨hx.1, hxp⟩
    have hunion : (A ^ t ∩ torusNonRegSS g).ncard ≤ ∑ p ∈ P, (S p).ncard := by
      refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
      refine ((Set.toFinite (P : Set (n × n))).ncard_biUnion_le S).trans ?_
      rw [finsum_mem_coe_finset]
    have hdiag : ∀ i j, i ≠ j → ((U.val)⁻¹ *
        (slMap n F (AlgebraicClosure F) g : Matrix n n (AlgebraicClosure F)) * U.val) i j = 0 := by
      intro i j hij
      rw [← Matrix.coe_units_inv, slMap, SpecialLinearGroup.map_apply_coe,
        RingHom.mapMatrix_apply, hU, diagonal_apply_ne _ hij]
    have hbound : ∀ p ∈ P, ((S p).ncard : ℝ) ≤ toC₁ N * X := by
      intro p hp
      have hp' : p.1 ≠ p.2 := (Finset.mem_offDiag.1 hp).2.2
      exact ncard_pow_inter_subtorus_le h3 hq hchar hA hg U.isUnit hdiag hp' ht
    have hPcard : (P.card : ℝ) ≤ (N : ℝ) ^ 2 := by
      have : P.card ≤ N ^ 2 := by
        rw [Finset.offDiag_card, Finset.card_univ, ← hN, sq]
        exact Nat.sub_le _ _
      exact_mod_cast this
    calc ((A ^ t ∩ torusNonRegSS g).ncard : ℝ) ≤ ∑ p ∈ P, ((S p).ncard : ℝ) := by
          exact_mod_cast hunion
      _ ≤ ∑ _p ∈ P, toC₁ N * X := Finset.sum_le_sum hbound
      _ = P.card * (toC₁ N * X) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) ^ 2 * (toC₁ N * X) :=
          mul_le_mul_of_nonneg_right hPcard (mul_nonneg (by linarith) hX0)
      _ = torC₁ N * X := by unfold torC₁; ring

end BDH21
