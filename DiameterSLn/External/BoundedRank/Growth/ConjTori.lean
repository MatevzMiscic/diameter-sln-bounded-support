import DiameterSLn.External.BoundedRank.Growth.RegSS

/-!
# Many conjugate tori (BDH, Lemma 5.1)

For a regular semisimple `g ∈ SL_N(F_q)` there are at least
`q ^ (N² - N) / (2 ^ (N - 1) N ^ (N + 1))` distinct tori `C(h g h⁻¹)`, `h ∈ SL_N(F_q)`.

Proof by counting:
* `|SL_N(F_q)| (q - 1) = |GL_N(F_q)| = ∏_{i < N} (q ^ N - q ^ i)`;
* the map `h ↦ h g h⁻¹` has fibres the cosets of `C(g)`, so `|SL_N(F_q)| ≤ |C(g)| |Cl(g)|`;
* the map `y ↦ C(y)` from `Cl(g)` onto the set of tori has fibres in `C(y) ∩ {χ_y = χ_g}`, of
  size at most `N ^ N`;
* `|C(g)| (q - 1) ≤ N (q ^ N - 1)`, and `2 (q ^ N - q ^ i) ≥ q ^ N` for `1 ≤ i ≤ N - 1`.
-/

open scoped Pointwise

namespace BDH

open Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {F : Type} [Field F]

/-- **Lemma B.** `|SL_N(F_q)| (q - 1) = |GL_N(F_q)| = ∏_{i < N} (q ^ N - q ^ i)`. -/
theorem card_SL_mul [Finite F] [Nonempty n] :
    Nat.card (SpecialLinearGroup n F) * (Nat.card F - 1) =
      ∏ i : Fin (Fintype.card n), (Nat.card F ^ Fintype.card n - Nat.card F ^ (i : ℕ)) := by
  classical
  have := Fintype.ofFinite F
  have hGL : Nat.card (GL n F) =
      ∏ i : Fin (Fintype.card n), (Nat.card F ^ Fintype.card n - Nat.card F ^ (i : ℕ)) := by
    rw [Nat.card_congr (Units.mapEquiv
      (Matrix.reindexAlgEquiv F F (Fintype.equivFin n)).toMulEquiv).toEquiv,
      Matrix.card_GL_field]
    simp only [Fintype.card_eq_nat_card]
  rw [← hGL, Nat.card_congr (SpecialLinearGroup.toGLKerEquiv (n := n) (R := F)).toEquiv,
    ← Nat.card_units F, ← (GeneralLinearGroup.det : GL n F →* Fˣ).ker.card_mul_index,
    Subgroup.index_ker, MonoidHom.range_eq_top.2 GeneralLinearGroup.det_surjective,
    Subgroup.card_top]

omit [Fintype n] [DecidableEq n] in
theorem charpoly_conj [Fintype n] [DecidableEq n] (h g : SpecialLinearGroup n F) :
    (h * g * h⁻¹).val.charpoly = g.val.charpoly := by
  have e : (h * g * h⁻¹).val = (h * g).val * (h⁻¹).val := rfl
  rw [e, charpoly_mul_comm]
  have e' : (h⁻¹).val * (h * g).val = (h⁻¹ * (h * g)).val := rfl
  rw [e', inv_mul_cancel_left]

/-- `|SL_N(F_q)| ≤ |C(g)| N ^ N |{C(h g h⁻¹)}|` for regular semisimple `g`. -/
theorem card_SL_le [Finite F] {g : SpecialLinearGroup n F} (hg : IsRegSS g.val) :
    Nat.card (SpecialLinearGroup n F) ≤
      Nat.card (torus g) * (Fintype.card n ^ Fintype.card n * (conjTori g).ncard) := by
  classical
  have := Fintype.ofFinite F
  set N := Fintype.card n
  let Ψ : SpecialLinearGroup n F → SpecialLinearGroup n F := fun h => h * g * h⁻¹
  let Y := (Finset.univ : Finset (SpecialLinearGroup n F)).image Ψ
  let T := (Finset.univ : Finset (SpecialLinearGroup n F)).image fun h => torus (h * g * h⁻¹)
  have hT : T.card = (conjTori g).ncard := by
    rw [← Set.ncard_coe_finset]
    simp [T, conjTori, Set.image_univ]
  have hTg : (Finset.univ.filter fun x => x ∈ torus g).card = Nat.card (torus g) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  -- the fibres of `h ↦ h g h⁻¹` are cosets of `C(g)`
  have h1 := Finset.card_le_mul_card_image_of_maps_to (s := Finset.univ) (t := Y) (f := Ψ)
    (fun h _ => Finset.mem_image_of_mem Ψ (Finset.mem_univ h)) (Nat.card (torus g)) (by
      intro y hy
      obtain ⟨h₀, -, rfl⟩ := Finset.mem_image.1 hy
      rw [← hTg]
      refine Finset.card_le_card_of_injOn (fun h => h₀⁻¹ * h) ?_ ?_
      · intro h hh
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Ψ] at hh
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, torus,
          Subgroup.mem_centralizer_singleton_iff]
        calc h₀⁻¹ * h * g = h₀⁻¹ * (h * g * h⁻¹) * h := by group
          _ = h₀⁻¹ * (h₀ * g * h₀⁻¹) * h := by rw [hh]
          _ = g * (h₀⁻¹ * h) := by group
      · intro a _ b _ hab
        exact mul_left_cancel hab)
  -- the fibres of `y ↦ C(y)` on the conjugacy class lie in `C(y) ∩ {χ = χ_g}`
  have h2 := Finset.card_le_mul_card_image_of_maps_to (s := Y) (t := T) (f := fun y => torus y)
    (by
      intro y hy
      obtain ⟨h, -, rfl⟩ := Finset.mem_image.1 hy
      exact Finset.mem_image_of_mem _ (Finset.mem_univ h)) (N ^ N) (by
      intro T' hT'
      obtain ⟨h₁, -, rfl⟩ := Finset.mem_image.1 hT'
      have hg₁ : IsRegSS (h₁ * g * h₁⁻¹).val := by
        unfold IsRegSS; rw [charpoly_conj]; exact hg
      refine le_trans ?_ (ncard_torus_inter_charpolyFibre_le hg₁ g.val.charpoly)
      rw [← Set.ncard_coe_finset]
      apply Set.ncard_le_ncard _ (Set.toFinite _)
      intro y hy
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Y, Finset.mem_image, Finset.mem_univ,
        true_and] at hy
      obtain ⟨⟨h, rfl⟩, hy⟩ := hy
      refine ⟨?_, charpoly_conj h g⟩
      rw [← hy]
      exact Subgroup.mem_centralizer_singleton_iff.2 rfl)
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h1
  rw [hT] at h2
  exact h1.trans (Nat.mul_le_mul_left _ h2)

/-- **Lemma 5.1** (BDH, `le:hth`) for `SL_n(F_q)`, by counting: a regular semisimple `g` has at
least `q ^ (n² - n) / (2 ^ (n - 1) n ^ (n + 1))` distinct tori `C(h g h⁻¹)`, `h ∈ SL_n(F_q)`. -/
theorem card_conjTori_ge [Finite F] (hn : 2 ≤ Fintype.card n) {g : SpecialLinearGroup n F}
    (hg : IsRegSS g.val) :
    Nat.card F ^ (Fintype.card n ^ 2 - Fintype.card n) ≤
      2 ^ (Fintype.card n - 1) * Fintype.card n ^ (Fintype.card n + 1) * (conjTori g).ncard := by
  have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  set N := Fintype.card n with hN
  set q := Nat.card F
  set c := (conjTori g).ncard
  have hq2 : 2 ≤ q := Finite.one_lt_card
  obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  -- `|SL| (q - 1) = (q ^ N - 1) P`
  set P := ∏ i : Fin M, (q ^ N - q ^ ((i : ℕ) + 1)) with hP
  have hSL : Nat.card (SpecialLinearGroup n F) * (q - 1) = (q ^ N - 1) * P := by
    rw [card_SL_mul]
    rw [← hN, hM, Fin.prod_univ_succ]
    simp [hP, hM, Fin.val_succ]
    rfl
  have hqN : 1 ≤ q ^ N - 1 := by
    have : q ≤ q ^ N := Nat.le_self_pow (by omega) q
    omega
  -- `P ≤ N ^ (N + 1) c`
  have hPle : P ≤ N ^ (N + 1) * c := by
    have h1 := card_SL_le hg
    have h2 := card_torus_mul_le_of_pos (by omega) hg
    have : (q ^ N - 1) * P ≤ (q ^ N - 1) * (N ^ (N + 1) * c) := by
      rw [← hSL]
      calc Nat.card (SpecialLinearGroup n F) * (q - 1)
          ≤ Nat.card (torus g) * (N ^ N * c) * (q - 1) := Nat.mul_le_mul_right _ h1
        _ = Nat.card (torus g) * (q - 1) * (N ^ N * c) := by ring
        _ ≤ N * (q ^ N - 1) * (N ^ N * c) := Nat.mul_le_mul_right _ h2
        _ = (q ^ N - 1) * (N ^ (N + 1) * c) := by ring
    exact Nat.le_of_mul_le_mul_left this (by omega)
  -- `q ^ (N² - N) ≤ 2 ^ (N - 1) P`
  have hP2 : q ^ (N ^ 2 - N) ≤ 2 ^ (N - 1) * P := by
    have hexp : N ^ 2 - N = N * M := by rw [hM]; ring_nf; omega
    have hNM : N - 1 = M := by omega
    rw [hexp, hNM, pow_mul, hP, ← Fin.prod_const, ← Fin.prod_const M 2, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro i _
    have hi : (i : ℕ) + 1 ≤ N - 1 := by omega
    have a1 : q ^ ((i : ℕ) + 1) ≤ q ^ (N - 1) := Nat.pow_le_pow_right (by omega) hi
    have a2 : q ^ N = q * q ^ (N - 1) := by rw [← pow_succ']; congr 1; omega
    have a3 : 2 * q ^ (N - 1) ≤ q ^ N := by rw [a2]; exact Nat.mul_le_mul_right _ hq2
    omega
  calc q ^ (N ^ 2 - N) ≤ 2 ^ (N - 1) * P := hP2
    _ ≤ 2 ^ (N - 1) * (N ^ (N + 1) * c) := Nat.mul_le_mul_left _ hPle
    _ = 2 ^ (N - 1) * N ^ (N + 1) * c := by ring

end BDH
