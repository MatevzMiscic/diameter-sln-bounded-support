import DiameterSLn.External.BoundedRank.Growth.ConjTori
import DiameterSLn.External.BoundedRank.Growth.MinDegree

/-!
# Large subsets of `SL_n(F_q)` (BDH, Proposition 5.5)

BDH cite Nikolov–Pyber (Cor. 1) and the minimal degree of a complex representation from
Tiep–Zalesskii. Here both are proved: the mixing bound of Gowers and Babai–Nikolov–Pyber by linear
algebra, and the elementary lower bound `(q - 1) / 2` for the dimension of a nontrivial complex
representation of `SL_n(F_q)`. The weaker bound changes the threshold from `3 q ^ (δ - r/3)` to `3 q
^ (δ - 1/3)`, which is enough for the growth theorem.
-/

open scoped Pointwise

namespace BDH

open Matrix

/-- `|SL_n(F_q)| ≤ q ^ (n² - 1)`, from the formula of `card_SL_mul`. -/
theorem card_SL_le_pow_sub_one {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    {F : Type} [Field F] [Finite F] :
    Nat.card (SpecialLinearGroup n F) ≤ Nat.card F ^ (Fintype.card n ^ 2 - 1) := by
  have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
  have h := card_SL_mul (n := n) (F := F)
  obtain ⟨M, hM⟩ : ∃ M, Fintype.card n = M + 1 :=
    ⟨Fintype.card n - 1, by have := Fintype.card_pos (α := n); omega⟩
  rw [hM] at h ⊢
  set q := Nat.card F
  rw [Fin.prod_univ_castSucc] at h
  have h1 : ∏ i : Fin M, (q ^ (M + 1) - q ^ (i.castSucc : ℕ)) ≤ (q ^ (M + 1)) ^ M := by
    calc _ ≤ ∏ _i : Fin M, q ^ (M + 1) := Finset.prod_le_prod' fun i _ => Nat.sub_le _ _
      _ = _ := by simp
  have h2 : q ^ (M + 1) - q ^ (Fin.last M : ℕ) = q ^ M * (q - 1) := by
    rw [Fin.val_last, pow_succ, Nat.mul_sub, mul_one]
  rw [h2] at h
  refine Nat.le_of_mul_le_mul_right (c := q - 1) ?_ (by omega)
  rw [h]
  calc _ ≤ (q ^ (M + 1)) ^ M * (q ^ M * (q - 1)) := Nat.mul_le_mul_right _ h1
    _ = q ^ ((M + 1) ^ 2 - 1) * (q - 1) := by
      rw [← mul_assoc, ← pow_mul, ← pow_add]
      congr 2
      have : (M + 1) ^ 2 = (M + 1) * M + M + 1 := by ring
      omega

/-- **Proposition 5.5** (BDH, `pr:np11`) for a finite group `G`, from the minimal degree bound
`(q - 1) / 2` and the size bound `|G| ≤ c q ^ (N² - 1)` with `2 c³ q < 27 (q - 1)`: a subset `A`
with `|A| ≥ 3 q ^ (N² - 1 - 1/3)` satisfies `A ^ 3 = G`. (For `SL_N(F_q)`: `c = 1`, `q ≥ 2`; for
`SU_N(q)`: `c = 2`, `q ≥ 3`.) -/
theorem pow_three_eq_univ_of_minDegreeGe {G : Type*} [Group G] [Fintype G] {N : ℕ} (hN : 1 ≤ N)
    {q c : ℝ} (hq : 2 ≤ q) (hc : 0 ≤ c) (hcq : 2 * c ^ 3 * q < 27 * (q - 1))
    (hmin : MinDegreeGe G ((q - 1) / 2))
    (hcard : (Nat.card G : ℝ) ≤ c * q ^ (N ^ 2 - 1)) (A : Set G)
    (hA : 3 * q ^ ((N : ℝ) ^ 2 - 1 - 1 / 3) ≤ (A.ncard : ℝ)) :
    A ^ 3 = Set.univ := by
  classical
  have hq0 : 0 < q := by linarith
  set P : ℝ := q ^ (N ^ 2 - 1) with hP
  have hP0 : 0 < P := by positivity
  rw [Nat.card_eq_fintype_card] at hcard
  have hN1 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hcube : (q ^ ((N : ℝ) ^ 2 - 1 - 1 / 3)) ^ 3 = P ^ 3 / q := by
    rw [← Real.rpow_natCast (q ^ ((N : ℝ) ^ 2 - 1 - 1 / 3)) 3, ← Real.rpow_mul hq0.le, hP,
      ← pow_mul, ← Real.rpow_natCast q, eq_div_iff hq0.ne', ← Real.rpow_add_one hq0.ne']
    congr 1
    push_cast [Nat.cast_sub hN1]
    ring
  set X := A.toFinset
  have hX : (A.ncard : ℝ) = X.card := by rw [Set.ncard_eq_toFinset_card']
  rw [hX] at hA
  have hA3 : 27 * (P ^ 3 / q) ≤ (X.card : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by positivity) hA 3
    rw [mul_pow, hcube] at this
    linarith
  have hlt : (Fintype.card G : ℝ) ^ 3 < (q - 1) / 2 * X.card * X.card * X.card := by
    have h1 : (Fintype.card G : ℝ) ^ 3 ≤ (c * P) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hcard 3
    have h2 : (c * P) ^ 3 < (q - 1) / 2 * (27 * (P ^ 3 / q)) := by
      rw [show (q - 1) / 2 * (27 * (P ^ 3 / q)) = P ^ 3 * (27 * (q - 1)) / (2 * q) by
        field_simp, lt_div_iff₀ (by positivity), mul_pow]
      have hP3 : 0 < P ^ 3 := by positivity
      nlinarith
    have h3 : (q - 1) / 2 * (27 * (P ^ 3 / q)) ≤ (q - 1) / 2 * (X.card : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left hA3 (by linarith)
    calc _ ≤ (c * P) ^ 3 := h1
      _ < _ := h2
      _ ≤ _ := h3
      _ = _ := by ring
  rw [Set.eq_univ_iff_forall]
  intro x
  have hx := mem_mul_mul_of_minDegreeGe (by linarith) hmin X X X hlt x
  have hx' : x ∈ ((X * X * X : Finset G) : Set _) := hx
  rw [Finset.coe_mul, Finset.coe_mul, Set.coe_toFinset] at hx'
  rwa [pow_succ, pow_two]

/-- **Proposition 5.5** (BDH, `pr:np11`), with threshold `3 q ^ (δ - 1/3)`: a subset `A` of
`SL_n(F_q)`, `n ≥ 2`, with `|A| ≥ 3 q ^ (n² - 1 - 1/3)` satisfies `A ^ 3 = SL_n(F_q)`. -/
theorem pow_three_eq_univ_of_card_ge {n : Type} [Fintype n] [DecidableEq n]
    (hn : 2 ≤ Fintype.card n) {F : Type} [Field F] [Finite F]
    (A : Set (SpecialLinearGroup n F))
    (hA : 3 * (Nat.card F : ℝ) ^ ((Fintype.card n : ℝ) ^ 2 - 1 - 1 / 3) ≤ (A.ncard : ℝ)) :
    A ^ 3 = Set.univ := by
  classical
  have := Fintype.ofFinite F
  have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  have hq2 : (2 : ℝ) ≤ Nat.card F := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card F)
  refine pow_three_eq_univ_of_minDegreeGe (by omega) hq2 zero_le_one (by linarith) ?_ ?_ A hA
  · rw [Nat.card_eq_fintype_card]
    exact minDegreeGe_specialLinearGroup
  · rw [one_mul]
    exact_mod_cast card_SL_le_pow_sub_one (n := n) (F := F)

end BDH
