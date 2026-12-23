import DiameterSLn.External.BoundedRankPrime.Growth
import DiameterSLn.External.BoundedRankPrime.Iteration
import DiameterSLn.External.Statements.BoundedRank
import DiameterSLn.External.BoundedRank.Growth.Main

/-!
# [BDH21] Main Theorem for `SL_N` over prime fields: `BoundedRankThm`

BDH Main Theorem (: `(2r)^{930r⁴} (log |G|)^{57r²}`), for `SL_N(F_p)`, with `c = 1000`.

* `p ≤ N⁷`: `diam ≤ |SL_N(F_p)| ≤ p^{N²} ≤ N^{7N²}`
  (`IsSymmGen.cayleyDiam_le_card`, `card_SL_le_pow_sq`).
* `p > N⁷`: Thm 6.4 for `A' = A^K`. Instead of `K = ⌈max cᵢ^{2/εᵢ}⌉` we take the explicit
  `K = N^{640 N⁴} ≥ max cᵢ^{2/εᵢ}` (`cᵢ ≤ N^{40N²}`, `2/εᵢ ≤ 16N²`). If `A^K ≠ G`, then
  `|A^K| ≥ K + 1` by `succ_le_ncard_pow`, hence `|A'| ≥ cᵢ^{2/εᵢ}` and `|A'| ≥ 2`; the
  iteration with `λ = growthLam N = 12 (N+2)²` (`m₁ ≤ (1 + ε/2)^λ` by Bernoulli,
  `log_growthM1_le`); `cayleyDiam_le_mul`.
  Sizes: `max m₁ ≤ 2(N+2)`, `max m₀ ≤ N^{6N²}`; `log₂ |G| ≤ N² log₂ p` and `λ ≤ 48 N²`, so
  `(log₂ |G|)^λ ≤ N^{96 N²} (log₂ p)^{48 N²}`; altogether
  `diam ≤ N^{640N⁴ + 110N²} (log₂ p)^{48N²} ≤ N^{1000 N⁴} (log₂ p)^{1000 N²}`.
-/

open scoped Pointwise

namespace BDH21

open BDH Matrix

/-! ### Sizes of the constants in `ℕ` -/

theorem escM_le {d D : ℕ} (hD : 1 ≤ D) : escM d D ≤ (d + 1) * D ^ (d + 1) := by
  unfold escM
  calc ∑ d' ∈ Finset.range (d + 1), D ^ (d - d' + 1)
      ≤ ∑ _d' ∈ Finset.range (d + 1), D ^ (d + 1) :=
        Finset.sum_le_sum fun d' _ => Nat.pow_le_pow_right hD (by omega)
    _ = (d + 1) * D ^ (d + 1) := by simp

theorem clM_le {N : ℕ} (hN : 2 ≤ N) : clM N ≤ N ^ (5 * N ^ 2) := by
  have h4 : 4 ≤ N ^ 2 := by nlinarith
  have hD1 : 1 ≤ clDegF N :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) (by omega))
  have hD : clDegF N ≤ N ^ 4 :=
    calc N ^ 2 * (N ^ 2 - 1) ≤ N ^ 2 * N ^ 2 := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = N ^ 4 := by ring
  have hs : N ^ 2 - 1 + 1 = N ^ 2 := by omega
  calc clM N ≤ (N ^ 2 - 1 + 1) * clDegF N ^ (N ^ 2 - 1 + 1) := escM_le hD1
    _ = N ^ 2 * clDegF N ^ (N ^ 2) := by rw [hs]
    _ ≤ N ^ 2 * (N ^ 4) ^ (N ^ 2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD _)
    _ = N ^ (2 + 4 * N ^ 2) := by rw [← pow_mul, ← pow_add]
    _ ≤ N ^ (5 * N ^ 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem escRS_le {N : ℕ} (hN : 2 ≤ N) : escRS N ≤ N ^ (4 * N ^ 2) := by
  have h4 : 4 ≤ N ^ 2 := by nlinarith
  have hD1 : 1 ≤ N * (2 * N - 1) := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hD : N * (2 * N - 1) ≤ N ^ 3 :=
    calc N * (2 * N - 1) ≤ N * N ^ 2 := Nat.mul_le_mul_left _ (by
          have : 2 * N ≤ N ^ 2 := by nlinarith
          omega)
      _ = N ^ 3 := by ring
  have hs : N ^ 2 - 1 + 1 = N ^ 2 := by omega
  calc escRS N ≤ (N ^ 2 - 1 + 1) * (N * (2 * N - 1)) ^ (N ^ 2 - 1 + 1) := escM_le hD1
    _ = N ^ 2 * (N * (2 * N - 1)) ^ (N ^ 2) := by rw [hs]
    _ ≤ N ^ 2 * (N ^ 3) ^ (N ^ 2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD _)
    _ = N ^ (2 + 3 * N ^ 2) := by rw [← pow_mul, ← pow_add]
    _ ≤ N ^ (4 * N ^ 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem one_le_clFib {N : ℕ} (hN : 2 ≤ N) : 1 ≤ clFib N :=
  Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (Nat.factorial_ne_zero _)))

theorem clFib_le {N : ℕ} (hN : 2 ≤ N) : clFib N ≤ N ^ (3 * N ^ 2) := by
  have h4 : 2 * N ≤ N ^ 2 := by nlinarith
  have hf : (N - 1).factorial ≤ N ^ N :=
    (Nat.factorial_le (Nat.sub_le N 1)).trans (Nat.factorial_le_pow N)
  calc N * (N - 1).factorial ^ (N + 1) ≤ N ^ 1 * (N ^ N) ^ (N + 1) := by
        rw [pow_one]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hf _)
    _ = N ^ (1 + N * (N + 1)) := by rw [← pow_mul, ← pow_add]
    _ ≤ N ^ (3 * N ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)

theorem toM_le {N : ℕ} (hN : 2 ≤ N) : toM N ≤ N ^ (3 * N ^ 2) := by
  have hb : N ^ 2 + 1 ≤ N ^ 3 := by nlinarith [pow_succ N 2]
  calc (N ^ 2 + 1) ^ (N * (N - 2)) ≤ (N ^ 3) ^ (N * (N - 2)) := Nat.pow_le_pow_left hb _
    _ ≤ (N ^ 3) ^ (N ^ 2) :=
        Nat.pow_le_pow_right (by positivity) (by rw [sq]; exact Nat.mul_le_mul_left _ (by omega))
    _ = N ^ (3 * N ^ 2) := by rw [← pow_mul]

theorem toFib_le {N : ℕ} (hN : 2 ≤ N) : toFib N ≤ N ^ (4 * N ^ 2) := by
  have h4 : 2 * N ≤ N ^ 2 := by nlinarith
  calc N ^ (N + 2) * (N + 2) ^ (N ^ 2) ≤ N ^ (N + 2) * (N ^ 2) ^ (N ^ 2) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = N ^ (N + 2 + 2 * N ^ 2) := by rw [← pow_mul, ← pow_add]
    _ ≤ N ^ (4 * N ^ 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem toriConst_le_pow {N : ℕ} (hN : 2 ≤ N) : toriConst N ≤ N ^ (2 * N ^ 2) := by
  have h4 : 2 * N ≤ N ^ 2 := by nlinarith
  calc 2 ^ (N - 1) * N ^ (N + 1) ≤ N ^ (N - 1) * N ^ (N + 1) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hN _)
    _ = N ^ (N - 1 + (N + 1)) := by rw [← pow_add]
    _ ≤ N ^ (2 * N ^ 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem growthM0_le {N : ℕ} (hN : 2 ≤ N) (i : Fin 3) : growthM0 N i ≤ N ^ (6 * N ^ 2) := by
  have h4 : 4 ≤ N ^ 2 := by nlinarith
  have hN3 : 2 * (N + 1) ≤ N ^ 3 := by nlinarith [pow_succ N 2]
  have hN4 : 16 ≤ N ^ 4 := by nlinarith [pow_succ N 3, pow_succ N 2]
  have h1 : 1 ≤ N ^ (5 * N ^ 2) := Nat.one_le_pow _ _ (by omega)
  have hRS : escRS N ≤ N ^ (5 * N ^ 2) :=
    (escRS_le hN).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hBb : growthBb N ≤ N ^ (6 * N ^ 2) :=
    calc 4 * clM N + 2 * escRS N + 4 ≤ 16 * N ^ (5 * N ^ 2) := by linarith [clM_le hN]
      _ ≤ N ^ 4 * N ^ (5 * N ^ 2) := Nat.mul_le_mul_right _ hN4
      _ = N ^ (4 + 5 * N ^ 2) := by rw [← pow_add]
      _ ≤ N ^ (6 * N ^ 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hB : torB N ≤ N ^ (6 * N ^ 2) :=
    calc 2 * (N + 1) * toM N ≤ N ^ 3 * N ^ (3 * N ^ 2) := Nat.mul_le_mul hN3 (toM_le hN)
      _ = N ^ (3 + 3 * N ^ 2) := by rw [← pow_add]
      _ ≤ N ^ (6 * N ^ 2) := Nat.pow_le_pow_right (by omega) (by omega)
  fin_cases i
  · exact hB
  · exact hBb
  · exact hBb

theorem growthM1_le {N : ℕ} (hN : 2 ≤ N) (i : Fin 3) :
    2 ≤ growthM1 N i ∧ growthM1 N i ≤ 2 * (N + 2) := by
  fin_cases i <;> simp [growthM1] <;> omega

/-! ### Sizes of the real constants -/

theorem clC₁_le {N : ℕ} (hN : 2 ≤ N) : clC₁ N ≤ (N : ℝ) ^ (9 * N ^ 2) := by
  have hF : (1 : ℝ) ≤ clFib N := by exact_mod_cast one_le_clFib hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h1 : (clFib N : ℝ) ^ ((1 : ℝ) / (N + 1)) ≤ clFib N := by
    calc _ ≤ (clFib N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hF (by rw [div_le_one (by positivity)]; linarith)
      _ = _ := Real.rpow_one _
  have hnat : (clM N + 1) * clFib N ≤ N ^ (9 * N ^ 2) :=
    calc (clM N + 1) * clFib N ≤ (2 * N ^ (5 * N ^ 2)) * N ^ (3 * N ^ 2) := by
          have := Nat.one_le_pow (5 * N ^ 2) N (by omega)
          exact Nat.mul_le_mul (by linarith [clM_le hN]) (clFib_le hN)
      _ ≤ (N ^ 1 * N ^ (5 * N ^ 2)) * N ^ (3 * N ^ 2) := by rw [pow_one]; gcongr
      _ = N ^ (1 + 5 * N ^ 2 + 3 * N ^ 2) := by rw [← pow_add, ← pow_add]
      _ ≤ N ^ (9 * N ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
  unfold clC₁
  calc ((clM N : ℝ) + 1) * (clFib N : ℝ) ^ ((1 : ℝ) / (N + 1))
      ≤ ((clM N : ℝ) + 1) * clFib N := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (((clM N + 1) * clFib N : ℕ) : ℝ) := by push_cast; ring
    _ ≤ ((N ^ (9 * N ^ 2) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = _ := by push_cast; ring

theorem toC₁_le {N : ℕ} (hN : 2 ≤ N) : toC₁ N ≤ (N : ℝ) ^ (8 * N ^ 2) := by
  set Z := (toM N + 1) * toFib N with hZ
  have hX : (toM N + 1) ^ (N + 1) * toFib N ≤ Z ^ (N + 2) := by
    rw [hZ, mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
      (Nat.le_self_pow (by omega) _)
  have hZle : Z ≤ N ^ (8 * N ^ 2) :=
    calc (toM N + 1) * toFib N ≤ (2 * N ^ (3 * N ^ 2)) * N ^ (4 * N ^ 2) := by
          have := Nat.one_le_pow (3 * N ^ 2) N (by omega)
          exact Nat.mul_le_mul (by linarith [toM_le hN]) (toFib_le hN)
      _ ≤ (N ^ 1 * N ^ (3 * N ^ 2)) * N ^ (4 * N ^ 2) := by rw [pow_one]; gcongr
      _ = N ^ (1 + 3 * N ^ 2 + 4 * N ^ 2) := by rw [← pow_add, ← pow_add]
      _ ≤ N ^ (8 * N ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
  unfold toC₁
  calc (((toM N + 1) ^ (N + 1) * toFib N : ℕ) : ℝ) ^ ((1 : ℝ) / (N + 2))
      ≤ ((Z ^ (N + 2) : ℕ) : ℝ) ^ ((1 : ℝ) / (N + 2)) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hX) (by positivity)
    _ = (Z : ℝ) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        rw [show ((N + 2 : ℕ) : ℝ) * (1 / ((N : ℝ) + 2)) = 1 by push_cast; field_simp]
        exact Real.rpow_one _
    _ ≤ ((N ^ (8 * N ^ 2) : ℕ) : ℝ) := by exact_mod_cast hZle
    _ = _ := by push_cast; ring

theorem growthC_le {N : ℕ} (hN : 2 ≤ N) (i : Fin 3) :
    0 ≤ growthC N i ∧ growthC N i ≤ (N : ℝ) ^ (40 * N ^ 2) := by
  have hc : 0 ≤ clC₁ N := by unfold clC₁; positivity
  have ht : 0 ≤ toC₁ N := by unfold toC₁; positivity
  have hcl := clC₁_le hN
  have hto := toC₁_le hN
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hab : 2 * clC₁ N * torC₁ N ≤ (N : ℝ) ^ (20 * N ^ 2) := by
    unfold torC₁
    calc 2 * clC₁ N * ((N : ℝ) ^ 2 * toC₁ N)
        ≤ (N : ℝ) * (N : ℝ) ^ (9 * N ^ 2) * ((N : ℝ) ^ 2 * (N : ℝ) ^ (8 * N ^ 2)) := by gcongr
      _ = (N : ℝ) ^ (1 + 9 * N ^ 2 + 2 + 8 * N ^ 2) := by ring
      _ ≤ _ := pow_le_pow_right₀ hN1 (by nlinarith)
  have hab0 : 0 ≤ 2 * clC₁ N * torC₁ N := by unfold torC₁; positivity
  have hκ : (toriConst N : ℝ) ≤ (N : ℝ) ^ (2 * N ^ 2) := by
    exact_mod_cast toriConst_le_pow hN
  have h3 : (3 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  fin_cases i
  · change 0 ≤ (2 * clC₁ N * torC₁ N) ^ 2 ∧ (2 * clC₁ N * torC₁ N) ^ 2 ≤ _
    refine ⟨by positivity, ?_⟩
    calc (2 * clC₁ N * torC₁ N) ^ 2 ≤ ((N : ℝ) ^ (20 * N ^ 2)) ^ 2 := by gcongr
      _ = _ := by rw [← pow_mul]; ring_nf
  · change 0 ≤ (2 * clC₁ N * torC₁ N) ^ 2 ∧ (2 * clC₁ N * torC₁ N) ^ 2 ≤ _
    refine ⟨by positivity, ?_⟩
    calc (2 * clC₁ N * torC₁ N) ^ 2 ≤ ((N : ℝ) ^ (20 * N ^ 2)) ^ 2 := by gcongr
      _ = _ := by rw [← pow_mul]; ring_nf
  · change 0 ≤ 3 * (toriConst N : ℝ) * clC₁ N ∧ 3 * (toriConst N : ℝ) * clC₁ N ≤ _
    refine ⟨by positivity, ?_⟩
    calc 3 * (toriConst N : ℝ) * clC₁ N
        ≤ (N : ℝ) ^ 2 * (N : ℝ) ^ (2 * N ^ 2) * (N : ℝ) ^ (9 * N ^ 2) := by gcongr
      _ = (N : ℝ) ^ (2 + 2 * N ^ 2 + 9 * N ^ 2) := by ring
      _ ≤ _ := pow_le_pow_right₀ hN1 (by nlinarith)

theorem growthEps_facts {N : ℕ} (hN : 2 ≤ N) (i : Fin 3) :
    0 < growthEps N i ∧ 2 / growthEps N i ≤ ((16 * N ^ 2 : ℕ) : ℝ) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  push_cast
  fin_cases i
  · change 0 < 1 / (6 * ((N : ℝ) + 2)) ∧ 2 / (1 / (6 * ((N : ℝ) + 2))) ≤ 16 * (N : ℝ) ^ 2
    rw [div_div_eq_mul_div, div_one]
    exact ⟨by positivity, by nlinarith⟩
  · change 0 < 1 / (2 * ((N : ℝ) + 2) ^ 2) ∧ 2 / (1 / (2 * ((N : ℝ) + 2) ^ 2)) ≤ 16 * (N : ℝ) ^ 2
    rw [div_div_eq_mul_div, div_one]
    exact ⟨by positivity, by nlinarith⟩
  · change 0 < 1 / (6 * ((N : ℝ) + 2)) ∧ 2 / (1 / (6 * ((N : ℝ) + 2))) ≤ 16 * (N : ℝ) ^ 2
    rw [div_div_eq_mul_div, div_one]
    exact ⟨by positivity, by nlinarith⟩

/-! ### The exponent `λ` -/

theorem two_pow_le_one_add_inv_pow (k M : ℕ) (hk : 0 < k) :
    (2 : ℝ) ^ M ≤ (1 + 1 / (k : ℝ)) ^ (k * M) := by
  rw [pow_mul]
  apply pow_le_pow_left₀ (by norm_num)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h := one_add_mul_le_pow (a := 1 / (k : ℝ)) (by
    have : 0 ≤ 1 / (k : ℝ) := by positivity
    linarith) k
  have he : (1 : ℝ) + k * (1 / k) = 2 := by field_simp; ring
  linarith

theorem log_le_lam {m k M Λ : ℕ} (hk : 0 < k) (hm : 0 < m) (hmM : m ≤ 2 ^ M) (hΛ : Λ = k * M)
    {x : ℝ} (hx : x = 1 / (k : ℝ)) : Real.log m ≤ (Λ : ℝ) * Real.log (1 + x) := by
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast hm)
  rw [hΛ, hx]
  calc (m : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast hmM
    _ ≤ _ := two_pow_le_one_add_inv_pow k M hk

theorem log_growthM1_le {N : ℕ} (hN : 2 ≤ N) (i : Fin 3) :
    Real.log (growthM1 N i) ≤ (growthLam N : ℝ) * Real.log (1 + growthEps N i / 2) := by
  have h2N : N < 2 ^ N := Nat.lt_two_pow_self
  have h4 : 4 ≤ 2 ^ N := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ N := Nat.pow_le_pow_right two_pos hN
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  fin_cases i
  · refine log_le_lam (k := 12 * (N + 2)) (M := N + 2) (by omega) (by simp [growthM1])
      ?_ (by simp [growthLam]; ring) ?_
    · change 2 * (N + 2) ≤ 2 ^ (N + 2); rw [pow_add]; omega
    · simp [growthEps]; field_simp; ring
  · refine log_le_lam (k := 4 * (N + 2) ^ 2) (M := 3) (by positivity) (by simp [growthM1])
      (by simp [growthM1]) (by simp [growthLam]; ring) ?_
    · simp [growthEps]; field_simp; ring
  · refine log_le_lam (k := 12 * (N + 2)) (M := N + 2) (by omega) (by simp [growthM1])
      ?_ (by simp [growthLam]; ring) ?_
    · change 8 ≤ 2 ^ (N + 2); rw [pow_add]; omega
    · simp [growthEps]; field_simp; ring

/-! ### The theorem -/

/-- The large-`p` case: `diam(A) ≤ N^{110 N²} (log₂ p)^{48 N²}` for `A = S^K`. -/
theorem cayleyDiam_pow_le {n : Type} [Fintype n] [DecidableEq n] (hn : 2 ≤ Fintype.card n)
    {p : ℕ} [Fact p.Prime] (hp : qMin (Fintype.card n) < p)
    {A : Set (SpecialLinearGroup n (ZMod p))} (hA : IsSymmGen A) {K : ℕ}
    (hK : (Fintype.card n : ℝ) ^ (640 * Fintype.card n ^ 4) ≤ K)
    (hAK : A = Set.univ ∨ K + 1 ≤ A.ncard) :
    (cayleyDiam (SpecialLinearGroup n (ZMod p)) A : ℝ) ≤
      (Fintype.card n : ℝ) ^ (110 * Fintype.card n ^ 2) *
        Real.logb 2 p ^ (48 * Fintype.card n ^ 2) := by
  set N := Fintype.card n with hNdef
  have hN : 2 ≤ N := hn
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hL : (1 : ℝ) ≤ Real.logb 2 p := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity), Real.rpow_one]
    exact_mod_cast hp2
  have hRHS1 : 1 ≤ (N : ℝ) ^ (110 * N ^ 2) * Real.logb 2 p ^ (48 * N ^ 2) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN1) (one_le_pow₀ hL)
  rcases hAK with hu | hcard
  · have h1 : cayleyDiam _ A ≤ 1 := cayleyDiam_le hA.one_mem (by rw [pow_one]; exact hu)
    calc (cayleyDiam _ A : ℝ) ≤ 1 := by exact_mod_cast h1
      _ ≤ _ := hRHS1
  have hNp : N < p := by
    have : N ≤ N ^ 7 := Nat.le_self_pow (by norm_num) N
    simp only [qMin] at hp
    omega
  have hchar : ((N : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  have hq : qMin N < Fintype.card (ZMod p) := by rw [ZMod.card]; exact hp
  have hK1 : (1 : ℝ) ≤ K := (one_le_pow₀ hN1).trans hK
  have hA2 : 2 ≤ A.ncard := by
    have : 1 ≤ K := by exact_mod_cast hK1
    omega
  have hAc : ∀ i, growthC N i ^ (2 / growthEps N i) ≤ (A.ncard : ℝ) := by
    intro i
    obtain ⟨hc0, hc⟩ := growthC_le hN i
    obtain ⟨he0, he⟩ := growthEps_facts hN i
    have hB1 : (1 : ℝ) ≤ (N : ℝ) ^ (40 * N ^ 2) := one_le_pow₀ hN1
    calc growthC N i ^ (2 / growthEps N i)
        ≤ ((N : ℝ) ^ (40 * N ^ 2)) ^ (2 / growthEps N i) :=
          Real.rpow_le_rpow hc0 hc (by positivity)
      _ ≤ ((N : ℝ) ^ (40 * N ^ 2)) ^ ((16 * N ^ 2 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hB1 he
      _ = (N : ℝ) ^ (640 * N ^ 4) := by rw [Real.rpow_natCast, ← pow_mul]; ring_nf
      _ ≤ K := hK
      _ ≤ (A.ncard : ℝ) := by exact_mod_cast (show K ≤ A.ncard by omega)
  have hit := cayleyDiam_le_of_growth_triples hA (growthC N) (growthEps N) (growthM1 N)
    (growthM0 N) (Λ := (growthLam N : ℝ)) (fun i => (growthEps_facts hN i).1)
    (fun i => (growthC_le hN i).1) (fun i => (growthM1_le hN i).1) (log_growthM1_le hN) hA2 hAc
    (fun l hl => growth hn hq hchar hA hl)
  -- the factors
  have hM1 : (Finset.univ.sup (growthM1 N) : ℕ) ≤ 2 * (N + 2) :=
    Finset.sup_le fun i _ => (growthM1_le hN i).2
  have hM0 : (Finset.univ.sup (growthM0 N) : ℕ) ≤ N ^ (6 * N ^ 2) :=
    Finset.sup_le fun i _ => growthM0_le hN i
  have hfac : 3 * (Finset.univ.sup (growthM1 N) : ℕ) * (1 + (Finset.univ.sup (growthM0 N) : ℕ)) ≤
      N ^ (6 + 6 * N ^ 2) := by
    have h5 : 3 * (2 * (N + 2)) ≤ N ^ 5 := by
      have h3 : 4 * N ≤ N ^ 3 := by nlinarith [pow_succ N 2]
      have : 4 * N ^ 3 ≤ N ^ 5 := by
        rw [show N ^ 5 = N ^ 2 * N ^ 3 by ring]
        exact Nat.mul_le_mul_right _ (by nlinarith)
      omega
    have h1 : 1 ≤ N ^ (6 * N ^ 2) := Nat.one_le_pow _ _ (by omega)
    calc 3 * (Finset.univ.sup (growthM1 N) : ℕ) * (1 + (Finset.univ.sup (growthM0 N) : ℕ))
        ≤ 3 * (2 * (N + 2)) * (1 + N ^ (6 * N ^ 2)) := by gcongr
      _ ≤ N ^ 5 * (N * N ^ (6 * N ^ 2)) := Nat.mul_le_mul h5 (by nlinarith)
      _ = N ^ (6 + 6 * N ^ 2) := by ring
  -- the logarithm
  have hG1 : 1 ≤ Nat.card (SpecialLinearGroup n (ZMod p)) := Nat.card_pos
  have hcardG : Nat.card (SpecialLinearGroup n (ZMod p)) ≤ p ^ (N ^ 2) := by
    have := card_SL_le_pow_sq (n := n) (F := ZMod p)
    rwa [Nat.card_zmod] at this
  have hlog0 : 0 ≤ Real.logb 2 (Nat.card (SpecialLinearGroup n (ZMod p))) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast hG1)
  have hlog : Real.logb 2 (Nat.card (SpecialLinearGroup n (ZMod p))) ≤
      (N : ℝ) ^ 2 * Real.logb 2 p := by
    calc Real.logb 2 (Nat.card (SpecialLinearGroup n (ZMod p)))
        ≤ Real.logb 2 ((p : ℝ) ^ (N ^ 2)) :=
          Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast hG1) (by exact_mod_cast hcardG)
      _ = _ := by rw [Real.logb_pow]; push_cast; ring
  have hΛ : growthLam N ≤ 48 * N ^ 2 := by
    simp only [growthLam]
    nlinarith
  have hlogΛ : Real.logb 2 (Nat.card (SpecialLinearGroup n (ZMod p))) ^ (growthLam N : ℝ) ≤
      (N : ℝ) ^ (96 * N ^ 2) * Real.logb 2 p ^ (48 * N ^ 2) := by
    rw [Real.rpow_natCast]
    calc Real.logb 2 (Nat.card (SpecialLinearGroup n (ZMod p))) ^ growthLam N
        ≤ ((N : ℝ) ^ 2 * Real.logb 2 p) ^ growthLam N := pow_le_pow_left₀ hlog0 hlog _
      _ = (N : ℝ) ^ (2 * growthLam N) * Real.logb 2 p ^ growthLam N := by
          rw [mul_pow, pow_mul]
      _ ≤ (N : ℝ) ^ (96 * N ^ 2) * Real.logb 2 p ^ (48 * N ^ 2) := by
          have h24' : N ^ 2 ≤ N ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
          exact mul_le_mul (pow_le_pow_right₀ hN1 (by omega)) (pow_le_pow_right₀ hL hΛ)
            (by positivity) (by positivity)
  calc (cayleyDiam _ A : ℝ)
      ≤ 3 * (Finset.univ.sup (growthM1 N) : ℕ) * (1 + (Finset.univ.sup (growthM0 N) : ℕ)) *
          Real.logb 2 (Nat.card (SpecialLinearGroup n (ZMod p))) ^ (growthLam N : ℝ) := hit
    _ ≤ (N : ℝ) ^ (6 + 6 * N ^ 2) *
          ((N : ℝ) ^ (96 * N ^ 2) * Real.logb 2 p ^ (48 * N ^ 2)) := by
        gcongr
        · exact_mod_cast hfac
    _ = (N : ℝ) ^ (6 + 6 * N ^ 2 + 96 * N ^ 2) * Real.logb 2 p ^ (48 * N ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN1 (by
          have : 4 ≤ N ^ 2 := by nlinarith
          omega)) (by positivity)

/-- **Main Theorem** of [BDH21] for `SL_N(F_p)` (BDH), in the form of the hypothesis
`BoundedRankThm` (Theorem 5.17 of the paper), with `c = 1000`. -/
theorem boundedRankThm : BoundedRankThm := by
  refine ⟨1000, ?_⟩
  intro n _ _ hn p _ hp S hS
  set N := Fintype.card n with hNdef
  have hN : 2 ≤ N := hn
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hL : (1 : ℝ) ≤ Real.logb 2 p := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity), Real.rpow_one]
    exact_mod_cast hp2
  have h24 : N ^ 2 ≤ N ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h4 : 4 ≤ N ^ 2 := by nlinarith
  have hRHS : (N : ℝ) ^ (1000 * N ^ 4) * Real.logb 2 p ^ (48 * N ^ 2) ≤
      (N : ℝ) ^ ((1000 : ℝ) * (N : ℝ) ^ 4) * Real.logb 2 p ^ ((1000 : ℝ) * (N : ℝ) ^ 2) := by
    rw [show (1000 : ℝ) * (N : ℝ) ^ 4 = ((1000 * N ^ 4 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast,
      show (1000 : ℝ) * (N : ℝ) ^ 2 = ((1000 * N ^ 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by omega)) (by positivity)
  refine le_trans ?_ hRHS
  by_cases hsmall : p ≤ N ^ 7
  · -- `p ≤ N⁷`: the trivial bound
    have h1 : cayleyDiam _ S ≤ N ^ (1000 * N ^ 4) :=
      calc cayleyDiam _ S ≤ Nat.card (SpecialLinearGroup n (ZMod p)) := hS.cayleyDiam_le_card
        _ ≤ Nat.card (ZMod p) ^ (N ^ 2) := card_SL_le_pow_sq
        _ = p ^ (N ^ 2) := by rw [Nat.card_zmod]
        _ ≤ (N ^ 7) ^ (N ^ 2) := Nat.pow_le_pow_left hsmall _
        _ = N ^ (7 * N ^ 2) := by rw [← pow_mul]
        _ ≤ N ^ (1000 * N ^ 4) := Nat.pow_le_pow_right (by omega) (by omega)
    calc (cayleyDiam _ S : ℝ) ≤ ((N ^ (1000 * N ^ 4) : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (N : ℝ) ^ (1000 * N ^ 4) * 1 := by push_cast; ring
      _ ≤ _ := by gcongr; exact one_le_pow₀ hL
  -- `p > N⁷`: pass to `S ^ K`
  push Not at hsmall
  set K : ℕ := N ^ (640 * N ^ 4) with hKdef
  have hK0 : K ≠ 0 := pow_ne_zero _ (by omega)
  have hA : IsSymmGen (S ^ K) := hS.pow hK0
  have hAK : S ^ K = Set.univ ∨ K + 1 ≤ (S ^ K).ncard := by
    by_cases hu : S ^ K = Set.univ
    · exact Or.inl hu
    · exact Or.inr (succ_le_ncard_pow hS K hu)
  have hdA := cayleyDiam_pow_le hn (p := p) hsmall hA (K := K) (by rw [hKdef]; push_cast; rfl) hAK
  calc (cayleyDiam _ S : ℝ) ≤ (K : ℝ) * cayleyDiam _ (S ^ K) := by
        exact_mod_cast cayleyDiam_le_mul hS hK0
    _ ≤ (K : ℝ) * ((N : ℝ) ^ (110 * N ^ 2) * Real.logb 2 p ^ (48 * N ^ 2)) := by gcongr
    _ = (N : ℝ) ^ (640 * N ^ 4 + 110 * N ^ 2) * Real.logb 2 p ^ (48 * N ^ 2) := by
        rw [hKdef]; push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN1 (by omega)) (by positivity)

end BDH21
