import DiameterSLn.External.BoundedRankPrime.ClBound
import DiameterSLn.External.BoundedRankPrime.TorusNonRS
import DiameterSLn.External.BoundedRankPrime.NonRS
import DiameterSLn.External.BoundedRankPrime.LargeSets
import DiameterSLn.External.BoundedRank.Growth.ConjTori
import DiameterSLn.External.BoundedRank.Growth.Growth

/-!
# [BDH21] Theorem 6.4: growth

BDH, for `SL_N` (`r = N - 1`, `ℓ = N + 1`, `dim G = N² - 1`). Inputs: Thm 4.4 (`|A^t ∩ Cl(g')| ≤ C₁
|A^{4 clM + 2t}|^{1 - 1/ℓ}`), Cor 5.6 (`|A^t ∩ C(g') ∩ 𝔅| ≤ C₁' |A^{(N+2)t + torB}|^{1/(ℓ+1)}`),
Prop 6.2 (`k = escRS N`), Prop 6.3 (threshold `(4/3) q^{dim G - r/3}`), Lemma 6.1 =
`BDH.card_conjTori_ge` (`q^{N² - N} ≤ κ · #tori`, `κ = toriConst N`, D8).

Proof, with `k' = max(k, 2l) ≤ k + 2l`:
* Case 1: `|A^l| ≤ C₁C₁' x^{1-1/ℓ} y^{1/(ℓ+1)}`, `x = |A^{8l + Bb}|` (as `4 clM + 2(k' + 2l + 2) ≤
  8l + Bb`), `y = |A^{2(N+2)l + torB}|`. Refinement (1) `x ≤ y^{1-1/(6ℓ)}` gives
  exponent `1 + η₁`, `η₁ = (ℓ²+6ℓ-1)/(6ℓ²(ℓ+1)) ≥ 1/(6(N+2))` (triple (a)); refinement (2) gives `η₂
  = (5ℓ-1)/(ℓ(ℓ+1)(6ℓ-1)) ≥ 1/(2(N+2)²)` (triple (b)); the constant `(C₁C₁')^{1+η} ≤ (2C₁C₁')²`.
* Case 2, (6.14) holds: as Case 1 with `2C₁C₁'`.
* Case 2, (6.14) fails (6.17): `x^{2-1/ℓ} ≥ q^{N²-N} |A^l| / (2κC₁)` and `|A^l| < (4/3) q^{dim G -
  r/3}`, i.e. `q^{N² - N} > ((3/4)|A^l|)^{3N/(3N+2)}`; this gives the exponent `1 + N/((3N+2)(2N+1))
  ≥ 1 + 1/(6(N+2))` and the constant `3κC₁` (triple (c)).
-/

open scoped Pointwise

namespace BDH21

open BDH Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

namespace GrowthAux

/-! ### Numerical lemmas -/

/-- Refinement (1) of Case 1: `α (1 - 1/(6ℓ)) + 1/(ℓ+1) ≤ 1 - 1/(6(N+2))`. -/
theorem exponent_a {N : ℝ} (hN : 2 ≤ N) :
    N / (N + 1) * (1 - 1 / (6 * (N + 1))) + 1 / (N + 2) ≤ 1 - 1 / (6 * (N + 2)) := by
  have h1 : 0 < N + 1 := by linarith
  have h2 : 0 < N + 2 := by linarith
  rw [← sub_nonneg]
  have e : 1 - 1 / (6 * (N + 2)) - (N / (N + 1) * (1 - 1 / (6 * (N + 1))) + 1 / (N + 2)) =
      (6 * N + 5) / (6 * (N + 1) ^ 2 * (N + 2)) := by
    field_simp; ring
  rw [e]; positivity

/-- Refinement (2) of Case 1: `α + (1/(ℓ+1)) / (1 - 1/(6ℓ)) ≤ 1 - 1/(2(N+2)²)`. -/
theorem exponent_b {N : ℝ} (hN : 2 ≤ N) :
    N / (N + 1) + 1 / (N + 2) / (1 - 1 / (6 * (N + 1))) ≤ 1 - 1 / (2 * (N + 2) ^ 2) := by
  have h1 : 0 < N + 1 := by linarith
  have h2 : 0 < N + 2 := by linarith
  have h3 : 0 < 6 * N + 5 := by linarith
  have e0 : 1 - 1 / (6 * (N + 1)) = (6 * N + 5) / (6 * (N + 1)) := by field_simp; ring
  rw [e0, ← sub_nonneg]
  have e : 1 - 1 / (2 * (N + 2) ^ 2) -
      (N / (N + 1) + 1 / (N + 2) / ((6 * N + 5) / (6 * (N + 1)))) =
      (4 * N ^ 2 + 17 * N + 11) / (2 * (N + 1) * (N + 2) ^ 2 * (6 * N + 5)) := by
    field_simp; ring
  rw [e]; positivity

/-- Case 2, (6.17): with `γ = 3N/(3N+2)` and `ρ = (1 + 1/(6(N+2)))/(1 + γ)`, `(1 + α) ρ ≤ 1`. -/
theorem exponent_c {N : ℝ} (hN : 2 ≤ N) :
    (1 + N / (N + 1)) * ((1 + 1 / (6 * (N + 2))) / (1 + 3 * N / (3 * N + 2))) ≤ 1 := by
  have h1 : 0 < N + 1 := by linarith
  have h2 : 0 < N + 2 := by linarith
  have h3 : 0 < 3 * N + 2 := by linarith
  rw [← sub_nonneg]
  have e : 1 - (1 + N / (N + 1)) * ((1 + 1 / (6 * (N + 2))) / (1 + 3 * N / (3 * N + 2))) =
      (5 * N - 2) / (6 * (N + 1) * (N + 2) * (6 * N + 2)) := by
    field_simp; ring
  rw [e]
  have : 0 ≤ 5 * N - 2 := by linarith
  positivity

/-- The exponent of Prop 6.3 times `γ = 3N/(3N+2)` is `N² - N`. -/
theorem exponent_large {N : ℝ} (hN : 2 ≤ N) :
    (N ^ 2 - 1 - (N - 1) / 3) * (3 * N / (3 * N + 2)) = N ^ 2 - N := by
  have h3 : 0 < 3 * N + 2 := by linarith
  field_simp; ring

/-! ### The constants -/

theorem one_le_clC₁ {N : ℕ} (hN : 2 ≤ N) : 1 ≤ clC₁ N := by
  have hF : (1 : ℝ) ≤ clFib N := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (Nat.factorial_ne_zero _)))
  have h1 : (1 : ℝ) ≤ (clFib N : ℝ) ^ ((1 : ℝ) / (N + 1)) :=
    Real.one_le_rpow hF (by positivity)
  unfold clC₁
  have : (1 : ℝ) ≤ (clM N : ℝ) + 1 := by have := (clM N).cast_nonneg (α := ℝ); linarith
  nlinarith

theorem one_le_torC₁ {N : ℕ} (hN : 2 ≤ N) : 1 ≤ torC₁ N := by
  have hb : 1 ≤ (toM N + 1) ^ (N + 1) * toFib N :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ (by omega))
      (Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (pow_ne_zero _ (by omega))))
  have h1 : (1 : ℝ) ≤ toC₁ N := by
    unfold toC₁
    exact Real.one_le_rpow (by exact_mod_cast hb) (by positivity)
  have h2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  unfold torC₁
  nlinarith

/-! ### The two endings of the proof -/

/-- Refinements (1) and (2) of Case 1 (BDH): from `L ≤ C x^α y^{1/(ℓ+1)}`, `α = N/(N+1)`, either
`L^{1 + 1/(6(N+2))} ≤ C² y` or `L^{1 + 1/(2(N+2)²)} ≤ C² x`. -/
theorem case_ab {N L x y C : ℝ} (hN : 2 ≤ N) (hL : 0 ≤ L) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y)
    (hC : 1 ≤ C) (h : L ≤ C * x ^ (N / (N + 1)) * y ^ (1 / (N + 2))) :
    L ^ (1 + 1 / (6 * (N + 2))) ≤ C ^ 2 * y ∨ L ^ (1 + 1 / (2 * (N + 2) ^ 2)) ≤ C ^ 2 * x := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hα0 : 0 ≤ N / (N + 1) := div_nonneg (by linarith) (by linarith)
  have hβ0 : 0 ≤ 1 / (N + 2) := div_nonneg (by norm_num) (by linarith)
  set θ : ℝ := 1 - 1 / (6 * (N + 1)) with hθ
  have hθ0 : 0 < θ := by
    rw [hθ, sub_pos, div_lt_one (by linarith)]; linarith
  have hC0 : 0 ≤ C := by linarith
  by_cases hxy : x ≤ y ^ θ
  · left
    refine rpow_le_sq_mul hL hy1 hC (by positivity) ?_ (exponent_a hN) (h.trans ?_)
    · rw [div_le_one (by linarith)]; linarith
    · have hxa : x ^ (N / (N + 1)) ≤ y ^ (N / (N + 1) * θ) := by
        calc x ^ (N / (N + 1)) ≤ (y ^ θ) ^ (N / (N + 1)) := Real.rpow_le_rpow hx0.le hxy hα0
          _ = y ^ (N / (N + 1) * θ) := by rw [← Real.rpow_mul hy0.le, mul_comm]
      calc C * x ^ (N / (N + 1)) * y ^ (1 / (N + 2))
          ≤ C * y ^ (N / (N + 1) * θ) * y ^ (1 / (N + 2)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxa hC0) (by positivity)
        _ = C * y ^ (N / (N + 1) * θ + 1 / (N + 2)) := by rw [Real.rpow_add hy0]; ring
  · right
    push Not at hxy
    have hyx : y ≤ x ^ (1 / θ) := by
      calc y = (y ^ θ) ^ (1 / θ) := by
            rw [← Real.rpow_mul hy0.le, mul_one_div_cancel hθ0.ne', Real.rpow_one]
        _ ≤ x ^ (1 / θ) := Real.rpow_le_rpow (by positivity) hxy.le (by positivity)
    refine rpow_le_sq_mul hL hx1 hC (by positivity) ?_ (exponent_b hN) (h.trans ?_)
    · rw [div_le_one (by positivity)]; nlinarith
    · have hyb : y ^ (1 / (N + 2)) ≤ x ^ (1 / (N + 2) / θ) := by
        calc y ^ (1 / (N + 2)) ≤ (x ^ (1 / θ)) ^ (1 / (N + 2)) :=
              Real.rpow_le_rpow hy0.le hyx hβ0
          _ = x ^ (1 / (N + 2) / θ) := by rw [← Real.rpow_mul hx0.le]; ring_nf
      calc C * x ^ (N / (N + 1)) * y ^ (1 / (N + 2))
          ≤ C * x ^ (N / (N + 1)) * x ^ (1 / (N + 2) / θ) :=
            mul_le_mul_of_nonneg_left hyb (by positivity)
        _ = C * x ^ (N / (N + 1) + 1 / (N + 2) / θ) := by rw [Real.rpow_add hx0]; ring

/-- Case 2 when (6.14) fails (BDH (6.17)–(6.18), recomputed for `SL_N`): from
`q^{N²-N} L ≤ 2κC x^{1+α}` and `L < (4/3) q^{N² - 1 - (N-1)/3}` (Prop 6.3 not applicable),
`L^{1 + 1/(6(N+2))} ≤ 3κC x`. -/
theorem case_c {N L x κ C q : ℝ} (hN : 2 ≤ N) (hL1 : 1 ≤ L) (hx1 : 1 ≤ x) (hκ : 1 ≤ κ)
    (hC : 1 ≤ C) (hq : 0 < q) (hbig : L < 4 / 3 * q ^ (N ^ 2 - 1 - (N - 1) / 3))
    (h : q ^ (N ^ 2 - N) * L ≤ 2 * κ * C * x ^ (N / (N + 1)) * x) :
    L ^ (1 + 1 / (6 * (N + 2))) ≤ 3 * κ * C * x := by
  have hL0 : 0 ≤ L := by linarith
  have hx0 : 0 < x := by linarith
  set α : ℝ := N / (N + 1) with hα
  set γ : ℝ := 3 * N / (3 * N + 2) with hγ
  have hγ0 : 0 ≤ γ := div_nonneg (by linarith) (by linarith)
  have hγ1 : γ ≤ 1 := by rw [hγ, div_le_one (by linarith)]; linarith
  have hP : ((3 / 4) * L) ^ γ ≤ q ^ (N ^ 2 - N) := by
    calc ((3 / 4) * L) ^ γ ≤ (q ^ (N ^ 2 - 1 - (N - 1) / 3)) ^ γ :=
          Real.rpow_le_rpow (by positivity) (by linarith) hγ0
      _ = q ^ ((N ^ 2 - 1 - (N - 1) / 3) * γ) := by rw [← Real.rpow_mul hq.le]
      _ = _ := by rw [hγ, exponent_large hN]
  have h34 : (3 / 4 : ℝ) ≤ (3 / 4) ^ γ := by
    calc (3 / 4 : ℝ) = (3 / 4) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (3 / 4) ^ γ := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hγ1
  have hLγ : 0 ≤ L ^ γ := by positivity
  have h1 : (3 / 4) * (L ^ γ * L) ≤ 2 * κ * C * (x ^ α * x) := by
    have e : (3 / 4) ^ γ * L ^ γ = ((3 / 4) * L) ^ γ := (Real.mul_rpow (by norm_num) hL0).symm
    have h2 : (3 / 4) * L ^ γ ≤ (3 / 4) ^ γ * L ^ γ := mul_le_mul_of_nonneg_right h34 hLγ
    have h3 : (3 / 4) * L ^ γ * L ≤ q ^ (N ^ 2 - N) * L := by
      rw [e] at h2
      exact mul_le_mul_of_nonneg_right (h2.trans hP) hL0
    calc (3 / 4) * (L ^ γ * L) = (3 / 4) * L ^ γ * L := by ring
      _ ≤ _ := h3.trans h
      _ = _ := by ring
  have hmain : L ^ (1 + γ) ≤ (8 / 3) * κ * C * x ^ (1 + α) := by
    rw [add_comm (1 : ℝ) γ, Real.rpow_add (by linarith), Real.rpow_one, add_comm (1 : ℝ) α,
      Real.rpow_add hx0, Real.rpow_one]
    have : 0 ≤ κ * C * (x ^ α * x) := by positivity
    linarith
  set ρ : ℝ := (1 + 1 / (6 * (N + 2))) / (1 + γ) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρc : (1 + α) * ρ ≤ 1 := exponent_c hN
  have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
  have hρ1 : ρ ≤ 1 := by nlinarith
  have hK1 : 1 ≤ (8 / 3) * κ * C := by nlinarith
  calc L ^ (1 + 1 / (6 * (N + 2))) = (L ^ (1 + γ)) ^ ρ := by
        rw [← Real.rpow_mul hL0, hρ, mul_div_cancel₀ _ (by positivity)]
    _ ≤ ((8 / 3) * κ * C * x ^ (1 + α)) ^ ρ := Real.rpow_le_rpow (by positivity) hmain hρ0
    _ = ((8 / 3) * κ * C) ^ ρ * x ^ ((1 + α) * ρ) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx0.le]
    _ ≤ ((8 / 3) * κ * C) ^ (1 : ℝ) * x ^ (1 : ℝ) :=
        mul_le_mul (Real.rpow_le_rpow_of_exponent_le hK1 hρ1)
          (Real.rpow_le_rpow_of_exponent_le hx1 hρc) (by positivity) (by positivity)
    _ ≤ 3 * κ * C * x := by
        rw [Real.rpow_one, Real.rpow_one]
        have : 0 ≤ κ * C * x := by positivity
        nlinarith

end GrowthAux

open GrowthAux

/-- **Theorem 6.4** (constants for `SL_N`). Let `N ≥ 2`, `q > N⁷`, `N ≠ 0` in `F_q`, `A` a symmetric
generating set of `SL_N(F_q)`, `l ≥ 1`. Then `A^{3l} = SL_N(F_q)` or, for one of the three triples
`i`, `|A^l|^{1 + εᵢ} ≤ cᵢ |A^{m₁ᵢ l + m₀ᵢ}|` with (`growthEps`, `growthC`, `growthM1`, `growthM0`)
(a) `ε = 1/(6(N+2))`, `c = (2C₁C₁')²`, `m(l) = 2(N+2) l + 2(N+1) toM`; (b) `ε = 1/(2(N+2)²)`, `c =
(2C₁C₁')²`, `m(l) = 8l + 4 clM + 2 escRS + 4`; (c) `ε = 1/(6(N+2))`, `c = 3κC₁`, `m(l) = 8l + 4 clM
+ 2 escRS + 4`. -/
theorem growth (hn : 2 ≤ Fintype.card n) {F : Type} [Field F] [Fintype F]
    (hq : qMin (Fintype.card n) < Fintype.card F) (hchar : ((Fintype.card n : ℕ) : F) ≠ 0)
    {A : Set (SpecialLinearGroup n F)} (hA : IsSymmGen A) {l : ℕ} (hl : 1 ≤ l) :
    A ^ (3 * l) = Set.univ ∨ ∃ i : Fin 3,
      ((A ^ l).ncard : ℝ) ^ (1 + growthEps (Fintype.card n) i) ≤
        growthC (Fintype.card n) i *
          ((A ^ (growthM1 (Fintype.card n) i * l + growthM0 (Fintype.card n) i)).ncard : ℝ) := by
  classical
  set N := Fintype.card n with hNdef
  have hclM : clM (Fintype.card n) = clM N := rfl
  have hesc : escRS (Fintype.card n) = escRS N := rfl
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
  have mono : ∀ {i j : ℕ}, i ≤ j → A ^ i ⊆ A ^ j := fun h => Set.pow_subset_pow_right hA.one_mem h
  have hcard1 : ∀ i : ℕ, (1 : ℝ) ≤ ((A ^ i).ncard : ℝ) := fun i => by
    have : 0 < (A ^ i).ncard :=
      (Set.ncard_pos (Set.toFinite _)).2 ⟨1, Set.one_mem_pow hA.one_mem⟩
    exact_mod_cast this
  have hq9 : 9 < Fintype.card F := by
    have : 2 ^ 7 ≤ N ^ 7 := Nat.pow_le_pow_left hn 7
    simp only [qMin] at hq
    omega
  -- Prop 6.2: a regular semisimple `g₀ ∈ A^k`
  obtain ⟨g₀, hg₀, hg₀r⟩ := exists_isRegSS_mem_pow hn hA
  have hBb : growthBb N = 4 * clM N + 2 * escRS N + 4 := rfl
  set mx := 8 * l + growthBb N with hmx
  set my := 2 * (N + 2) * l + torB N with hmy
  set L : ℝ := ((A ^ l).ncard : ℝ) with hL
  set x : ℝ := ((A ^ mx).ncard : ℝ) with hx
  set y : ℝ := ((A ^ my).ncard : ℝ) with hy
  have hL1 : 1 ≤ L := hcard1 l
  have hx1 : 1 ≤ x := hcard1 mx
  have hy1 : 1 ≤ y := hcard1 my
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hxle : ∀ {i : ℕ}, i ≤ mx → ((A ^ i).ncard : ℝ) ≤ x := fun h => by
    rw [hx]; exact_mod_cast Set.ncard_le_ncard (mono h)
  set C₁ := clC₁ N with hC₁def
  set C₁' := torC₁ N with hC₁'def
  have hC₁ : 1 ≤ C₁ := one_le_clC₁ hn
  have hC₁' : 1 ≤ C₁' := one_le_torC₁ hn
  have hC0 : 0 ≤ C₁ := by linarith
  have hC0' : 0 ≤ C₁' := by linarith
  set α : ℝ := (N : ℝ) / (N + 1) with hα
  set β : ℝ := (1 : ℝ) / (N + 2) with hβ
  have hα0 : 0 ≤ α := by positivity
  have hβ0 : 0 ≤ β := by positivity
  -- Thm 4.4, with `x` on the right
  have hClx : ∀ j ≤ escRS N + 2 * l + 2, ∀ g : SpecialLinearGroup n F, IsRegSS g.val →
      ((A ^ (l + j + l) ∩ charpolyFibre g.val.charpoly).ncard : ℝ) ≤ C₁ * x ^ α := by
    intro j hj g hg
    refine (ncard_pow_inter_charpolyFibre_le hn hq hA hg (t := l + j + l) (by omega)).trans
      (mul_le_mul_of_nonneg_left ?_ hC0)
    refine Real.rpow_le_rpow (Nat.cast_nonneg _) (hxle ?_) hα0
    omega
  -- Cor 5.6, with `y` on the right
  have hTy : ∀ g : SpecialLinearGroup n F, IsRegSS g.val →
      ((A ^ (2 * l) ∩ torusNonRegSS g).ncard : ℝ) ≤ C₁' * y ^ β := by
    intro g hg
    have h := ncard_pow_inter_torusNonRegSS_le hn hq hchar hA hg (t := 2 * l) (by omega)
    have e : (N + 2) * (2 * l) + torB N = my := by rw [hmy]; ring
    rw [e] at h
    exact h
  -- the end of Case 1 and of Case 2 when (6.14) holds: refinements (1) and (2)
  have fin1 : L ≤ 2 * (C₁ * C₁') * x ^ α * y ^ β → ∃ i : Fin 3,
      L ^ (1 + growthEps N i) ≤
        growthC N i * ((A ^ (growthM1 N i * l + growthM0 N i)).ncard : ℝ) := by
    intro h
    have hc : 1 ≤ 2 * (C₁ * C₁') := by nlinarith
    rcases case_ab hN2 hL0 hx1 hy1 hc h with h' | h'
    · refine ⟨0, ?_⟩
      have e1 : growthM1 N 0 * l + growthM0 N 0 = my := by simp [growthM1, growthM0, hmy]
      have e2 : growthEps N 0 = 1 / (6 * ((N : ℝ) + 2)) := by simp [growthEps]
      have e3 : growthC N 0 = (2 * (C₁ * C₁')) ^ 2 := by simp [growthC, hC₁def, hC₁'def]; ring
      rw [e1, e2, e3]
      exact h'
    · refine ⟨1, ?_⟩
      have e1 : growthM1 N 1 * l + growthM0 N 1 = mx := by simp [growthM1, growthM0, hmx]
      have e2 : growthEps N 1 = 1 / (2 * ((N : ℝ) + 2) ^ 2) := by simp [growthEps]
      have e3 : growthC N 1 = (2 * (C₁ * C₁')) ^ 2 := by simp [growthC, hC₁def, hC₁'def]; ring
      rw [e1, e2, e3]
      exact h'
  by_cases hinv : ∀ h : SpecialLinearGroup n F,
      ∃ z ∈ A ^ (escRS N + 2 * l), z ∈ torus (h * g₀ * h⁻¹) ∧ IsRegSS z.val
  swap
  · -- Case 1: an involved torus `T` and `h ∈ A` with `h T h⁻¹` not involved
    right
    apply fin1
    obtain ⟨g, hgK, hgr, h, hhA, hnot⟩ : ∃ g ∈ A ^ (escRS N + 2 * l), IsRegSS g.val ∧
        ∃ h ∈ A, ∀ z ∈ A ^ (escRS N + 2 * l), z ∈ torus (h * g * h⁻¹) → ¬ IsRegSS z.val := by
      by_contra hcon
      push Not at hcon
      apply hinv
      have step : ∀ i : ℕ, ∀ h ∈ A ^ i,
          ∃ z ∈ A ^ (escRS N + 2 * l), z ∈ torus (h * g₀ * h⁻¹) ∧ IsRegSS z.val := by
        intro i
        induction i with
        | zero =>
          intro h hh
          rw [pow_zero, Set.mem_one] at hh
          subst hh
          refine ⟨g₀, mono (by omega) hg₀, ?_, hg₀r⟩
          simp [torus, Subgroup.mem_centralizer_singleton_iff]
        | succ i ih =>
          intro h hh
          rw [pow_succ'] at hh
          obtain ⟨u, hu, w, hw, rfl⟩ := Set.mem_mul.1 hh
          obtain ⟨z, hzK, hzT, hzr⟩ := ih w hw
          obtain ⟨z', hz'K, hz'T, hz'r⟩ := hcon z hzK hzr u hu
          refine ⟨z', hz'K, ?_, hz'r⟩
          have e : u * w * g₀ * (u * w)⁻¹ = u * (w * g₀ * w⁻¹) * u⁻¹ := by group
          rw [e, ← torus_eq_of_mem_of_isRegSS (isRegSS_conj u (isRegSS_conj w hg₀r))
            (conj_mem_torus_conj u hzT) (isRegSS_conj u hzr)]
          exact hz'T
      intro h
      obtain ⟨i, hi⟩ := hA.exists_mem_pow h
      exact step i h hi
    have hg'r : IsRegSS (h * g * h⁻¹).val := isRegSS_conj h hgr
    have hg'K : h * g * h⁻¹ ∈ A ^ (escRS N + 2 * l + 2) := by
      have e : escRS N + 2 * l + 2 = 1 + (escRS N + 2 * l) + 1 := by ring
      rw [e, pow_add, pow_add, pow_one]
      exact Set.mul_mem_mul (Set.mul_mem_mul hhA hgK) (hA.inv_mem hhA)
    have h1 := ncard_pow_le_mul hA l _ hg'K
    have h2 : A ^ (2 * l) ∩ (torus (h * g * h⁻¹) : Set _) ⊆
        A ^ (2 * l) ∩ torusNonRegSS (h * g * h⁻¹) :=
      fun z hz => ⟨hz.1, hz.2, hnot z (mono (by omega) hz.1) hz.2⟩
    have h3 : ((A ^ (2 * l) ∩ (torus (h * g * h⁻¹) : Set _)).ncard : ℝ) ≤ C₁' * y ^ β :=
      le_trans (by exact_mod_cast Set.ncard_le_ncard h2) (hTy _ hg'r)
    have h4 := hClx _ le_rfl _ hg'r
    calc L ≤ ((A ^ (2 * l) ∩ (torus (h * g * h⁻¹) : Set _)).ncard : ℝ) *
          ((A ^ (l + (escRS N + 2 * l + 2) + l) ∩
            charpolyFibre (h * g * h⁻¹).val.charpoly).ncard : ℝ) := by
            rw [hL]; exact_mod_cast h1
      _ ≤ (C₁' * y ^ β) * (C₁ * x ^ α) :=
          mul_le_mul h3 h4 (Nat.cast_nonneg _) (by positivity)
      _ ≤ 2 * (C₁ * C₁') * x ^ α * y ^ β := by
          have : 0 ≤ C₁ * C₁' * x ^ α * y ^ β := by positivity
          nlinarith
  -- Case 2: every conjugate of `C(g₀)` is involved
  by_cases h2a : L ≤ 2 * (C₁ * C₁') * x ^ α * y ^ β
  · exact Or.inr (fin1 h2a)
  push Not at h2a
  set Z : ℝ := ((A ^ (2 * l)).ncard : ℝ) with hZ
  have hZx : Z ≤ x := hxle (by omega)
  set T := (conjTori g₀).toFinset with hTdef
  have hTform : ∀ t ∈ T, ∃ h : SpecialLinearGroup n F, torus (h * g₀ * h⁻¹) = t := by
    intro t ht
    rw [hTdef, Set.mem_toFinset] at ht
    exact ht
  -- (6.12) minus the non-regular-semisimple part: each torus has many regular semisimple elements
  have hone : ∀ t ∈ T, L ≤ 2 * (C₁ * x ^ α) *
      ((A ^ (2 * l) ∩ {z | z ∈ t ∧ IsRegSS z.val}).ncard : ℝ) := by
    intro t ht
    obtain ⟨h, rfl⟩ := hTform t ht
    obtain ⟨z, hzK, hzT, hzr⟩ := hinv h
    have hzt : torus z = torus (h * g₀ * h⁻¹) :=
      torus_eq_of_mem_of_isRegSS (isRegSS_conj h hg₀r) hzT hzr
    rw [← hzt]
    set s := (A ^ (2 * l) ∩ {w | w ∈ torus z ∧ IsRegSS w.val}).ncard
    have h1 := ncard_pow_le_mul hA l _ hzK
    have h4 := hClx (escRS N + 2 * l) (by omega) _ hzr
    have h5 : (A ^ (2 * l) ∩ (torus z : Set _)).ncard ≤
        s + (A ^ (2 * l) ∩ torusNonRegSS z).ncard := by
      refine le_trans (Set.ncard_le_ncard ?_) (Set.ncard_union_le _ _)
      intro w hw
      by_cases hwr : IsRegSS w.val
      · exact Or.inl ⟨hw.1, hw.2, hwr⟩
      · exact Or.inr ⟨hw.1, hw.2, hwr⟩
    have h6 : ((A ^ (2 * l) ∩ (torus z : Set _)).ncard : ℝ) ≤ s + C₁' * y ^ β := by
      have : ((A ^ (2 * l) ∩ (torus z : Set _)).ncard : ℝ) ≤
          s + ((A ^ (2 * l) ∩ torusNonRegSS z).ncard : ℝ) := by exact_mod_cast h5
      linarith [hTy z hzr]
    have h7 : L ≤ (s + C₁' * y ^ β) * (C₁ * x ^ α) := by
      calc L ≤ ((A ^ (2 * l) ∩ (torus z : Set _)).ncard : ℝ) *
            ((A ^ (l + (escRS N + 2 * l) + l) ∩ charpolyFibre z.val.charpoly).ncard : ℝ) := by
              rw [hL]; exact_mod_cast h1
        _ ≤ _ := mul_le_mul h6 h4 (Nat.cast_nonneg _) (by positivity)
    have h8 : (s + C₁' * y ^ β) * (C₁ * x ^ α) =
        2 * (C₁ * x ^ α) * s / 2 + C₁ * C₁' * x ^ α * y ^ β := by ring
    rw [h8] at h7
    linarith
  have hsum : (T.card : ℝ) * L ≤ 2 * (C₁ * x ^ α) * Z := by
    have h1 := sum_ncard_regSS_le (A ^ (2 * l)) T (fun t ht => by
      obtain ⟨h, rfl⟩ := hTform t ht
      exact ⟨_, isRegSS_conj h hg₀r, rfl⟩)
    have h1' : ∑ t ∈ T, ((A ^ (2 * l) ∩ {z | z ∈ t ∧ IsRegSS z.val}).ncard : ℝ) ≤ Z := by
      rw [hZ]; exact_mod_cast h1
    calc (T.card : ℝ) * L = ∑ _t ∈ T, L := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ T, 2 * (C₁ * x ^ α) *
          ((A ^ (2 * l) ∩ {z | z ∈ t ∧ IsRegSS z.val}).ncard : ℝ) := Finset.sum_le_sum hone
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left h1' (by positivity)
  -- Lemma 6.1: many conjugate tori
  set κ : ℝ := (toriConst N : ℝ) with hκ
  have hκ1 : 1 ≤ κ := by
    rw [hκ]
    exact_mod_cast Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero (by positivity) (pow_ne_zero _ (by omega)))
  set qr : ℝ := (Fintype.card F : ℝ) with hqr
  have hq0 : 0 < qr := by
    rw [hqr]; exact_mod_cast Fintype.card_pos
  have hD : qr ^ ((N : ℝ) ^ 2 - N) ≤ κ * T.card := by
    have h1 := card_conjTori_ge hn hg₀r
    rw [Set.ncard_eq_toFinset_card', Nat.card_eq_fintype_card] at h1
    have h2 : (qr ^ (N ^ 2 - N) : ℝ) ≤ κ * T.card := by
      rw [hqr, hκ]
      exact_mod_cast h1
    have h3 : ((N ^ 2 - N : ℕ) : ℝ) = (N : ℝ) ^ 2 - N := by
      rw [Nat.cast_sub (by nlinarith)]; push_cast; rfl
    rwa [← h3, Real.rpow_natCast]
  -- Case 3 (Prop 6.3): `A^l` very large
  by_cases hbig : (4 / 3 : ℝ) * qr ^ ((N : ℝ) ^ 2 - 1 - ((N : ℝ) - 1) / 3) ≤ L
  · left
    have h := pow_three_eq_univ_of_large hn hq9 (A ^ l) hbig
    rwa [← pow_mul, mul_comm] at h
  right
  push Not at hbig
  -- Case 2 when (6.14) fails: (6.17) and (6.18)
  refine ⟨2, ?_⟩
  have e1 : growthM1 N 2 * l + growthM0 N 2 = mx := by simp [growthM1, growthM0, hmx]
  have e2 : growthEps N 2 = 1 / (6 * ((N : ℝ) + 2)) := by simp [growthEps]
  have e3 : growthC N 2 = 3 * κ * C₁ := by simp [growthC, hκ, hC₁def]
  rw [e1, e2, e3]
  refine case_c hN2 hL1 hx1 hκ1 hC₁ hq0 hbig ?_
  calc qr ^ ((N : ℝ) ^ 2 - N) * L ≤ κ * T.card * L := mul_le_mul_of_nonneg_right hD hL0
    _ = κ * (T.card * L) := by ring
    _ ≤ κ * (2 * (C₁ * x ^ α) * Z) := mul_le_mul_of_nonneg_left hsum (by linarith)
    _ ≤ κ * (2 * (C₁ * x ^ α) * x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZx (by positivity)) (by linarith)
    _ = 2 * κ * C₁ * x ^ α * x := by ring

end BDH21
