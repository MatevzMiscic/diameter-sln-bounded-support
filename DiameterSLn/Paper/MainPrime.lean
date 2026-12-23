import DiameterSLn.Paper.ShortTransvection
import DiameterSLn.Paper.SmallFields
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# The large-field case for prime fields, and elements of order divisible by `p` (§5.5, §5.6)

## Main results

* `cayleyDiam_le_mul_of_mem_pow_isTransvection`: equation (1) (`eq:reduction`) with Halasi's
  theorem: if `A ^ m` contains a transvection, then `diam(G, A) ≤ m (n log q) ^ C`.
* `exists_monotone_envelope`: an increasing choice of the constant `C(s)`.
-/

open Module Matrix Matrix.SpecialLinearGroup
open scoped Pointwise

universe u

section Reduction

/-- **Equation (1)** (`eq:reduction`) with **Theorem 1.2** (`thm:halasi`): there is an absolute `C`
such that if `A ^ m` contains a transvection, `m ≥ 1`, then `diam(G, A) ≤ m (n log q) ^ C`. -/
theorem cayleyDiam_le_mul_of_mem_pow_isTransvection (hHalasi : HalasiThm.{u}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ (F : Type u) [Field F] [Finite F]
      (A : Set (SpecialLinearGroup (Fin n) F)), IsSymmGen A → ∀ m : ℕ, 1 ≤ m →
      (∃ t ∈ A ^ m, t.IsTransvection) →
      (cayleyDiam (SpecialLinearGroup (Fin n) F) A : ℝ) ≤
        m * ((n : ℝ) * Real.logb 2 (Nat.card F)) ^ C := by
  obtain ⟨C₀, hC₀⟩ := hHalasi
  refine ⟨max C₀ 0, le_max_right _ _, fun n hn F _ _ A hA m hm ht => ?_⟩
  have h1 := cayleyDiam_le_mul hA (by omega : m ≠ 0)
  have h2 := hC₀ n hn F (A ^ m) (hA.pow (by omega)) ht
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have hL : 1 ≤ Real.logb 2 (Nat.card F) := by
    have := Real.logb_le_logb_of_le (b := 2) one_lt_two (by norm_num)
      (by exact_mod_cast hq : (2 : ℝ) ≤ Nat.card F)
    rwa [Real.logb_self_eq_one one_lt_two] at this
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hb : 1 ≤ (n : ℝ) * Real.logb 2 (Nat.card F) := by nlinarith
  calc (cayleyDiam (SpecialLinearGroup (Fin n) F) A : ℝ)
      ≤ (m * cayleyDiam (SpecialLinearGroup (Fin n) F) (A ^ m) : ℕ) := by exact_mod_cast h1
    _ = m * (cayleyDiam (SpecialLinearGroup (Fin n) F) (A ^ m) : ℝ) := by push_cast; ring
    _ ≤ m * ((n : ℝ) * Real.logb 2 (Nat.card F)) ^ C₀ :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m)
    _ ≤ m * ((n : ℝ) * Real.logb 2 (Nat.card F)) ^ (max C₀ 0) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb (le_max_left _ _))
          (Nat.cast_nonneg m)

end Reduction

section Envelope

/-- An increasing function `C` dominating `g r` for all `r ≤ s` and of the same growth. -/
theorem exists_monotone_envelope (g : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (hg : ∀ r : ℕ, 2 ≤ r → g r ≤ Real.exp (c * (r * Real.logb 2 r))) :
    ∃ C : ℕ → ℝ, (∀ r s : ℕ, 1 ≤ r → r ≤ s → g r ≤ C s) ∧
      ∃ c' : ℝ, 0 < c' ∧ ∀ s : ℕ, 2 ≤ s → C s ≤ Real.exp (c' * (s * Real.logb 2 s)) := by
  have hmono : ∀ r s : ℕ, 2 ≤ r → r ≤ s → (r : ℝ) * Real.logb 2 r ≤ s * Real.logb 2 s := by
    intro r s hr hrs
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have hrs' : (r : ℝ) ≤ s := by exact_mod_cast hrs
    have h1 : 0 ≤ Real.logb 2 r := Real.logb_nonneg one_lt_two (by linarith)
    exact mul_le_mul hrs' (Real.logb_le_logb_of_le one_lt_two (by linarith) hrs') h1
      (by linarith)
  refine ⟨fun s => max (g 1) (Real.exp (c * (s * Real.logb 2 s))), ?_, ?_⟩
  · intro r s hr hrs
    rcases Nat.lt_or_ge r 2 with h | h
    · obtain rfl : r = 1 := by omega
      exact le_max_left _ _
    · exact (hg r h).trans ((Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hmono r s h hrs)
        hc.le)).trans (le_max_right _ _))
  · refine ⟨max c (Real.log (|g 1| + 1)), lt_max_of_lt_left hc, fun s hs => ?_⟩
    have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
    have hlog1 : 1 ≤ Real.logb 2 s := by
      have := Real.logb_le_logb_of_le (b := 2) one_lt_two (by norm_num) hs2
      rwa [Real.logb_self_eq_one one_lt_two] at this
    have hu : 2 ≤ (s : ℝ) * Real.logb 2 s := by nlinarith
    have hl : 0 ≤ Real.log (|g 1| + 1) := Real.log_nonneg (by linarith [abs_nonneg (g 1)])
    refine max_le ?_ (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)))
    calc g 1 ≤ |g 1| + 1 := by linarith [le_abs_self (g 1)]
      _ = Real.exp (Real.log (|g 1| + 1)) := by
          rw [Real.exp_log (by linarith [abs_nonneg (g 1)])]
      _ ≤ _ := Real.exp_le_exp.2 (by
          have := le_max_right c (Real.log (|g 1| + 1))
          nlinarith)

end Envelope

section Arithmetic

theorem mul_rpow_le_mul_rpow {n L a b e : ℝ} (hn : 1 ≤ n) (hL : 1 ≤ L) (ha : a ≤ e) (hb : b ≤ e) :
    n ^ a * L ^ b ≤ (n * L) ^ e := by
  rw [Real.mul_rpow (by linarith) (by linarith)]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hn ha)
    (Real.rpow_le_rpow_of_exponent_le hL hb) (by positivity) (by positivity)

theorem one_le_logb_nat {p : ℕ} (hp : 2 ≤ p) : 1 ≤ Real.logb 2 (p : ℝ) := by
  have := Real.logb_le_logb_of_le (b := 2) one_lt_two (by norm_num)
    (by exact_mod_cast hp : (2 : ℝ) ≤ p)
  rwa [Real.logb_self_eq_one one_lt_two] at this

/-- `(K + 14) r ^ 4 (D + 1) ≤ exp (c r log r)` for `D ≤ exp (a r log r)`, `r ≥ 2`. -/
theorem poly_mul_le_exp {D r : ℕ} {a K : ℝ} (ha : 0 < a) (hK : 0 < K) (hr : 2 ≤ r)
    (hD : (D : ℝ) ≤ Real.exp (a * (r * Real.logb 2 r))) :
    (9 * (r : ℝ) + 3) * (D + 1) + 2 * D + K * (r : ℝ) ^ 4 ≤
      Real.exp ((4 + a + Real.log (2 * K + 28)) * (r * Real.logb 2 r)) := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hlog1 : 1 ≤ Real.logb 2 r := by
    have := Real.logb_le_logb_of_le (b := 2) one_lt_two (by norm_num) hr2
    rwa [Real.logb_self_eq_one one_lt_two] at this
  set u := (r : ℝ) * Real.logb 2 r with hu
  have hu2 : 2 ≤ u := by nlinarith
  have hlns : Real.log r ≤ u := by
    have h1 : Real.log r ≤ Real.logb 2 r := by
      rw [Real.logb, le_div_iff₀ (Real.log_pos one_lt_two)]
      have : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9
        linarith
      nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ r)]
    nlinarith
  have hr4 : (r : ℝ) ^ 4 ≤ Real.exp (4 * u) := by
    rw [show (r : ℝ) ^ 4 = Real.exp (4 * Real.log r) by
      rw [show (4 : ℝ) * Real.log r = ((4 : ℕ) : ℝ) * Real.log r by norm_num, Real.exp_nat_mul,
        Real.exp_log (by linarith : (0 : ℝ) < r)]]
    exact Real.exp_le_exp.2 (by linarith)
  have hD1 : (D : ℝ) + 1 ≤ 2 * Real.exp (a * u) := by
    have : 1 ≤ Real.exp (a * u) := Real.one_le_exp (by positivity)
    linarith
  have hr1 : (1 : ℝ) ≤ r := by linarith
  have hr4' : (1 : ℝ) ≤ (r : ℝ) ^ 4 := one_le_pow₀ hr1
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hl : 0 ≤ Real.log (2 * K + 28) := Real.log_nonneg (by linarith)
  have hrr : (r : ℝ) ≤ (r : ℝ) ^ 4 := le_self_pow₀ hr1 (by norm_num)
  have e1 : (9 * (r : ℝ) + 3) * (D + 1) ≤ 12 * (r : ℝ) ^ 4 * (D + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have e2 : 2 * (D : ℝ) ≤ 2 * (r : ℝ) ^ 4 * (D + 1) := by nlinarith
  have e3 : K * (r : ℝ) ^ 4 ≤ K * (r : ℝ) ^ 4 * (D + 1) := by
    nlinarith [mul_nonneg hK.le (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 4)]
  calc (9 * (r : ℝ) + 3) * (D + 1) + 2 * D + K * (r : ℝ) ^ 4
      ≤ (K + 14) * (r : ℝ) ^ 4 * (D + 1) := by nlinarith
    _ ≤ (K + 14) * Real.exp (4 * u) * (2 * Real.exp (a * u)) := by
        gcongr
    _ = Real.exp (Real.log (2 * K + 28) + (4 + a) * u) := by
        rw [Real.exp_add, Real.exp_log (by linarith), show (4 + a) * u = 4 * u + a * u by ring,
          Real.exp_add]
        ring
    _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)

end Arithmetic

section LargePrime

/-- A nonidentity element of `SL_n` forces `n ≥ 2`. -/
theorem two_le_of_ne_one {n : ℕ} {F : Type*} [Field F] {h : SpecialLinearGroup (Fin n) F}
    (hne : h ≠ 1) : 2 ≤ n := by
  by_contra hlt
  have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 (by omega)
  exact hne (Subsingleton.elim _ _)

/-- `1 ≤ supp h` for `h ≠ 1`. -/
theorem one_le_supp {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]
    {h : SpecialLinearGroup n F} (hne : h ≠ 1) : 1 ≤ (h : Matrix n n F).supp := by
  rw [Nat.one_le_iff_ne_zero, Ne, Matrix.supp_eq_zero]
  exact fun h1 => hne (Subtype.ext h1)

/-- The identity is not a transvection. -/
theorem one_not_isTransvection {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F] :
    ¬ (1 : SpecialLinearGroup n F).IsTransvection := by
  intro h
  have : (((1 : SpecialLinearGroup n F)) : Matrix n n F).supp = 0 := by
    rw [Matrix.supp_eq_zero]
    rfl
  unfold Matrix.SpecialLinearGroup.IsTransvection at h
  omega

theorem one_le_of_mem_pow_isTransvection {n : Type*} [Fintype n] [DecidableEq n] {F : Type*}
    [Field F] {A : Set (SpecialLinearGroup n F)} {m : ℕ}
    (h : ∃ t ∈ A ^ m, t.IsTransvection) : 1 ≤ m := by
  obtain ⟨t, ht, htr⟩ := h
  by_contra hm
  obtain rfl : m = 0 := by omega
  rw [pow_zero, Set.mem_one] at ht
  exact one_not_isTransvection (ht ▸ htr)

/-- **Theorem 1.5 for prime fields** (`thm:largep`, `q` prime): there is an increasing
`C : ℕ → ℝ` with `C(s) = exp(O(s log s))` such that for `s ≥ 2` and every prime `p > C(s)`,
every symmetric generating set `A` of `SL_n(F_p)` containing a nonidentity element of support at
most `s` satisfies `diam(SL_n(F_p), A) ≤ (n log p) ^ C(s)`.

The proof is the paper's: the given element has support exactly some `r ≤ s` (`C` is increasing);
for `r = 1` it is a transvection and Halasi's theorem applies (`sec:guide`); for `n < N = 3 r` the
bounded-rank theorem applies; otherwise Proposition 5.18 gives a transvection in a short power of
`A`, and Halasi's theorem with (`eq:reduction`) concludes. -/
theorem cayleyDiam_le_of_large_prime (hCollins : CollinsThm) (hNori : NoriThmC)
    (hGur : GuralnickThm) (hLie : LieDimThm) (hBR : BoundedRankThm) (hHalasi : HalasiThm.{0}) :
    ∃ C : ℕ → ℝ, (∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, 2 ≤ s → C s ≤ Real.exp (c * (s * Real.logb 2 s))) ∧
      ∀ s : ℕ, 2 ≤ s → ∀ (n p : ℕ) [Fact p.Prime], C s < p →
      ∀ A : Set (SpecialLinearGroup (Fin n) (ZMod p)), IsSymmGen A →
      (∃ h ∈ A, h ≠ 1 ∧ h.val.supp ≤ s) →
      (cayleyDiam (SpecialLinearGroup (Fin n) (ZMod p)) A : ℝ) ≤
        ((n : ℝ) * Real.logb 2 p) ^ C s := by
  obtain ⟨c₁, hc₁, h518⟩ := exists_mem_pow_isTransvection_of_large_prime hNori hGur hLie hBR
  obtain ⟨cBR, hcBR⟩ := hBR
  obtain ⟨C₀, hC₀, hC₀'⟩ := cayleyDiam_le_mul_of_mem_pow_isTransvection hHalasi
  obtain ⟨a, ha, hD⟩ := exists_certDegree_le hCollins
  set cB : ℝ := max cBR 1 with hcB
  have hcB1 : 1 ≤ cB := le_max_right _ _
  set K : ℝ := c₁ + 81 * cB + C₀ with hK
  have hK0 : 0 < K := by positivity
  let g : ℕ → ℝ := fun r => (9 * (r : ℝ) + 3) * (certDegree r + 1) + 2 * certDegree r +
    K * (r : ℝ) ^ 4
  obtain ⟨C, hCg, c', hc', hCle⟩ := exists_monotone_envelope g (c := 4 + a + Real.log (2 * K + 28))
    (by have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * K + 28); positivity)
    (fun r hr => poly_mul_le_exp ha hK0 hr (hD r hr))
  refine ⟨C, ⟨c', hc', hCle⟩, fun s hs n p _ hpC A hA ⟨h, hh, hne, hsupp⟩ => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, h.val.supp = r := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := hr ▸ one_le_supp hne
  have hrs : r ≤ s := hr ▸ hsupp
  have hn2 := two_le_of_ne_one hne
  have hgC : g r ≤ C s := hCg r s hr1 hrs
  have hpg : g r < p := hgC.trans_lt hpC
  have hpge : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hL := one_le_logb_nat hpge
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hX : 1 ≤ (n : ℝ) * Real.logb 2 p := by nlinarith
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hr4 : (1 : ℝ) ≤ (r : ℝ) ^ 4 := one_le_pow₀ hr1'
  have hD0 : (0 : ℝ) ≤ certDegree r := Nat.cast_nonneg _
  have hrr : (r : ℝ) ≤ (r : ℝ) ^ 4 := le_self_pow₀ hr1' (by norm_num)
  have hr2 : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 4 := pow_le_pow_right₀ hr1' (by norm_num)
  have hnat : (Nat.card (ZMod p)) = p := Nat.card_zmod p
  -- support `1`: `h` is a transvection, and Halasi's theorem applies
  rcases Nat.lt_or_ge r 2 with hrtwo | hrtwo
  · obtain rfl : r = 1 := by omega
    have ht : ∃ t ∈ A ^ 1, t.IsTransvection := ⟨h, by simpa using hh, hr⟩
    have hdiam := hC₀' n hn2 (ZMod p) A hA 1 le_rfl ht
    rw [hnat, Nat.cast_one, one_mul] at hdiam
    refine hdiam.trans (Real.rpow_le_rpow_of_exponent_le hX (le_trans ?_ hgC))
    simp only [g]
    push_cast
    nlinarith
  by_cases hnr : n < 3 * r
  · -- `n < N`: bounded rank
    have hp2 : 2 * Fintype.card (Fin n) < p := by
      have : (2 * n : ℝ) < p := by
        have : (n : ℝ) < 3 * r := by exact_mod_cast hnr
        have hg9 : 9 * (r : ℝ) + 3 ≤ g r := by
          simp only [g]
          nlinarith
        linarith
      rw [Fintype.card_fin]
      exact_mod_cast this
    have hd := hcBR (Fin n) (by rwa [Fintype.card_fin]) p hp2 A hA
    rw [Fintype.card_fin] at hd
    have hnr' : (n : ℝ) ≤ 3 * r := by exact_mod_cast hnr.le
    have hn4 : (n : ℝ) ^ 4 ≤ 81 * (r : ℝ) ^ 4 := by
      calc (n : ℝ) ^ 4 ≤ (3 * (r : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) hnr' 4
        _ = 81 * (r : ℝ) ^ 4 := by ring
    have hn24 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ hn1 (by norm_num)
    calc (cayleyDiam (SpecialLinearGroup (Fin n) (ZMod p)) A : ℝ)
        ≤ (n : ℝ) ^ (cBR * (n : ℝ) ^ 4) * Real.logb 2 p ^ (cBR * (n : ℝ) ^ 2) := hd
      _ ≤ (n : ℝ) ^ (cB * (n : ℝ) ^ 4) * Real.logb 2 p ^ (cB * (n : ℝ) ^ 4) := by
          refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le hn1
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
            (Real.rpow_le_rpow_of_exponent_le hL ?_) (by positivity) (by positivity)
          calc cBR * (n : ℝ) ^ 2 ≤ cB * (n : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
            _ ≤ cB * (n : ℝ) ^ 4 := mul_le_mul_of_nonneg_left hn24 (by linarith)
      _ ≤ ((n : ℝ) * Real.logb 2 p) ^ (cB * (n : ℝ) ^ 4) :=
          mul_rpow_le_mul_rpow hn1 hL le_rfl le_rfl
      _ ≤ _ := by
          refine Real.rpow_le_rpow_of_exponent_le hX (le_trans ?_ hgC)
          simp only [g]
          nlinarith [mul_le_mul_of_nonneg_left hn4 (by linarith : (0 : ℝ) ≤ cB)]
  · -- `n ≥ N`: Proposition 5.18, then Halasi
    push Not at hnr
    have hp518 : 3 * (3 * r + 1) * (certDegree r + 1) < p := by
      have : ((3 * (3 * r + 1) * (certDegree r + 1) : ℕ) : ℝ) < p := by
        push_cast
        have hg3 : 3 * (3 * (r : ℝ) + 1) * (certDegree r + 1) ≤ g r := by
          simp only [g]
          nlinarith
        linarith
      exact_mod_cast this
    obtain ⟨m, hm, ht⟩ := h518 r hrtwo n p hnr hp518 A hA h hh hr
    have hm1 := one_le_of_mem_pow_isTransvection ht
    have hdiam := hC₀' n hn2 (ZMod p) A hA m hm1 ht
    rw [hnat] at hdiam
    have hα : ((2 * certDegree r : ℕ) : ℝ) + c₁ * (r : ℝ) ^ 4 + C₀ ≤ C s := by
      refine le_trans ?_ hgC
      simp only [g]
      push_cast
      nlinarith
    have hmbound : (m : ℝ) ≤ ((n : ℝ) * Real.logb 2 p) ^
        (((2 * certDegree r : ℕ) : ℝ) + c₁ * (r : ℝ) ^ 4) := by
      refine hm.trans (mul_rpow_le_mul_rpow hn1 hL (le_refl _) ?_)
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hr2 hc₁.le]
    calc (cayleyDiam (SpecialLinearGroup (Fin n) (ZMod p)) A : ℝ)
        ≤ m * ((n : ℝ) * Real.logb 2 p) ^ C₀ := hdiam
      _ ≤ ((n : ℝ) * Real.logb 2 p) ^ (((2 * certDegree r : ℕ) : ℝ) + c₁ * (r : ℝ) ^ 4) *
          ((n : ℝ) * Real.logb 2 p) ^ C₀ := by gcongr
      _ = ((n : ℝ) * Real.logb 2 p) ^
          (((2 * certDegree r : ℕ) : ℝ) + c₁ * (r : ℝ) ^ 4 + C₀) := by
          exact (Real.rpow_add (by linarith) _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX hα

end LargePrime

section Unipotent

/-- **Theorem 1.6** (`thm:unipotent`): for a prime `p`, `s ≥ 1` and a symmetric generating set
`A` of `SL_n(F_p)` containing an element of support at most `s` whose order is divisible by `p`,
`diam ≤ n ^ (c s ^ 11) (log p) ^ (c s ^ 2)` for an absolute constant `c`. -/
theorem cayleyDiam_le_of_dvd_orderOf (hNori : NoriThmC) (hGur : GuralnickThm)
    (hLie : LieDimThm) (hBR : BoundedRankThm) (hHalasi : HalasiThm.{0}) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, 1 ≤ s → ∀ (n p : ℕ) [Fact p.Prime]
      (A : Set (SpecialLinearGroup (Fin n) (ZMod p))), IsSymmGen A →
      (∃ h ∈ A, h.val.supp ≤ s ∧ p ∣ orderOf h) →
      (cayleyDiam (SpecialLinearGroup (Fin n) (ZMod p)) A : ℝ) ≤
        (n : ℝ) ^ (c * (s : ℝ) ^ 11) * Real.logb 2 p ^ (c * (s : ℝ) ^ 2) := by
  obtain ⟨c₂, hc₂, h519⟩ := exists_mem_pow_isTransvection_of_orderOf hNori hGur hLie hBR
  obtain ⟨cBR, hcBR⟩ := hBR
  obtain ⟨C₀, hC₀, hC₀'⟩ := cayleyDiam_le_mul_of_mem_pow_isTransvection hHalasi
  obtain ⟨C₁, hC₁, hsmall⟩ := cayleyDiam_le_of_small_field hHalasi
  set cB : ℝ := max cBR 1 with hcB
  have hcB1 : 1 ≤ cB := le_max_right _ _
  refine ⟨C₁ * 157500 + c₂ + C₀ + 81 * cB, by positivity, ?_⟩
  intro s hs n p _ A hA ⟨h, hh, hsupp, hord⟩
  have hne : h ≠ 1 := by
    rintro rfl
    rw [orderOf_one] at hord
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 hord)
  have hn2 := two_le_of_ne_one hne
  obtain ⟨r, hr⟩ : ∃ r, h.val.supp = r := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := hr ▸ one_le_supp hne
  have hrs : r ≤ s := hr ▸ hsupp
  have hpge : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hL := one_le_logb_nat hpge
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hX : 1 ≤ (n : ℝ) * Real.logb 2 p := by nlinarith
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hrs' : (r : ℝ) ≤ s := by exact_mod_cast hrs
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hnat : (Nat.card (ZMod p)) = p := Nat.card_zmod p
  have hD0 : (certDegreeZero r : ℝ) ≤ 13124 * (r : ℝ) ^ 8 := by
    exact_mod_cast certDegreeZero_le r
  have hr8 : (r : ℝ) ^ 8 ≤ (s : ℝ) ^ 8 := pow_le_pow_left₀ (by linarith) hrs' 8
  have hs8 : (s : ℝ) ^ 8 ≤ (s : ℝ) ^ 11 := pow_le_pow_right₀ hs1 (by norm_num)
  have hs2 : (s : ℝ) ^ 2 ≤ (s : ℝ) ^ 11 := pow_le_pow_right₀ hs1 (by norm_num)
  have hs9 : (s : ℝ) ^ 9 * (s : ℝ) ^ 2 = (s : ℝ) ^ 11 := by ring
  have hs4 : (s : ℝ) ^ 4 ≤ (s : ℝ) ^ 8 := pow_le_pow_right₀ hs1 (by norm_num)
  have hs1_8 : (1 : ℝ) ≤ (s : ℝ) ^ 8 := one_le_pow₀ hs1
  have hs4' : (s : ℝ) ^ 4 ≤ (s : ℝ) ^ 11 := pow_le_pow_right₀ hs1 (by norm_num)
  have hs11 : (1 : ℝ) ≤ (s : ℝ) ^ 11 := one_le_pow₀ hs1
  have hC₁t : 0 ≤ C₁ * 157500 * (s : ℝ) ^ 11 := by positivity
  have hcBt : 0 ≤ 81 * cB * (s : ℝ) ^ 11 := by positivity
  have hc₂t : c₂ * (s : ℝ) ^ 8 ≤ c₂ * (s : ℝ) ^ 11 := mul_le_mul_of_nonneg_left hs8 hc₂.le
  have hc₂t2 : c₂ * (s : ℝ) ^ 2 ≤ c₂ * (s : ℝ) ^ 11 := mul_le_mul_of_nonneg_left hs2 hc₂.le
  have hC₀t : C₀ ≤ C₀ * (s : ℝ) ^ 11 := le_mul_of_one_le_right hC₀ hs11
  have hT : (3 * (3 * r + 1) * (certDegreeZero r + 1) : ℝ) ≤ 157500 * (s : ℝ) ^ 9 := by
    have h1 : (3 * (r : ℝ) + 1) ≤ 4 * s := by linarith
    have h2 : (certDegreeZero r : ℝ) + 1 ≤ 13125 * (s : ℝ) ^ 8 := by nlinarith
    have h3 : (s : ℝ) ^ 9 = s * (s : ℝ) ^ 8 := by ring
    calc (3 * (3 * r + 1) * (certDegreeZero r + 1) : ℝ)
        ≤ 3 * (4 * s) * (13125 * (s : ℝ) ^ 8) := by gcongr
      _ = 157500 * (s : ℝ) ^ 9 := by rw [h3]; ring
  by_cases hpT : 3 * (3 * r + 1) * (certDegreeZero r + 1) < p
  · -- large `p`
    by_cases hnr : 3 * r ≤ n
    · obtain ⟨m, hm1, hm2, ht⟩ := h519 r hr1 n p hnr hpT A hA h hh hr (Or.inl hord)
      have hm1' := one_le_of_mem_pow_isTransvection ht
      have hdiam := hC₀' n hn2 (ZMod p) A hA m hm1' ht
      rw [hnat] at hdiam
      have hmb : (m : ℝ) ≤ (n : ℝ) ^ (c₂ * (s : ℝ) ^ 8) * Real.logb 2 p ^ (c₂ * (s : ℝ) ^ 2) := by
        refine hm2.trans (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hn1 ?_)
          (Real.rpow_le_rpow_of_exponent_le hL ?_) (by positivity) (by positivity))
        · exact mul_le_mul_of_nonneg_left hr8 hc₂.le
        · refine mul_le_mul_of_nonneg_left ?_ hc₂.le
          exact pow_le_pow_left₀ (by linarith) hrs' 2
      calc (cayleyDiam (SpecialLinearGroup (Fin n) (ZMod p)) A : ℝ)
          ≤ m * ((n : ℝ) * Real.logb 2 p) ^ C₀ := hdiam
        _ ≤ ((n : ℝ) ^ (c₂ * (s : ℝ) ^ 8) * Real.logb 2 p ^ (c₂ * (s : ℝ) ^ 2)) *
            ((n : ℝ) * Real.logb 2 p) ^ C₀ := by gcongr
        _ = (n : ℝ) ^ (c₂ * (s : ℝ) ^ 8 + C₀) * Real.logb 2 p ^ (c₂ * (s : ℝ) ^ 2 + C₀) := by
            rw [Real.mul_rpow (by linarith) (by linarith), Real.rpow_add (by linarith),
              Real.rpow_add (by linarith)]
            ring
        _ ≤ _ := by
            refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le hn1 ?_)
              (Real.rpow_le_rpow_of_exponent_le hL ?_) (by positivity) (by positivity)
            · linarith
            · have := mul_le_mul_of_nonneg_left (one_le_pow₀ hs1 : (1 : ℝ) ≤ (s : ℝ) ^ 2) hC₀
              nlinarith [mul_nonneg hC₁.le (by positivity : (0 : ℝ) ≤ (s : ℝ) ^ 2),
                mul_nonneg (by linarith : (0 : ℝ) ≤ cB) (by positivity : (0 : ℝ) ≤ (s : ℝ) ^ 2)]
    · push Not at hnr
      have hp2 : 2 * Fintype.card (Fin n) < p := by
        rw [Fintype.card_fin]
        have : ((2 * n : ℕ) : ℝ) < p := by
          have : (n : ℝ) < 3 * r := by exact_mod_cast hnr
          have : (3 * (3 * r + 1) * (certDegreeZero r + 1) : ℝ) < p := by exact_mod_cast hpT
          push_cast
          nlinarith [(Nat.cast_nonneg (certDegreeZero r) : (0 : ℝ) ≤ _)]
        exact_mod_cast this
      have hd := hcBR (Fin n) (by rwa [Fintype.card_fin]) p hp2 A hA
      rw [Fintype.card_fin] at hd
      have hnr' : (n : ℝ) ≤ 3 * s := by
        have : (n : ℝ) ≤ 3 * r := by exact_mod_cast hnr.le
        linarith
      have hn4 : (n : ℝ) ^ 4 ≤ 81 * (s : ℝ) ^ 4 := by
        calc (n : ℝ) ^ 4 ≤ (3 * (s : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) hnr' 4
          _ = 81 * (s : ℝ) ^ 4 := by ring
      have hn2s : (n : ℝ) ^ 2 ≤ 9 * (s : ℝ) ^ 2 := by
        calc (n : ℝ) ^ 2 ≤ (3 * (s : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hnr' 2
          _ = 9 * (s : ℝ) ^ 2 := by ring
      refine hd.trans (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hn1 ?_)
        (Real.rpow_le_rpow_of_exponent_le hL ?_) (by positivity) (by positivity))
      · have h1 := mul_le_mul_of_nonneg_left hn4 (by linarith : (0 : ℝ) ≤ cB)
        have h2 := mul_le_mul_of_nonneg_left hs4' (by positivity : (0 : ℝ) ≤ 81 * cB)
        have h3 : cBR * (n : ℝ) ^ 4 ≤ cB * (n : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        have h5 : 0 ≤ c₂ * (s : ℝ) ^ 11 := by positivity
        have h6 : 0 ≤ C₀ * (s : ℝ) ^ 11 := by positivity
        nlinarith
      · have h1 := mul_le_mul_of_nonneg_left hn2s (by linarith : (0 : ℝ) ≤ cB)
        have h3 : cBR * (n : ℝ) ^ 2 ≤ cB * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        have h4 : 0 ≤ (s : ℝ) ^ 2 := by positivity
        nlinarith [mul_nonneg hC₁.le h4, mul_nonneg hc₂.le h4, mul_nonneg hC₀ h4,
          mul_nonneg (by linarith : (0 : ℝ) ≤ cB) h4]
  · -- small `p`: Theorem 1.4
    push Not at hpT
    have hd := hsmall s hs n (ZMod p) A hA ⟨h, hh, hne, hsupp⟩
    rw [hnat] at hd
    have hpR : (p : ℝ) ≤ 157500 * (s : ℝ) ^ 9 := by
      have : (p : ℝ) ≤ 3 * (3 * r + 1) * (certDegreeZero r + 1) := by exact_mod_cast hpT
      linarith
    have hexp : C₁ * p * (s : ℝ) ^ 2 ≤ (C₁ * 157500 + c₂ + C₀ + 81 * cB) * (s : ℝ) ^ 11 := by
      have h1 : C₁ * p * (s : ℝ) ^ 2 ≤ C₁ * (157500 * (s : ℝ) ^ 9) * (s : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hpR hC₁.le
        exact mul_le_mul_of_nonneg_right this (by positivity)
      have h2 : C₁ * (157500 * (s : ℝ) ^ 9) * (s : ℝ) ^ 2 = C₁ * 157500 * (s : ℝ) ^ 11 := by
        rw [← hs9]; ring
      have h5 : 0 ≤ c₂ * (s : ℝ) ^ 11 := by positivity
      have h6 : 0 ≤ C₀ * (s : ℝ) ^ 11 := by positivity
      have h7 : 0 ≤ cB * (s : ℝ) ^ 11 := by positivity
      linarith
    refine hd.trans ?_
    have hn_le : (n : ℝ) ^ (C₁ * p * (s : ℝ) ^ 2) ≤
        (n : ℝ) ^ ((C₁ * 157500 + c₂ + C₀ + 81 * cB) * (s : ℝ) ^ 11) :=
      Real.rpow_le_rpow_of_exponent_le hn1 hexp
    have hL1 : 1 ≤ Real.logb 2 p ^ ((C₁ * 157500 + c₂ + C₀ + 81 * cB) * (s : ℝ) ^ 2) :=
      Real.one_le_rpow hL (by positivity)
    calc (n : ℝ) ^ (C₁ * p * (s : ℝ) ^ 2)
        ≤ (n : ℝ) ^ ((C₁ * 157500 + c₂ + C₀ + 81 * cB) * (s : ℝ) ^ 11) * 1 := by
          rw [mul_one]; exact hn_le
      _ ≤ _ := mul_le_mul_of_nonneg_left hL1 (by positivity)

end Unipotent
