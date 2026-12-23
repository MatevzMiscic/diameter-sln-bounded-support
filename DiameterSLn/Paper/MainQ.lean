import DiameterSLn.Paper.DExp
import DiameterSLn.Paper.MainPrime
import DiameterSLn.Paper.TransvectionQ
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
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
import Mathlib.Tactic.SplitIfs

/-!
# Theorem 1.5 for arbitrary finite fields (`thm:largep`, §6.4)

For `s ≥ 2` and `q > C(s)` with `C(s) = exp (exp (O (s^10 log s)))`, every symmetric generating set
of `SL_n(F_q)` containing a nonidentity element of support at most `s` has diameter at most
`(n log q) ^ C(s)`.
-/

open Module Matrix Matrix.SpecialLinearGroup Real
open scoped Pointwise

/-- `2 ^ (2 ^ y) * L ^ y ≤ b ^ (2 ^ y + y)` for `2 ≤ b`, `1 ≤ L ≤ b`, `0 ≤ y`. -/
theorem two_pow_two_pow_mul_le {b L y : ℝ} (hb : 2 ≤ b) (hL : 1 ≤ L) (hLb : L ≤ b) (hy : 0 ≤ y) :
    (2 : ℝ) ^ ((2 : ℝ) ^ y) * L ^ y ≤ b ^ ((2 : ℝ) ^ y + y) := by
  rw [Real.rpow_add (by linarith)]
  exact mul_le_mul (Real.rpow_le_rpow (by norm_num) hb (by positivity))
    (Real.rpow_le_rpow (by linarith) hLb hy) (by positivity) (by positivity)

/-- The index `(0, 0)` of `Fin 3 × Fin r`, for `r ≥ 1`. -/
def firstIdx (r : ℕ) (h : 1 ≤ r) : Fin 3 × Fin r := (0, ⟨0, h⟩)

/-- `D(r)` as a real number, `0` for `r = 0`. -/
noncomputable def Dq (B K : ℕ → ℕ) (r : ℕ) : ℝ :=
  if h : 1 ≤ r then (Dsq B K r (firstIdx r h) : ℝ) else 0

theorem Dq_nonneg (B K : ℕ → ℕ) (r : ℕ) : 0 ≤ Dq B K r := by
  unfold Dq
  split_ifs <;> positivity

theorem dexpBdd_Dq {B K : ℕ → ℕ} (hBD : BajpaiDonaThm B K) : DExpBdd (Dq B K) := by
  obtain ⟨c, hc, h⟩ := exists_Dsq_le hBD
  refine ⟨c, hc, fun r hr => ⟨Dq_nonneg B K r, ?_⟩⟩
  have h1 : 1 ≤ r := by omega
  simp only [Dq, h1, ↓reduceDIte]
  exact h r hr _

/-- The function whose majorant gives `C(s)`. -/
noncomputable def thresholdQ (B K : ℕ → ℕ) (cc C₀ : ℝ) (r : ℕ) : ℝ :=
  (9 * (r : ℝ) + 3) * (Dq B K r + 1) + 2 * Dq B K r +
    (((2 : ℝ) ^ (27 * cc * ((r : ℝ) ^ 2 * logb 2 r)) + 27 * cc * ((r : ℝ) ^ 2 * logb 2 r)) + C₀)

theorem dexpBdd_thresholdQ {B K : ℕ → ℕ} (hBD : BajpaiDonaThm B K) {cc C₀ : ℝ} (hcc : 0 ≤ cc)
    (hC₀ : 0 ≤ C₀) : DExpBdd (thresholdQ B K cc C₀) := by
  have hD := dexpBdd_Dq hBD
  have c9 : DExpBdd fun _ => (9 : ℝ) := by
    simpa using DExpBdd.const (9 : ℝ)
  have c3 : DExpBdd fun _ => (3 : ℝ) := by
    simpa using DExpBdd.const (3 : ℝ)
  have c2 : DExpBdd fun _ => (2 : ℝ) := by
    simpa using DExpBdd.const (2 : ℝ)
  have c1 : DExpBdd fun _ => (1 : ℝ) := by
    simpa using DExpBdd.const (1 : ℝ)
  have cC : DExpBdd fun _ => C₀ := by
    simpa [abs_of_nonneg hC₀] using DExpBdd.const C₀
  have h := ((((c9.mul DExpBdd.natCast).add c3).mul (hD.add c1)).add (c2.mul hD)).add
    (((DExpBdd.rpow_two (c := 27 * cc) (by positivity)).add
      (DExpBdd.linX (c := 27 * cc) (by positivity))).add cC)
  exact h

theorem X_nonneg_of_one_le {r : ℕ} (hr : 1 ≤ r) : 0 ≤ (r : ℝ) ^ 2 * logb 2 r := by
  have : 0 ≤ logb 2 (r : ℝ) := logb_nonneg one_lt_two (by exact_mod_cast hr)
  positivity

theorem thresholdQ_ge {B K : ℕ → ℕ} {cc C₀ : ℝ} (hcc : 0 ≤ cc) (hC₀ : 0 ≤ C₀) {r : ℕ}
    (hr : 1 ≤ r) :
    (9 * (r : ℝ) + 3) * (Dq B K r + 1) ≤ thresholdQ B K cc C₀ r ∧
    2 * Dq B K r + (2 : ℝ) ^ (27 * cc * ((r : ℝ) ^ 2 * logb 2 r)) +
      27 * cc * ((r : ℝ) ^ 2 * logb 2 r) + C₀ ≤ thresholdQ B K cc C₀ r + 0 ∧
    C₀ ≤ thresholdQ B K cc C₀ r := by
  have hD := Dq_nonneg B K r
  have hX := X_nonneg_of_one_le hr
  have hp : 0 ≤ (2 : ℝ) ^ (27 * cc * ((r : ℝ) ^ 2 * logb 2 r)) := by positivity
  have hl : 0 ≤ 27 * cc * ((r : ℝ) ^ 2 * logb 2 r) := by positivity
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  unfold thresholdQ
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_nonneg hr0 hD]

/-- **Theorem 1.5** (`thm:largep`), general finite fields: there is
`C(s) = exp (exp (O (s^10 log s)))` such that for `s ≥ 2` and `q > C(s)`, every symmetric
generating set `A` of `SL_n(F_q)` containing a nonidentity element of support at most `s` has
`diam(SL_n(F_q), A) ≤ (n log q) ^ C(s)`. -/
theorem cayleyDiam_le_of_large_field (hHalasi : HalasiThm.{0})
    (hBD : ∃ B K : ℕ → ℕ, BajpaiDonaThm B K) (hSt : SteinbergThm) (hHe : HeintzThm)
    (hSL : BoundedRankSLThm) (hSU : BoundedRankSUThm) :
    ∃ C : ℕ → ℝ, (∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, 2 ≤ s →
        C s ≤ Real.exp (Real.exp (c * ((s : ℝ) ^ 10 * Real.logb 2 s)))) ∧
      ∀ s : ℕ, 2 ≤ s → ∀ (n : ℕ) (F : Type) [Field F] [Finite F], C s < Nat.card F →
      ∀ A : Set (SpecialLinearGroup (Fin n) F), IsSymmGen A →
      (∃ h ∈ A, h ≠ 1 ∧ h.val.supp ≤ s) →
      (cayleyDiam (SpecialLinearGroup (Fin n) F) A : ℝ) ≤
        ((n : ℝ) * Real.logb 2 (Nat.card F)) ^ C s := by
  obtain ⟨B, K, hBD'⟩ := hBD
  obtain ⟨cP, hcP, hP⟩ := exists_mem_pow_isTransvection_of_large_field hBD' hSt hHe hSL hSU
  obtain ⟨C₀, hC₀, hC₀'⟩ := cayleyDiam_le_mul_of_mem_pow_isTransvection hHalasi
  obtain ⟨cSL, hcSL⟩ := hSL
  set cc : ℝ := max cP (max cSL 1) with hcc
  have hcc1 : 1 ≤ cc := (le_max_right _ _).trans' (le_max_right _ _)
  have hcPcc : cP ≤ cc := le_max_left _ _
  have hcSLcc : cSL ≤ cc := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨C, hCg, c', hc', hCle⟩ := exists_monotone_envelope_dexp
    (dexpBdd_thresholdQ hBD' (by linarith : 0 ≤ cc) hC₀)
  refine ⟨C, ⟨c', hc', hCle⟩, fun s hs n F _ _ hq A hA ⟨h, hh, hne, hsupp⟩ => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, h.val.supp = r := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := hr ▸ one_le_supp hne
  have hrs : r ≤ s := hr ▸ hsupp
  have hn2 := two_le_of_ne_one hne
  have hGr : thresholdQ B K cc C₀ r ≤ C s := hCg r s hr1 hrs
  obtain ⟨hg1, hg2, hg3⟩ := thresholdQ_ge (B := B) (K := K) (by linarith : 0 ≤ cc) hC₀ hr1
  have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
  have hL := one_le_logb_nat hq2
  set Lq := Real.logb 2 (Nat.card F : ℝ) with hLq
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hbase : 2 ≤ (n : ℝ) * Lq := by nlinarith
  have hLb : Lq ≤ (n : ℝ) * Lq := by nlinarith
  have hnb : (n : ℝ) ≤ n * Lq := by nlinarith
  have hbase1 : (1 : ℝ) ≤ n * Lq := by linarith
  have hfin : ∀ E : ℝ, E ≤ thresholdQ B K cc C₀ r →
      ((n : ℝ) * Lq) ^ E ≤ ((n : ℝ) * Lq) ^ C s := fun E hE =>
    Real.rpow_le_rpow_of_exponent_le hbase1 (hE.trans hGr)
  rcases Nat.lt_or_ge r 2 with hr2 | hr2
  · obtain rfl : r = 1 := by omega
    have ht : ∃ t ∈ A ^ 1, t.IsTransvection := ⟨h, by simpa using hh, hr⟩
    have := hC₀' n hn2 F A hA 1 le_rfl ht
    refine this.trans ?_
    rw [Nat.cast_one, one_mul]
    exact hfin _ hg3
  by_cases hnr : 3 * r ≤ n
  · -- large `n`: Proposition 6.11, then Halasi
    have hDq : Dq B K r = (Dsq B K r (firstIdx r hr1) : ℝ) := by simp [Dq, hr1]
    have hqbig : 3 * (3 * r + 1) * (Dsq B K r (firstIdx r hr1) + 1) < Nat.card F := by
      have : ((3 * (3 * r + 1) * (Dsq B K r (firstIdx r hr1) + 1) : ℕ) : ℝ) <
          (Nat.card F : ℝ) := by
        push_cast
        rw [← hDq]
        nlinarith [hg1, hGr, hq]
      exact_mod_cast this
    have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
    obtain ⟨m, hm, ht⟩ := hP r hr2 (firstIdx r hr1) (Fin n) (by simpa using hnr) (ringChar F) F
      hqbig A hA h hh hr
    have hm1 := one_le_of_mem_pow_isTransvection ht
    have hdiam := hC₀' n hn2 F A hA m hm1 ht
    simp only [Fintype.card_fin] at hm
    set X : ℝ := (r : ℝ) ^ 2 * logb 2 r with hX
    have hX0 : 0 ≤ X := X_nonneg_of_one_le hr1
    have hy0 : 0 ≤ cP * X := mul_nonneg hcP.le hX0
    have hyle : cP * X ≤ 27 * cc * X := by nlinarith
    have hnD : (n : ℝ) ^ (2 * Dsq B K r (firstIdx r hr1)) ≤
        ((n : ℝ) * Lq) ^ ((2 * Dq B K r)) := by
      rw [hDq, show (2 * (Dsq B K r (firstIdx r hr1) : ℝ)) =
        ((2 * Dsq B K r (firstIdx r hr1) : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      exact pow_le_pow_left₀ (by positivity) hnb _
    have hmb : (m : ℝ) ≤ ((n : ℝ) * Lq) ^ (2 * Dq B K r + ((2 : ℝ) ^ (cP * X) + cP * X)) := by
      rw [Real.rpow_add (by linarith)]
      calc (m : ℝ) ≤ (n : ℝ) ^ (2 * Dsq B K r (firstIdx r hr1)) * (2 ^ (2 ^ (cP * X)) *
            Lq ^ (cP * X)) := by rw [← mul_assoc]; exact hm
        _ ≤ _ := mul_le_mul hnD (two_pow_two_pow_mul_le hbase hL hLb hy0)
            (by positivity) (by positivity)
    calc (cayleyDiam (SpecialLinearGroup (Fin n) F) A : ℝ)
        ≤ m * ((n : ℝ) * Lq) ^ C₀ := hdiam
      _ ≤ ((n : ℝ) * Lq) ^ (2 * Dq B K r + ((2 : ℝ) ^ (cP * X) + cP * X)) *
          ((n : ℝ) * Lq) ^ C₀ := by gcongr
      _ = ((n : ℝ) * Lq) ^ (2 * Dq B K r + ((2 : ℝ) ^ (cP * X) + cP * X) + C₀) :=
          (Real.rpow_add (by linarith) _ _).symm
      _ ≤ _ := hfin _ (by
          have h2 : (2 : ℝ) ^ (cP * X) ≤ (2 : ℝ) ^ (27 * cc * X) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hyle
          linarith)
  · -- small `n`: bounded rank
    push Not at hnr
    have hd := hcSL (Fin n) (by simpa using hn2) F A hA
    rw [Fintype.card_fin] at hd
    have hmono := boundedRankBound_mono_c hcSLcc hq2 (d := n)
    set X : ℝ := (r : ℝ) ^ 2 * logb 2 r with hX
    have hnr' : (n : ℝ) ≤ 3 * r := by exact_mod_cast hnr.le
    have hr2' : (2 : ℝ) ≤ r := by exact_mod_cast hr2
    have hlogn : 0 ≤ logb 2 (n : ℝ) := logb_nonneg one_lt_two hn1
    have hlog3 : logb 2 (n : ℝ) ≤ 3 * logb 2 r := by
      have h1 : logb 2 (n : ℝ) ≤ logb 2 ((3 * r : ℕ) : ℝ) :=
        logb_le_logb_of_le one_lt_two (by linarith) (by push_cast; exact hnr')
      exact h1.trans (logb_three_mul_le hr2)
    have hy : (n : ℝ) ^ 2 * logb 2 n ≤ 27 * X := by
      have h0 : (0 : ℝ) ≤ logb 2 r := logb_nonneg one_lt_two (by linarith)
      calc (n : ℝ) ^ 2 * logb 2 n ≤ (3 * (r : ℝ)) ^ 2 * (3 * logb 2 r) :=
            mul_le_mul (pow_le_pow_left₀ (by linarith) hnr' 2) hlog3 hlogn (by positivity)
        _ = 27 * X := by rw [hX]; ring
    have hy0 : 0 ≤ cc * ((n : ℝ) ^ 2 * logb 2 n) := by positivity
    have hyle : cc * ((n : ℝ) ^ 2 * logb 2 n) ≤ 27 * cc * X := by nlinarith
    have hX0 : 0 ≤ X := X_nonneg_of_one_le hr1
    unfold boundedRankBound at hmono
    have hDq0 := Dq_nonneg B K r
    calc (cayleyDiam (SpecialLinearGroup (Fin n) F) A : ℝ)
        ≤ boundedRankBound cSL n (Nat.card F) := hd
      _ ≤ boundedRankBound cc n (Nat.card F) := hmono
      _ ≤ ((n : ℝ) * Lq) ^ ((2 : ℝ) ^ (cc * ((n : ℝ) ^ 2 * logb 2 n)) +
            cc * ((n : ℝ) ^ 2 * logb 2 n)) := two_pow_two_pow_mul_le hbase hL hLb hy0
      _ ≤ _ := hfin _ (by
          have h2 : (2 : ℝ) ^ (cc * ((n : ℝ) ^ 2 * logb 2 n)) ≤ (2 : ℝ) ^ (27 * cc * X) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hyle
          linarith)
