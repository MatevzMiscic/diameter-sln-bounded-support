import DiameterSLn.External.Statements.LarsenPink
import DiameterSLn.Paper.StrongCertificate
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The size of `D(s)` in the general case (§6.2, eq. (12))

`Dsq B K s o = 2 s + 2 B (dim P_B)² + (N K)³` with `N = 3 s`, `B = B(N)`, `K = K(N)`.
Given the growth of `B` and `K` from `BajpaiDonaThm`, it is at most
`exp (exp (c s^10 log s))` for `s ≥ 2`.
-/

open Real Matrix

section Analysis

theorem sq_le_four_mul_exp {t : ℝ} (ht : 0 ≤ t) : t ^ 2 ≤ 4 * exp t := by
  have h1 : t / 2 ≤ exp (t / 2) := by linarith [add_one_le_exp (t / 2)]
  have h2 : (t / 2) ^ 2 ≤ exp (t / 2) ^ 2 := by gcongr
  have h3 : exp (t / 2) ^ 2 = exp t := by
    rw [sq, ← exp_add]
    ring_nf
  nlinarith

theorem le_exp_of_le_mul_sq {t M x : ℝ} (ht : 1 ≤ t) (hM : 0 ≤ M) (hx : x ≤ M * t ^ 2) :
    x ≤ exp ((1 + 4 * M) * t) := by
  have h1 := sq_le_four_mul_exp (by linarith : 0 ≤ t)
  have h2 : 4 * M ≤ exp (4 * M) := by linarith [add_one_le_exp (4 * M)]
  calc x ≤ M * t ^ 2 := hx
    _ ≤ M * (4 * exp t) := by gcongr
    _ = (4 * M) * exp t := by ring
    _ ≤ exp (4 * M) * exp t := by gcongr
    _ = exp (4 * M + t) := (exp_add _ _).symm
    _ ≤ exp ((1 + 4 * M) * t) := by
      apply exp_le_exp.2
      nlinarith

theorem two_le_exp_one : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]

theorem le_exp_self (x : ℝ) : x ≤ exp x := by linarith [add_one_le_exp x]

end Analysis

section Terms

/-- The quantity `s^10 log₂ s`. -/
noncomputable abbrev tt (s : ℕ) : ℝ := (s : ℝ) ^ 10 * logb 2 s

theorem one_le_logb_two {s : ℕ} (hs : 2 ≤ s) : 1 ≤ logb 2 (s : ℝ) := by
  have := Real.logb_le_logb_of_le (b := 2) one_lt_two (by norm_num)
    (by exact_mod_cast hs : (2 : ℝ) ≤ s)
  rwa [Real.logb_self_eq_one one_lt_two] at this

theorem one_le_tt {s : ℕ} (hs : 2 ≤ s) : 1 ≤ tt s := by
  have h1 := one_le_logb_two hs
  have h2 : (1 : ℝ) ≤ (s : ℝ) ^ 10 :=
    one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ s))
  unfold tt
  nlinarith

theorem pow_le_tt {s : ℕ} (hs : 2 ≤ s) {k : ℕ} (hk : k ≤ 10) : (s : ℝ) ^ k ≤ tt s := by
  have h1 := one_le_logb_two hs
  have h2 : (s : ℝ) ^ k ≤ (s : ℝ) ^ 10 :=
    pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ s)) hk
  unfold tt
  nlinarith [pow_pos (by exact_mod_cast (by omega : 0 < s) : (0 : ℝ) < s) 10]

theorem logb_three_mul_le {s : ℕ} (hs : 2 ≤ s) : logb 2 ((3 * s : ℕ) : ℝ) ≤ 3 * logb 2 s := by
  have h0 : (0 : ℝ) < ((3 * s : ℕ) : ℝ) := by positivity
  have h3 : ((3 * s : ℕ) : ℝ) ≤ (s : ℝ) ^ 3 := by
    have : (2 : ℝ) ≤ s := by exact_mod_cast hs
    push_cast
    nlinarith [mul_pos (by linarith : (0 : ℝ) < s) (by linarith : (0 : ℝ) < s)]
  calc logb 2 ((3 * s : ℕ) : ℝ) ≤ logb 2 ((s : ℝ) ^ 3) :=
        Real.logb_le_logb_of_le one_lt_two h0 h3
    _ = 3 * logb 2 s := by rw [Real.logb_pow]; norm_num

/-- `N^k log₂ N` for `N = 3 s`. -/
theorem Nk_logb_le {s : ℕ} (hs : 2 ≤ s) {k : ℕ} (hk : k ≤ 10) :
    ((3 * s : ℕ) : ℝ) ^ k * logb 2 ((3 * s : ℕ) : ℝ) ≤ 3 ^ (k + 1) * tt s := by
  have h1 := logb_three_mul_le hs
  have h2 := pow_le_tt hs hk
  have h3 : (0 : ℝ) ≤ logb 2 (s : ℝ) := by linarith [one_le_logb_two hs]
  have h4 : (s : ℝ) ^ k * logb 2 s ≤ tt s := by
    calc (s : ℝ) ^ k * logb 2 s ≤ (s : ℝ) ^ 10 * logb 2 s := by
          gcongr
          exact_mod_cast (by omega : 1 ≤ s)
      _ = tt s := rfl
  have e : ((3 * s : ℕ) : ℝ) = 3 * s := by push_cast; ring
  rw [e] at h1 ⊢
  calc ((3 : ℝ) * s) ^ k * logb 2 (3 * (s : ℝ)) ≤ (3 * s) ^ k * (3 * logb 2 s) := by
        gcongr
    _ = 3 ^ (k + 1) * ((s : ℝ) ^ k * logb 2 s) := by ring
    _ ≤ 3 ^ (k + 1) * tt s := by gcongr

end Terms

section Bounds

theorem dimPB_le {s : ℕ} (o : Fin 3 × Fin s) (B : ℕ) : dimPB o B ≤ (B + 1) ^ (81 * s ^ 4) := by
  have hcardI : Fintype.card (SlIndex o) = (3 * s) ^ 2 - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    simp [sq]
  have hcard : Fintype.card (SlIndex o × SlIndex o) ≤ 81 * s ^ 4 := by
    rw [Fintype.card_prod, hcardI, ← sq]
    calc (((3 * s) ^ 2 - 1) ^ 2) ≤ ((3 * s) ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.sub_le _ _) 2
      _ = 81 * s ^ 4 := by ring
  exact (natCard_mon_le _ B).trans (Nat.pow_le_pow_right (Nat.succ_pos B) hcard)

theorem term_two {s B D : ℕ} (hs : 2 ≤ s) {a : ℝ} (ha : 1 ≤ a)
    (hB : (B : ℝ) ≤ exp (a * tt s)) (hD : D ≤ (B + 1) ^ (81 * s ^ 4)) :
    ((2 * B * D ^ 2 : ℕ) : ℝ) ≤ exp (exp ((1 + 4 * (326 * a)) * tt s)) := by
  have ht := one_le_tt hs
  set E := exp (a * tt s) with hEdef
  have hE2 : 2 ≤ E := two_le_exp_one.trans (exp_le_exp.2 (by nlinarith))
  have hB1 : (B : ℝ) + 1 ≤ E ^ 2 := by nlinarith
  set m := 81 * s ^ 4 with hm
  have hDr : (D : ℝ) ≤ (E ^ 2) ^ m := by
    calc (D : ℝ) ≤ ((B + 1 : ℕ) : ℝ) ^ m := by exact_mod_cast hD
      _ ≤ (E ^ 2) ^ m := pow_le_pow_left₀ (by positivity) (by push_cast; exact hB1) _
  have hprod : ((2 * B * D ^ 2 : ℕ) : ℝ) ≤ E ^ (2 + 4 * m) := by
    push_cast
    have h2B : 2 * (B : ℝ) ≤ E * E := mul_le_mul hE2 hB (by positivity) (by linarith)
    have hD2 : (D : ℝ) ^ 2 ≤ ((E ^ 2) ^ m) ^ 2 := pow_le_pow_left₀ (by positivity) hDr 2
    calc 2 * (B : ℝ) * (D : ℝ) ^ 2 ≤ (E * E) * ((E ^ 2) ^ m) ^ 2 :=
          mul_le_mul h2B hD2 (by positivity) (by positivity)
      _ = E ^ (2 + 4 * m) := by ring
  have hexp : E ^ (2 + 4 * m) = exp (((2 + 4 * m : ℕ) : ℝ) * (a * tt s)) := by
    rw [Real.exp_nat_mul]
  have hs4 : (1 : ℝ) ≤ (s : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ s))
  have hs4t : (s : ℝ) ^ 4 ≤ tt s := pow_le_tt hs (by norm_num)
  have hcoef : ((2 + 4 * m : ℕ) : ℝ) ≤ 326 * tt s := by
    rw [hm]
    push_cast
    nlinarith
  have hat : 0 ≤ a * tt s := by positivity
  have hlin : ((2 + 4 * m : ℕ) : ℝ) * (a * tt s) ≤ (326 * a) * tt s ^ 2 := by
    calc ((2 + 4 * m : ℕ) : ℝ) * (a * tt s) ≤ (326 * tt s) * (a * tt s) :=
          mul_le_mul_of_nonneg_right hcoef hat
      _ = (326 * a) * tt s ^ 2 := by ring
  calc ((2 * B * D ^ 2 : ℕ) : ℝ) ≤ E ^ (2 + 4 * m) := hprod
    _ = exp (((2 + 4 * m : ℕ) : ℝ) * (a * tt s)) := hexp
    _ ≤ exp (exp ((1 + 4 * (326 * a)) * tt s)) :=
        exp_le_exp.2 (le_exp_of_le_mul_sq ht (by positivity) hlin)

theorem term_three {s K : ℕ} (hs : 2 ≤ s) {b : ℝ} (hb : 1 ≤ b)
    (hK : (K : ℝ) ≤ exp (exp (b * tt s))) :
    (((3 * s * K) ^ 3 : ℕ) : ℝ) ≤ exp (exp ((b + 4) * tt s)) := by
  have ht := one_le_tt hs
  have hst : (s : ℝ) ≤ tt s := by
    simpa using pow_le_tt hs (k := 1) (by norm_num)
  have htb : tt s ≤ exp (b * tt s) := by
    calc tt s ≤ b * tt s := by nlinarith
      _ ≤ _ := le_exp_self _
  have h1 : ((3 * s * K : ℕ) : ℝ) ≤ exp (3 * s + exp (b * tt s)) := by
    push_cast
    rw [exp_add]
    exact mul_le_mul (le_exp_self _) hK (by positivity) (by positivity)
  have h12 : (12 : ℝ) ≤ exp 4 := by
    have : exp 4 = exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    nlinarith [two_le_exp_one, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) two_le_exp_one 4]
  calc (((3 * s * K) ^ 3 : ℕ) : ℝ) = ((3 * s * K : ℕ) : ℝ) ^ 3 := by push_cast; ring
    _ ≤ exp (3 * s + exp (b * tt s)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
    _ = exp (3 * (3 * s + exp (b * tt s))) := by
        rw [← Real.exp_nat_mul]; norm_num
    _ ≤ exp (exp ((b + 4) * tt s)) := by
        apply exp_le_exp.2
        calc 3 * (3 * (s : ℝ) + exp (b * tt s)) ≤ 12 * exp (b * tt s) := by linarith
          _ ≤ exp 4 * exp (b * tt s) := by gcongr
          _ = exp (b * tt s + 4) := by rw [← exp_add]; ring_nf
          _ ≤ exp ((b + 4) * tt s) := exp_le_exp.2 (by nlinarith)

end Bounds

section Main

/-- The degree `D(s) = 2 s + 2 B (dim P_B)² + (N K(N))³` of eq. (12), with `N = 3 s`, `B = B(N)`,
`K = K(N)`. -/
noncomputable def Dsq (B K : ℕ → ℕ) (s : ℕ) (o : Fin 3 × Fin s) : ℕ :=
  2 * s + 2 * B (3 * s) * dimPB o (B (3 * s)) ^ 2 + (3 * s * K (3 * s)) ^ 3

/-- **Equation (12)** (`lem:Dsq-asymp`): `D(s) = exp(exp(O(s^10 log s)))` for `s ≥ 2`, given the
growth of `B(N)` and `K(N)` from `BajpaiDonaThm`. -/
theorem exists_Dsq_le {B K : ℕ → ℕ} (hBD : BajpaiDonaThm B K) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, 2 ≤ s → ∀ o : Fin 3 × Fin s,
      (Dsq B K s o : ℝ) ≤ exp (exp (c * (s ^ 10 * logb 2 s))) := by
  obtain ⟨⟨c1, hc1, hB⟩, ⟨c2, hc2, hK⟩, -⟩ := hBD
  set a : ℝ := 3 ^ 7 * c1 + 1 with ha
  set b : ℝ := 3 ^ 11 * c2 + 1 with hb
  have ha1 : 1 ≤ a := by rw [ha]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) 7]
  have hb1 : 1 ≤ b := by rw [hb]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) 11]
  set C : ℝ := 1 + (1 + 4 * (326 * a)) + (b + 4) with hC
  have hCpos : 0 < C := by rw [hC]; positivity
  refine ⟨C + 1, by positivity, fun s hs o => ?_⟩
  have ht := one_le_tt hs
  have hN : 2 ≤ 3 * s := by omega
  have hBr : (B (3 * s) : ℝ) ≤ exp (a * tt s) := by
    refine (hB (3 * s) hN).trans (exp_le_exp.2 ?_)
    have := Nk_logb_le hs (k := 6) (by norm_num)
    calc c1 * (((3 * s : ℕ) : ℝ) ^ 6 * logb 2 ((3 * s : ℕ) : ℝ)) ≤ c1 * (3 ^ 7 * tt s) := by
          gcongr
      _ ≤ a * tt s := by rw [ha]; nlinarith
  have hKr : (K (3 * s) : ℝ) ≤ exp (exp (b * tt s)) := by
    refine (hK (3 * s) hN).trans (exp_le_exp.2 (exp_le_exp.2 ?_))
    have := Nk_logb_le hs (k := 10) (by norm_num)
    calc c2 * (((3 * s : ℕ) : ℝ) ^ 10 * logb 2 ((3 * s : ℕ) : ℝ)) ≤ c2 * (3 ^ 11 * tt s) := by
          gcongr
      _ ≤ b * tt s := by rw [hb]; nlinarith
  have h1 : ((2 * s : ℕ) : ℝ) ≤ exp (exp (1 * tt s)) := by
    have hst : (s : ℝ) ≤ tt s := by simpa using pow_le_tt hs (k := 1) (by norm_num)
    have : (2 : ℝ) * s ≤ tt s := by
      have h2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
      have : (s : ℝ) ^ 2 ≤ tt s := pow_le_tt hs (by norm_num)
      nlinarith
    calc ((2 * s : ℕ) : ℝ) = 2 * s := by push_cast; ring
      _ ≤ tt s := this
      _ ≤ exp (1 * tt s) := by rw [one_mul]; exact le_exp_self _
      _ ≤ exp (exp (1 * tt s)) := le_exp_self _
  have h2 := term_two hs ha1 hBr (dimPB_le o (B (3 * s)))
  have h3 := term_three hs hb1 hKr
  have hmono : ∀ c' : ℝ, c' ≤ C → exp (exp (c' * tt s)) ≤ exp (exp (C * tt s)) := fun c' h =>
    exp_le_exp.2 (exp_le_exp.2 (mul_le_mul_of_nonneg_right h (by linarith)))
  have hX3 : (3 : ℝ) ≤ exp (exp (C * tt s)) := by
    have h5 : 2 ≤ exp (C * tt s) := by nlinarith [add_one_le_exp (C * tt s)]
    calc (3 : ℝ) ≤ exp 2 := by
          have : exp 2 = exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          rw [this]; nlinarith [two_le_exp_one]
      _ ≤ _ := exp_le_exp.2 h5
  set X := exp (exp (C * tt s)) with hX
  have hsum : (Dsq B K s o : ℝ) ≤ 3 * X := by
    have e : (Dsq B K s o : ℝ) = ((2 * s : ℕ) : ℝ) +
        ((2 * B (3 * s) * dimPB o (B (3 * s)) ^ 2 : ℕ) : ℝ) +
        (((3 * s * K (3 * s)) ^ 3 : ℕ) : ℝ) := by
      unfold Dsq; push_cast; ring
    rw [e]
    have a1 := h1.trans (hmono 1 (by rw [hC]; nlinarith [ha1]))
    have a2 := h2.trans (hmono _ (by rw [hC]; linarith))
    have a3 := h3.trans (hmono _ (by rw [hC]; linarith))
    linarith
  calc (Dsq B K s o : ℝ) ≤ 3 * X := hsum
    _ ≤ X * X := by nlinarith
    _ = exp (2 * exp (C * tt s)) := by rw [hX, ← exp_add]; ring_nf
    _ ≤ exp (exp (C * tt s + 1)) := by
        apply exp_le_exp.2
        rw [exp_add]
        nlinarith [two_le_exp_one, exp_pos (C * tt s)]
    _ ≤ exp (exp ((C + 1) * tt s)) := exp_le_exp.2 (exp_le_exp.2 (by nlinarith))

end Main
