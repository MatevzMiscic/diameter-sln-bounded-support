import DiameterSLn.Paper.DsqAsymp
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Functions of size `exp (exp (O (s^10 log s)))`

`DExpBdd f` says that `0 ≤ f r ≤ exp (exp (c r^10 log₂ r))` for some `c > 0` and all `r ≥ 2`. It
is closed under sums, products and monotone majorants; this is used to bound the constant `C(s)` of
Theorem 1.5 (`thm:largep`).
-/

open Real

/-- `0 ≤ f r ≤ exp (exp (c · r^10 log₂ r))` for `r ≥ 2`. -/
def DExpBdd (f : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 2 ≤ r → 0 ≤ f r ∧ f r ≤ exp (exp (c * tt r))

namespace DExpBdd

theorem mono {f g : ℕ → ℝ} (hg : DExpBdd g) (h0 : ∀ r, 2 ≤ r → 0 ≤ f r)
    (h : ∀ r, 2 ≤ r → f r ≤ g r) : DExpBdd f := by
  obtain ⟨c, hc, hg⟩ := hg
  exact ⟨c, hc, fun r hr => ⟨h0 r hr, (h r hr).trans (hg r hr).2⟩⟩

theorem const (a : ℝ) : DExpBdd fun _ => |a| := by
  refine ⟨max 1 (log (log (|a| + 3))), by positivity, fun r hr => ⟨abs_nonneg _, ?_⟩⟩
  have h1 := one_le_tt hr
  have hpos : (0 : ℝ) < |a| + 3 := by positivity
  have hlog : 1 ≤ log (|a| + 3) := by
    rw [← log_exp 1]
    refine log_le_log (exp_pos 1) ?_
    have := exp_one_lt_d9
    linarith [abs_nonneg a]
  have hll : 0 ≤ log (log (|a| + 3)) := log_nonneg hlog
  calc |a| ≤ |a| + 3 := by linarith
    _ = exp (exp (log (log (|a| + 3)))) := by
        rw [exp_log (by linarith), exp_log hpos]
    _ ≤ _ := by
        refine exp_le_exp.2 (exp_le_exp.2 ?_)
        calc log (log (|a| + 3)) ≤ max 1 (log (log (|a| + 3))) * 1 := by
              rw [mul_one]; exact le_max_right _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

theorem prod_le {a b t : ℝ} (ha : 0 ≤ a) (ht : 1 ≤ t) :
    exp (exp (a * t)) * exp (exp (b * t)) ≤ exp (exp ((max a b + 1) * t)) := by
  have hA : exp (a * t) ≤ exp (max a b * t) :=
    exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  have hB : exp (b * t) ≤ exp (max a b * t) :=
    exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
  have hu : 1 ≤ exp (max a b * t) := one_le_exp (by positivity)
  have ht2 : 2 ≤ exp t := by linarith [add_one_le_exp t]
  calc exp (exp (a * t)) * exp (exp (b * t)) = exp (exp (a * t) + exp (b * t)) :=
        (exp_add _ _).symm
    _ ≤ exp (exp (max a b * t) * exp t) := by
        refine exp_le_exp.2 ?_
        nlinarith
    _ = exp (exp ((max a b + 1) * t)) := by
        rw [← exp_add]
        ring_nf

theorem mul {f g : ℕ → ℝ} (hf : DExpBdd f) (hg : DExpBdd g) : DExpBdd fun r => f r * g r := by
  obtain ⟨a, ha, hf⟩ := hf
  obtain ⟨b, hb, hg⟩ := hg
  refine ⟨max a b + 1, by positivity, fun r hr => ⟨mul_nonneg (hf r hr).1 (hg r hr).1, ?_⟩⟩
  exact (mul_le_mul (hf r hr).2 (hg r hr).2 (hg r hr).1 (exp_pos _).le).trans
    (prod_le ha.le (one_le_tt hr))

theorem add {f g : ℕ → ℝ} (hf : DExpBdd f) (hg : DExpBdd g) : DExpBdd fun r => f r + g r := by
  obtain ⟨a, ha, hf⟩ := hf
  obtain ⟨b, hb, hg⟩ := hg
  refine ⟨max a b + 1, by positivity, fun r hr => ⟨add_nonneg (hf r hr).1 (hg r hr).1, ?_⟩⟩
  have h1 := one_le_tt hr
  have hA : 2 ≤ exp (exp (a * tt r)) := by
    have : 1 ≤ exp (a * tt r) := one_le_exp (by positivity)
    have := add_one_le_exp (exp (a * tt r))
    have := add_one_le_exp (1 : ℝ)
    nlinarith [exp_one_lt_d9, add_one_le_exp (1 : ℝ), exp_le_exp.2 ‹1 ≤ exp (a * tt r)›]
  have hB : 2 ≤ exp (exp (b * tt r)) := by
    have : 1 ≤ exp (b * tt r) := one_le_exp (by positivity)
    nlinarith [exp_one_lt_d9, add_one_le_exp (1 : ℝ), exp_le_exp.2 ‹1 ≤ exp (b * tt r)›]
  calc f r + g r ≤ exp (exp (a * tt r)) + exp (exp (b * tt r)) := add_le_add (hf r hr).2 (hg r hr).2
    _ ≤ exp (exp (a * tt r)) * exp (exp (b * tt r)) := by nlinarith
    _ ≤ _ := prod_le ha.le h1

/-- `r ↦ r`. -/
theorem natCast : DExpBdd fun r : ℕ => (r : ℝ) := by
  refine ⟨1, one_pos, fun r hr => ⟨Nat.cast_nonneg r, ?_⟩⟩
  have h1 : (r : ℝ) ≤ tt r := by simpa using pow_le_tt hr (k := 1) (by norm_num)
  calc (r : ℝ) ≤ tt r := h1
    _ ≤ exp (tt r) := le_exp_self _
    _ ≤ exp (exp (1 * tt r)) := by
        rw [one_mul]
        exact exp_le_exp.2 (le_exp_self _)

theorem le_tt_X {r : ℕ} (hr : 2 ≤ r) : (r : ℝ) ^ 2 * logb 2 r ≤ tt r := by
  have h1 := one_le_logb_two hr
  have h2 : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 10 :=
    pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ r)) (by norm_num)
  exact mul_le_mul_of_nonneg_right h2 (by linarith)

theorem X_nonneg {r : ℕ} (hr : 2 ≤ r) : 0 ≤ (r : ℝ) ^ 2 * logb 2 r := by
  have := one_le_logb_two hr
  positivity

/-- `r ↦ c r² log₂ r` for `c ≥ 0`. -/
theorem linX {c : ℝ} (hc : 0 ≤ c) : DExpBdd fun r : ℕ => c * ((r : ℝ) ^ 2 * logb 2 r) := by
  refine ⟨c + 1, by linarith, fun r hr => ⟨mul_nonneg hc (X_nonneg hr), ?_⟩⟩
  have h1 := one_le_tt hr
  calc c * ((r : ℝ) ^ 2 * logb 2 r) ≤ c * tt r := mul_le_mul_of_nonneg_left (le_tt_X hr) hc
    _ ≤ exp (c * tt r) := le_exp_self _
    _ ≤ exp (exp (c * tt r)) := le_exp_self _ |> fun h => exp_le_exp.2 h
    _ ≤ _ := exp_le_exp.2 (exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (by linarith)))

/-- `r ↦ 2 ^ (c r² log₂ r)` for `c ≥ 0`. -/
theorem rpow_two {c : ℝ} (hc : 0 ≤ c) :
    DExpBdd fun r : ℕ => (2 : ℝ) ^ (c * ((r : ℝ) ^ 2 * logb 2 r)) := by
  refine ⟨c + 1, by linarith, fun r hr => ⟨by positivity, ?_⟩⟩
  have h1 := one_le_tt hr
  have hX : c * ((r : ℝ) ^ 2 * logb 2 r) ≤ exp ((c + 1) * tt r) :=
    calc c * ((r : ℝ) ^ 2 * logb 2 r) ≤ c * tt r := mul_le_mul_of_nonneg_left (le_tt_X hr) hc
      _ ≤ exp (c * tt r) := le_exp_self _
      _ ≤ exp ((c + 1) * tt r) := exp_le_exp.2 (by nlinarith)
  calc (2 : ℝ) ^ (c * ((r : ℝ) ^ 2 * logb 2 r)) ≤ exp (c * ((r : ℝ) ^ 2 * logb 2 r)) := by
        rw [Real.rpow_def_of_pos two_pos]
        refine exp_le_exp.2 ?_
        have : log 2 ≤ 1 := by linarith [log_two_lt_d9]
        have := mul_nonneg hc (X_nonneg hr)
        nlinarith
    _ ≤ _ := exp_le_exp.2 hX

end DExpBdd

theorem tt_mono {r s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) : tt r ≤ tt s := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hrs' : (r : ℝ) ≤ s := by exact_mod_cast hrs
  have h1 : 0 ≤ logb 2 (r : ℝ) := logb_nonneg one_lt_two (by linarith)
  exact mul_le_mul (pow_le_pow_left₀ (by linarith) hrs' 10)
    (logb_le_logb_of_le one_lt_two (by linarith) hrs') h1 (by positivity)

/-- An increasing choice of the bound: `C s ≥ g r` for `1 ≤ r ≤ s`, with `C` still of size
`exp (exp (O (s^10 log s)))`. -/
theorem exists_monotone_envelope_dexp {g : ℕ → ℝ} (hg : DExpBdd g) :
    ∃ C : ℕ → ℝ, (∀ r s : ℕ, 1 ≤ r → r ≤ s → g r ≤ C s) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, 2 ≤ s → C s ≤ exp (exp (c * tt s)) := by
  obtain ⟨c, hc, hg⟩ := hg
  obtain ⟨c₁, hc₁, h1⟩ := DExpBdd.const (g 1)
  refine ⟨fun s => max (g 1) (exp (exp (c * tt s))), ?_, max c c₁, by positivity, fun s hs => ?_⟩
  · intro r s hr hrs
    rcases Nat.lt_or_ge r 2 with h | h
    · obtain rfl : r = 1 := by omega
      exact le_max_left _ _
    · exact (hg r h).2.trans (le_trans (exp_le_exp.2 (exp_le_exp.2
        (mul_le_mul_of_nonneg_left (tt_mono h hrs) hc.le))) (le_max_right _ _))
  · have hs1 := one_le_tt hs
    refine max_le ?_ (exp_le_exp.2 (exp_le_exp.2
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))))
    exact (le_abs_self _).trans ((h1 s hs).2.trans (exp_le_exp.2 (exp_le_exp.2
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)))))
