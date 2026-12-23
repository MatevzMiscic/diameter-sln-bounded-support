import DiameterSLn.Paper.MainQ
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Theorem 1.3 (`thm:main`)

The main theorem combines Theorem 1.4 (`thm:fixedp`, fields with `q ≤ C(s)`) and Theorem 1.5
(`thm:largep`, `q > C(s)`); for prime `q` the constant is `exp (O (s log s))`.
-/

open Matrix Matrix.SpecialLinearGroup Real

section Combine

/-- The small-field bound, rewritten in the form `(n log q) ^ E` for `q ≤ T`. -/
theorem diam_le_of_small {C₁ : ℝ} (hC₁ : 0 < C₁) {s n : ℕ} (hs : 1 ≤ s) (F : Type) [Field F]
    [Finite F] (A : Set (SpecialLinearGroup (Fin n) F)) (hn : 2 ≤ n) {T : ℝ}
    (hqT : (Nat.card F : ℝ) ≤ T)
    (hfix : (cayleyDiam (SpecialLinearGroup (Fin n) F) A : ℝ) ≤
      (n : ℝ) ^ (C₁ * Nat.card F * (s : ℝ) ^ 2)) :
    (cayleyDiam (SpecialLinearGroup (Fin n) F) A : ℝ) ≤
      ((n : ℝ) * Real.logb 2 (Nat.card F)) ^ (C₁ * T * (s : ℝ) ^ 2) := by
  have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
  have hL := one_le_logb_nat hq2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hnb : (n : ℝ) ≤ n * Real.logb 2 (Nat.card F) := by nlinarith
  refine hfix.trans ((Real.rpow_le_rpow (by linarith) hnb (by positivity)).trans ?_)
  refine Real.rpow_le_rpow_of_exponent_le (by nlinarith) ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqT hC₁.le) (by positivity)

end Combine

/-- **Theorem 1.3** (`thm:main`), general finite fields: there is
`C(s) = exp (exp (O (s^10 log s)))` with `diam(SL_n(F_q), A) ≤ (n log q) ^ C(s)` for `s ≥ 2`,
every finite field, and every symmetric generating set `A` containing a nonidentity element of
support at most `s`. -/
theorem cayleyDiam_le_of_general (hHalasi : HalasiThm.{0})
    (hBD : ∃ B K : ℕ → ℕ, BajpaiDonaThm B K) (hSt : SteinbergThm) (hHe : HeintzThm)
    (hSL : BoundedRankSLThm) (hSU : BoundedRankSUThm) :
    ∃ C : ℕ → ℝ, (∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, 2 ≤ s →
        C s ≤ Real.exp (Real.exp (c * ((s : ℝ) ^ 10 * Real.logb 2 s)))) ∧
      ∀ s : ℕ, 2 ≤ s → ∀ (n : ℕ) (F : Type) [Field F] [Finite F]
      (A : Set (SpecialLinearGroup (Fin n) F)), IsSymmGen A →
      (∃ h ∈ A, h ≠ 1 ∧ h.val.supp ≤ s) →
      (cayleyDiam (SpecialLinearGroup (Fin n) F) A : ℝ) ≤
        ((n : ℝ) * Real.logb 2 (Nat.card F)) ^ C s := by
  obtain ⟨CL, ⟨cL, hcL, hCL⟩, hL⟩ := cayleyDiam_le_of_large_field hHalasi hBD hSt hHe hSL hSU
  obtain ⟨C₁, hC₁, hfix⟩ := cayleyDiam_le_of_small_field hHalasi
  set f : ℕ → ℝ := fun s => max (CL s) 0 with hf
  have hfD : DExpBdd f := ⟨cL, hcL, fun r hr => ⟨le_max_right _ _,
    max_le (hCL r hr) (exp_pos _).le⟩⟩
  have hCD : DExpBdd fun s : ℕ => f s + |C₁| * f s * ((s : ℝ) * s) :=
    hfD.add (((DExpBdd.const C₁).mul hfD).mul (DExpBdd.natCast.mul DExpBdd.natCast))
  obtain ⟨c, hc, hC⟩ := hCD
  refine ⟨fun s => f s + |C₁| * f s * ((s : ℝ) * s), ⟨c, hc, fun s hs => (hC s hs).2⟩, ?_⟩
  intro s hs n F _ _ A hA hex
  obtain ⟨h, hh, hne, hsupp⟩ := hex
  have hn2 := two_le_of_ne_one hne
  have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
  have hL1 := one_le_logb_nat hq2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hbase : (1 : ℝ) ≤ n * Real.logb 2 (Nat.card F) := by nlinarith
  have hf0 : 0 ≤ f s := le_max_right _ _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  by_cases hq : CL s < Nat.card F
  · refine (hL s hs n F hq A hA ⟨h, hh, hne, hsupp⟩).trans
      (Real.rpow_le_rpow_of_exponent_le hbase ?_)
    have : CL s ≤ f s := le_max_left _ _
    have : 0 ≤ |C₁| * f s * ((s : ℝ) * s) := by positivity
    linarith
  · push Not at hq
    have h1 := hfix s (by omega) n F A hA ⟨h, hh, hne, hsupp⟩
    have h2 := diam_le_of_small hC₁ (s := s) (by omega) F A hn2 (T := f s)
      (hq.trans (le_max_left _ _)) h1
    refine h2.trans (Real.rpow_le_rpow_of_exponent_le hbase ?_)
    rw [abs_of_pos hC₁]
    nlinarith

/-- Size of the constant of the prime case: `f (1 + C₁ s²) ≤ exp (c' s log s)`. -/
theorem prime_const_le {c C₁ : ℝ} (hC₁ : 0 < C₁) {s : ℕ} (hs : 2 ≤ s) {f : ℝ}
    (hf : f ≤ Real.exp (c * (s * Real.logb 2 s))) :
    f + C₁ * f * ((s : ℝ) * s) ≤
      Real.exp ((c + 1 + Real.log (4 * (1 + C₁))) * (s * Real.logb 2 s)) := by
  set u : ℝ := (s : ℝ) * Real.logb 2 s with hu
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hlog := one_le_logb_two hs
  have hu1 : 1 ≤ u := by rw [hu]; nlinarith
  have hsu : (s : ℝ) ≤ u := by rw [hu]; nlinarith
  have hss : (s : ℝ) * s ≤ 4 * Real.exp u := by
    have := sq_le_four_mul_exp (by linarith : 0 ≤ u)
    nlinarith
  have hss1 : (1 : ℝ) ≤ s * s := by nlinarith
  have hl : 0 ≤ Real.log (4 * (1 + C₁)) := Real.log_nonneg (by linarith)
  calc f + C₁ * f * ((s : ℝ) * s) = f * (1 + C₁ * ((s : ℝ) * s)) := by ring
    _ ≤ Real.exp (c * u) * (4 * (1 + C₁) * Real.exp u) := by
        refine mul_le_mul hf ?_ (by positivity) (Real.exp_pos _).le
        nlinarith
    _ = Real.exp (Real.log (4 * (1 + C₁)) + c * u + u) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity)]
        ring
    _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)

/-- **Theorem 1.3** (`thm:main`), prime fields: `C(s) = exp (O (s log s))`. -/
theorem cayleyDiam_le_of_prime (hCollins : CollinsThm) (hNori : NoriThmC)
    (hGur : GuralnickThm) (hLie : LieDimThm) (hBR : BoundedRankThm) (hHalasi : HalasiThm.{0}) :
    ∃ C : ℕ → ℝ, (∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, 2 ≤ s → C s ≤ Real.exp (c * (s * Real.logb 2 s))) ∧
      ∀ s : ℕ, 2 ≤ s → ∀ (n p : ℕ) [Fact p.Prime]
      (A : Set (SpecialLinearGroup (Fin n) (ZMod p))), IsSymmGen A →
      (∃ h ∈ A, h ≠ 1 ∧ h.val.supp ≤ s) →
      (cayleyDiam (SpecialLinearGroup (Fin n) (ZMod p)) A : ℝ) ≤
        ((n : ℝ) * Real.logb 2 p) ^ C s := by
  obtain ⟨CL, ⟨cL, hcL, hCL⟩, hL⟩ :=
    cayleyDiam_le_of_large_prime hCollins hNori hGur hLie hBR hHalasi
  obtain ⟨C₁, hC₁, hfix⟩ := cayleyDiam_le_of_small_field hHalasi
  set f : ℕ → ℝ := fun s => max (CL s) 0 with hf
  refine ⟨fun s => f s + C₁ * f s * ((s : ℝ) * s), ⟨cL + 1 + Real.log (4 * (1 + C₁)), by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 4 * (1 + C₁))
    linarith, fun s hs => ?_⟩, ?_⟩
  · exact prime_const_le hC₁ hs (max_le (hCL s hs) (Real.exp_pos _).le)
  intro s hs n p _ A hA hex
  obtain ⟨h, hh, hne, hsupp⟩ := hex
  have hn2 := two_le_of_ne_one hne
  have hnat : Nat.card (ZMod p) = p := Nat.card_zmod p
  have hq2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hL1 := one_le_logb_nat hq2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hbase : (1 : ℝ) ≤ n * Real.logb 2 p := by nlinarith
  have hf0 : 0 ≤ f s := le_max_right _ _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  by_cases hq : CL s < p
  · refine (hL s hs n p hq A hA ⟨h, hh, hne, hsupp⟩).trans
      (Real.rpow_le_rpow_of_exponent_le hbase ?_)
    have : CL s ≤ f s := le_max_left _ _
    have : 0 ≤ C₁ * f s * ((s : ℝ) * s) := by positivity
    change CL s ≤ f s + C₁ * f s * ((s : ℝ) * s)
    linarith
  · push Not at hq
    have h1 := hfix s (by omega) n (ZMod p) A hA ⟨h, hh, hne, hsupp⟩
    have h2 := diam_le_of_small hC₁ (s := s) (by omega) (ZMod p) A hn2 (T := f s)
      (by rw [hnat]; exact hq.trans (le_max_left _ _)) h1
    rw [hnat] at h2
    refine h2.trans (Real.rpow_le_rpow_of_exponent_le hbase ?_)
    change C₁ * f s * (s : ℝ) ^ 2 ≤ f s + C₁ * f s * ((s : ℝ) * s)
    nlinarith

/-- **Theorem 1.3** (`thm:main`, the main theorem). Assuming the cited results in its hypotheses: for `s ≥ 2`
and every symmetric generating set `A` of `SL_n(F_q)` containing a nonidentity element of support
at most `s`, `diam(SL_n(F_q), A) ≤ (n log q) ^ C(s)` with `C(s) = exp (exp (O (s^10 log s)))`; and
for `q` prime, with `C(s) = exp (O (s log s))`. -/
theorem cayleyDiam_le_main (hHalasi : HalasiThm.{0}) (hCollins : CollinsThm) (hNori : NoriThmC)
    (hGur : GuralnickThm) (hLie : LieDimThm) (hBR : BoundedRankThm)
    (hBD : ∃ B K : ℕ → ℕ, BajpaiDonaThm B K) (hSt : SteinbergThm) (hHe : HeintzThm)
    (hSL : BoundedRankSLThm) (hSU : BoundedRankSUThm) :
    (∃ C : ℕ → ℝ, (∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, 2 ≤ s →
        C s ≤ Real.exp (Real.exp (c * ((s : ℝ) ^ 10 * Real.logb 2 s)))) ∧
      ∀ s : ℕ, 2 ≤ s → ∀ (n : ℕ) (F : Type) [Field F] [Finite F]
      (A : Set (SpecialLinearGroup (Fin n) F)), IsSymmGen A →
      (∃ h ∈ A, h ≠ 1 ∧ h.val.supp ≤ s) →
      (cayleyDiam (SpecialLinearGroup (Fin n) F) A : ℝ) ≤
        ((n : ℝ) * Real.logb 2 (Nat.card F)) ^ C s) ∧
    (∃ C : ℕ → ℝ, (∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, 2 ≤ s → C s ≤ Real.exp (c * (s * Real.logb 2 s))) ∧
      ∀ s : ℕ, 2 ≤ s → ∀ (n p : ℕ) [Fact p.Prime]
      (A : Set (SpecialLinearGroup (Fin n) (ZMod p))), IsSymmGen A →
      (∃ h ∈ A, h ≠ 1 ∧ h.val.supp ≤ s) →
      (cayleyDiam (SpecialLinearGroup (Fin n) (ZMod p)) A : ℝ) ≤
        ((n : ℝ) * Real.logb 2 p) ^ C s) :=
  ⟨cayleyDiam_le_of_general hHalasi hBD hSt hHe hSL hSU,
    cayleyDiam_le_of_prime hCollins hNori hGur hLie hBR hHalasi⟩
