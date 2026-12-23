import DiameterSLn.Paper.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# [BDH21] The iteration in the proof of the Main Theorem

BDH: BDH write `m(l) = m₁ l + m₀` for one triple, but the triple depends on `l`. With several
triples `(cᵢ, m₁ᵢ, m₀ᵢ, εᵢ)` and `log m₁ᵢ ≤ λ log(1 + εᵢ/2)` for all `i`, the iteration `l_{j+1} =
m₁ l_j + m₀` (triple chosen at each step) keeps `∏ m₁ ≤ (∏ (1 + ε/2))^λ`, `l_j + M₀ ≤ (1 + M₀) ∏ m₁`
and `|A^{l_j}| ≥ |A|^{∏ (1 + ε/2)}`.
-/

open scoped Pointwise

namespace BDH21

/-- **The iteration** (BDH). Let `A` be a symmetric generating set of a finite group `G` with `|A|
≥ 2`, and finitely many (at least one) triples with `εᵢ > 0`, `cᵢ ≥ 0`, `m₁ᵢ ≥ 2`, `log m₁ᵢ ≤
λ log(1 + εᵢ/2)` and `|A| ≥ cᵢ^{2/εᵢ}`. If every `l ≥ 1` has `A^{3l} = G` or `|A^l|^{1+εᵢ} ≤
cᵢ |A^{m₁ᵢ l + m₀ᵢ}|` for some `i`, then `diam(G, A) ≤ 3 · max m₁ · (1 + max m₀) · (log₂
|G|)^λ`. -/
theorem cayleyDiam_le_of_growth_triples {G : Type*} [Group G] [Finite G] {A : Set G}
    (hA : IsSymmGen A) {ι : Type*} [Fintype ι] [Nonempty ι] (c ε : ι → ℝ) (m₁ m₀ : ι → ℕ) {Λ : ℝ}
    (hε : ∀ i, 0 < ε i) (hc : ∀ i, 0 ≤ c i) (hm₁ : ∀ i, 2 ≤ m₁ i)
    (hΛ : ∀ i, Real.log (m₁ i) ≤ Λ * Real.log (1 + ε i / 2))
    (hA2 : 2 ≤ A.ncard) (hAc : ∀ i, c i ^ (2 / ε i) ≤ (A.ncard : ℝ))
    (hgrow : ∀ l : ℕ, 1 ≤ l → A ^ (3 * l) = Set.univ ∨ ∃ i,
      ((A ^ l).ncard : ℝ) ^ (1 + ε i) ≤ c i * ((A ^ (m₁ i * l + m₀ i)).ncard : ℝ)) :
    (cayleyDiam G A : ℝ) ≤ 3 * (Finset.univ.sup m₁ : ℕ) * (1 + (Finset.univ.sup m₀ : ℕ)) *
      Real.logb 2 (Nat.card G) ^ Λ := by
  classical
  set M₁ : ℕ := Finset.univ.sup m₁ with hM₁
  set M₀ : ℕ := Finset.univ.sup m₀ with hM₀
  have hm₁M : ∀ i, m₁ i ≤ M₁ := fun i => Finset.le_sup (Finset.mem_univ i)
  have hm₀M : ∀ i, m₀ i ≤ M₀ := fun i => Finset.le_sup (Finset.mem_univ i)
  -- `Λ > 0`
  have hΛpos : 0 < Λ := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have h1 : 0 < Real.log (m₁ i) :=
      Real.log_pos (by exact_mod_cast (by have := hm₁ i; omega : 1 < m₁ i))
    have h2 : 0 < Real.log (1 + ε i / 2) := Real.log_pos (by linarith [hε i])
    by_contra h
    push Not at h
    nlinarith [hΛ i]
  -- each step factor: `m₁ ≤ (1 + ε/2)^Λ`
  have hm₁le : ∀ i, (m₁ i : ℝ) ≤ (1 + ε i / 2) ^ Λ := by
    intro i
    have hpos : (0 : ℝ) < m₁ i := by exact_mod_cast (by have := hm₁ i; omega : 0 < m₁ i)
    have hb : (0 : ℝ) < 1 + ε i / 2 := by linarith [hε i]
    rw [← Real.log_le_log_iff hpos (Real.rpow_pos_of_pos hb _), Real.log_rpow hb]
    exact hΛ i
  -- choice of the triple at each `l`
  have hex : ∀ l : ℕ, ∃ i, 1 ≤ l → A ^ (3 * l) = Set.univ ∨
      ((A ^ l).ncard : ℝ) ^ (1 + ε i) ≤ c i * ((A ^ (m₁ i * l + m₀ i)).ncard : ℝ) := by
    intro l
    by_cases hl : 1 ≤ l
    · rcases hgrow l hl with h | ⟨i, hi⟩
      · exact ⟨Classical.arbitrary ι, fun _ => Or.inl h⟩
      · exact ⟨i, fun _ => Or.inr hi⟩
    · exact ⟨Classical.arbitrary ι, fun h => absurd h hl⟩
  choose f hf using hex
  -- the sequence `l_j`
  let L : ℕ → ℕ := fun j => Nat.rec 1 (fun _ l => m₁ (f l) * l + m₀ (f l)) j
  have hL0 : L 0 = 1 := rfl
  have hLs : ∀ j, L (j + 1) = m₁ (f (L j)) * L j + m₀ (f (L j)) := fun j => rfl
  let P : ℕ → ℝ := fun j => ∏ k ∈ Finset.range j, (1 + ε (f (L k)) / 2)
  let Q : ℕ → ℕ := fun j => ∏ k ∈ Finset.range j, m₁ (f (L k))
  have hP0 : P 0 = 1 := by simp [P]
  have hPs : ∀ j, P (j + 1) = P j * (1 + ε (f (L j)) / 2) := fun j => Finset.prod_range_succ _ _
  have hQ0 : Q 0 = 1 := by simp [Q]
  have hQs : ∀ j, Q (j + 1) = Q j * m₁ (f (L j)) := fun j => Finset.prod_range_succ _ _
  have hL1 : ∀ j, 1 ≤ L j := by
    intro j
    induction j with
    | zero => simp [hL0]
    | succ j ih => rw [hLs]; nlinarith [hm₁ (f (L j))]
  have hLj : ∀ j, j + 1 ≤ L j := by
    intro j
    induction j with
    | zero => simp [hL0]
    | succ j ih => rw [hLs]; nlinarith [hm₁ (f (L j))]
  have hP1 : ∀ j, 1 ≤ P j := by
    intro j
    induction j with
    | zero => simp [hP0]
    | succ j ih => rw [hPs]; nlinarith [hε (f (L j))]
  -- `l_j + M₀ ≤ (1 + M₀) ∏ m₁`
  have hLQ : ∀ j, L j + M₀ ≤ (1 + M₀) * Q j := by
    intro j
    induction j with
    | zero => simp [hL0, hQ0, add_comm]
    | succ j ih =>
      rw [hLs, hQs]
      have h2 := hm₁ (f (L j))
      have h0 := hm₀M (f (L j))
      calc m₁ (f (L j)) * L j + m₀ (f (L j)) + M₀ ≤ m₁ (f (L j)) * (L j + M₀) := by nlinarith
        _ ≤ m₁ (f (L j)) * ((1 + M₀) * Q j) := Nat.mul_le_mul_left _ ih
        _ = (1 + M₀) * (Q j * m₁ (f (L j))) := by ring
  -- `∏ m₁ ≤ (∏ (1 + ε/2))^Λ`
  have hQP : ∀ j, (Q j : ℝ) ≤ P j ^ Λ := by
    intro j
    induction j with
    | zero => simp [hQ0, hP0]
    | succ j ih =>
      rw [hQs, hPs, Nat.cast_mul,
        Real.mul_rpow (by linarith [hP1 j]) (by linarith [hε (f (L j))])]
      exact mul_le_mul ih (hm₁le _) (Nat.cast_nonneg _) (Real.rpow_nonneg (by linarith [hP1 j]) _)
  -- growth: `|A^{l_j}| ≥ |A|^{∏ (1 + ε/2)}` while `A^{3 l_k} ≠ G`
  have hAsub : ∀ l, 1 ≤ l → A.ncard ≤ (A ^ l).ncard := by
    intro l hl
    apply Set.ncard_le_ncard _ (Set.toFinite _)
    exact Set.subset_pow hA.one_mem (by omega)
  have hgr : ∀ j, (∀ k < j, A ^ (3 * L k) ≠ Set.univ) →
      (A.ncard : ℝ) ^ P j ≤ ((A ^ L j).ncard : ℝ) := by
    intro j
    induction j with
    | zero => intro _; simp [hP0, hL0]
    | succ j ih =>
      intro hne
      have ih' := ih fun k hk => hne k (by omega)
      set i := f (L j)
      rcases hf (L j) (hL1 j) with h | h
      · exact absurd h (hne j (by omega))
      set X : ℝ := ((A ^ L j).ncard : ℝ)
      set Y : ℝ := ((A ^ (m₁ i * L j + m₀ i)).ncard : ℝ)
      have hXA : (A.ncard : ℝ) ≤ X := by
        change (A.ncard : ℝ) ≤ ((A ^ L j).ncard : ℝ); exact_mod_cast hAsub _ (hL1 j)
      have hX2 : (2 : ℝ) ≤ X := le_trans (by exact_mod_cast hA2) hXA
      have hX0 : (0 : ℝ) ≤ X := by linarith
      have hεi := hε i
      have hci := hc i
      have hcX : c i ≤ X ^ (ε i / 2) := by
        calc c i = (c i ^ (2 / ε i)) ^ (ε i / 2) := by
              rw [← Real.rpow_mul hci]
              field_simp
              simp
          _ ≤ X ^ (ε i / 2) :=
              Real.rpow_le_rpow (Real.rpow_nonneg hci _) (le_trans (hAc i) hXA) (by linarith)
      have hsplit : X ^ (1 + ε i) = X ^ (ε i / 2) * X ^ (1 + ε i / 2) := by
        rw [← Real.rpow_add (by linarith)]; ring_nf
      have hXpos : 0 < X ^ (1 + ε i / 2) := Real.rpow_pos_of_pos (by linarith) _
      have hstep : X ^ (1 + ε i / 2) ≤ Y := by
        rcases hci.lt_or_eq with hcpos | hc0
        · have : c i * X ^ (1 + ε i / 2) ≤ c i * Y := by
            calc c i * X ^ (1 + ε i / 2) ≤ X ^ (ε i / 2) * X ^ (1 + ε i / 2) :=
                  mul_le_mul_of_nonneg_right hcX hXpos.le
              _ = X ^ (1 + ε i) := hsplit.symm
              _ ≤ c i * Y := h
          exact le_of_mul_le_mul_left this hcpos
        · exfalso
          have : 0 < X ^ (1 + ε i) := Real.rpow_pos_of_pos (by linarith) _
          rw [← hc0] at h
          linarith
      rw [hPs, Real.rpow_mul (by positivity)]
      calc ((A.ncard : ℝ) ^ P j) ^ (1 + ε i / 2) ≤ X ^ (1 + ε i / 2) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) ih' (by linarith)
        _ ≤ Y := hstep
  -- termination
  have hterm : ∃ j, A ^ (3 * L j) = Set.univ := by
    obtain ⟨k, hk⟩ := hA.exists_pow_eq_univ
    refine ⟨k, ?_⟩
    rw [← Set.univ_subset_iff, ← hk]
    exact Set.pow_subset_pow_right hA.one_mem (by have := hLj k; omega)
  have hG2 : (2 : ℝ) ≤ Nat.card G := by
    have := Set.ncard_le_card A
    exact_mod_cast le_trans hA2 this
  have hlog1 : 1 ≤ Real.logb 2 (Nat.card G) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; simpa using hG2
  have hM₁2 : (2 : ℝ) ≤ M₁ := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact_mod_cast le_trans (hm₁ i) (hm₁M i)
  set J := Nat.find hterm with hJ
  have hJspec : A ^ (3 * L J) = Set.univ := Nat.find_spec hterm
  have hdiam : (cayleyDiam G A : ℝ) ≤ 3 * (Nat.cast (L J) : ℝ) := by
    exact_mod_cast cayleyDiam_le hA.one_mem hJspec
  rcases Nat.eq_zero_or_eq_succ_pred J with hJ0 | hJs
  · rw [hJ0, hL0] at hdiam
    have h1 : 1 ≤ Real.logb 2 (Nat.card G) ^ Λ := Real.one_le_rpow hlog1 hΛpos.le
    have h0 : (0 : ℝ) ≤ M₀ := Nat.cast_nonneg _
    calc (cayleyDiam G A : ℝ) ≤ 3 * 1 * 1 * 1 := by simpa using hdiam
      _ ≤ 3 * M₁ * (1 + M₀) * Real.logb 2 (Nat.card G) ^ Λ := by gcongr <;> linarith
  · set j := J.pred
    have hne : ∀ k < j + 1, A ^ (3 * L k) ≠ Set.univ := by
      intro k hk
      exact Nat.find_min hterm (by omega)
    have hg := hgr j (fun k hk => hne k (by omega))
    have hXG : ((A ^ L j).ncard : ℝ) ≤ Nat.card G := by exact_mod_cast Set.ncard_le_card _
    have hPlog : P j ≤ Real.logb 2 (Nat.card G) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
      calc (2 : ℝ) ^ P j ≤ (A.ncard : ℝ) ^ P j :=
            Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hA2) (by linarith [hP1 j])
        _ ≤ _ := hg
        _ ≤ _ := hXG
    have hQ : (Q j : ℝ) ≤ Real.logb 2 (Nat.card G) ^ Λ :=
      le_trans (hQP j) (Real.rpow_le_rpow (by linarith [hP1 j]) hPlog hΛpos.le)
    have hLJ : (Nat.cast (L J) : ℝ) ≤ (1 + M₀) * (Q j * M₁) := by
      have h1 := hLQ (j + 1)
      rw [hQs] at h1
      have h2 : (L (j + 1) : ℝ) + M₀ ≤ (1 + M₀) * (Q j * m₁ (f (L j))) := by exact_mod_cast h1
      have h3 : (m₁ (f (L j)) : ℝ) ≤ M₁ := by exact_mod_cast hm₁M _
      rw [show J = j + 1 by omega]
      have : (0 : ℝ) ≤ (1 + M₀) * Q j := by positivity
      nlinarith [Nat.cast_nonneg (α := ℝ) M₀]
    have hQ0' : (0 : ℝ) ≤ Q j := Nat.cast_nonneg _
    calc (cayleyDiam G A : ℝ) ≤ 3 * ((1 + M₀) * (Q j * M₁)) := by linarith
      _ ≤ 3 * ((1 + M₀) * (Real.logb 2 (Nat.card G) ^ Λ * M₁)) := by gcongr
      _ = _ := by ring

end BDH21
