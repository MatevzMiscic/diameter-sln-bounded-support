import DiameterSLn.Paper.Basic
import Mathlib

/-!
# Iterating a growth statement (BDH, proof of Theorem 5.7)

Purely combinatorial lemmas about a symmetric generating set `B` of a finite group `G`:

* `succ_le_ncard_pow`: `|B ^ j| ≥ j + 1` unless `B ^ j = G` (Lemma H);
* `cayleyDiam_le_of_growth`: if every power `B ^ m` either fills `G` after six steps or grows,
  `|B ^ (ℓ₁ m + ℓ₀)| ≥ |B ^ m| ^ (1 + θ)`, then `diam(G, B) ≤ 6 (1 + ℓ₀) ℓ₁ ^ K` as soon as
  `|G| < 2 ^ ((1 + θ) ^ K)` (Lemma M).
-/

open scoped Pointwise

namespace BDH

variable {G : Type*} [Group G] {B : Set G}

/-- If two consecutive powers of a symmetric generating set of a finite group coincide, they are
the whole group. -/
theorem pow_eq_univ_of_pow_succ_eq [Finite G] (hB : IsSymmGen B) {j : ℕ}
    (h : B ^ (j + 1) = B ^ j) : B ^ j = Set.univ := by
  have hstab : ∀ k, B ^ (j + k) = B ^ j := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [← add_assoc, pow_succ, ih, ← pow_succ, h]
  obtain ⟨k, hk⟩ := hB.exists_pow_eq_univ
  rw [← hstab k, Set.eq_univ_iff_forall]
  intro g
  exact Set.pow_subset_pow_right hB.one_mem (Nat.le_add_left k j) (hk ▸ Set.mem_univ g)

/-- **Lemma H**: `|B ^ j| ≥ j + 1` unless `B ^ j` is the whole group. -/
theorem succ_le_ncard_pow [Finite G] (hB : IsSymmGen B) (j : ℕ)
    (hj : B ^ j ≠ Set.univ) : j + 1 ≤ (B ^ j).ncard := by
  induction j with
  | zero => rw [pow_zero, ← Set.singleton_one, Set.ncard_singleton]
  | succ j ih =>
    have hsub : B ^ j ⊆ B ^ (j + 1) := Set.pow_subset_pow_right hB.one_mem (Nat.le_succ j)
    have hj' : B ^ j ≠ Set.univ := fun h => hj (Set.eq_univ_of_univ_subset (h ▸ hsub))
    have hne : B ^ j ≠ B ^ (j + 1) := fun h => hj' (pow_eq_univ_of_pow_succ_eq hB h.symm)
    have hlt := Set.ncard_lt_ncard (hsub.ssubset_of_ne hne)
    have := ih hj'
    omega

/-- The sequence `m₀ = 1`, `m_{i+1} = ℓ₁ m_i + ℓ₀` of the proof of BDH, Theorem 5.7. -/
def iterSeq (ℓ₀ ℓ₁ : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => ℓ₁ * iterSeq ℓ₀ ℓ₁ i + ℓ₀

theorem one_le_iterSeq {ℓ₀ ℓ₁ : ℕ} (h : 1 ≤ ℓ₁) (i : ℕ) : 1 ≤ iterSeq ℓ₀ ℓ₁ i := by
  induction i with
  | zero => simp [iterSeq]
  | succ i ih =>
    simp only [iterSeq]
    nlinarith

theorem iterSeq_mono {ℓ₀ ℓ₁ : ℕ} (h : 1 ≤ ℓ₁) : Monotone (iterSeq ℓ₀ ℓ₁) := by
  refine monotone_nat_of_le_succ fun i => ?_
  simp only [iterSeq]
  nlinarith [one_le_iterSeq (ℓ₀ := ℓ₀) h i]

theorem iterSeq_add_le {ℓ₀ ℓ₁ : ℕ} (h : 2 ≤ ℓ₁) (i : ℕ) :
    iterSeq ℓ₀ ℓ₁ i + ℓ₀ ≤ (1 + ℓ₀) * ℓ₁ ^ i := by
  induction i with
  | zero => simp [iterSeq, add_comm]
  | succ i ih =>
    simp only [iterSeq, pow_succ]
    nlinarith

/-- **Lemma M** (the iteration in the proof of BDH, Theorem 5.7), abstractly. -/
theorem cayleyDiam_le_of_growth [Finite G] (hB : IsSymmGen B) {θ : ℝ} (hθ : 0 < θ)
    {ℓ₀ ℓ₁ K : ℕ} (hℓ₁ : 2 ≤ ℓ₁) (hB2 : 2 ≤ B.ncard)
    (hgrow : ∀ m : ℕ, 1 ≤ m → B ^ (6 * m) = Set.univ ∨
      ((B ^ m).ncard : ℝ) ^ (1 + θ) ≤ ((B ^ (ℓ₁ * m + ℓ₀)).ncard : ℝ))
    (hK : (Nat.card G : ℝ) < (2 : ℝ) ^ ((1 + θ) ^ K)) :
    cayleyDiam G B ≤ 6 * ((1 + ℓ₀) * ℓ₁ ^ K) := by
  have hm1 : ∀ i, 1 ≤ iterSeq ℓ₀ ℓ₁ i := one_le_iterSeq (by omega)
  have key : ∀ i, (∃ j ≤ i, B ^ (6 * iterSeq ℓ₀ ℓ₁ j) = Set.univ) ∨
      (2 : ℝ) ^ ((1 + θ) ^ i) ≤ ((B ^ iterSeq ℓ₀ ℓ₁ i).ncard : ℝ) := by
    intro i
    induction i with
    | zero =>
      right
      simp only [pow_zero, Real.rpow_one, iterSeq, pow_one]
      exact_mod_cast hB2
    | succ i ih =>
      rcases ih with ⟨j, hj, hj'⟩ | ih
      · exact Or.inl ⟨j, by omega, hj'⟩
      rcases hgrow (iterSeq ℓ₀ ℓ₁ i) (hm1 i) with h | h
      · exact Or.inl ⟨i, by omega, h⟩
      right
      have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 + θ) ^ i) := by positivity
      calc (2 : ℝ) ^ ((1 + θ) ^ (i + 1))
          = ((2 : ℝ) ^ ((1 + θ) ^ i)) ^ (1 + θ) := by
            rw [← Real.rpow_mul (by norm_num), pow_succ]
        _ ≤ ((B ^ iterSeq ℓ₀ ℓ₁ i).ncard : ℝ) ^ (1 + θ) :=
            Real.rpow_le_rpow h0 ih (by linarith)
        _ ≤ _ := h
  rcases key K with ⟨j, hj, hj'⟩ | h
  · calc cayleyDiam G B ≤ 6 * iterSeq ℓ₀ ℓ₁ j := cayleyDiam_le hB.one_mem hj'
      _ ≤ 6 * iterSeq ℓ₀ ℓ₁ K := Nat.mul_le_mul_left 6 (iterSeq_mono (by omega) hj)
      _ ≤ 6 * ((1 + ℓ₀) * ℓ₁ ^ K) := by
        have := iterSeq_add_le (ℓ₀ := ℓ₀) hℓ₁ K
        omega
  · exfalso
    have : ((B ^ iterSeq ℓ₀ ℓ₁ K).ncard : ℝ) ≤ Nat.card G := by exact_mod_cast Set.ncard_le_card _
    linarith

end BDH
