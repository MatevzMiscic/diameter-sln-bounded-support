import Mathlib

/-!
# Invariant subspaces of `Mat_n`

A subspace of `Mat_n(k)` stable under conjugation by the elementary matrices `1 + t E_ij`, `i ≠ j`,
for two distinct nonzero values of `t`, consists of scalar matrices or contains `𝔰𝔩_n(k)`.
-/

namespace BDH

open Matrix

/-- Stability under conjugation by `1 + t E_ij` for two distinct nonzero `t` separates the terms of
degree one and two in `t`: both `[E_ij, Z]` and `Z_ji E_ij` stay in the subspace. -/
theorem bracket_mem_and_smul_single_mem {n : Type} [Fintype n] [DecidableEq n]
    {k : Type} [Field k] {t₁ t₂ : k} (h₁ : t₁ ≠ 0) (h₂ : t₂ ≠ 0) (h₁₂ : t₁ ≠ t₂)
    (L : Submodule k (Matrix n n k)) (i j : n)
    (hL : ∀ t ∈ ({t₁, t₂} : Set k), ∀ Z ∈ L,
      (1 + t • single i j (1 : k)) * Z * (1 - t • single i j (1 : k)) ∈ L)
    {Z : Matrix n n k} (hZ : Z ∈ L) :
    single i j (1 : k) * Z - Z * single i j (1 : k) ∈ L ∧ Z j i • single i j (1 : k) ∈ L := by
  set E : Matrix n n k := single i j (1 : k) with hE
  set C : Matrix n n k := E * Z - Z * E with hC
  set D : Matrix n n k := Z j i • E with hD
  have hEZE : E * Z * E = D := by
    rw [hD, hE, single_mul_mul_single, smul_single, one_mul, mul_one, smul_eq_mul, mul_one]
  have hconj : ∀ t : k, (1 + t • E) * Z * (1 - t • E) - Z = t • (C - t • D) := by
    intro t
    rw [← hEZE, hC]
    simp only [add_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub,
      smul_add]
    abel
  have hmem : ∀ t ∈ ({t₁, t₂} : Set k), t ≠ 0 → C - t • D ∈ L := by
    intro t ht ht0
    have h := L.sub_mem (hL t ht Z hZ) hZ
    rw [hconj t] at h
    exact (L.smul_mem_iff ht0).1 h
  have hm₁ := hmem t₁ (Set.mem_insert _ _) h₁
  have hm₂ := hmem t₂ (Set.mem_insert_of_mem _ rfl) h₂
  have hDmem : D ∈ L := by
    have h := L.sub_mem hm₁ hm₂
    rw [sub_sub_sub_cancel_left, ← sub_smul] at h
    exact (L.smul_mem_iff (sub_ne_zero.2 h₁₂.symm)).1 h
  refine ⟨?_, hDmem⟩
  have h := L.add_mem hm₁ (L.smul_mem t₁ hDmem)
  rwa [sub_add_cancel] at h

/-- **Invariant subspaces of `Mat_n`.** -/
theorem scalar_or_traceZero_le {n : Type} [Fintype n] [DecidableEq n] (hn : 2 ≤ Fintype.card n)
    {k : Type} [Field k] {t₁ t₂ : k} (h₁ : t₁ ≠ 0) (h₂ : t₂ ≠ 0) (h₁₂ : t₁ ≠ t₂)
    (L : Submodule k (Matrix n n k))
    (hL : ∀ i j : n, i ≠ j → ∀ t ∈ ({t₁, t₂} : Set k), ∀ Z ∈ L,
      (1 + t • single i j (1 : k)) * Z * (1 - t • single i j (1 : k)) ∈ L) :
    (∀ Z ∈ L, ∃ c : k, Z = c • (1 : Matrix n n k)) ∨ (∀ Z : Matrix n n k, Z.trace = 0 → Z ∈ L) := by
  by_cases hsc : ∀ Z ∈ L, ∃ c : k, Z = c • (1 : Matrix n n k)
  · exact Or.inl hsc
  right
  have key : ∀ i j : n, i ≠ j → ∀ Z ∈ L,
      single i j (1 : k) * Z - Z * single i j (1 : k) ∈ L ∧ Z j i • single i j (1 : k) ∈ L :=
    fun i j hij _ hZ =>
      bracket_mem_and_smul_single_mem h₁ h₂ h₁₂ L i j (hL i j hij) hZ
  obtain ⟨a₀⟩ : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  -- Some elementary matrix lies in `L`.
  have hex : ∃ i j : n, i ≠ j ∧ single i j (1 : k) ∈ L := by
    push Not at hsc
    obtain ⟨Z, hZ, hns⟩ := hsc
    by_cases hoff : ∃ i j : n, i ≠ j ∧ Z j i ≠ 0
    · obtain ⟨i, j, hij, h0⟩ := hoff
      exact ⟨i, j, hij, (L.smul_mem_iff h0).1 (key i j hij Z hZ).2⟩
    push Not at hoff
    have hdiag : Z = diagonal (fun a => Z a a) := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp
      · rw [diagonal_apply_ne _ hab]
        exact hoff b a (Ne.symm hab)
    obtain ⟨i, j, hd⟩ : ∃ i j : n, Z i i ≠ Z j j := by
      by_contra hcon
      push Not at hcon
      apply hns (Z a₀ a₀)
      rw [smul_one_eq_diagonal]
      conv_lhs => rw [hdiag]
      exact congrArg diagonal (funext fun a => hcon a a₀)
    have hij : i ≠ j := fun h => hd (by rw [h])
    have hbr : single i j (1 : k) * Z - Z * single i j (1 : k)
        = (Z j j - Z i i) • single i j (1 : k) := by
      conv_lhs => rw [hdiag]
      ext a b
      rw [Matrix.sub_apply, mul_diagonal, diagonal_mul, Matrix.smul_apply, single_apply]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h
        simp
      · simp
    have h := (key i j hij Z hZ).1
    rw [hbr] at h
    exact ⟨i, j, hij, (L.smul_mem_iff (sub_ne_zero.2 hd.symm)).1 h⟩
  -- Transposition, moving along a row, and moving along a column.
  have htr : ∀ i j : n, i ≠ j → single i j (1 : k) ∈ L → single j i (1 : k) ∈ L := by
    intro i j hij h
    have h' := (key j i hij.symm _ h).2
    rwa [single_apply_same, one_smul] at h'
  have hrow : ∀ i j l : n, i ≠ j → l ≠ i → single i j (1 : k) ∈ L → single i l (1 : k) ∈ L := by
    intro i j l _ hli h
    by_cases hlj : l = j
    · rwa [hlj]
    have h' := (key j l (Ne.symm hlj) _ h).1
    rw [single_mul_single_of_ne (h := hli), single_mul_single_same, one_mul, zero_sub] at h'
    exact neg_mem_iff.1 h'
  have hcol : ∀ i j m : n, i ≠ j → m ≠ j → single i j (1 : k) ∈ L → single m j (1 : k) ∈ L := by
    intro i j m _ hmj h
    by_cases hmi : m = i
    · rwa [hmi]
    have h' := (key m i hmi _ h).1
    rwa [single_mul_single_same, single_mul_single_of_ne (h := hmj.symm), one_mul, sub_zero] at h'
  have hoffdiag : ∀ a b : n, a ≠ b → single a b (1 : k) ∈ L := by
    obtain ⟨i, j, hij, h⟩ := hex
    intro a b hab
    by_cases haj : a = j
    · subst haj
      by_cases hbi : b = i
      · subst hbi
        exact htr _ _ hij h
      exact hcol i b a (Ne.symm hbi) hab (hrow i a b hij hbi h)
    exact hrow a j b haj hab.symm (hcol i j a hij haj h)
  have hdg : ∀ a b : n, a ≠ b → single a a (1 : k) - single b b (1 : k) ∈ L := by
    intro a b hab
    have h := (key a b hab _ (hoffdiag b a hab.symm)).1
    rwa [single_mul_single_same, single_mul_single_same, one_mul] at h
  -- Decompose a trace-zero matrix.
  intro Z htrZ
  have hZ : Z = ∑ a, ∑ b, (single a b (Z a b) - if a = b then single a₀ a₀ (Z a b) else 0) := by
    have h0 : (∑ a : n, ∑ b : n, if a = b then single a₀ a₀ (Z a b) else 0) = 0 := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      have h := map_sum (singleAddMonoidHom (α := k) a₀ a₀) (fun a => Z a a) Finset.univ
      simp only [singleAddMonoidHom_apply] at h
      have htr0 : ∑ a, Z a a = 0 := htrZ
      rw [← h, htr0, single_zero]
    simp only [Finset.sum_sub_distrib]
    rw [h0, sub_zero]
    exact matrix_eq_sum_single Z
  rw [hZ]
  refine L.sum_mem fun a _ => L.sum_mem fun b _ => ?_
  have hsingle : ∀ (x y : n) (c : k), single x y c = c • single x y (1 : k) := by
    intro x y c
    rw [smul_single, smul_eq_mul, mul_one]
  split_ifs with hab
  · subst hab
    rw [hsingle a a, hsingle a₀ a₀, ← smul_sub]
    refine L.smul_mem _ ?_
    by_cases ha : a = a₀
    · rw [ha, sub_self]
      exact L.zero_mem
    exact hdg a a₀ ha
  · rw [sub_zero, hsingle a b]
    exact L.smul_mem _ (hoffdiag a b hab)

end BDH
