import Mathlib

/-!
# The constants of the dimensional estimate

`C₁(0, D) = D` and `C₁(d, D) = (2δ) ^ (δ ^ d) D ^ (δ (δ - 1) ⋯ (δ - d + 1))` for `d ≥ 1`.
-/

namespace BDH

/-- The constant `C₁(d, D)` of BDH Theorem 4.5 for a group of dimension `δ`. -/
def C1 (δ d D : ℕ) : ℕ := if d = 0 then D else (2 * δ) ^ (δ ^ d) * D ^ Nat.descFactorial δ d

lemma one_le_C1 {δ d D : ℕ} (hδ : 1 ≤ δ) (hD : 1 ≤ D) : 1 ≤ C1 δ d D := by
  unfold C1
  split_ifs
  · exact hD
  · exact Nat.one_le_iff_ne_zero.2 (by positivity)

lemma descFactorial_mono_of_le {n k k' : ℕ} (h : k ≤ k') (h' : k' ≤ n) :
    n.descFactorial k ≤ n.descFactorial k' := by
  induction k', h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hkm ih =>
    rw [Nat.descFactorial_succ]
    exact (ih (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))

lemma C1_le_pow {δ e x : ℕ} (hδ : 1 ≤ δ) :
    C1 δ e x ≤ (2 * δ) ^ (δ ^ e) * x ^ Nat.descFactorial δ e := by
  unfold C1
  split_ifs with he
  · subst he; simp only [pow_zero, pow_one, Nat.descFactorial_zero]
    exact Nat.le_mul_of_pos_left _ (by omega)
  · exact le_rfl

theorem C1_mono_D {δ d D D' : ℕ} (h : D ≤ D') : C1 δ d D ≤ C1 δ d D' := by
  unfold C1
  split_ifs
  · exact h
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

theorem C1_mono_d {δ d d' D : ℕ} (hD : 1 ≤ D) (hδ : 1 ≤ δ) (h : d ≤ d') (hd' : d' ≤ δ) :
    C1 δ d D ≤ C1 δ d' D := by
  unfold C1
  split_ifs with h1 h2 h2
  · exact le_rfl
  · have hP : 1 ≤ Nat.descFactorial δ d' := by
      rw [Nat.one_le_iff_ne_zero, Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
    calc D = 1 * D ^ 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.one_le_pow _ _ (by omega)) (Nat.pow_le_pow_right hD hP)
  · omega
  · exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right hδ h))
      (Nat.pow_le_pow_right hD (descFactorial_mono_of_le h hd'))

theorem C1_add_le {δ d D D' : ℕ} (hd : d ≤ δ) : C1 δ d D + C1 δ d D' ≤ C1 δ d (D + D') := by
  unfold C1
  split_ifs
  · exact le_rfl
  · rw [← mul_add]
    refine Nat.mul_le_mul_left _ (pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) ?_)
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega

lemma C1_succ_pow (δ e D n : ℕ) :
    C1 δ (e + 1) D ^ n =
      (2 * δ) ^ (δ ^ e * δ * n) * D ^ ((δ - e) * Nat.descFactorial δ e * n) := by
  simp only [C1, Nat.add_one_ne_zero, ↓reduceIte]
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.descFactorial_succ, pow_succ]

lemma pow_le_of_le_mul_pow {c D A B s E F X : ℕ} (hc : 1 ≤ c) (hD : 1 ≤ D) (hA : A * s ≤ E)
    (hB : B * s ≤ F) (hX : X ≤ c ^ A * D ^ B) : X ^ s ≤ c ^ E * D ^ F :=
  calc X ^ s ≤ (c ^ A * D ^ B) ^ s := Nat.pow_le_pow_left hX _
    _ = c ^ (A * s) * D ^ (B * s) := by rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right hc hA) (Nat.pow_le_pow_right hD hB)

/-- (4.13): the bound in Case 1 of the induction. -/
theorem C1_case_one {δ d ℓ D : ℕ} (hδ : 3 ≤ δ) (hd : 1 ≤ d) (hdδ : d ≤ δ - 1) (hℓ : 2 ≤ ℓ)
    (hℓd : ℓ ≤ δ - d + 1) (hD : 1 ≤ D) :
    2 * ∏ i ∈ Finset.Icc 1 (ℓ - 1), C1 δ (d - 1) (2 ^ δ * ℓ ^ (δ - 1) * D ^ (i + 1)) ≤
      C1 δ d D ^ ℓ := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [C1_succ_pow]
  set c := 2 * δ with hc
  set a := δ ^ e with ha
  set Q := Nat.descFactorial δ e with hQ
  have hc1 : 2 ≤ c := by omega
  have hQa : Q ≤ a := Nat.descFactorial_le_pow _ _
  have ha1 : 1 ≤ a := Nat.one_le_pow _ _ (by omega)
  have hK : 2 ^ δ * (m + 1) ^ (δ - 1) ≤ c ^ δ := by
    rw [hc, mul_pow]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)).trans
      (Nat.pow_le_pow_left (by omega) _))
  have hfac : ∀ i ∈ Finset.Icc 1 m,
      C1 δ e (2 ^ δ * (m + 1) ^ (δ - 1) * D ^ (i + 1)) ≤ c ^ (a + δ * Q) * D ^ ((m + 1) * Q) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    calc _ ≤ c ^ a * (2 ^ δ * (m + 1) ^ (δ - 1) * D ^ (i + 1)) ^ Q := C1_le_pow (by omega)
      _ ≤ c ^ a * (c ^ δ * D ^ (m + 1)) ^ Q :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
            (Nat.mul_le_mul hK (Nat.pow_le_pow_right hD (by omega))) _)
      _ = c ^ (a + δ * Q) * D ^ ((m + 1) * Q) := by
          rw [mul_pow (c ^ δ), ← pow_mul, ← pow_mul, pow_add]; ring
  have hprod := Finset.prod_le_pow_card _ _ _ hfac
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hprod
  have hm : m + 1 ≤ δ - e := by omega
  have hE : (a + δ * Q) * m + 1 ≤ a * δ * (m + 1) := by
    have h1 : δ * Q * m ≤ δ * a * m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hQa)
    have h2 : a * (m + 1) ≤ a * δ := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have hF : (m + 1) * Q * m ≤ (δ - e) * Q * (m + 1) := by
    calc (m + 1) * Q * m = m * Q * (m + 1) := by ring
      _ ≤ (δ - e) * Q * (m + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  calc 2 * ∏ i ∈ Finset.Icc 1 m, C1 δ e (2 ^ δ * (m + 1) ^ (δ - 1) * D ^ (i + 1))
      ≤ 2 * (c ^ (a + δ * Q) * D ^ ((m + 1) * Q)) ^ m := Nat.mul_le_mul_left _ hprod
    _ = (2 * c ^ ((a + δ * Q) * m)) * D ^ ((m + 1) * Q * m) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]; ring
    _ ≤ c ^ ((a + δ * Q) * m + 1) * D ^ ((m + 1) * Q * m) := by
        refine Nat.mul_le_mul_right _ ?_
        rw [pow_succ, mul_comm]
        exact Nat.mul_le_mul_left _ hc1
    _ ≤ c ^ (a * δ * (m + 1)) * D ^ ((δ - e) * Q * (m + 1)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hE) (Nat.pow_le_pow_right hD hF)

/-- (4.14): the bound in Case 2 of the induction, `ρ = (δ - d) / (δ - d + 1)`. -/
theorem C1_case_two {δ d ℓ D : ℕ} (hδ : 3 ≤ δ) (hd : 1 ≤ d) (hdδ : d ≤ δ - 1) (hℓ : 2 ≤ ℓ)
    (hℓd : ℓ ≤ δ - d + 1) (hD : 1 ≤ D) :
    ((2 * ℓ * C1 δ (d - 1) ((2 * ℓ) ^ δ * D ^ (ℓ + 1)) : ℕ) : ℝ) ^
        (((δ : ℝ) - d) / ((δ : ℝ) - d + 1)) ≤ (C1 δ d D : ℝ) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  obtain ⟨s, hs⟩ : ∃ s, δ = e + 1 + s := ⟨δ - (e + 1), by omega⟩
  simp only [Nat.add_sub_cancel]
  set X := 2 * ℓ * C1 δ e ((2 * ℓ) ^ δ * D ^ (ℓ + 1)) with hXdef
  have hc1 : 1 ≤ 2 * δ := by omega
  have h2ℓ : 2 * ℓ ≤ 2 * δ := by omega
  have key : X ^ s ≤ C1 δ (e + 1) D ^ (s + 1) := by
    rw [C1_succ_pow]
    have hδe : δ - e = s + 1 := by omega
    rcases Nat.eq_zero_or_pos e with he | he
    · subst he
      have hX : X ≤ (2 * δ) ^ (δ + 1) * D ^ (ℓ + 1) := by
        have : X = (2 * ℓ) ^ (δ + 1) * D ^ (ℓ + 1) := by
          have h0 : ∀ x, C1 δ 0 x = x := fun x => by simp [C1]
          rw [hXdef, h0]; ring
        rw [this]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2ℓ _)
      refine pow_le_of_le_mul_pow hc1 hD ?_ ?_ hX
      · simp only [pow_zero, one_mul]; rw [hs]; nlinarith
      · simp only [Nat.descFactorial_zero, mul_one]
        rw [hδe]; nlinarith
    · set a := δ ^ e with ha
      set Q := Nat.descFactorial δ e with hQ
      have hQa : Q ≤ a := Nat.descFactorial_le_pow _ _
      have hδa : δ ≤ a := Nat.le_self_pow (by omega) _
      have hX : X ≤ (2 * δ) ^ (1 + a + δ * Q) * D ^ ((ℓ + 1) * Q) := by
        calc X ≤ 2 * ℓ * ((2 * δ) ^ a * ((2 * ℓ) ^ δ * D ^ (ℓ + 1)) ^ Q) :=
              Nat.mul_le_mul_left _ (C1_le_pow (by omega))
          _ ≤ 2 * δ * ((2 * δ) ^ a * ((2 * δ) ^ δ * D ^ (ℓ + 1)) ^ Q) :=
              Nat.mul_le_mul h2ℓ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
                (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2ℓ _)) _))
          _ = _ := by
              rw [mul_pow ((2 * δ) ^ δ), ← pow_mul, ← pow_mul, pow_add, pow_add, pow_one]; ring
      refine pow_le_of_le_mul_pow hc1 hD ?_ ?_ hX
      · have h1 : δ * Q * s ≤ δ * a * s := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hQa)
        have h2 : (s + 2) * a ≤ δ * a := Nat.mul_le_mul_right _ (by omega)
        have h3 : s ≤ a := by omega
        nlinarith
      · rw [hδe]
        have hℓs : ℓ ≤ s + 1 := by omega
        have h1 : (ℓ + 1) * s ≤ (s + 1) * (s + 1) := by
          nlinarith [Nat.mul_le_mul_right s hℓs]
        calc (ℓ + 1) * Q * s = ((ℓ + 1) * s) * Q := by ring
          _ ≤ ((s + 1) * (s + 1)) * Q := Nat.mul_le_mul_right _ h1
          _ = _ := by ring
  have hδR : (δ : ℝ) = e + 1 + s := by exact_mod_cast hs
  have hρ : ((δ : ℝ) - ((e + 1 : ℕ) : ℝ)) / ((δ : ℝ) - ((e + 1 : ℕ) : ℝ) + 1) =
      (s : ℝ) / ((s + 1 : ℕ) : ℝ) := by
    push_cast; rw [hδR]; congr 1 <;> ring
  rw [hρ, ← pow_le_pow_iff_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
    (Nat.succ_ne_zero s), ← Real.rpow_natCast _ (s + 1), ← Real.rpow_mul (Nat.cast_nonneg _),
    div_mul_cancel₀ _ (by positivity), Real.rpow_natCast]
  exact_mod_cast key

end BDH
