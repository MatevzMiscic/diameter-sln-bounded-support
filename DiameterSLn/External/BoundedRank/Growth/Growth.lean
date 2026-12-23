import DiameterSLn.External.BoundedRank.Growth.Generic

/-!
# The growth theorem for `SL_n(F_q)` (BDH, Theorem 5.6)

The two instances of the dimensional estimate are hypotheses of the theorem.
-/

open scoped Pointwise

namespace BDH

open Matrix

/-! ### Counting lemmas -/

section Counting

variable {n : Type} [Fintype n] [DecidableEq n] {F : Type} [Field F]

theorem conj_mem_torus_conj {g x : SpecialLinearGroup n F} (h : SpecialLinearGroup n F)
    (hx : x ∈ torus g) : h * x * h⁻¹ ∈ torus (h * g * h⁻¹) := by
  rw [torus, Subgroup.mem_centralizer_singleton_iff] at hx ⊢
  calc h * x * h⁻¹ * (h * g * h⁻¹) = h * (x * g) * h⁻¹ := by group
    _ = h * (g * x) * h⁻¹ := by rw [hx]
    _ = h * g * h⁻¹ * (h * x * h⁻¹) := by group

theorem isRegSS_conj {g : SpecialLinearGroup n F} (h : SpecialLinearGroup n F)
    (hg : IsRegSS g.val) : IsRegSS (h * g * h⁻¹).val := by
  unfold IsRegSS
  rw [charpoly_conj]
  exact hg

/-- The orbit–stabiliser count for `A ^ m` acting on `g ∈ A ^ j` by conjugation. -/
theorem ncard_pow_le_mul [Finite F] {A : Set (SpecialLinearGroup n F)} (hA : IsSymmGen A)
    (m j : ℕ) {g : SpecialLinearGroup n F} (hg : g ∈ A ^ j) :
    (A ^ m).ncard ≤ (A ^ (2 * m) ∩ torus g).ncard *
      (A ^ (m + j + m) ∩ charpolyFibre g.val.charpoly).ncard := by
  classical
  have := Fintype.ofFinite F
  have hinv : ∀ {k : ℕ} {x}, x ∈ A ^ k → x⁻¹ ∈ A ^ k := by
    intro k x hx
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [pow_zero, Set.mem_one] at hx ⊢
      rw [hx, inv_one]
    · exact (hA.pow hk.ne').inv_mem hx
  let s := (A ^ m).toFinset
  let t := (A ^ (m + j + m) ∩ charpolyFibre g.val.charpoly).toFinset
  have key := Finset.card_le_mul_card_image_of_maps_to (s := s) (t := t)
    (f := fun a => a * g * a⁻¹) (fun a ha => by
      rw [Set.mem_toFinset] at ha ⊢
      refine ⟨?_, charpoly_conj a g⟩
      rw [pow_add, pow_add]
      exact Set.mul_mem_mul (Set.mul_mem_mul ha hg) (hinv ha))
    (A ^ (2 * m) ∩ torus g).ncard (by
      intro y hy
      rcases (s.filter fun a => a * g * a⁻¹ = y).eq_empty_or_nonempty with h0 | ⟨a₀, ha₀⟩
      · rw [h0]; simp
      rw [Finset.mem_filter, Set.mem_toFinset] at ha₀
      rw [Set.ncard_eq_toFinset_card']
      refine Finset.card_le_card_of_injOn (fun a => a₀⁻¹ * a) ?_ ?_
      · intro a ha
        rw [Finset.mem_coe, Finset.mem_filter, Set.mem_toFinset] at ha
        rw [Finset.mem_coe, Set.mem_toFinset]
        refine ⟨?_, ?_⟩
        · rw [two_mul, pow_add]
          exact Set.mul_mem_mul (hinv ha₀.1) ha.1
        · rw [SetLike.mem_coe, torus, Subgroup.mem_centralizer_singleton_iff]
          calc a₀⁻¹ * a * g = a₀⁻¹ * (a * g * a⁻¹) * a := by group
            _ = a₀⁻¹ * (a₀ * g * a₀⁻¹) * a := by rw [ha.2, ha₀.2]
            _ = g * (a₀⁻¹ * a) := by group
      · intro a _ b _ hab
        exact mul_left_cancel hab)
  rwa [Set.ncard_eq_toFinset_card' (A ^ m),
    Set.ncard_eq_toFinset_card' (A ^ (m + j + m) ∩ charpolyFibre g.val.charpoly)]

/-- Distinct tori have disjoint sets of regular semisimple elements. -/
theorem sum_ncard_regSS_le [Finite F] (S : Set (SpecialLinearGroup n F))
    (T : Finset (Subgroup (SpecialLinearGroup n F)))
    (hT : ∀ t ∈ T, ∃ g : SpecialLinearGroup n F, IsRegSS g.val ∧ t = torus g) :
    ∑ t ∈ T, (S ∩ {x | x ∈ t ∧ IsRegSS x.val}).ncard ≤ S.ncard := by
  classical
  have := Fintype.ofFinite F
  simp_rw [Set.ncard_eq_toFinset_card']
  rw [← Finset.card_biUnion]
  · apply Finset.card_le_card
    intro x hx
    obtain ⟨t, -, hx⟩ := Finset.mem_biUnion.1 hx
    rw [Set.mem_toFinset] at hx ⊢
    exact hx.1
  · intro t ht t' ht' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    rw [Set.mem_toFinset] at hx hx'
    obtain ⟨g, hg, rfl⟩ := hT t ht
    obtain ⟨g', hg', rfl⟩ := hT t' ht'
    exact hne ((torus_eq_of_mem_of_isRegSS hg hx.2.1 hx.2.2).symm.trans
      (torus_eq_of_mem_of_isRegSS hg' hx'.2.1 hx'.2.2))

end Counting

/-- **Theorem 5.6** (BDH, `th:growth`) for `SL_n(F_q)`, `n ≥ 2`, with explicit constants.
Let `A` be a symmetric generating set satisfying the two dimensional estimates with constants
`C₁`, `C₁'` and `C₂(m) = a m + b`. Then for every `m ≥ 1`, either `A ^ (6 m)` is the whole group,
or `|A ^ (4 a m + a (k + 2) + b)| ≥ |A ^ m| ^ (1 + 1 / (4 n²)) / (6 κ C₁ C₁')²`, where
`k = escSteps n` and `κ = toriConst n`. -/
theorem growth {n : Type} [Fintype n] [DecidableEq n] (hn : 2 ≤ Fintype.card n)
    {F : Type} [Field F] [Finite F] {A : Set (SpecialLinearGroup n F)} (hA : IsSymmGen A)
    {C₁ C₁' : ℝ} {a b : ℕ} (hC₁ : 1 ≤ C₁) (hC₁' : 1 ≤ C₁') (ha : 1 ≤ a)
    (hCl : ∀ m : ℕ, 1 ≤ m → ∀ χ : Polynomial F, χ.Separable →
      ((A ^ m ∩ charpolyFibre χ).ncard : ℝ) ≤
        C₁ * ((A ^ (a * m + b)).ncard : ℝ) ^ ((Fintype.card n : ℝ) / (Fintype.card n + 1)))
    (hT : ∀ m : ℕ, 1 ≤ m → ∀ g : SpecialLinearGroup n F, IsRegSS g.val →
      ((A ^ m ∩ torusNonRegSS g).ncard : ℝ) ≤
        C₁' * ((A ^ (a * m + b)).ncard : ℝ) ^
          (((Fintype.card n : ℝ) - 2) / ((Fintype.card n : ℝ) ^ 2 - 1)))
    {m : ℕ} (hm : 1 ≤ m) :
    A ^ (6 * m) = Set.univ ∨
      ((A ^ m).ncard : ℝ) ^ (1 + 1 / (4 * (Fintype.card n : ℝ) ^ 2)) ≤
        (6 * toriConst (Fintype.card n) * C₁ * C₁') ^ 2 *
          ((A ^ (4 * a * m + (a * (escSteps (Fintype.card n) + 2) + b))).ncard : ℝ) := by
  classical
  have := Fintype.ofFinite F
  have hq : 1 ≤ Nat.card F := Nat.card_pos
  have hκ : 1 ≤ toriConst (Fintype.card n) :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) (pow_ne_zero _ (by omega)))
  exact growthG hn (MonoidHom.id _) Function.injective_id hq hκ exists_isRegSS
    (fun g hg => card_conjTori_ge hn hg) (fun B hB => pow_three_eq_univ_of_card_ge hn B hB) hA
    hC₁ hC₁' ha hCl hT hm

end BDH
