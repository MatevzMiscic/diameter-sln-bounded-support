import DiameterSLn.External.BoundedRank.SU.Field
import DiameterSLn.External.BoundedRank.Growth.Defs

/-!
# A regular semisimple element of `SU_n(q)` (Proposition 5.2 for `SU`)

Construction. Let `ζ` generate `μ_{q+1} = {x | x σ(x) = 1}`
(`IsFrobInvolution.exists_norm_one_orderOf`). The diagonal matrix with entries `ζ^k`, `k ∈ {0, ±1,
…, ±⌊n/2⌋}` (drop `0` for `n` even), lies in `SU_n(q)` (the standard form has Gram matrix `1`, `ζ^k
σ(ζ^k) = 1`, the exponents sum to `0`), and its entries are distinct as soon as `q + 1 > n`, so its
characteristic polynomial is separable. This replaces Lang–Weil / Lehrer–Steinberg.

In the proof the exponents form a finite set `S ⊆ ℤ` of size `n`, closed under negation (so
its sum is `0`), with `2 |k| ≤ n` for `k ∈ S` (so two exponents differ by at most `n < q + 1`).
-/

namespace BDH

open Matrix Matrix.SpecialLinearGroup

variable {n : Type} [Fintype n] [DecidableEq n] {F : Type} [Field F] {σ : F →+* F} {q : ℕ}

/-- `a ^ (∑ f) = ∏ a ^ f` for integer exponents. -/
private theorem zpow_finset_sum {G ι : Type*} [CommGroup G] (a : G) (s : Finset ι) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, _root_.zpow_add, ih]

/-- A finite set of integers closed under negation has sum `0`. -/
private theorem sum_eq_zero_of_neg_mem {S : Finset ℤ} (hS : ∀ x ∈ S, -x ∈ S) :
    ∑ x ∈ S, x = 0 := by
  have h : ∑ x ∈ S, x = ∑ x ∈ S, -x :=
    Finset.sum_nbij' (fun x => -x) (fun x => -x) hS hS (by simp) (by simp) (by simp)
  rw [Finset.sum_neg_distrib] at h
  linarith

/-- The exponents: `{±1, …, ±m}` for `N = 2m`, `{0, ±1, …, ±m}` for `N = 2m + 1`. -/
private theorem exists_symm_finset (N : ℕ) :
    ∃ S : Finset ℤ, S.card = N ∧ ∑ x ∈ S, x = 0 ∧ ∀ x ∈ S, 2 * |x| ≤ N := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' N
  · refine ⟨(Finset.Icc (-(m : ℤ)) m).erase 0, ?_, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem (by simp), Int.card_Icc]
      omega
    · exact sum_eq_zero_of_neg_mem fun x hx => by
        simp only [Finset.mem_erase, Finset.mem_Icc] at hx ⊢
        omega
    · intro x hx
      simp only [Finset.mem_erase, Finset.mem_Icc] at hx
      have := abs_le.2 hx.2
      push_cast
      linarith
  · refine ⟨Finset.Icc (-(m : ℤ)) m, ?_, ?_, ?_⟩
    · rw [Int.card_Icc]
      omega
    · exact sum_eq_zero_of_neg_mem fun x hx => by
        simp only [Finset.mem_Icc] at hx ⊢
        omega
    · intro x hx
      simp only [Finset.mem_Icc] at hx
      have := abs_le.2 hx
      push_cast
      linarith

/-- A diagonal matrix with distinct entries is regular semisimple. -/
theorem isRegSS_diagonal {d : n → F} (hd : Function.Injective d) :
    IsRegSS (diagonal d) := by
  unfold IsRegSS
  rw [charpoly_diagonal]
  exact Polynomial.separable_prod_X_sub_C_iff.2 hd

/-- A diagonal matrix with entries of norm `1` and product `1` lies in `SU_n(q)` (standard
hermitian form). -/
theorem exists_mem_unitary_diagonal {d : n → F} (hd : ∀ i, d i * σ (d i) = 1)
    (hprod : ∏ i, d i = 1) :
    ∃ g : SpecialLinearGroup n F, g ∈ SpecialLinearGroup.unitary σ ∧ g.val = diagonal d := by
  refine ⟨⟨diagonal d, by rw [det_diagonal, hprod]⟩, ?_, rfl⟩
  change (diagonal d).map σ * (diagonal d)ᵀ = 1
  rw [diagonal_map (map_zero σ), diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  rw [mul_comm]
  exact hd i

/-- **Proposition 5.2 for `SU_n(q)`**: for `q ≥ n` there is a regular semisimple element of
`SU_n(q) ≤ SL_n(F_{q²})`. (For `n` odd, `q ≥ n - 1` suffices; not needed.) -/
theorem exists_isRegSS_unitary (hF : IsFrobInvolution σ q) (hq : Fintype.card n ≤ q) :
    ∃ g : SpecialLinearGroup n F, g ∈ SpecialLinearGroup.unitary σ ∧ IsRegSS g.val := by
  classical
  obtain ⟨ζ, hζ, hord⟩ := hF.exists_norm_one_orderOf
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    simp at hζ
  set u := Units.mk0 ζ hζ0 with hu_def
  have hu : orderOf u = q + 1 := by
    rw [← orderOf_units, hu_def, Units.val_mk0, hord]
  obtain ⟨S, hSc, hSs, hSb⟩ := exists_symm_finset (Fintype.card n)
  let ε : n ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hSc])
  let d : n → F := fun i => ((u ^ ((ε i : ℤ)) : Fˣ) : F)
  have hnorm : ∀ i, d i * σ (d i) = 1 := by
    intro i
    simp only [d]
    rw [hF.pow_eq, ← pow_succ', ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← _root_.zpow_mul,
      mul_comm, _root_.zpow_mul, zpow_natCast, ← hu, pow_orderOf_eq_one, _root_.one_zpow,
      Units.val_one]
  have hprod : ∏ i, d i = 1 := by
    simp only [d]
    rw [← Units.coe_prod, ← zpow_finset_sum, Equiv.sum_comp ε (fun x : S => (x : ℤ)),
      Finset.sum_coe_sort S (fun x => x), hSs, _root_.zpow_zero, Units.val_one]
  have hinj : Function.Injective d := by
    intro i j hij
    have h1 : u ^ (ε i : ℤ) = u ^ (ε j : ℤ) := Units.ext hij
    rw [zpow_eq_zpow_iff_modEq, hu] at h1
    have hi := hSb _ (ε i).2
    have hj := hSb _ (ε j).2
    have h2 := abs_sub ((ε j : ℤ)) (ε i)
    have h0 := Int.eq_zero_of_abs_lt_dvd h1.dvd (by push_cast; linarith)
    exact ε.injective (Subtype.ext (by linarith))
  obtain ⟨g, hg, hgv⟩ := exists_mem_unitary_diagonal hnorm hprod
  exact ⟨g, hg, hgv ▸ isRegSS_diagonal hinj⟩

end BDH
