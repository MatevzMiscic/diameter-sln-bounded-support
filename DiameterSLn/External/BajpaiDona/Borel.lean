import DiameterSLn.External.Steinberg.Flag
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Regular unipotents and the Borel subgroup

Matrices are indexed by a finite linearly ordered type `n`, and we work in `GL n F`; `B = upperGL`,
`U = unipGL`, `T = diagGL` (from `External/Steinberg/Basic.lean`). The superdiagonal is the set of pairs `i
⋖ j` (`CovBy`), and `flagIdx i = #{j | j < i}` is the position of `i` (`0, …, N − 1`).

**L8.1.**
* `IsRegUnip u`: `u` unipotent with `(u − 1)^(N−1) ≠ 0`.
* `isRegUnip_iff_of_mem_unipGL`: `u ∈ U` is regular iff all its superdiagonal entries are
  nonzero.
* `IsRegUnip.conj_iff`: regularity is invariant under conjugation.
* `exists_det_eq_one_conj_mem_unipGL`: every regular unipotent is conjugate, by a matrix of
  determinant `1`, into `U`, with all superdiagonal entries nonzero (`F` algebraically closed).
* `mulVec_pow_eq_zero_iff`: for regular `u ∈ U`, `ker (u − 1)^r = ⟨e_i : flagIdx i < r⟩`.
* `mem_upperGL_of_conj_eq`: if `u ∈ U` is regular and `g u g⁻¹ ∈ U`, then `g ∈ B`.
* `mem_span_pow_of_commute`, `mem_upperGL_of_commute`: the centraliser of a regular `u ∈ U` lies
  in `k[u − 1] = span {(u − 1)^m : m < N}` and in `B`.

**L8.2.** For a finite `Γ ≤ GL_N(F)`, `F` of characteristic `p`:
* `isPGroup_inf_unipGL`, `not_dvd_index_inf_unipGL`, `normal_inf_unipGL`: `Γ ∩ U` is a normal
  `p`-subgroup of `Γ ∩ B` of index prime to `p` (so a normal Sylow `p`-subgroup).
* `exists_mem_unipGL_conj_mem_diagGL`: a finite subgroup `Q ≤ B` with `|Q| ≠ 0` in `F` is
  conjugated into `T` by some `v ∈ U` (averaging).
* `exists_mem_unipGL_semidirect`: there is `v ∈ U` such that `Γ' := v⁻¹ Γ v` satisfies
  `Γ' ∩ B = (Γ' ∩ U)(Γ' ∩ T)` and `|Γ' ∩ B| = |Γ' ∩ U| |Γ' ∩ T|`.
* `IsRegUnip` and membership in `U` are kept by conjugation by `v ∈ U`
  (`IsRegUnip.conj_iff`, `conj_mem_unipGL`), and `det v = 1` (`det_eq_one_of_mem_unipGL`).
-/

open Matrix
open Cited.Steinberg

namespace Cited.BajpaiDona

variable {n : Type*} [Fintype n] {F : Type*} [Field F]

/-! ### Positions in a finite linear order -/

section Idx

variable [LinearOrder n]

/-- The position of `i`: the number of indices below it. -/
def flagIdx (i : n) : ℕ := (Finset.univ.filter (· < i)).card

theorem flagIdx_lt_flagIdx {i j : n} (h : i < j) : flagIdx i < flagIdx j := by
  unfold flagIdx
  refine Finset.card_lt_card ⟨fun x hx => ?_, fun hs => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.trans h
  · have := hs (by simp [h] : i ∈ Finset.univ.filter (· < j))
    simp at this

theorem flagIdx_lt_flagIdx_iff {i j : n} : flagIdx i < flagIdx j ↔ i < j := by
  refine ⟨fun h => ?_, flagIdx_lt_flagIdx⟩
  by_contra h'
  rcases (not_lt.1 h').lt_or_eq with h'' | h''
  · exact absurd (flagIdx_lt_flagIdx h'') (by omega)
  · subst h''; omega

theorem flagIdx_le_flagIdx_iff {i j : n} : flagIdx i ≤ flagIdx j ↔ i ≤ j := by
  rw [← not_lt, ← not_lt, flagIdx_lt_flagIdx_iff]

theorem flagIdx_injective : Function.Injective (flagIdx (n := n)) := by
  intro i j h
  exact le_antisymm (flagIdx_le_flagIdx_iff.1 h.le) (flagIdx_le_flagIdx_iff.1 h.ge)

theorem flagIdx_lt_card (i : n) : flagIdx i < Fintype.card n := by
  unfold flagIdx
  refine Finset.card_lt_card ⟨Finset.subset_univ _, fun hs => ?_⟩
  have := hs (Finset.mem_univ i)
  simp at this

theorem exists_flagIdx_eq {m : ℕ} (hm : m < Fintype.card n) : ∃ i : n, flagIdx i = m := by
  let f : n → Fin (Fintype.card n) := fun i => ⟨flagIdx i, flagIdx_lt_card i⟩
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun i j h => flagIdx_injective (congrArg Fin.val h), by simp⟩
  obtain ⟨i, hi⟩ := hf.2 ⟨m, hm⟩
  exact ⟨i, congrArg Fin.val hi⟩

theorem covBy_iff_flagIdx {i j : n} : i ⋖ j ↔ flagIdx j = flagIdx i + 1 := by
  constructor
  · intro h
    have h1 := flagIdx_lt_flagIdx h.lt
    obtain ⟨k, hk⟩ := exists_flagIdx_eq (n := n) (m := flagIdx i + 1) (by
      have := flagIdx_lt_card j; omega)
    by_contra hne
    have hik : i < k := flagIdx_lt_flagIdx_iff.1 (by omega)
    have hkj : k < j := flagIdx_lt_flagIdx_iff.1 (by omega)
    exact h.2 hik hkj
  · intro h
    refine ⟨flagIdx_lt_flagIdx_iff.1 (by omega), fun c hic hcj => ?_⟩
    have := flagIdx_lt_flagIdx hic
    have := flagIdx_lt_flagIdx hcj
    omega

end Idx

variable [DecidableEq n]

/-- `u` is a regular unipotent: `u` is unipotent and `(u − 1)^(N−1) ≠ 0`. -/
def IsRegUnip (u : GL n F) : Prop := IsUnip u ∧ (u.val - 1) ^ (Fintype.card n - 1) ≠ 0


/-! ### Powers of a strictly upper triangular matrix -/

section Strict

variable [LinearOrder n]

/-- `X` is strictly upper triangular. -/
def StrictUpper (X : Matrix n n F) : Prop := ∀ i j, j ≤ i → X i j = 0

variable {X : Matrix n n F}

theorem StrictUpper.pow_apply_eq_zero (hX : StrictUpper X) :
    ∀ (m : ℕ) (i j : n), flagIdx j < flagIdx i + m → (X ^ m) i j = 0 := by
  intro m
  induction m with
  | zero =>
    intro i j h
    rw [pow_zero, one_apply_ne]
    rintro rfl; omega
  | succ m ih =>
    intro i j h
    rw [pow_succ', mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : l ≤ i
    · rw [hX i l hl, zero_mul]
    · have := flagIdx_lt_flagIdx (lt_of_not_ge hl)
      rw [ih l j (by omega), mul_zero]

theorem StrictUpper.pow_succ_apply (hX : StrictUpper X) {m : ℕ} {i j k : n}
    (hj : flagIdx j = flagIdx i + m + 1) (hk : flagIdx k = flagIdx i + 1) :
    (X ^ (m + 1)) i j = X i k * (X ^ m) k j := by
  rw [pow_succ', mul_apply]
  refine Finset.sum_eq_single k (fun l _ hlk => ?_) (fun h => absurd (Finset.mem_univ k) h)
  by_cases hl : l ≤ i
  · rw [hX i l hl, zero_mul]
  · have h1 := flagIdx_lt_flagIdx (lt_of_not_ge hl)
    have h2 : flagIdx l ≠ flagIdx k := fun h => hlk (flagIdx_injective h)
    rw [hX.pow_apply_eq_zero m l j (by omega), mul_zero]

/-- Along a chain of nonzero superdiagonal entries, `(X^m)_{ij} ≠ 0` for
`flagIdx j = flagIdx i + m`. -/
theorem StrictUpper.pow_apply_ne_zero (hX : StrictUpper X)
    (hs : ∀ a b : n, a ⋖ b → X a b ≠ 0) :
    ∀ (m : ℕ) (i j : n), flagIdx j = flagIdx i + m → (X ^ m) i j ≠ 0 := by
  intro m
  induction m with
  | zero =>
    intro i j h
    rw [add_zero] at h
    rw [flagIdx_injective h, pow_zero, one_apply_eq]
    exact one_ne_zero
  | succ m ih =>
    intro i j h
    obtain ⟨k, hk⟩ := exists_flagIdx_eq (n := n) (m := flagIdx i + 1) (by
      have := flagIdx_lt_card j; omega)
    rw [hX.pow_succ_apply (by omega) hk]
    exact mul_ne_zero (hs i k (covBy_iff_flagIdx.2 hk)) (ih k j (by omega))

theorem StrictUpper.pow_apply_eq_zero_of_chain (hX : StrictUpper X) {a b : n} (hab : a ⋖ b)
    (h0 : X a b = 0) :
    ∀ (m : ℕ) (i j : n), flagIdx j = flagIdx i + m → flagIdx i ≤ flagIdx a →
      flagIdx b ≤ flagIdx j → (X ^ m) i j = 0 := by
  have hb := covBy_iff_flagIdx.1 hab
  intro m
  induction m with
  | zero => intro i j h hi hj; omega
  | succ m ih =>
    intro i j h hi hj
    obtain ⟨k, hk⟩ := exists_flagIdx_eq (n := n) (m := flagIdx i + 1) (by
      have := flagIdx_lt_card j; omega)
    rw [hX.pow_succ_apply (by omega) hk]
    by_cases hia : i = a
    · subst hia
      rw [flagIdx_injective (hk.trans hb.symm), h0, zero_mul]
    · have : flagIdx i ≠ flagIdx a := fun h => hia (flagIdx_injective h)
      rw [ih k j (by omega) (by omega) hj, mul_zero]

theorem StrictUpper.pow_ne_zero_iff [Nonempty n] (hX : StrictUpper X) :
    X ^ (Fintype.card n - 1) ≠ 0 ↔ ∀ a b : n, a ⋖ b → X a b ≠ 0 := by
  have hN : 0 < Fintype.card n := Fintype.card_pos
  constructor
  · intro h a b hab h0
    refine h (Matrix.ext fun i j => ?_)
    rw [Matrix.zero_apply]
    by_cases hij : flagIdx j < flagIdx i + (Fintype.card n - 1)
    · exact hX.pow_apply_eq_zero _ i j hij
    · have := flagIdx_lt_card j
      have := flagIdx_lt_card b
      exact hX.pow_apply_eq_zero_of_chain hab h0 _ i j (by omega) (by omega) (by omega)
  · intro hs h
    obtain ⟨i, hi⟩ := exists_flagIdx_eq hN
    have hN1 : Fintype.card n - 1 < Fintype.card n := by omega
    obtain ⟨j, hj⟩ := exists_flagIdx_eq hN1
    exact hX.pow_apply_ne_zero hs (Fintype.card n - 1) i j (by omega) (by rw [h, Matrix.zero_apply])

/-- The flag of kernels: `ker X^r = ⟨e_i : flagIdx i < r⟩` for a regular nilpotent
`X ∈ 𝔫`. -/
theorem StrictUpper.mulVec_pow_eq_zero_iff (hX : StrictUpper X)
    (hs : ∀ a b : n, a ⋖ b → X a b ≠ 0) (r : ℕ) (v : n → F) :
    (X ^ r) *ᵥ v = 0 ↔ ∀ i, r ≤ flagIdx i → v i = 0 := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    classical
    obtain ⟨i₁, hi₁, hv₁⟩ := hc
    set S := Finset.univ.filter fun l => v l ≠ 0
    have hS : S.Nonempty := ⟨i₁, by simp [S, hv₁]⟩
    set i := S.max' hS
    have hvi : v i ≠ 0 := by simpa [S] using S.max'_mem hS
    have hmax : ∀ l, v l ≠ 0 → l ≤ i := fun l hl => S.le_max' l (by simp [S, hl])
    have hri : r ≤ flagIdx i := hi₁.trans (flagIdx_le_flagIdx_iff.2 (hmax i₁ hv₁))
    obtain ⟨i', hi'⟩ := exists_flagIdx_eq (n := n) (m := flagIdx i - r) (by
      have := flagIdx_lt_card i; omega)
    have e := congrFun h i'
    rw [mulVec, dotProduct, Pi.zero_apply,
      Finset.sum_eq_single i (fun l _ hl => ?_) (fun h => absurd (Finset.mem_univ i) h)] at e
    · exact mul_ne_zero (hX.pow_apply_ne_zero hs r i' i (by omega)) hvi e
    · by_cases hvl : v l = 0
      · rw [hvl, mul_zero]
      · have := flagIdx_lt_flagIdx (lt_of_le_of_ne (hmax l hvl) hl)
        rw [hX.pow_apply_eq_zero r i' l (by omega), zero_mul]
  · intro h
    ext a
    rw [mulVec, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : r ≤ flagIdx l
    · rw [h l hl, mul_zero]
    · rw [hX.pow_apply_eq_zero r a l (by omega), zero_mul]

end Strict

/-! ### L8.1: regular unipotents -/

section Conj

theorem val_conj_sub_one (g u : GL n F) :
    (g * u * g⁻¹).val - 1 = g.val * (u.val - 1) * (g⁻¹ : GL n F).val := by
  rw [mul_sub, sub_mul, mul_one, Units.mul_inv, Units.val_mul, Units.val_mul]

theorem pow_conj_sub_one (g u : GL n F) (m : ℕ) :
    ((g * u * g⁻¹).val - 1) ^ m = g.val * (u.val - 1) ^ m * (g⁻¹ : GL n F).val := by
  rw [val_conj_sub_one, Units.conj_pow]

theorem IsRegUnip.conj {u : GL n F} (hu : IsRegUnip u) (g : GL n F) :
    IsRegUnip (g * u * g⁻¹) := by
  obtain ⟨⟨k, hk⟩, h⟩ := hu
  refine ⟨⟨k, by rw [pow_conj_sub_one, hk, mul_zero, zero_mul]⟩, fun h' => h ?_⟩
  rw [pow_conj_sub_one] at h'
  have : (u.val - 1) ^ (Fintype.card n - 1) =
      (g⁻¹ : GL n F).val * (g.val * (u.val - 1) ^ (Fintype.card n - 1) * (g⁻¹ : GL n F).val) *
        g.val := by
    simp only [← mul_assoc, Units.inv_mul, one_mul]
    rw [mul_assoc, Units.inv_mul, mul_one]
  rw [this, h', mul_zero, zero_mul]

/-- **L8.1.** Regularity is a conjugacy invariant. -/
theorem IsRegUnip.conj_iff {u : GL n F} (g : GL n F) :
    IsRegUnip (g * u * g⁻¹) ↔ IsRegUnip u := by
  refine ⟨fun h => ?_, fun h => h.conj g⟩
  have := h.conj g⁻¹
  rwa [inv_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, mul_assoc, inv_mul_cancel,
    mul_one] at this

theorem isUnip_pow {u : GL n F} (hu : IsUnip u) (m : ℕ) : IsUnip (u ^ m) := by
  have hc : Commute (∑ i ∈ Finset.range m, u.val ^ i) (u.val - 1) :=
    Commute.sum_left _ _ _ fun i _ =>
      (((Commute.refl u.val).sub_right (Commute.one_right _))).pow_left i
  have := hc.isNilpotent_mul_left hu
  rwa [geom_sum_mul, ← Units.val_pow_eq_pow_val] at this

theorem isUnip_inv {u : GL n F} (hu : IsUnip u) : IsUnip u⁻¹ := by
  have hc : Commute (u⁻¹ : GL n F).val (u.val - 1) :=
    ((Commute.refl u.val).units_inv_left).sub_right (Commute.one_right _)
  have h := (hc.isNilpotent_mul_left hu).neg
  have e : -((u⁻¹ : GL n F).val * (u.val - 1)) = (u⁻¹ : GL n F).val - 1 := by
    rw [mul_sub, Units.inv_mul, mul_one, neg_sub]
  unfold IsUnip
  rwa [e] at h

theorem isUnip_zpow {u : GL n F} (hu : IsUnip u) (k : ℤ) : IsUnip (u ^ k) := by
  cases k with
  | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact isUnip_pow hu m
  | negSucc m => rw [zpow_negSucc]; exact isUnip_inv (isUnip_pow hu _)

end Conj

section Reg

variable [LinearOrder n]

theorem strictUpper_of_mem_unipGL {u : GL n F} (hu : u ∈ unipGL) : StrictUpper (u.val - 1) := by
  intro i j hji
  rcases hji.lt_or_eq with h | rfl
  · rw [Matrix.sub_apply, (mem_unipGL.1 hu).1 i j h, one_apply_ne h.ne', sub_zero]
  · rw [Matrix.sub_apply, (mem_unipGL.1 hu).2 j, one_apply_eq, sub_self]

theorem sub_one_apply_of_covBy (u : GL n F) {i j : n} (h : i ⋖ j) :
    (u.val - 1) i j = u.val i j := by
  rw [Matrix.sub_apply, one_apply_ne h.lt.ne, sub_zero]

/-- **L8.1.** `u ∈ U` is regular iff all its superdiagonal entries are nonzero. -/
theorem isRegUnip_iff_of_mem_unipGL [Nonempty n] {u : GL n F} (hu : u ∈ unipGL) :
    IsRegUnip u ↔ ∀ i j : n, i ⋖ j → u.val i j ≠ 0 := by
  rw [IsRegUnip, (strictUpper_of_mem_unipGL hu).pow_ne_zero_iff]
  constructor
  · rintro ⟨-, h⟩ i j hij
    rw [← sub_one_apply_of_covBy u hij]
    exact h i j hij
  · intro h
    refine ⟨isUnip_of_mem_unipGL hu, fun i j hij => ?_⟩
    rw [sub_one_apply_of_covBy u hij]
    exact h i j hij

/-- **L8.1 (normal form).** A regular unipotent `u` is conjugate, by a matrix of determinant `1`,
into `U`, and the conjugate has all superdiagonal entries nonzero. -/
theorem exists_det_eq_one_conj_mem_unipGL [IsAlgClosed F] [Nonempty n] {u : GL n F}
    (hu : IsRegUnip u) :
    ∃ g : GL n F, g.val.det = 1 ∧ g⁻¹ * u * g ∈ unipGL ∧
      ∀ i j : n, i ⋖ j → (g⁻¹ * u * g).val i j ≠ 0 := by
  obtain ⟨g, hg⟩ := exists_conj_mem_unipGL (Subgroup.zpowers u) (by
    rintro x ⟨k, rfl⟩
    exact isUnip_zpow hu.1 k)
  obtain ⟨i₀⟩ := ‹Nonempty n›
  let c : Fˣ := (Matrix.GeneralLinearGroup.det g)⁻¹
  let d : GL n F := diagHom fun i => if i = i₀ then c else 1
  have hd : d⁻¹ ∈ upperGL := inv_mem (diagGL_le_upperGL (diagHom_mem_diagGL _))
  have hmem : (g * d)⁻¹ * u * (g * d) ∈ unipGL := by
    have := conj_mem_unipGL hd (hg u (Subgroup.mem_zpowers u))
    rw [inv_inv] at this
    convert this using 1
    group
  refine ⟨g * d, ?_, hmem, ?_⟩
  · rw [Units.val_mul, det_mul, diagHom_val, det_diagonal]
    simp only [apply_ite Units.val, Units.val_one, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    simp [c, mul_inv_cancel₀ (Matrix.GeneralLinearGroup.det_ne_zero g)]
  · rw [← isRegUnip_iff_of_mem_unipGL hmem]
    have := hu.conj (g * d)⁻¹
    rwa [inv_inv] at this

/-- **L8.1 (kernel flag).** For regular `u ∈ U`, `ker (u − 1)^r = ⟨e_i : flagIdx i < r⟩`. -/
theorem mulVec_pow_eq_zero_iff [Nonempty n] {u : GL n F} (hu : u ∈ unipGL) (hr : IsRegUnip u)
    (r : ℕ) (v : n → F) :
    ((u.val - 1) ^ r) *ᵥ v = 0 ↔ ∀ i, r ≤ flagIdx i → v i = 0 := by
  refine (strictUpper_of_mem_unipGL hu).mulVec_pow_eq_zero_iff (fun a b hab => ?_) r v
  rw [sub_one_apply_of_covBy u hab]
  exact (isRegUnip_iff_of_mem_unipGL hu).1 hr a b hab

/-- **L8.1 (unique flag).** If `u ∈ U` is regular and `g u g⁻¹ ∈ U`, then `g ∈ B`. -/
theorem mem_upperGL_of_conj_eq [Nonempty n] {u u' g : GL n F} (hu : u ∈ unipGL)
    (hr : IsRegUnip u) (hu' : u' ∈ unipGL) (h : g * u * g⁻¹ = u') : g ∈ upperGL := by
  have hr' : IsRegUnip u' := h ▸ hr.conj g
  have hsemi : SemiconjBy g.val (u.val - 1) (u'.val - 1) := by
    have : g * u = u' * g := by rw [← h, inv_mul_cancel_right]
    have := congrArg Units.val this
    simp only [Units.val_mul] at this
    change g.val * (u.val - 1) = (u'.val - 1) * g.val
    rw [mul_sub, sub_mul, this, mul_one, one_mul]
  rw [mem_upperGL]
  intro i j hji
  have hz : ((u.val - 1) ^ (flagIdx j + 1)) *ᵥ Pi.single j 1 = 0 := by
    refine (mulVec_pow_eq_zero_iff hu hr _ _).2 fun l hl => ?_
    have hlj : l ≠ j := by rintro rfl; omega
    exact Pi.single_eq_of_ne hlj _
  have hw : ((u'.val - 1) ^ (flagIdx j + 1)) *ᵥ (g.val *ᵥ Pi.single j 1) = 0 := by
    rw [mulVec_mulVec, ← (hsemi.pow_right _).eq, ← mulVec_mulVec, hz, mulVec_zero]
  have := (mulVec_pow_eq_zero_iff hu' hr' _ _).1 hw i (flagIdx_lt_flagIdx hji)
  rwa [mulVec_single_one, col_apply] at this

/-- **L8.1 (centraliser).** A matrix commuting with a regular `u ∈ U` lies in
`k[u − 1] = span {(u − 1)^m : m < N}`. -/
theorem mem_span_pow_of_commute [Nonempty n] {u : GL n F} (hu : u ∈ unipGL) (hr : IsRegUnip u)
    {g : Matrix n n F} (hg : g * u.val = u.val * g) :
    g ∈ Submodule.span F (Set.range fun m : Fin (Fintype.card n) => (u.val - 1) ^ (m : ℕ)) := by
  set X := u.val - 1 with hXdef
  have hX : StrictUpper X := strictUpper_of_mem_unipGL hu
  have hs : ∀ a b : n, a ⋖ b → X a b ≠ 0 := fun a b hab => by
    rw [hXdef, sub_one_apply_of_covBy u hab]
    exact (isRegUnip_iff_of_mem_unipGL hu).1 hr a b hab
  have hgX : Commute g X := by
    change g * (u.val - 1) = (u.val - 1) * g
    rw [mul_sub, sub_mul, hg, mul_one, one_mul]
  set N := Fintype.card n with hN
  have hN0 : 0 < N := Fintype.card_pos
  obtain ⟨j₀, hj₀⟩ := exists_flagIdx_eq (n := n) (m := N - 1) (by omega)
  let e : n → ℕ := fun i => N - 1 - flagIdx i
  let W : Matrix n n F := Matrix.of fun l i => (X ^ e i) l j₀
  have hW : W.IsUpperTriangular := by
    intro l i hil
    change i < l at hil
    have := flagIdx_lt_flagIdx hil
    have := flagIdx_lt_card l
    exact hX.pow_apply_eq_zero (e i) l j₀ (by simp only [e]; omega)
  have hdet : IsUnit W.det := by
    rw [det_of_isUpperTriangular hW, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    have := flagIdx_lt_card i
    exact hX.pow_apply_ne_zero hs (e i) i j₀ (by simp only [e]; omega)
  let v₀ : n → F := fun k => g k j₀
  let c : n → F := W⁻¹ *ᵥ v₀
  have hWc : W *ᵥ c = v₀ := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  set h := g - ∑ i, c i • X ^ e i with hh
  have hhX : ∀ m, Commute h (X ^ m) := fun m => by
    refine (hgX.sub_left (Commute.sum_left _ _ _ fun i _ =>
      ((Commute.refl X).pow_left _).smul_left (c i))).pow_right m
  have hcol : ∀ k, h k j₀ = 0 := by
    intro k
    have := congrFun hWc k
    simp only [mulVec, dotProduct, W, Matrix.of_apply] at this
    rw [hh, Matrix.sub_apply, Matrix.sum_apply]
    simp only [Matrix.smul_apply, smul_eq_mul]
    change ∑ i, (X ^ e i) k j₀ * c i = g k j₀ at this
    rw [← this, sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hhW : h * W = 0 := by
    ext l i
    have : (h * W) l i = (h * X ^ e i) l j₀ := by
      simp only [mul_apply, W, Matrix.of_apply]
    rw [this, (hhX (e i)).eq, mul_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun k _ => by rw [hcol k, mul_zero]
  have h0 : h = 0 := by
    rw [← mul_nonsing_inv_cancel_right W h hdet, hhW, Matrix.zero_mul]
  have hg' : g = ∑ i, c i • X ^ e i := sub_eq_zero.1 h0
  rw [hg']
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨⟨e i, by simp only [e]; omega⟩, rfl⟩

omit [LinearOrder n] in
/-- Conversely, everything in `k[u − 1]` commutes with `u`. -/
theorem commute_of_mem_span_pow (u : GL n F) {g : Matrix n n F}
    (hg : g ∈ Submodule.span F
      (Set.range fun m : Fin (Fintype.card n) => (u.val - 1) ^ (m : ℕ))) :
    g * u.val = u.val * g := by
  have hu : u.val = (u.val - 1) + 1 := by abel
  suffices Commute g (u.val - 1) by
    rw [hu, mul_add, add_mul, this.eq, mul_one, one_mul]
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    exact (Commute.refl _).pow_left _
  | zero => exact Commute.zero_left _
  | add x y _ _ hx hy => exact hx.add_left hy
  | smul a x _ hx => exact hx.smul_left a

/-- **L8.1 (centraliser in `B`).** An invertible matrix commuting with a regular `u ∈ U` is
upper triangular. -/
theorem mem_upperGL_of_commute [Nonempty n] {u g : GL n F} (hu : u ∈ unipGL) (hr : IsRegUnip u)
    (h : g * u = u * g) : g ∈ upperGL :=
  mem_upperGL_of_conj_eq hu hr hu (by rw [h, mul_inv_cancel_right])

end Reg

/-! ### L8.2: `Γ ∩ B = (Γ ∩ U) ⋊ (Γ ∩ T)` after conjugating by an element of `U` -/

section Borel

variable [LinearOrder n]

theorem det_eq_one_of_mem_unipGL {v : GL n F} (hv : v ∈ unipGL) : v.val.det = 1 := by
  rw [det_of_isUpperTriangular (mem_unipGL.1 hv).1]
  exact Finset.prod_eq_one fun i _ => (mem_unipGL.1 hv).2 i

/-- Conjugation by `v ∈ U` keeps a regular `u ∈ U` regular and in `U`. -/
theorem conj_mem_unipGL_and_isRegUnip {u v : GL n F} (hu : u ∈ unipGL) (hr : IsRegUnip u)
    (hv : v ∈ unipGL) : v⁻¹ * u * v ∈ unipGL ∧ IsRegUnip (v⁻¹ * u * v) := by
  have h1 := conj_mem_unipGL (inv_mem (unipGL_le_upperGL hv)) hu
  have h2 := hr.conj v⁻¹
  rw [inv_inv] at h1 h2
  exact ⟨h1, h2⟩

theorem eq_one_of_mem_unipGL_of_mem_diagGL {x : GL n F} (hU : x ∈ unipGL) (hT : x ∈ diagGL) :
    x = 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  by_cases hij : i = j
  · subst hij
    rw [(mem_unipGL.1 hU).2 i, Units.val_one, one_apply_eq]
  · rw [mem_diagGL.1 hT i j hij, Units.val_one, one_apply_ne hij]

theorem diag_pow_of_mem_upperGL {b : GL n F} (hb : b ∈ upperGL) (m : ℕ) (i : n) :
    (b ^ m).val i i = b.val i i ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Units.val_mul, upper_mul_diag (upperGL.pow_mem hb m) hb, ih, pow_succ]

theorem diag_ne_zero_of_mem_upperGL {b : GL n F} (hb : b ∈ upperGL) (i : n) :
    b.val i i ≠ 0 := by
  have h := congrArg (fun M : Matrix n n F => M i i) (Units.mul_inv b)
  simp only [upper_mul_diag hb (inv_mem hb), one_apply_eq] at h
  exact left_ne_zero_of_mul_eq_one h

/-- The sum `Γ' ∩ B = (Γ' ∩ U)(Γ' ∩ T)` gives `|Γ' ∩ B| = |Γ' ∩ U| |Γ' ∩ T|`. -/
theorem card_inf_upperGL_eq (Γ : Subgroup (GL n F))
    (h : ∀ b ∈ Γ ⊓ upperGL, ∃ x ∈ Γ ⊓ unipGL, ∃ t ∈ Γ ⊓ diagGL, b = x * t) :
    Nat.card ↥(Γ ⊓ upperGL) = Nat.card ↥(Γ ⊓ unipGL) * Nat.card ↥(Γ ⊓ diagGL) := by
  let f : ↥(Γ ⊓ unipGL) × ↥(Γ ⊓ diagGL) → ↥(Γ ⊓ upperGL) := fun xt =>
    ⟨xt.1.val * xt.2.val, mul_mem xt.1.2.1 xt.2.2.1,
      mul_mem (unipGL_le_upperGL xt.1.2.2) (diagGL_le_upperGL xt.2.2.2)⟩
  have hf : Function.Bijective f := by
    refine ⟨fun ⟨x, t⟩ ⟨x', t'⟩ hxt => ?_, fun b => ?_⟩
    · have e : (x : GL n F) * t = x' * t' := congrArg Subtype.val hxt
      have h1 : (x' : GL n F)⁻¹ * x = t' * (t : GL n F)⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e, mul_inv_cancel_right]
      have hU : (x' : GL n F)⁻¹ * x ∈ unipGL := mul_mem (inv_mem x'.2.2) x.2.2
      have hT : (x' : GL n F)⁻¹ * x ∈ diagGL := h1 ▸ mul_mem t'.2.2 (inv_mem t.2.2)
      have hx : (x : GL n F) = x' := by
        have := eq_one_of_mem_unipGL_of_mem_diagGL hU hT
        rwa [inv_mul_eq_one, eq_comm] at this
      have ht : (t : GL n F) = t' := by rw [hx] at e; exact mul_left_cancel e
      exact Prod.ext (Subtype.ext hx) (Subtype.ext ht)
    · obtain ⟨x, hx, t, ht, hb⟩ := h b b.2
      exact ⟨(⟨x, hx⟩, ⟨t, ht⟩), Subtype.ext hb.symm⟩
  rw [← Nat.card_prod]
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

/-- **L8.2, step 3.** A finite subgroup `Q ≤ B` whose order is invertible in `F` is conjugated
into `T` by an element of `U`: with `D(q)` the diagonal of `q`, the average
`M = |Q|⁻¹ Σ_q q D(q)⁻¹` is unitriangular and `q M = M D(q)`. -/
theorem exists_mem_unipGL_conj_mem_diagGL (Q : Subgroup (GL n F)) [Finite Q] (hQ : Q ≤ upperGL)
    (hc : (Nat.card Q : F) ≠ 0) : ∃ v ∈ unipGL, ∀ q ∈ Q, v⁻¹ * q * v ∈ diagGL := by
  classical
  have := Fintype.ofFinite Q
  let D : GL n F → Matrix n n F := fun b => diagonal fun i => b.val i i
  let Di : GL n F → Matrix n n F := fun b => diagonal fun i => (b.val i i)⁻¹
  let M : Matrix n n F := ∑ q : Q, (q : GL n F).val * Di q
  have hkey : ∀ r ∈ Q, r.val * M = M * D r := by
    intro r hr
    have hterm : ∀ q : Q, r.val * ((q : GL n F).val * Di q) =
        ((⟨r, hr⟩ * q : Q) : GL n F).val * Di (⟨r, hr⟩ * q : Q) * D r := by
      intro q
      have hdiag : Di q = Di ((⟨r, hr⟩ * q : Q) : GL n F) * D r := by
        simp only [Di, D, diagonal_mul_diagonal, Subgroup.coe_mul, Units.val_mul]
        congr 1
        funext i
        rw [upper_mul_diag (hQ hr) (hQ q.2), mul_inv, mul_comm, ← mul_assoc,
          mul_inv_cancel₀ (diag_ne_zero_of_mem_upperGL (hQ hr) i), one_mul]
      rw [hdiag, Subgroup.coe_mul, Units.val_mul, ← mul_assoc, ← mul_assoc]
    rw [Finset.mul_sum, Finset.sum_congr rfl fun q _ => hterm q, ← Finset.sum_mul]
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft (⟨r, hr⟩ : Q)) (fun q : Q => (q : GL n F).val * Di q)
  have hMup : M.IsUpperTriangular := by
    intro i j hij
    simp only [M, Di, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [mul_diagonal, hQ q.2 hij, zero_mul]
  have hMdiag : ∀ i, M i i = (Nat.card Q : F) := by
    intro i
    simp only [M, Di, Matrix.sum_apply, mul_diagonal]
    rw [Finset.sum_congr rfl fun (q : Q) _ =>
        mul_inv_cancel₀ (diag_ne_zero_of_mem_upperGL (hQ q.2) i),
      Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one]
  let M' : Matrix n n F := (Nat.card Q : F)⁻¹ • M
  have hM'up : M'.IsUpperTriangular := fun i j hij => by
    simp only [M', Matrix.smul_apply, hMup hij, smul_zero]
  have hM'diag : ∀ i, M' i i = 1 := fun i => by
    simp only [M', Matrix.smul_apply, hMdiag i, smul_eq_mul, inv_mul_cancel₀ hc]
  have hdet : M'.det = 1 := by
    rw [det_of_isUpperTriangular hM'up]
    exact Finset.prod_eq_one fun i _ => hM'diag i
  let v : GL n F := Matrix.GeneralLinearGroup.mkOfDetNeZero M' (by rw [hdet]; exact one_ne_zero)
  have hv : v.val = M' := rfl
  refine ⟨v, mem_unipGL.2 ⟨fun i j hij => by rw [hv]; exact hM'up hij, fun i => by
    rw [hv]; exact hM'diag i⟩, fun q hq => ?_⟩
  have hqv : q.val * v.val = v.val * D q := by
    rw [hv]
    simp only [M', Matrix.mul_smul, Matrix.smul_mul, hkey q hq]
  have hval : (v⁻¹ * q * v).val = D q := by
    simp only [Units.val_mul]
    rw [mul_assoc, hqv, ← mul_assoc, Units.inv_mul, Matrix.one_mul]
  rw [mem_diagGL]
  intro i j hij
  rw [hval]
  exact diagonal_apply_ne _ hij

variable {p : ℕ} [hp : Fact p.Prime] [CharP F p]

/-- In `B`, the `p`-elements are exactly the elements of `U`. -/
theorem mem_unipGL_of_pow_eq_one {b : GL n F} (hb : b ∈ upperGL) {k : ℕ} (h : b ^ p ^ k = 1) :
    b ∈ unipGL := by
  refine mem_unipGL.2 ⟨hb, fun i => eq_one_of_pow_char_pow_eq_one (p := p) (k := k) ?_⟩
  rw [← diag_pow_of_mem_upperGL hb, h, Units.val_one, one_apply_eq]

variable (p) in
/-- **L8.2, step 1.** `Γ ∩ U` is a `p`-group. -/
theorem isPGroup_inf_unipGL [Nonempty n] (Γ : Subgroup (GL n F)) :
    IsPGroup p ↥(Γ ⊓ unipGL) := by
  intro x
  obtain ⟨k, hk⟩ := (isUnip_iff_exists_pow_eq_one p).1 (isUnip_of_mem_unipGL x.2.2)
  exact ⟨k, Subtype.ext (by simpa using hk)⟩

/-- **L8.2, step 1.** `Γ ∩ U` is normal in `Γ ∩ B`. -/
theorem normal_inf_unipGL (Γ : Subgroup (GL n F)) :
    ((Γ ⊓ unipGL).subgroupOf (Γ ⊓ upperGL)).Normal := by
  refine ⟨fun x hx g => ?_⟩
  rw [Subgroup.mem_subgroupOf] at hx ⊢
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  exact ⟨Γ.mul_mem (Γ.mul_mem g.2.1 hx.1) (Γ.inv_mem g.2.1), conj_mem_unipGL g.2.2 hx.2⟩

variable (p) in
/-- **L8.2, step 1.** The index of `Γ ∩ U` in `Γ ∩ B` is prime to `p`. -/
theorem not_dvd_index_inf_unipGL (Γ : Subgroup (GL n F)) [Finite Γ] :
    ¬ p ∣ ((Γ ⊓ unipGL).subgroupOf (Γ ⊓ upperGL)).index := by
  intro hdvd
  set N := (Γ ⊓ unipGL).subgroupOf (Γ ⊓ upperGL)
  have := normal_inf_unipGL Γ
  have : Finite ↥(Γ ⊓ upperGL) :=
    Finite.of_injective _ (Subgroup.inclusion_injective (inf_le_left : Γ ⊓ upperGL ≤ Γ))
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := ↥(Γ ⊓ upperGL) ⧸ N) p hdvd
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective x
  have hbp : b ^ p ∈ N := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hx, pow_orderOf_eq_one]
  have hbN : b ∉ N := by
    intro hb
    rw [← QuotientGroup.eq_one_iff] at hb
    rw [hb, orderOf_one] at hx
    exact hp.out.one_lt.ne hx
  apply hbN
  rw [Subgroup.mem_subgroupOf] at hbp ⊢
  have hU : ((b : GL n F)) ^ p ∈ unipGL := by simpa using hbp.2
  refine ⟨b.2.1, mem_unipGL.2 ⟨b.2.2, fun i =>
    eq_one_of_pow_char_pow_eq_one (p := p) (k := 1) ?_⟩⟩
  rw [pow_one, ← diag_pow_of_mem_upperGL b.2.2, (mem_unipGL.1 hU).2 i]

variable (p) in
include hp in
/-- **L8.2.** For a finite `Γ ≤ GL_N(F)`, `F` of characteristic `p`, there is `v ∈ U` such that
`Γ' := v⁻¹ Γ v` satisfies `Γ' ∩ B = (Γ' ∩ U)(Γ' ∩ T)`, hence
`|Γ' ∩ B| = |Γ' ∩ U| |Γ' ∩ T|`. (Schur–Zassenhaus gives a complement `Q` of `Γ ∩ U` in
`Γ ∩ B`,
and `exists_mem_unipGL_conj_mem_diagGL` conjugates `Q` into `T`.) -/
theorem exists_mem_unipGL_semidirect [Nonempty n] (Γ : Subgroup (GL n F)) [Finite Γ] :
    ∃ v ∈ unipGL,
      (∀ b ∈ Γ.map (MulAut.conj v⁻¹).toMonoidHom ⊓ upperGL,
        ∃ x ∈ Γ.map (MulAut.conj v⁻¹).toMonoidHom ⊓ unipGL,
        ∃ t ∈ Γ.map (MulAut.conj v⁻¹).toMonoidHom ⊓ diagGL, b = x * t) ∧
      Nat.card ↥(Γ.map (MulAut.conj v⁻¹).toMonoidHom ⊓ upperGL) =
        Nat.card ↥(Γ.map (MulAut.conj v⁻¹).toMonoidHom ⊓ unipGL) *
          Nat.card ↥(Γ.map (MulAut.conj v⁻¹).toMonoidHom ⊓ diagGL) := by
  set GB := Γ ⊓ upperGL
  set N := (Γ ⊓ unipGL).subgroupOf GB
  have := normal_inf_unipGL Γ
  have : Finite GB :=
    Finite.of_injective _ (Subgroup.inclusion_injective (inf_le_left : Γ ⊓ upperGL ≤ Γ))
  have hnd := not_dvd_index_inf_unipGL p Γ
  have hNp : IsPGroup p N := by
    intro x
    obtain ⟨k, hk⟩ := (isUnip_iff_exists_pow_eq_one p).1
      (isUnip_of_mem_unipGL (Subgroup.mem_subgroupOf.1 x.2).2)
    exact ⟨k, Subtype.ext (Subtype.ext (by simpa using hk))⟩
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card).1 hNp
  have hcop : Nat.Coprime (Nat.card N) N.index := by
    rw [hk]
    exact Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hnd)
  obtain ⟨H, hH⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  set Q := H.map GB.subtype
  have hQΓ : Q ≤ Γ := by rintro _ ⟨h, _, rfl⟩; exact h.2.1
  have hQB : Q ≤ upperGL := by rintro _ ⟨h, _, rfl⟩; exact h.2.2
  have : Finite Q := Finite.of_injective _ (Subgroup.inclusion_injective hQΓ)
  have hcardQ : Nat.card Q = N.index := by
    rw [Subgroup.card_map_of_injective GB.subtype_injective, hH.symm.index_eq_card]
  have hc : (Nat.card Q : F) ≠ 0 := by
    rw [hcardQ, Ne, CharP.cast_eq_zero_iff F p]
    exact hnd
  obtain ⟨v, hvU, hvT⟩ := exists_mem_unipGL_conj_mem_diagGL Q hQB hc
  have hfac : ∀ b ∈ Γ.map (MulAut.conj v⁻¹).toMonoidHom ⊓ upperGL,
      ∃ x ∈ Γ.map (MulAut.conj v⁻¹).toMonoidHom ⊓ unipGL,
      ∃ t ∈ Γ.map (MulAut.conj v⁻¹).toMonoidHom ⊓ diagGL, b = x * t := by
    rintro b ⟨hbΓ, hbB⟩
    obtain ⟨b₀, hb₀, rfl⟩ := Subgroup.mem_map.1 hbΓ
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] at hbB ⊢
    have hvB : v ∈ upperGL := unipGL_le_upperGL hvU
    have hb₀B : b₀ ∈ upperGL := by
      have := upperGL.mul_mem (upperGL.mul_mem hvB hbB) (upperGL.inv_mem hvB)
      convert this using 1
      group
    obtain ⟨⟨⟨y, hyN⟩, ⟨z, hzH⟩⟩, hyz, -⟩ :=
      (Subgroup.isComplement'_def.1 hH).existsUnique (⟨b₀, hb₀, hb₀B⟩ : GB)
    have hyz' : (y : GL n F) * z = b₀ := congrArg Subtype.val hyz
    have hy := (Subgroup.mem_subgroupOf.1 hyN)
    have hzQ : (z : GL n F) ∈ Q := ⟨z, hzH, rfl⟩
    refine ⟨v⁻¹ * y * v, ⟨Subgroup.mem_map.2 ⟨y, hy.1, by simp⟩, ?_⟩,
      v⁻¹ * z * v, ⟨Subgroup.mem_map.2 ⟨z, hQΓ hzQ, by simp⟩, hvT _ hzQ⟩, ?_⟩
    · have := conj_mem_unipGL (upperGL.inv_mem hvB) hy.2
      rwa [inv_inv] at this
    · rw [← hyz']
      group
  exact ⟨v, hvU, hfac, card_inf_upperGL_eq _ hfac⟩

end Borel

end Cited.BajpaiDona
