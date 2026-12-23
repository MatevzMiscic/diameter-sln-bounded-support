import DiameterSLn.Paper.Perfect
import DiameterSLn.Paper.SuQ
import Mathlib

/-!
# The hermitian field `F_{q²}` with its involution `x ↦ x ^ q`

The SU files work with an abstract finite field `F` with a ring endomorphism `σ` such that `σ x = x
^ q` and `|F| = q²` (`BDH.IsFrobInvolution σ q`). The field `Matrix.SpecialLinearGroup.hermField K p
e` with `hermInvolution K p e` is such a pair with `q = p ^ e` (`isFrobInvolution_hermInvolution`);
this is the bridge to `BoundedRankSUThm` through `Matrix.SpecialLinearGroup.unitary_eq_map`
(`Paper/Perfect.lean`).

Facts used downstream:
* the fixed field `F_q = Fix σ` has `q` elements (`card_fixed`), the norm `x σ(x)` is onto `F_q`
  with fibres of size `q + 1` (`card_norm_fibre`); in particular there are `q + 1` values of `a`
  with `a σ(a) = -1` (used in `AdIrred`);
* the nonzero skew elements `c + σ c = 0` number `q - 1` (`card_skew_ne_zero`), in every
  characteristic (in characteristic 2 they are the nonzero elements of `F_q`);
* `μ_{q+1} = {x | x σ(x) = 1}` is cyclic of order `q + 1` (`exists_norm_one_orderOf`), used for the
  regular semisimple element and the Cayley counts (§1.4);
* the elements outside `F_q` number `q² - q` (`card_not_fixed`) (Cayley lower bound, §1.4);
* `λ ↦ λ ^ (2q - 1)` has fibres of size at most `3` on `F^×` (`card_pow_two_q_sub_one_fibre_le`) (q²
  - 1) ∣ 3`).

Proofs: everything is counted in the cyclic group `F^×` of order `q² - 1 = (q - 1)(q + 1)`
through `IsCyclic.card_powMonoidHom_ker` (the solutions of `u ^ d = 1` number
`gcd(q² - 1, d)`); for `k m = q² - 1` the image of `u ↦ u ^ k` is the kernel of `u ↦ u ^ m`
(`exists_pow_eq`). The field `hermField K p e` is the root set of the separable polynomial
`X ^ (p^e · p^e) - X` in the algebraically closed field `K`.
-/

namespace BDH

open Matrix Matrix.SpecialLinearGroup

/-- `σ` is the involution `x ↦ x ^ q` of a field with `q²` elements. -/
structure IsFrobInvolution {F : Type*} [Field F] (σ : F →+* F) (q : ℕ) : Prop where
  pow_eq : ∀ x, σ x = x ^ q
  card_eq : Nat.card F = q ^ 2

/-- `q² - 1 = (q - 1)(q + 1)` in `ℕ`. -/
private theorem sq_sub_one_eq' (q : ℕ) (hq : 1 ≤ q) : q ^ 2 - 1 = (q - 1) * (q + 1) := by
  have h1 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq
  zify [hq, h1]
  ring

/-- The solutions of `t ^ k = s` are a coset of the solutions of `u ^ k = 1`. -/
private theorem card_pow_fibre {G : Type*} [CommGroup G] {k : ℕ} {s t₀ : G} (ht : t₀ ^ k = s) :
    Nat.card {t : G // t ^ k = s} = Nat.card {u : G // u ^ k = 1} :=
  Nat.card_congr
    { toFun := fun t => ⟨t.1 * t₀⁻¹, by rw [mul_pow, inv_pow, t.2, ht, mul_inv_cancel]⟩
      invFun := fun u => ⟨u.1 * t₀, by rw [mul_pow, u.2, one_mul, ht]⟩
      left_inv := fun t => by ext; simp
      right_inv := fun u => by ext; simp }

section Abstract

variable {F : Type} [Field F] {σ : F →+* F} {q : ℕ}

/-- A set of nonzero elements is counted in `F^×`. -/
private theorem card_subtype_units {P : F → Prop} (hP : ∀ x, P x → x ≠ 0) :
    Nat.card {x : F // P x} = Nat.card {u : Fˣ // P u} :=
  Nat.card_congr
    { toFun := fun x => ⟨Units.mk0 x.1 (hP _ x.2), x.2⟩
      invFun := fun u => ⟨u.1, u.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext (Units.ext rfl) }

private theorem IsFrobInvolution.q_ne_zero (h : IsFrobInvolution σ q) : q ≠ 0 := by
  rintro rfl
  have := h.pow_eq 0
  simp at this

private theorem IsFrobInvolution.finite (h : IsFrobInvolution σ q) : Finite F :=
  Nat.finite_of_card_ne_zero (by rw [h.card_eq]; exact pow_ne_zero _ h.q_ne_zero)

/-- `q ≥ 2`: a field has at least two elements. -/
theorem IsFrobInvolution.two_le (h : IsFrobInvolution σ q) : 2 ≤ q := by
  have := h.finite
  have h1 : 1 < Nat.card F := Finite.one_lt_card
  rw [h.card_eq] at h1
  rcases Nat.lt_or_ge q 2 with hq | hq
  · interval_cases q <;> simp_all
  · exact hq

/-- `σ` is an involution: `x ^ (q²) = x` in a field with `q²` elements. -/
theorem IsFrobInvolution.involutive (h : IsFrobInvolution σ q) (x : F) : σ (σ x) = x := by
  have := h.finite
  let := Fintype.ofFinite F
  rw [h.pow_eq, h.pow_eq, ← pow_mul, ← sq, ← h.card_eq, Nat.card_eq_fintype_card,
    FiniteField.pow_card]

private theorem IsFrobInvolution.card_units (h : IsFrobInvolution σ q) :
    Nat.card Fˣ = q ^ 2 - 1 := by
  rw [Nat.card_units, h.card_eq]

private theorem IsFrobInvolution.card_units_ne_zero (h : IsFrobInvolution σ q) :
    q ^ 2 - 1 ≠ 0 := by
  have := h.two_le
  have : 4 ≤ q ^ 2 := by nlinarith
  omega

/-- The solutions of `u ^ d = 1` in `F^×` number `gcd(q² - 1, d)`. -/
private theorem IsFrobInvolution.card_pow_eq_one (h : IsFrobInvolution σ q) (d : ℕ) :
    Nat.card {u : Fˣ // u ^ d = 1} = Nat.gcd (q ^ 2 - 1) d := by
  have := h.finite
  rw [← h.card_units, ← IsCyclic.card_powMonoidHom_ker]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun u => by simp [MonoidHom.mem_ker])

/-- For `k m = q² - 1`, every solution of `s ^ m = 1` in `F^×` is a `k`-th power. -/
private theorem IsFrobInvolution.exists_pow_eq (h : IsFrobInvolution σ q) {k m : ℕ}
    (hkm : k * m = q ^ 2 - 1) {s : Fˣ} (hs : s ^ m = 1) : ∃ t : Fˣ, t ^ k = s := by
  have := h.finite
  have hN : Nat.card Fˣ = k * m := by rw [h.card_units, hkm]
  have hN0 : k * m ≠ 0 := hkm ▸ h.card_units_ne_zero
  have hk : k ≠ 0 := left_ne_zero_of_mul hN0
  have hle : (powMonoidHom k : Fˣ →* Fˣ).range ≤ (powMonoidHom m : Fˣ →* Fˣ).ker := by
    rintro _ ⟨t, rfl⟩
    rw [MonoidHom.mem_ker, powMonoidHom_apply, powMonoidHom_apply, ← pow_mul, ← hN,
      pow_card_eq_one']
  have heq := Subgroup.eq_of_le_of_card_ge hle (by
    rw [IsCyclic.card_powMonoidHom_range, IsCyclic.card_powMonoidHom_ker, hN,
      Nat.gcd_eq_right (Dvd.intro m rfl), Nat.gcd_eq_right (Dvd.intro_left k rfl),
      Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hk)])
  have hs' : s ∈ (powMonoidHom m : Fˣ →* Fˣ).ker := by
    rw [MonoidHom.mem_ker, powMonoidHom_apply, hs]
  rw [← heq] at hs'
  obtain ⟨t, ht⟩ := hs'
  exact ⟨t, ht⟩

/-- For a unit, `u ^ q = u` iff `u ^ (q - 1) = 1`. -/
private theorem IsFrobInvolution.units_fixed_iff (h : IsFrobInvolution σ q) (u : Fˣ) :
    σ u = u ↔ u ^ (q - 1) = 1 := by
  have hq := h.two_le
  have e : u ^ q = u ^ (q - 1) * u := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [h.pow_eq, ← Units.val_pow_eq_pow_val, Units.val_inj, e, mul_eq_right]

private theorem IsFrobInvolution.card_fixed_ne_zero (h : IsFrobInvolution σ q) :
    Nat.card {x : F // x ≠ 0 ∧ σ x = x} = q - 1 := by
  rw [card_subtype_units (fun x hx => hx.1),
    Nat.card_congr (Equiv.subtypeEquivRight fun u : Fˣ =>
      (and_iff_right u.ne_zero).trans (h.units_fixed_iff u)),
    h.card_pow_eq_one, sq_sub_one_eq' q (by have := h.two_le; omega),
    Nat.gcd_eq_right (Dvd.intro _ rfl)]

/-- The fixed field `F_q` of `σ` has `q` elements. -/
theorem IsFrobInvolution.card_fixed (h : IsFrobInvolution σ q) :
    Nat.card {x : F // σ x = x} = q := by
  have := h.finite
  have hq := h.two_le
  have hs : {x : F | σ x = x} = insert 0 {x | x ≠ 0 ∧ σ x = x} := by
    ext x
    by_cases hx : x = 0 <;> simp [hx]
  have h1 : Nat.card {x : F // σ x = x} = ({x : F | σ x = x} : Set F).ncard :=
    Nat.card_coe_set_eq _
  have h2 : Nat.card {x : F // x ≠ 0 ∧ σ x = x} = ({x : F | x ≠ 0 ∧ σ x = x} : Set F).ncard :=
    Nat.card_coe_set_eq _
  rw [h1, hs, Set.ncard_insert_of_notMem (by simp), ← h2, h.card_fixed_ne_zero]
  omega

/-- `σ` is not the identity (the fixed field `F_q` is proper). -/
theorem IsFrobInvolution.exists_ne (h : IsFrobInvolution σ q) : ∃ ζ : F, σ ζ ≠ ζ := by
  by_contra hall
  push Not at hall
  have hq := h.two_le
  have h1 := h.card_fixed
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall), h.card_eq] at h1
  nlinarith

/-- The fixed field of `σ`, as a field, has `q` elements (the additive group of the root group of
MinDegree step 1). -/
theorem IsFrobInvolution.card_eqLocusField (h : IsFrobInvolution σ q) :
    Nat.card (RingHom.eqLocusField σ (RingHom.id F)) = q := by
  rw [← h.card_fixed]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => Iff.rfl)

/-- There are `q² - q` elements of `F` outside `F_q` (the choices of `c` in the Cayley lower
bound). -/
theorem IsFrobInvolution.card_not_fixed (h : IsFrobInvolution σ q) :
    Nat.card {x : F // σ x ≠ x} = q ^ 2 - q := by
  classical
  have := h.finite
  have h1 := Nat.card_congr (Equiv.sumCompl (fun x : F => σ x = x))
  rw [Nat.card_sum, h.card_eq, h.card_fixed] at h1
  change Nat.card {x : F // ¬ σ x = x} = _
  omega

/-- **Norm fibres.** For `a ∈ F_q^×` there are exactly `q + 1` elements `x` with `x σ(x) = a`. -/
theorem IsFrobInvolution.card_norm_fibre (h : IsFrobInvolution σ q) {a : F} (ha : σ a = a)
    (ha0 : a ≠ 0) : Nat.card {x : F // x * σ x = a} = q + 1 := by
  have hq := h.two_le
  set a' := Units.mk0 a ha0
  rw [card_subtype_units (fun x hx h0 => ha0 (by rw [← hx, h0, zero_mul]))]
  have e : ∀ u : Fˣ, ((u : F) * σ u = a ↔ u ^ (q + 1) = a') := fun u => by
    rw [h.pow_eq, ← pow_succ', Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_mk0]
  rw [Nat.card_congr (Equiv.subtypeEquivRight e)]
  have ha' : a' ^ (q - 1) = 1 := (h.units_fixed_iff a').1 ha
  obtain ⟨t, ht⟩ := h.exists_pow_eq (k := q + 1) (m := q - 1)
    (by rw [sq_sub_one_eq' q (by omega), mul_comm]) ha'
  rw [card_pow_fibre ht, h.card_pow_eq_one, sq_sub_one_eq' q (by omega),
    Nat.gcd_eq_right (Dvd.intro_left _ rfl)]

/-- There are exactly `q + 1` elements `a` with `a σ(a) = -1`. -/
theorem IsFrobInvolution.card_norm_eq_neg_one (h : IsFrobInvolution σ q) :
    Nat.card {a : F // a * σ a = -1} = q + 1 :=
  h.card_norm_fibre (by rw [map_neg, map_one]) (neg_ne_zero.2 one_ne_zero)

/-- `μ_{q+1}`: there are exactly `q + 1` elements of norm `1`. -/
theorem IsFrobInvolution.card_norm_eq_one (h : IsFrobInvolution σ q) :
    Nat.card {x : F // x * σ x = 1} = q + 1 :=
  h.card_norm_fibre (map_one σ) one_ne_zero

/-- `μ_{q+1}` is cyclic: some `ζ` of norm `1` has order `q + 1`. -/
theorem IsFrobInvolution.exists_norm_one_orderOf (h : IsFrobInvolution σ q) :
    ∃ ζ : F, ζ * σ ζ = 1 ∧ orderOf ζ = q + 1 := by
  have := h.finite
  have hq := h.two_le
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  rw [h.card_units, sq_sub_one_eq' q (by omega)] at hg
  refine ⟨((g ^ (q - 1) : Fˣ) : F), ?_, ?_⟩
  · rw [h.pow_eq, ← pow_succ', ← Units.val_pow_eq_pow_val, ← pow_mul, ← hg, pow_orderOf_eq_one,
      Units.val_one]
  · rw [orderOf_units, orderOf_pow_of_dvd (by omega) (hg ▸ Dvd.intro _ rfl), hg,
      Nat.mul_div_cancel_left _ (by omega)]

/-- A nonzero skew element: `c ^ (q - 1) = -1` has a solution since `(-1) ^ (q + 1) = 1`. -/
private theorem IsFrobInvolution.exists_skew (h : IsFrobInvolution σ q) :
    ∃ c : F, c ≠ 0 ∧ σ c = -c := by
  have hq := h.two_le
  have hm1 : (-1 : F) = (-1) ^ q := by rw [← h.pow_eq, map_neg, map_one]
  obtain ⟨t, ht⟩ := h.exists_pow_eq (k := q - 1) (m := q + 1) (s := -1)
    (by rw [sq_sub_one_eq' q (by omega)]) (by
      rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, pow_succ, ← hm1]
      ring)
  refine ⟨t, t.ne_zero, ?_⟩
  have h1 : (t : F) ^ (q - 1) = -1 := by
    rw [← Units.val_pow_eq_pow_val, ht, Units.val_neg, Units.val_one]
  have e : (t : F) ^ q = (t : F) ^ (q - 1) * t := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [h.pow_eq, e, h1, neg_one_mul]

/-- The nonzero skew elements (`c + σ c = 0`) number `q - 1`, in every characteristic. -/
theorem IsFrobInvolution.card_skew_ne_zero (h : IsFrobInvolution σ q) :
    Nat.card {c : F // c ≠ 0 ∧ c + σ c = 0} = q - 1 := by
  obtain ⟨c₀, hc₀, hσ⟩ := h.exists_skew
  rw [← h.card_fixed_ne_zero]
  refine Nat.card_congr
    { toFun := fun c => ⟨c.1 * c₀⁻¹, mul_ne_zero c.2.1 (inv_ne_zero hc₀), ?_⟩
      invFun := fun x => ⟨x.1 * c₀, mul_ne_zero x.2.1 hc₀, ?_⟩
      left_inv := fun c => Subtype.ext (inv_mul_cancel_right₀ hc₀ c.1)
      right_inv := fun x => Subtype.ext (mul_inv_cancel_right₀ hc₀ x.1) }
  · have hc : σ c.1 = -c.1 := by linear_combination c.2.2
    rw [map_mul, map_inv₀, hc, hσ, inv_neg, neg_mul_neg]
  · rw [map_mul, x.2.2, hσ]
    ring

/-- **Fibres of `λ ↦ λ ^ (2q - 1)`** on `F^×` have at most `3` elements, since `gcd(2q - 1, q² - 1)`
divides `4(q² - 1) - (2q - 1)(2q + 1) = -3`. -/
theorem IsFrobInvolution.card_pow_two_q_sub_one_fibre_le (h : IsFrobInvolution σ q) (s : Fˣ) :
    Nat.card {t : Fˣ // t ^ (2 * q - 1) = s} ≤ 3 := by
  have := h.finite
  have hq := h.two_le
  by_cases hne : ∃ t₀ : Fˣ, t₀ ^ (2 * q - 1) = s
  · obtain ⟨t₀, ht⟩ := hne
    rw [card_pow_fibre ht, h.card_pow_eq_one]
    have h1 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hid : (2 * q - 1) * (2 * q + 1) = 4 * (q ^ 2 - 1) + 3 := by
      zify [h1, (by omega : 1 ≤ 2 * q)]
      ring
    have hg : Nat.gcd (q ^ 2 - 1) (2 * q - 1) ∣ 3 := by
      have ha : Nat.gcd (q ^ 2 - 1) (2 * q - 1) ∣ 4 * (q ^ 2 - 1) :=
        Dvd.dvd.mul_left (Nat.gcd_dvd_left _ _) 4
      have hb : Nat.gcd (q ^ 2 - 1) (2 * q - 1) ∣ 4 * (q ^ 2 - 1) + 3 :=
        hid ▸ Dvd.dvd.mul_right (Nat.gcd_dvd_right _ _) _
      exact (Nat.dvd_add_right ha).1 hb
    exact Nat.le_of_dvd (by norm_num) hg
  · push Not at hne
    have : IsEmpty {t : Fˣ // t ^ (2 * q - 1) = s} := ⟨fun t => hne t.1 t.2⟩
    simp

/-- A Frobenius involution satisfies the hypotheses `Matrix.IsHermitianField` of `Paper/Siegel.lean`
(norm onto the fixed field, an element of trace `1`, a nonzero skew element). -/
theorem IsFrobInvolution.isHermitianField (h : IsFrobInvolution σ q) : IsHermitianField σ := by
  refine ⟨h.involutive, fun a ha => ?_, ?_, ?_⟩
  · by_cases ha0 : a = 0
    · exact ⟨0, by simp [ha0]⟩
    · have h1 := h.card_norm_fibre ha ha0
      have := h.finite
      have : Nonempty {x : F // x * σ x = a} :=
        (Nat.card_pos_iff.1 (by rw [h1]; omega)).1
      obtain ⟨⟨x, hx⟩⟩ := this
      exact ⟨x, hx⟩
  · obtain ⟨x₀, hx₀⟩ : ∃ x₀ : F, x₀ + σ x₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      obtain ⟨ζ, hζ⟩ := h.exists_ne
      have h2 : (1 : F) + 1 = 0 := by simpa using hall 1
      exact hζ (by linear_combination hall ζ - ζ * h2)
    have hb : σ (x₀ + σ x₀) = x₀ + σ x₀ := by rw [map_add, h.involutive, add_comm]
    refine ⟨x₀ * (x₀ + σ x₀)⁻¹, ?_⟩
    rw [map_mul, map_inv₀, hb, ← add_mul, mul_inv_cancel₀ hx₀]
  · obtain ⟨c, hc, hσ⟩ := h.exists_skew
    exact ⟨c, hc, hσ⟩

end Abstract

section Herm

variable {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p] {e : ℕ}

/-- `hermField K p e` is the root set of `X ^ (p^e · p^e) - X`, which has `p^e · p^e` distinct
roots in the algebraically closed field `K`. -/
private theorem card_hermField (he : 1 ≤ e) :
    Nat.card (hermField K p e) = p ^ e * p ^ e := by
  classical
  have hp := (Fact.out : p.Prime).one_lt
  have hQ : 1 < p ^ e * p ^ e := Nat.one_lt_mul_iff.2 ⟨Nat.pos_of_ne_zero (by positivity),
    Nat.pos_of_ne_zero (by positivity), Or.inl (Nat.one_lt_pow (by omega) hp)⟩
  set P : Polynomial K := Polynomial.X ^ (p ^ e * p ^ e) - Polynomial.X with hP
  have hP0 : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hQ
  have hsep : P.Separable := galois_poly_separable p _
    (Dvd.dvd.mul_right (dvd_pow_self p (by omega)) _)
  have hmem : ∀ x : K, x ∈ hermField K p e ↔ x ∈ P.roots.toFinset := fun x => by
    rw [mem_hermField, Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def,
      hP, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero,
      iterateFrobenius_def, iterateFrobenius_def, ← pow_mul]
  rw [show Nat.card (hermField K p e) = Nat.card {x : K // x ∈ P.roots.toFinset} from
      Nat.card_congr (Equiv.subtypeEquivRight hmem), Nat.card_eq_fintype_card, Fintype.card_coe,
    Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
    IsAlgClosed.card_roots_eq_natDegree, FiniteField.X_pow_card_sub_X_natDegree_eq K hQ]

/-- The field `hermField K p e` (the fixed field of `Fr^{2e}` in `K`) is finite for `e ≥ 1`: it
consists of the roots of `X ^ (p ^ (2e)) - X`. -/
theorem finite_hermField (he : 1 ≤ e) : Finite (hermField K p e) :=
  Nat.finite_of_card_ne_zero (by
    rw [card_hermField he]
    exact mul_ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
      (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))

/-- **The bridge.** `hermInvolution K p e` is the involution `x ↦ x ^ (p ^ e)` of the field
`hermField K p e` with `p ^ (2 e)` elements. -/
theorem isFrobInvolution_hermInvolution (he : 1 ≤ e) :
    IsFrobInvolution (hermInvolution K p e) (p ^ e) where
  pow_eq x := Subtype.ext (by
    rw [coe_hermInvolution, iterateFrobenius_def, SubmonoidClass.coe_pow])
  card_eq := by rw [card_hermField he, sq]

end Herm

end BDH
