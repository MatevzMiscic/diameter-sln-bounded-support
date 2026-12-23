import DiameterSLn.External.Steinberg.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Normal.Defs

/-!
# Steinberg endomorphisms: the field automorphism is a Frobenius power (step C8)

Let `σ = Int(h) ∘ f̃ ∘ γ^ε` be an automorphism of `PGL_N(F)`, `N ≥ 3`, `F` an algebraically closed
algebraic extension of `F_p` (in the statement `F = AlgebraicClosure (ZMod p)`), with
`σ^m = (Fr^a)~` (`m, a ≥ 1`) as `IsSteinberg` provides. Then `ε m` is even, `m ∣ a` and
`f = Fr^(a/m)`.

## Proof

* Field part (`dvd_and_eq_pow_of_iterate_eq`): `F_{p^k} = {y | y ^ p ^ k = y}` (`frobField`) has
  `p ^ k` elements since `F` is algebraically closed, and `f` restricts to it
  (`AlgEquiv.restrictNormal`) as a Frobenius power `Fr^c`
  (`FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow`), with `c m ≡ a (mod k)` because `Fr`
  has order `k` there. For `x ∈ F_{p^d}` take `k = d m`: then `m ∣ a` and `c ≡ a/m (mod d)`, so
  `f x = x ^ p ^ (a/m)`. (Taking `k` a multiple of `m` alone only gives `c ≡ a/m (mod k/m)`; the
  passage from `F_{p^{dm}}` down to `F_{p^d}` is what pins down `f x`.)
* Uniqueness (`eq_one_of_conj_mul_pglMapEquiv_mul_gammaPGL_pow_eq_one`): if
  `Int(h) ∘ f̃ ∘ γ^ε = id`, write `σ(x_ij(1)) = x_ij(1)` in `GL_N` as
  `h (1 + E) h⁻¹ = c (1 + E_ij)` with `E² = 0`; squaring gives `c = 1`
  (`conj_eq_single_of_conj_one_add`). For `ε` even, `h` commutes with every `E_ij`, so `h` is
  scalar, and then `f̃ = id` forces `f = id` on root groups. For `ε` odd, `h E_ji h⁻¹ = -E_ij`,
  and `0 = h E_ba E_cb h⁻¹ = E_ab E_bc = E_ac` for distinct `a, b, c`, a contradiction.
* Consequence (`steinberg_eq_frobenius_twist`): `(Int(h) ∘ f̃ ∘ γ^ε)^m = Int(h') ∘ (f^m)~ ∘ γ^(εm)`
  (`conj_mul_pglMapEquiv_mul_gammaPGL_pow_pow`), so uniqueness applied to
  `Int(h') ∘ (f^m Fr^-a)~ ∘ γ^(εm)` gives `εm` even and `f^m = Fr^a`; then the field part.

## Main results (namespace `Cited.Steinberg`)

* `frobField`, `natCard_frobField`, `finrank_frobField`, `exists_eq_pow_on_frobField`,
  `modEq_of_pow_eq_on_frobField`, `exists_pow_eq_self`, `dvd_and_eq_pow_of_iterate_eq`,
  `eq_iterateFrobeniusEquiv_of_pow_eq` (field part).
* `gammaPGL_sq`, `gammaPGL_pow_even`, `gammaPGL_pow_odd`, `conj_eq_single_of_conj_one_add`,
  `eq_refl_of_conj_mul_pglMapEquiv_eq_one`, `conj_mul_pglMapEquiv_mul_gammaPGL_ne_one`,
  `eq_one_of_conj_mul_pglMapEquiv_mul_gammaPGL_pow_eq_one` (uniqueness).
* `pglMapEquiv_one`, `pglMapEquiv_mul`, `pglMapEquiv_inv`, `pglMapEquiv_mul_conj`,
  `gammaPGL_mul_conj`, `gammaPGL_pow_mul_conj`, `commute_gammaPGL_pglMapEquiv`,
  `conj_mul_pglMapEquiv_mul_gammaPGL_pow_pow`, `mulAut_pow_apply`, `steinberg_eq_frobenius_twist`.
-/

open Matrix Polynomial

namespace Cited.Steinberg

section Field

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K] [CharP K p]

variable (p K) in
/-- `F_{p^k}` inside `K`: the elements with `y ^ p ^ k = y`. -/
def frobField (k : ℕ) : IntermediateField (ZMod p) K :=
  (RingHom.eqLocusField (iterateFrobenius K p k) (RingHom.id K)).toIntermediateField fun r => by
    change iterateFrobenius K p k (algebraMap (ZMod p) K r) = algebraMap (ZMod p) K r
    rw [iterateFrobenius_def, ← map_pow, ZMod.pow_card_pow]

theorem mem_frobField {k : ℕ} {y : K} : y ∈ frobField p K k ↔ y ^ p ^ k = y := Iff.rfl

theorem frobField_eq_rootSet {k : ℕ} (hk : k ≠ 0) :
    (frobField p K k : Set K) = ((X ^ p ^ k - X : (ZMod p)[X]).rootSet K) := by
  ext y
  rw [SetLike.mem_coe, mem_frobField, mem_rootSet_of_ne
    (FiniteField.X_pow_card_pow_sub_X_ne_zero _ hk hp.out.one_lt)]
  simp [sub_eq_zero]

variable [IsAlgClosed K]

theorem natCard_frobField {k : ℕ} (hk : k ≠ 0) : Nat.card (frobField p K k) = p ^ k := by
  have hsep := galois_poly_separable (K := ZMod p) p (p ^ k) (dvd_pow_self p hk)
  have h := card_rootSet_eq_natDegree (K := K) hsep (IsAlgClosed.splits _)
  rw [FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ hk hp.out.one_lt] at h
  rw [← h, ← Nat.card_eq_fintype_card]
  change Nat.card ((frobField p K k : Set K)) = _
  rw [frobField_eq_rootSet hk]

instance finite_frobField (k : ℕ) [NeZero k] : Finite (frobField p K k) :=
  Nat.finite_of_card_ne_zero <| by
    rw [natCard_frobField (NeZero.ne k)]; exact pow_ne_zero _ hp.out.ne_zero

theorem finrank_frobField {k : ℕ} [NeZero k] : Module.finrank (ZMod p) (frobField p K k) = k := by
  have := Module.natCard_eq_pow_finrank (K := ZMod p) (V := frobField p K k)
  rw [natCard_frobField (NeZero.ne k), Nat.card_zmod] at this
  exact (Nat.pow_right_injective hp.out.two_le this).symm

omit [IsAlgClosed K] in
variable (p) in
/-- A ring automorphism of `K` is a `ZMod p`-algebra automorphism. -/
def toAlgEquivZMod (f : K ≃+* K) : K ≃ₐ[ZMod p] K :=
  AlgEquiv.ofRingEquiv (f := f) fun r =>
    RingHom.congr_fun (Subsingleton.elim ((f : K →+* K).comp (algebraMap (ZMod p) K))
      (algebraMap (ZMod p) K)) r

theorem frobAlgEquiv_pow_apply (k c : ℕ) [NeZero k] (y : frobField p K k) :
    ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (frobField p K k) ^ c) y : K) =
      (y : K) ^ p ^ c := by
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card]
  simp

/-- Every automorphism of `K` is a power of the Frobenius on `F_{p^k}`. -/
theorem exists_eq_pow_on_frobField (f : K ≃+* K) (k : ℕ) [NeZero k] :
    ∃ c : ℕ, ∀ y ∈ frobField p K k, f y = y ^ p ^ c := by
  obtain ⟨⟨c, _⟩, hc⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p)
    (frobField p K k)).2 ((toAlgEquivZMod p f).restrictNormal (frobField p K k))
  refine ⟨c, fun y hy => ?_⟩
  have h := AlgEquiv.restrictNormal_commutes (toAlgEquivZMod p f) (frobField p K k) ⟨y, hy⟩
  rw [← hc] at h
  exact h.symm.trans (frobAlgEquiv_pow_apply k c ⟨y, hy⟩)

/-- On `F_{p^k}`, `Fr^i = Fr^j` forces `i ≡ j mod k`. -/
theorem modEq_of_pow_eq_on_frobField {k i j : ℕ} [NeZero k]
    (h : ∀ y ∈ frobField p K k, y ^ p ^ i = y ^ p ^ j) : i ≡ j [MOD k] := by
  have := FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (ZMod p) (frobField p K k)
  rw [finrank_frobField] at this
  rw [← this, ← pow_eq_pow_iff_modEq]
  ext y
  rw [frobAlgEquiv_pow_apply, frobAlgEquiv_pow_apply]
  exact h y y.2

omit [IsAlgClosed K] [CharP K p] in
/-- Every element of an algebraic extension of `F_p` lies in some `F_{p^d}`, `d ≥ 1`. -/
theorem exists_pow_eq_self [Algebra.IsAlgebraic (ZMod p) K] (x : K) :
    ∃ d : ℕ, 0 < d ∧ x ^ p ^ d = x := by
  let E := IntermediateField.adjoin (ZMod p) {x}
  have : FiniteDimensional (ZMod p) E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : Finite E := Module.finite_of_finite (ZMod p)
  have := Fintype.ofFinite E
  have : CharP E p := charP_of_injective_algebraMap (algebraMap (ZMod p) E).injective p
  obtain ⟨d, -, hd⟩ := FiniteField.card E p
  refine ⟨d, d.pos, ?_⟩
  have := FiniteField.pow_card (⟨x, IntermediateField.mem_adjoin_simple_self _ x⟩ : E)
  rw [hd] at this
  exact congrArg Subtype.val this

/-- **C8, field part.** If `f ∈ Aut(K)` and `f^m = Fr^a` with `m ≥ 1`, then `m ∣ a` and
`f = Fr^(a/m)`. -/
theorem dvd_and_eq_pow_of_iterate_eq [Algebra.IsAlgebraic (ZMod p) K] (f : K ≃+* K) {m a : ℕ}
    (hm : 0 < m) (h : ∀ x, f^[m] x = x ^ p ^ a) : m ∣ a ∧ ∀ x, f x = x ^ p ^ (a / m) := by
  have key : ∀ d, 0 < d → ∃ c, (∀ y ∈ frobField p K (d * m), f y = y ^ p ^ c) ∧
      c * m ≡ a [MOD d * m] := by
    intro d hd
    have : NeZero (d * m) := ⟨(Nat.mul_pos hd hm).ne'⟩
    obtain ⟨c, hc⟩ := exists_eq_pow_on_frobField (p := p) f (d * m)
    refine ⟨c, hc, modEq_of_pow_eq_on_frobField (p := p) (K := K) fun y hy => ?_⟩
    have hit : ∀ j, ∀ y ∈ frobField p K (d * m), f^[j] y = y ^ p ^ (c * j) := by
      intro j
      induction j with
      | zero => intro y _; simp
      | succ j ih =>
        intro y hy
        rw [Function.iterate_succ_apply, hc y hy, ih _ (pow_mem hy _), ← pow_mul, ← pow_add,
          Nat.mul_succ, add_comm]
    exact (hit m y hy).symm.trans (h y)
  have hdvd : m ∣ a := by
    obtain ⟨c, -, hc⟩ := key 1 one_pos
    rw [one_mul] at hc
    exact (hc.dvd_iff dvd_rfl).1 (dvd_mul_left m c)
  refine ⟨hdvd, fun x => ?_⟩
  obtain ⟨d, hd, hx⟩ := exists_pow_eq_self (p := p) x
  obtain ⟨c, hc, hmod⟩ := key d hd
  have hper : Function.IsPeriodicPt (frobenius K p) d x := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, iterate_frobenius, hx]
  have hxL : x ∈ frobField p K (d * m) := by
    rw [mem_frobField, ← iterate_frobenius]
    exact hper.mul_const m
  rw [← Nat.div_mul_cancel hdvd] at hmod
  have hcd := Nat.ModEq.mul_right_cancel' hm.ne' hmod
  rw [hc x hxL, ← iterate_frobenius, ← iterate_frobenius, ← hper.iterate_mod_apply,
    ← hper.iterate_mod_apply (a / m), hcd]

theorem eq_iterateFrobeniusEquiv_of_pow_eq [Algebra.IsAlgebraic (ZMod p) K] (f : K ≃+* K)
    {m a : ℕ} (hm : 0 < m) (h : f ^ m = iterateFrobeniusEquiv K p a) :
    m ∣ a ∧ f = iterateFrobeniusEquiv K p (a / m) := by
  obtain ⟨hdvd, hf⟩ := dvd_and_eq_pow_of_iterate_eq (p := p) f hm fun x => by
    rw [← RingAut.coe_pow, h, iterateFrobeniusEquiv_def]
  exact ⟨hdvd, RingEquiv.ext fun x => by rw [hf, iterateFrobeniusEquiv_def]⟩

end Field

/-! ### Uniqueness of the decomposition `Int(h) ∘ f̃ ∘ γ^ε` -/

section Unique

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

local notation "scalar" => GeneralLinearGroup.scalar n

/-- If `h (1 + E) h⁻¹ = c (1 + E_ij)` with `E² = 0`, then `c = 1` and `h E h⁻¹ = E_ij`. -/
theorem conj_eq_single_of_conj_one_add {i j : n} (hij : i ≠ j) (h : GL n F) {E : Matrix n n F}
    (hE : E * E = 0) {c : F} (H : h.val * (1 + E) * (h⁻¹).val = c • (1 + single i j 1)) :
    h.val * E * (h⁻¹).val = single i j 1 := by
  have hP : h.val * E * (h⁻¹).val = (c - 1) • (1 : Matrix n n F) + c • single i j 1 := by
    have H' : h.val * E * (h⁻¹).val = c • (1 + single i j 1) - 1 := by
      rw [eq_sub_iff_add_eq, ← H, mul_add, add_mul, mul_one, Units.mul_inv, add_comm]
    rw [H', smul_add, sub_smul, one_smul]
    abel
  have hsq : (h.val * E * (h⁻¹).val) * (h.val * E * (h⁻¹).val) = 0 := by
    calc _ = h.val * (E * ((h⁻¹).val * h.val) * E) * (h⁻¹).val := by noncomm_ring
      _ = 0 := by rw [Units.inv_mul, mul_one, hE, mul_zero, zero_mul]
  have hc : c - 1 = 0 := by
    have := congrFun (congrFun hsq i) i
    rw [hP] at this
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.single_apply, hij, Ne.symm hij,
      Finset.sum_add_distrib, add_mul, mul_add] using this
  rw [hP, hc, zero_smul, zero_add, sub_eq_zero.1 hc, one_smul]

variable [IsAlgClosed F] (o : n)

theorem gammaPGL_sq : gammaPGL (F := F) o ^ 2 = 1 :=
  MulEquiv.ext fun A => by rw [pow_two, MulAut.mul_apply, gammaPGL_gammaPGL]; rfl

theorem gammaPGL_pow_even {ε : ℕ} (hε : Even ε) : gammaPGL (F := F) o ^ ε = 1 := by
  obtain ⟨r, rfl⟩ := hε
  rw [← two_mul, pow_mul, gammaPGL_sq, one_pow]

theorem gammaPGL_pow_odd {ε : ℕ} (hε : Odd ε) : gammaPGL (F := F) o ^ ε = gammaPGL o := by
  obtain ⟨r, rfl⟩ := hε
  rw [pow_succ, pow_mul, gammaPGL_sq, one_pow, one_mul]

variable {o}

/-- `Ad(h x h⁻¹) = Ad y` gives `h x h⁻¹ = c y` on matrices. -/
theorem exists_smul_of_toPGL_conj_eq {h x y : GL n F} (H : toPGL o (h * x * h⁻¹) = toPGL o y) :
    ∃ c : F, h.val * x.val * (h⁻¹).val = c • y.val := by
  obtain ⟨c, hc⟩ := (toPGL_eq_toPGL_iff o).1 H
  exact ⟨c, by rw [← Units.val_mul, ← Units.val_mul, hc, scalar_mul_val]⟩

/-- **C8, uniqueness, untwisted case.** `Int(h) ∘ f̃ = id` forces `f = id` and `Ad h = 1`. -/
theorem eq_refl_of_conj_mul_pglMapEquiv_eq_one (hn : 2 ≤ Fintype.card n) {h : GL n F}
    {f : F ≃+* F} (hσ : MulAut.conj (toPGL o h) * pglMapEquiv o f = 1) :
    f = RingEquiv.refl F ∧ toPGL o h = 1 := by
  obtain ⟨i₀, j₀, hij₀⟩ := Fintype.exists_pair_of_one_lt_card hn
  have : Nonempty n := ⟨i₀⟩
  have hcomm : ∀ i j : n, i ≠ j → Commute (single i j (1 : F)) h.val := by
    intro i j hij
    have H := DFunLike.congr_fun hσ (xPGL o i j 1)
    rw [MulAut.mul_apply, pglMapEquiv_xPGL, map_one, MulAut.conj_apply, xPGL, ← MulAut.conj_apply,
      ← toPGL_conj] at H
    obtain ⟨c, hc⟩ := exists_smul_of_toPGL_conj_eq H
    rw [rootElt_val hij] at hc
    have h1 := conj_eq_single_of_conj_one_add hij h
      (single_mul_single_of_ne _ _ _ _ (Ne.symm hij) _) hc
    calc single i j 1 * h.val = h.val * single i j 1 * ((h⁻¹).val * h.val) := by
          rw [← mul_assoc, h1]
      _ = h.val * single i j 1 := by rw [Units.inv_mul, mul_one]
  obtain ⟨d, hd⟩ := mem_range_scalar_iff_commute_single.2 hcomm
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact h.ne_zero (by rw [← hd, map_zero])
  have hh : toPGL o h = 1 := (toPGL_eq_one_iff o).2 ⟨Units.mk0 d hd0, Units.ext <| by
    rw [scalar_val, ← hd]; rfl⟩
  refine ⟨RingEquiv.ext fun t => ?_, hh⟩
  rw [hh, map_one, one_mul] at hσ
  have H := DFunLike.congr_fun hσ (xPGL o i₀ j₀ t)
  rw [pglMapEquiv_xPGL] at H
  exact xPGL_injective o hij₀ H

/-- **C8, uniqueness, twisted case.** `Int(h) ∘ f̃ ∘ γ ≠ id` for `N ≥ 3`: the transvections
`x_ab(1)`, `x_bc(1)` would go to `h x_ba(-1) h⁻¹`, `h x_cb(-1) h⁻¹`, i.e. `h E_ba h⁻¹ = -E_ab`,
`h E_cb h⁻¹ = -E_bc`, and then `0 = h E_ba E_cb h⁻¹ = E_ab E_bc = E_ac`. -/
theorem conj_mul_pglMapEquiv_mul_gammaPGL_ne_one (hn : 3 ≤ Fintype.card n) (h : GL n F)
    (f : F ≃+* F) : MulAut.conj (toPGL o h) * pglMapEquiv o f * gammaPGL o ≠ 1 := by
  intro hσ
  have key : ∀ i j : n, i ≠ j → h.val * single j i (-1) * (h⁻¹).val = single i j 1 := by
    intro i j hij
    have H := DFunLike.congr_fun hσ (xPGL o i j 1)
    rw [MulAut.mul_apply, MulAut.mul_apply, gammaPGL_xPGL, pglMapEquiv_xPGL, map_neg, map_one,
      MulAut.conj_apply, xPGL, ← MulAut.conj_apply, ← toPGL_conj] at H
    obtain ⟨c, hc⟩ := exists_smul_of_toPGL_conj_eq H
    rw [rootElt_val hij, rootElt_val (Ne.symm hij)] at hc
    exact conj_eq_single_of_conj_one_add hij h (single_mul_single_of_ne _ _ _ _ hij _) hc
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.1 hn
  have h0 : single a c (1 : F) = 0 := by
    calc single a c (1 : F) = single a b 1 * single b c 1 := by rw [single_mul_single_same, mul_one]
      _ = (h.val * single b a (-1) * (h⁻¹).val) * (h.val * single c b (-1) * (h⁻¹).val) := by
          rw [key a b hab, key b c hbc]
      _ = h.val * (single b a (-1) * ((h⁻¹).val * h.val) * single c b (-1)) * (h⁻¹).val := by
          noncomm_ring
      _ = 0 := by
          rw [Units.inv_mul, mul_one, single_mul_single_of_ne _ _ _ _ hac, mul_zero, zero_mul]
  have := congrFun (congrFun h0 a) c
  simp at this

/-- **C8, uniqueness.** `Int(h) ∘ f̃ ∘ γ^ε = id` forces `ε` even, `f = id` and `Ad h = 1`. -/
theorem eq_one_of_conj_mul_pglMapEquiv_mul_gammaPGL_pow_eq_one (hn : 3 ≤ Fintype.card n)
    {h : GL n F} {f : F ≃+* F} {ε : ℕ}
    (hσ : MulAut.conj (toPGL o h) * pglMapEquiv o f * gammaPGL o ^ ε = 1) :
    Even ε ∧ f = RingEquiv.refl F ∧ toPGL o h = 1 := by
  rcases Nat.even_or_odd ε with hε | hε
  · rw [gammaPGL_pow_even o hε, mul_one] at hσ
    exact ⟨hε, eq_refl_of_conj_mul_pglMapEquiv_eq_one (by omega) hσ⟩
  · rw [gammaPGL_pow_odd o hε] at hσ
    exact absurd hσ (conj_mul_pglMapEquiv_mul_gammaPGL_ne_one hn h f)

end Unique

/-! ### Powers of `Int(h) ∘ f̃ ∘ γ^ε` and the consequence of `σ^m = Fr^a` -/

section Powers

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F] [IsAlgClosed F] {o : n}

theorem pglMapEquiv_one : pglMapEquiv o (1 : RingAut F) = 1 := by
  refine MulEquiv.ext fun A => ?_
  obtain ⟨x, rfl⟩ := toPGL_surjective o A
  rw [pglMapEquiv_toPGL]
  rfl

theorem pglMapEquiv_mul (f g : RingAut F) :
    pglMapEquiv o (f * g) = pglMapEquiv o f * pglMapEquiv o g :=
  pglMapEquiv_trans o g f

theorem pglMapEquiv_inv (f : RingAut F) : pglMapEquiv o f⁻¹ = (pglMapEquiv o f)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← pglMapEquiv_mul, inv_mul_cancel, pglMapEquiv_one])

theorem pglMapEquiv_mul_conj (f : F ≃+* F) (h : GL n F) :
    pglMapEquiv o f * MulAut.conj (toPGL o h) =
      MulAut.conj (toPGL o (mapGLEquiv f h)) * pglMapEquiv o f := by
  refine MulEquiv.ext fun A => ?_
  obtain ⟨x, rfl⟩ := toPGL_surjective o A
  simp only [MulAut.mul_apply, ← toPGL_conj, pglMapEquiv_toPGL, map_mul, map_inv]

theorem gammaPGL_mul_conj (h : GL n F) :
    gammaPGL o * MulAut.conj (toPGL o h) = MulAut.conj (toPGL o (invTranspose h)) * gammaPGL o := by
  refine MulEquiv.ext fun A => ?_
  obtain ⟨x, rfl⟩ := toPGL_surjective o A
  simp only [MulAut.mul_apply, ← toPGL_conj, gammaPGL_toPGL, map_mul, map_inv]

theorem gammaPGL_pow_mul_conj (j : ℕ) (h : GL n F) :
    ∃ h' : GL n F, gammaPGL o ^ j * MulAut.conj (toPGL o h) =
      MulAut.conj (toPGL o h') * gammaPGL o ^ j := by
  induction j generalizing h with
  | zero => exact ⟨h, by rw [pow_zero, one_mul, mul_one]⟩
  | succ j ih =>
    obtain ⟨h', hh'⟩ := ih (invTranspose h)
    refine ⟨h', ?_⟩
    rw [pow_succ, mul_assoc, gammaPGL_mul_conj, ← mul_assoc, hh', mul_assoc]

theorem commute_gammaPGL_pglMapEquiv (f : F ≃+* F) :
    Commute (gammaPGL o) (pglMapEquiv o f) :=
  MulEquiv.ext fun A => gammaPGL_pglMapEquiv o f A

/-- `(Int(h) ∘ f̃ ∘ γ^ε)^k = Int(h') ∘ (f^k)~ ∘ γ^(εk)`. -/
theorem conj_mul_pglMapEquiv_mul_gammaPGL_pow_pow (h : GL n F) (f : RingAut F) (ε k : ℕ) :
    ∃ h' : GL n F, (MulAut.conj (toPGL o h) * pglMapEquiv o f * gammaPGL o ^ ε) ^ k =
      MulAut.conj (toPGL o h') * pglMapEquiv o (f ^ k) * gammaPGL o ^ (ε * k) := by
  induction k with
  | zero => exact ⟨1, by rw [pow_zero, pow_zero, pglMapEquiv_one, mul_zero, pow_zero, map_one,
      map_one, mul_one, mul_one]⟩
  | succ k ih =>
    obtain ⟨h₁, hh₁⟩ := ih
    obtain ⟨h₂, hh₂⟩ := gammaPGL_pow_mul_conj (o := o) (ε * k) h
    refine ⟨h₁ * mapGLEquiv (f ^ k) h₂, ?_⟩
    rw [pow_succ, hh₁, pow_succ f, pglMapEquiv_mul, Nat.mul_succ, pow_add, map_mul, map_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (gammaPGL o ^ (ε * k)), hh₂, mul_assoc, ← mul_assoc (pglMapEquiv o (f ^ k)),
      pglMapEquiv_mul_conj, mul_assoc, ← mul_assoc (gammaPGL o ^ (ε * k)) (pglMapEquiv o f),
      ((commute_gammaPGL_pglMapEquiv f).pow_left (ε * k)).eq, mul_assoc]

theorem mulAut_pow_apply {G : Type*} [Mul G] (X : MulAut G) (k : ℕ) (A : G) :
    (X ^ k) A = X^[k] A := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', MulAut.mul_apply, ih, Function.iterate_succ_apply']

/-- **C8.** Let `σ` be a Steinberg endomorphism of `PGL_N(F)`, `N ≥ 3`, with
`σ = Int(h) ∘ f̃ ∘ γ^ε`. Then `f = Fr^e` with `e ≥ 1`. More precisely, if `σ^m = (Fr^a)~`
(`m, a ≥ 1`, as `IsSteinberg` provides), then `ε m` is even, `m ∣ a`, `e = a / m`. -/
theorem steinberg_eq_frobenius_twist {p : ℕ} [Fact p.Prime] [CharP F p] [Algebra (ZMod p) F]
    [Algebra.IsAlgebraic (ZMod p) F] (hn : 3 ≤ Fintype.card n) {σ : PGL F o →* PGL F o}
    (hσ : IsSteinberg p o σ) {h : GL n F} {f : F ≃+* F} {ε : ℕ}
    (hdec : ∀ A, σ A =
      (MulAut.conj (toPGL o h) * pglMapEquiv o f * gammaPGL o ^ ε : MulAut (PGL F o)) A) :
    ∃ e m : ℕ, 1 ≤ e ∧ 1 ≤ m ∧ Even (ε * m) ∧ f = iterateFrobeniusEquiv F p e ∧
      (∀ A, σ A = (MulAut.conj (toPGL o h) * pglMapEquiv o (iterateFrobeniusEquiv F p e) *
        gammaPGL o ^ ε : MulAut (PGL F o)) A) ∧
      ∀ A, σ^[m] A = pglMapEquiv o (iterateFrobeniusEquiv F p (e * m)) A := by
  obtain ⟨m, a, hm, ha, hit⟩ := steinberg_exists_iterate_eq hσ
  have hσX : ⇑σ = ⇑(MulAut.conj (toPGL o h) * pglMapEquiv o f * gammaPGL o ^ ε :
      MulAut (PGL F o)) :=
    _root_.funext hdec
  have hXm : (MulAut.conj (toPGL o h) * pglMapEquiv o f * gammaPGL o ^ ε) ^ m =
      pglMapEquiv o (iterateFrobeniusEquiv F p a) :=
    MulEquiv.ext fun A => by rw [mulAut_pow_apply, ← hσX, hit]
  obtain ⟨h', hh'⟩ := conj_mul_pglMapEquiv_mul_gammaPGL_pow_pow (o := o) h f ε m
  have h1 : MulAut.conj (toPGL o h') * pglMapEquiv o (f ^ m * (iterateFrobeniusEquiv F p a)⁻¹) *
      gammaPGL o ^ (ε * m) = 1 := by
    rw [pglMapEquiv_mul, pglMapEquiv_inv, mul_assoc (MulAut.conj _), mul_assoc,
      ← ((commute_gammaPGL_pglMapEquiv _).pow_left (ε * m)).inv_right.eq, ← mul_assoc,
      ← mul_assoc, ← hh', hXm, mul_inv_cancel]
  obtain ⟨hev, hf, -⟩ := eq_one_of_conj_mul_pglMapEquiv_mul_gammaPGL_pow_eq_one hn h1
  have hfm : f ^ m = iterateFrobeniusEquiv F p a := mul_inv_eq_one.1 hf
  obtain ⟨hdvd, hfe⟩ := eq_iterateFrobeniusEquiv_of_pow_eq f hm hfm
  have he : 1 ≤ a / m := Nat.div_pos (Nat.le_of_dvd ha hdvd) hm
  refine ⟨a / m, m, he, hm, hev, hfe, fun A => by rw [hdec, hfe], fun A => ?_⟩
  rw [Nat.div_mul_cancel hdvd, hit]

end Powers

/-- The instances needed by `steinberg_eq_frobenius_twist` hold for `F̄_p`. -/
example (p : ℕ) [Fact p.Prime] : Algebra.IsAlgebraic (ZMod p) (AlgebraicClosure (ZMod p)) ∧
    CharP (AlgebraicClosure (ZMod p)) p ∧ IsAlgClosed (AlgebraicClosure (ZMod p)) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

end Cited.Steinberg
