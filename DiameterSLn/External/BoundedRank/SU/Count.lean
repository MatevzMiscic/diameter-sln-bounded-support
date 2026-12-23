import DiameterSLn.External.BoundedRank.SU.Field
import DiameterSLn.External.BoundedRank.Growth.RegSS

/-!
# Counting in `SU_n(q)` by the Cayley transform

Notation: `ι(M) = σ(M)ᵀ` (written out as `(M.map σ)ᵀ`). Unitary matrices (all determinants):
`x.map σ * xᵀ = 1`, the condition of `Matrix.SpecialLinearGroup.unitary` without `det = 1`;
equivalently `ι(x) x = 1`. Hermitian matrices: `ι(y) = y`.

* For `c ∉ F_q`, `y ↦ (y - c)(y - σc)⁻¹` and `x ↦ (x - 1)⁻¹(σc x - c)` are inverse bijections
  between hermitian `y` with `det(y - σc) ≠ 0` and unitary `x` with `det(x - 1) ≠ 0`; no division
  by `2` (all characteristics).
* `|R^h|² ≤ |R|` for an `F`-subspace `R` (injectivity of `(a, b) ↦ a + ζ b`, `σ ζ ≠ ζ`).
* Upper: `(q + 1 - N) |U(R)| ≤ (q + 1) |R^h|` for a unital subalgebra `R` (scaling by `μ_{q+1}`).
* Lower: `(q² - q - N) q^{N²} ≤ (q² - q) |U_N|` (summing over `c ∉ F_q`).
* `|U_N| = (q + 1) |SU_N|`; `(q + 1) |C_SU(g)| ≤ N |C_U(g)|`.

Consequences for `q ≥ 2N`: `|SU_N(q)| ≤ 2 q^{N² - 1}`, `q^{N² - 1} ≤ 3 |SU_N(q)|`, `|C_SU(g)| ≤ 2N
q^{N - 1}` for `g` regular semisimple, and hence (with Lemma D, as in `BDH.card_SL_le`) at least
`q^{N² - N} / (6 N^{N + 1})` tori `C(h g h⁻¹)`.

`SU_N(q)` is `Matrix.SpecialLinearGroup.unitary σ ≤ SL_N(F)`, `F = F_{q²}`.
-/

namespace BDH

open Matrix Matrix.SpecialLinearGroup

section Algebra

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] (σ : k →+* k)

/-- The Cayley transform `y ↦ (y - c)(y - σ c)⁻¹`. -/
noncomputable def cayley (c : k) (y : Matrix n n k) : Matrix n n k :=
  (y - c • 1) * (y - σ c • 1)⁻¹

/-- The inverse Cayley transform `x ↦ (x - 1)⁻¹ (σ c x - c)`. -/
noncomputable def cayleyInv (c : k) (x : Matrix n n k) : Matrix n n k :=
  (x - 1)⁻¹ * (σ c • x - c • 1)

omit [Fintype n] [DecidableEq n] in
private theorem iota_add (A B : Matrix n n k) :
    ((A + B).map σ)ᵀ = (A.map σ)ᵀ + (B.map σ)ᵀ := by
  ext i j; simp

omit [Fintype n] [DecidableEq n] in
private theorem iota_sub (A B : Matrix n n k) :
    ((A - B).map σ)ᵀ = (A.map σ)ᵀ - (B.map σ)ᵀ := by
  ext i j; simp

omit [Fintype n] [DecidableEq n] in
private theorem iota_smul (a : k) (A : Matrix n n k) :
    ((a • A).map σ)ᵀ = σ a • (A.map σ)ᵀ := by
  ext i j; simp

omit [Fintype n] in
private theorem iota_one : (((1 : Matrix n n k)).map σ)ᵀ = 1 := by
  rw [Matrix.map_one _ (map_zero _) (map_one _), transpose_one]

omit [DecidableEq n] in
private theorem iota_mul (A B : Matrix n n k) :
    ((A * B).map σ)ᵀ = (B.map σ)ᵀ * (A.map σ)ᵀ := by
  rw [Matrix.map_mul, transpose_mul]

omit [Fintype n] [DecidableEq n] in
private theorem iota_iota (hσ : ∀ a, σ (σ a) = a) (A : Matrix n n k) :
    ((((A.map σ)ᵀ).map σ)ᵀ) = A := by
  ext i j; simp [hσ]

private theorem unitary_of_mul_iota {x : Matrix n n k} (h : x * (x.map σ)ᵀ = 1) :
    x.map σ * xᵀ = 1 := by
  have := congrArg transpose h
  rwa [transpose_mul, transpose_transpose, transpose_one] at this

private theorem mul_iota_of_unitary {x : Matrix n n k} (h : x.map σ * xᵀ = 1) :
    x * (x.map σ)ᵀ = 1 := by
  have := congrArg transpose h
  rwa [transpose_mul, transpose_transpose, transpose_one] at this

/-- `det ι(M) = σ(det M)`. -/
theorem det_map_transpose (M : Matrix n n k) : ((M.map σ)ᵀ).det = σ M.det := by
  rw [det_transpose, RingHom.map_det, RingHom.mapMatrix_apply]

/-- For hermitian `y`, `det(y - c) = σ(det(y - σ c))`; so
`det(y - σ c) ≠ 0` implies `det(y - c) ≠ 0`. -/
theorem det_sub_smul_one_of_herm (hσ : ∀ a, σ (σ a) = a) {y : Matrix n n k}
    (hy : (y.map σ)ᵀ = y) (c : k) :
    (y - c • (1 : Matrix n n k)).det = σ ((y - σ c • (1 : Matrix n n k)).det) := by
  have h : ((y - σ c • (1 : Matrix n n k)).map σ)ᵀ = y - c • 1 := by
    rw [iota_sub, iota_smul, iota_one, hy, hσ]
  rw [← h, det_map_transpose]

omit [Fintype n] [DecidableEq n] in
/-- The (nonsingular) inverse of an element of a unital
subalgebra of `Mat_n(k)` lies in the subalgebra (by Cayley–Hamilton; `x⁻¹ = 0` if `x` is
singular). -/
theorem inv_mem_subalgebra [Fintype n] [DecidableEq n] (R : Subalgebra k (Matrix n n k))
    {x : Matrix n n k} (hx : x ∈ R) : x⁻¹ ∈ R := by
  by_cases h : IsUnit x.det
  · let a : R := ⟨x, hx⟩
    let f : R →ₗ[k] R := LinearMap.mulLeft k a
    have hinj : Function.Injective f := by
      intro u v huv
      have h1 : x * (u : Matrix n n k) = x * v := congrArg Subtype.val huv
      have h2 := congrArg (x⁻¹ * ·) h1
      simp only [Matrix.nonsing_inv_mul_cancel_left _ _ h] at h2
      exact Subtype.ext h2
    obtain ⟨r, hr⟩ := (LinearMap.injective_iff_surjective.1 hinj) 1
    have hxr : x * (r : Matrix n n k) = 1 := congrArg Subtype.val hr
    rw [Matrix.inv_eq_right_inv hxr]
    exact r.2
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ h]
    exact R.zero_mem

/-- **Cayley, forward**. For hermitian `y`, `σ c ≠ c` and `det(y - σ c) ≠ 0`, `x = cayley σ c y` is
unitary, `det(x - 1) ≠ 0`, and `cayleyInv σ c x = y`. -/
theorem cayley_spec (hσ : ∀ a, σ (σ a) = a) {y : Matrix n n k} (hy : (y.map σ)ᵀ = y) {c : k}
    (hc : σ c ≠ c) (hdet : (y - σ c • (1 : Matrix n n k)).det ≠ 0) :
    (cayley σ c y).map σ * (cayley σ c y)ᵀ = 1 ∧ (cayley σ c y - 1).det ≠ 0 ∧
      cayleyInv σ c (cayley σ c y) = y := by
  have hd : σ c - c ≠ 0 := sub_ne_zero.2 hc
  set B := y - σ c • (1 : Matrix n n k) with hBdef
  set u := B⁻¹ with hu
  have hBu : B * u = 1 := Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.2 hdet)
  have huB : u * B = 1 := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.2 hdet)
  have hyB : y = B + σ c • 1 := by rw [hBdef, sub_add_cancel]
  have hA : y - c • (1 : Matrix n n k) = B + (σ c - c) • 1 := by
    rw [hyB, sub_smul]; abel
  have hx : cayley σ c y = 1 + (σ c - c) • u := by
    rw [cayley, hA, add_mul, hBu, smul_mul_assoc, one_mul]
  -- `ι u` is the inverse of `ι B = y - c`
  set w := (u.map σ)ᵀ with hw
  have hιB : (B.map σ)ᵀ = y - c • 1 := by
    rw [hBdef, iota_sub, iota_smul, iota_one, hy, hσ]
  have hAw : (y - c • 1) * w = 1 := by
    have := congrArg (fun M : Matrix n n k => (M.map σ)ᵀ) huB
    rwa [iota_mul, hιB, iota_one] at this
  have key : u = w + (σ c - c) • (u * w) := by
    calc u = u * ((y - c • 1) * w) := by rw [hAw, mul_one]
      _ = (u * B + (σ c - c) • u) * w := by
          rw [hA, ← mul_assoc, mul_add, mul_smul_comm, mul_one]
      _ = w + (σ c - c) • (u * w) := by rw [huB, add_mul, one_mul, smul_mul_assoc]
  have hσd : σ (σ c - c) = -(σ c - c) := by rw [map_sub, hσ, neg_sub]
  refine ⟨?_, ?_, ?_⟩
  · apply unitary_of_mul_iota
    rw [hx, iota_add, iota_one, iota_smul, ← hw, hσd]
    have e : (1 + (σ c - c) • u) * (1 + -(σ c - c) • w) =
        1 + (σ c - c) • u - (σ c - c) • w - ((σ c - c) * (σ c - c)) • (u * w) := by
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
      module
    have e2 : (σ c - c) • u = (σ c - c) • w + ((σ c - c) * (σ c - c)) • (u * w) := by
      conv_lhs => rw [key]
      rw [smul_add, smul_smul]
    rw [e, e2]
    module
  · rw [hx, add_sub_cancel_left, det_smul, hu, det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_ne_zero (pow_ne_zero _ hd) (inv_ne_zero hdet)
  · have hinv : (cayley σ c y - 1)⁻¹ = (σ c - c)⁻¹ • B := by
      apply Matrix.inv_eq_left_inv
      rw [hx, add_sub_cancel_left, smul_mul_smul_comm, inv_mul_cancel₀ hd, one_smul, hBu]
    rw [cayleyInv, hinv, hx]
    simp only [smul_add, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, mul_one,
      hBu]
    conv_rhs => rw [hyB]
    match_scalars <;> field_simp <;> ring

/-- **Cayley, backward**. For unitary `x`, `σ c ≠ c` and `det(x - 1) ≠ 0`, `y = cayleyInv σ c x` is
hermitian, `det(y - σ c) ≠ 0`, and `cayley σ c y = x`. -/
theorem cayleyInv_spec (hσ : ∀ a, σ (σ a) = a) {x : Matrix n n k} (hx : x.map σ * xᵀ = 1)
    {c : k} (hc : σ c ≠ c) (hdet : (x - 1).det ≠ 0) :
    ((cayleyInv σ c x).map σ)ᵀ = cayleyInv σ c x ∧
      (cayleyInv σ c x - σ c • (1 : Matrix n n k)).det ≠ 0 ∧ cayley σ c (cayleyInv σ c x) = x := by
  have hd : σ c - c ≠ 0 := sub_ne_zero.2 hc
  set w := (x.map σ)ᵀ with hw
  have hxw : x * w = 1 := mul_iota_of_unitary σ hx
  have hwx : w * x = 1 := mul_eq_one_comm.1 hxw
  set P := x - 1 with hPdef
  set p := P⁻¹ with hp
  have hPp : P * p = 1 := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.2 hdet)
  have hpP : p * P = 1 := Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.2 hdet)
  have hxP : x = P + 1 := by rw [hPdef, sub_add_cancel]
  have hy : cayleyInv σ c x = σ c • 1 + (σ c - c) • p := by
    rw [cayleyInv, ← hp]
    conv_lhs => rw [hxP]
    simp only [smul_add, mul_sub, mul_add, mul_smul_comm, hpP, mul_one]
    module
  -- `ι p = -1 - p`
  have hxp : x * p = 1 + p := by rw [hxP, add_mul, hPp, one_mul]
  have hwp : w + w * p = p := by
    calc w + w * p = w * (1 + p) := by rw [mul_add, mul_one]
      _ = w * (x * p) := by rw [hxp]
      _ = p := by rw [← mul_assoc, hwx, one_mul]
  have hιP : (P.map σ)ᵀ = w - 1 := by rw [hPdef, iota_sub, iota_one]
  have h1 : (w - 1) * (-1 - p) = 1 := by
    have e : (w - 1) * (-1 - p) = 1 + (p - (w + w * p)) := by noncomm_ring
    rw [e, hwp, sub_self, add_zero]
  have h2 : (p.map σ)ᵀ * (w - 1) = 1 := by
    have := congrArg (fun M : Matrix n n k => (M.map σ)ᵀ) hPp
    rwa [iota_mul, hιP, iota_one] at this
  have hιp : (p.map σ)ᵀ = -1 - p := by
    calc (p.map σ)ᵀ = (p.map σ)ᵀ * ((w - 1) * (-1 - p)) := by rw [h1, mul_one]
      _ = -1 - p := by rw [← mul_assoc, h2, one_mul]
  have hσd : σ (σ c - c) = -(σ c - c) := by rw [map_sub, hσ, neg_sub]
  have hys : cayleyInv σ c x - σ c • 1 = (σ c - c) • p := by rw [hy, add_sub_cancel_left]
  refine ⟨?_, ?_, ?_⟩
  · rw [hy, iota_add, iota_smul, iota_smul, iota_one, hιp, hσ, hσd]
    module
  · rw [hys, det_smul, hp, det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_ne_zero (pow_ne_zero _ hd) (inv_ne_zero hdet)
  · have hinv : (cayleyInv σ c x - σ c • 1)⁻¹ = (σ c - c)⁻¹ • P := by
      apply Matrix.inv_eq_left_inv
      rw [hys, smul_mul_smul_comm, inv_mul_cancel₀ hd, one_smul, hPp]
    have hyc : cayleyInv σ c x - c • 1 = (σ c - c) • (1 + p) := by rw [hy]; module
    rw [cayley, hinv, hyc, smul_mul_smul_comm, mul_inv_cancel₀ hd, one_smul, add_mul, one_mul,
      hpP, hxP]

/-- The inverse Cayley transform preserves a unital subalgebra (from `inv_mem_subalgebra`). -/
theorem cayleyInv_mem (R : Subalgebra k (Matrix n n k)) (c : k) {x : Matrix n n k} (hx : x ∈ R) :
    cayleyInv σ c x ∈ R :=
  R.mul_mem (inv_mem_subalgebra R (R.sub_mem hx R.one_mem))
    (R.sub_mem (R.smul_mem hx _) (R.smul_mem R.one_mem _))

omit [Fintype n] [DecidableEq n] in
/-- **`|R^h|² ≤ |R|`**: for a subspace `R` of `Mat_n(k)` and `ζ` with `σ ζ ≠ ζ`, the map `(a, b) ↦
a + ζ b` on pairs of hermitian elements of `R` is injective (apply `ι` and subtract). No
hypothesis on `ι(R)`. -/
theorem ncard_herm_sq_le [Finite n] [Finite k] (R : Submodule k (Matrix n n k)) {ζ : k}
    (hζ : σ ζ ≠ ζ) :
    ({y | y ∈ R ∧ (y.map σ)ᵀ = y}.ncard) ^ 2 ≤ Nat.card R := by
  set H := {y | y ∈ R ∧ (y.map σ)ᵀ = y}
  have hinj : Set.InjOn (fun p : Matrix n n k × Matrix n n k => p.1 + ζ • p.2) (H ×ˢ H) := by
    rintro ⟨a, b⟩ ⟨⟨-, ha⟩, ⟨-, hb⟩⟩ ⟨a', b'⟩ ⟨⟨-, ha'⟩, ⟨-, hb'⟩⟩ h
    simp only at h ha hb ha' hb' ⊢
    have h' := congrArg (fun M : Matrix n n k => (M.map σ)ᵀ) h
    simp only [iota_add, iota_smul, ha, hb, ha', hb'] at h'
    have hbb : b = b' := by
      have e : (ζ - σ ζ) • (b - b') =
          (a + ζ • b) - (a + σ ζ • b) - ((a' + ζ • b') - (a' + σ ζ • b')) := by module
      rw [h, h', sub_self] at e
      rcases smul_eq_zero.1 e with h0 | h0
      · exact absurd (sub_eq_zero.1 h0).symm hζ
      · exact sub_eq_zero.1 h0
    subst hbb
    exact Prod.ext (add_right_cancel h) rfl
  have hmaps : Set.MapsTo (fun p : Matrix n n k × Matrix n n k => p.1 + ζ • p.2) (H ×ˢ H)
      (R : Set (Matrix n n k)) := fun p hp => R.add_mem hp.1.1 (R.smul_mem _ hp.2.1)
  calc H.ncard ^ 2 = (H ×ˢ H).ncard := by rw [Set.ncard_prod, sq]
    _ ≤ (R : Set (Matrix n n k)).ncard :=
        Set.ncard_le_ncard_of_injOn _ hmaps hinj (Set.toFinite _)
    _ = Nat.card R := (Nat.card_coe_set_eq _).symm

end Algebra

section Counts

variable {n : Type} [Fintype n] [DecidableEq n] {F : Type} [Field F] {σ : F →+* F} {q : ℕ}

omit [Fintype n] [DecidableEq n] in
private theorem IsFrobInvolution.finite' (hF : IsFrobInvolution σ q) : Finite F :=
  Nat.finite_of_card_ne_zero (by
    rw [hF.card_eq]; exact pow_ne_zero 2 (by have := hF.two_le; omega))

private theorem unitary_smul {x : Matrix n n F} (hx : x.map σ * xᵀ = 1) {l : F}
    (hl : σ l * l = 1) : (l • x).map σ * (l • x)ᵀ = 1 := by
  have e : (l • x).map σ = σ l • x.map σ := by ext; simp
  rw [e, transpose_smul, smul_mul_smul_comm, hx, hl, one_smul]

/-- At most `N` elements `l` of `s` (`f` injective on `s`) make `x - f l` singular. -/
private theorem card_bad_le (x : Matrix n n F) (s : Finset F) (f : F → F) (hf : Set.InjOn f s)
    (Q : F → Prop) [DecidablePred Q]
    (hQ : ∀ l ∈ s, Q l → (x - f l • (1 : Matrix n n F)).det = 0) :
    (s.filter Q).card ≤ Fintype.card n := by
  classical
  refine (Finset.card_le_card_of_injOn f (t := x.charpoly.roots.toFinset) ?_ ?_).trans ?_
  · intro l hl
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hl
    obtain ⟨hs, hq⟩ := hl
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots x.charpoly_monic.ne_zero,
      Polynomial.IsRoot.def, Matrix.eval_charpoly]
    have e : Matrix.scalar n (f l) - x = -(x - f l • (1 : Matrix n n F)) := by
      rw [neg_sub, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
    rw [e, det_neg, hQ l hs hq, mul_zero]
  · exact hf.mono fun l hl => (Finset.mem_filter.1 hl).1
  · exact (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Matrix.charpoly_natDegree_eq_dim x).le)

omit [Fintype n] [DecidableEq n] in
/-- `|R^h| ≤ q ^ (dim_F R)`, from `ncard_herm_sq_le` and `|R| = q ^ (2 dim R)`. -/
theorem ncard_herm_le_pow_finrank [Finite n] (hF : IsFrobInvolution σ q)
    (R : Submodule F (Matrix n n F)) :
    {y | y ∈ R ∧ (y.map σ)ᵀ = y}.ncard ≤ q ^ Module.finrank F R := by
  have := hF.finite'
  obtain ⟨ζ, hζ⟩ := hF.exists_ne
  have h1 := ncard_herm_sq_le σ R hζ
  rw [Module.natCard_eq_pow_finrank (K := F), hF.card_eq, ← pow_mul, mul_comm, pow_mul] at h1
  exact (Nat.pow_le_pow_iff_left two_ne_zero).1 h1

/-- **Upper bound**. For a unital subalgebra `R` of `Mat_n(F_{q²})`: `(q + 1 - N) |U(R)| ≤ (q + 1)
|R^h|`. (Pairs `(x, λ)`, `λ ∈ μ_{q+1}`, with `det(λ⁻¹x - 1) ≠ 0`; at most `N` bad `λ` per `x`; the
inverse Cayley transform with a fixed `c ∉ F_q` is injective on `λ⁻¹x` and lands in `R^h`.) -/
theorem ncard_unitary_mem_mul_le (hF : IsFrobInvolution σ q) (R : Subalgebra F (Matrix n n F)) :
    (q + 1 - Fintype.card n) * {x | x ∈ R ∧ x.map σ * xᵀ = 1}.ncard ≤
      (q + 1) * {y | y ∈ R ∧ (y.map σ)ᵀ = y}.ncard := by
  classical
  have := hF.finite'
  have := Fintype.ofFinite F
  obtain ⟨c, hc⟩ := hF.exists_ne
  have hσ := hF.involutive
  set N := Fintype.card n
  let U : Finset (Matrix n n F) := Finset.univ.filter fun x => x ∈ R ∧ x.map σ * xᵀ = 1
  let H : Finset (Matrix n n F) := Finset.univ.filter fun y => y ∈ R ∧ (y.map σ)ᵀ = y
  let M : Finset F := Finset.univ.filter fun l => l * σ l = 1
  have hU : {x | x ∈ R ∧ x.map σ * xᵀ = 1}.ncard = U.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext; simp [U]
  have hH : {y | y ∈ R ∧ (y.map σ)ᵀ = y}.ncard = H.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext; simp [H]
  have hM : M.card = q + 1 := by
    rw [← hF.card_norm_eq_one, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hl0 : ∀ l ∈ M, l ≠ 0 := by
    intro l hl h0
    simp [M, h0] at hl
  have hlu : ∀ l ∈ M, σ l⁻¹ * l⁻¹ = 1 := by
    intro l hl
    have : l * σ l = 1 := (Finset.mem_filter.1 hl).2
    rw [map_inv₀, ← mul_inv, mul_comm, this, inv_one]
  have h1 : ∀ l ∈ M, (U.filter fun x => (l⁻¹ • x - 1).det ≠ 0).card ≤ H.card := by
    intro l hl
    have hu : ∀ x ∈ U.filter (fun x => (l⁻¹ • x - 1).det ≠ 0),
        (l⁻¹ • x).map σ * (l⁻¹ • x)ᵀ = 1 ∧ x ∈ R ∧ (l⁻¹ • x - 1).det ≠ 0 := by
      intro x hx
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact ⟨unitary_smul hx.1.2 (hlu l hl), hx.1.1, hx.2⟩
    refine Finset.card_le_card_of_injOn (fun x => cayleyInv σ c (l⁻¹ • x)) ?_ ?_
    · intro x hx
      obtain ⟨h1, h2, h3⟩ := hu x hx
      simp only [H, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq]
      exact ⟨cayleyInv_mem σ R c (R.smul_mem h2 _), (cayleyInv_spec σ hσ h1 hc h3).1⟩
    · intro x hx x' hx' hxx
      obtain ⟨h1, -, h3⟩ := hu x hx
      obtain ⟨h1', -, h3'⟩ := hu x' hx'
      have e := (cayleyInv_spec σ hσ h1 hc h3).2.2
      have e' := (cayleyInv_spec σ hσ h1' hc h3').2.2
      simp only at hxx
      rw [hxx, e'] at e
      exact smul_right_injective _ (inv_ne_zero (hl0 l hl)) e.symm
  have h2 : ∀ x ∈ U, q + 1 - N ≤ (M.filter fun l => (l⁻¹ • x - 1).det ≠ 0).card := by
    intro x _
    have hbad : (M.filter fun l => ¬ (l⁻¹ • x - 1).det ≠ 0).card ≤ N :=
      card_bad_le x M id Function.injective_id.injOn _ (fun l hl hq => by
        have e : x - id l • (1 : Matrix n n F) = l • (l⁻¹ • x - 1) := by
          rw [smul_sub, smul_smul, mul_inv_cancel₀ (hl0 l hl), one_smul, id]
        rw [e, det_smul, not_not.1 hq, mul_zero])
    have := Finset.card_filter_add_card_filter_not (s := M)
      (fun l => (l⁻¹ • x - 1).det ≠ 0)
    omega
  have hsum : ∑ l ∈ M, (U.filter fun x => (l⁻¹ • x - 1).det ≠ 0).card =
      ∑ x ∈ U, (M.filter fun l => (l⁻¹ • x - 1).det ≠ 0).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hU, hH]
  calc (q + 1 - N) * U.card = ∑ _x ∈ U, (q + 1 - N) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ U, (M.filter fun l => (l⁻¹ • x - 1).det ≠ 0).card := Finset.sum_le_sum h2
    _ = ∑ l ∈ M, (U.filter fun x => (l⁻¹ • x - 1).det ≠ 0).card := hsum.symm
    _ ≤ ∑ _l ∈ M, H.card := Finset.sum_le_sum h1
    _ = (q + 1) * H.card := by rw [Finset.sum_const, smul_eq_mul, hM]

omit [DecidableEq n] in
/-- `|Herm_N(F_{q²})| = q ^ (N²)`: diagonal entries in `F_q`, the upper triangle free. -/
theorem ncard_herm (hF : IsFrobInvolution σ q) :
    {y : Matrix n n F | (y.map σ)ᵀ = y}.ncard = q ^ (Fintype.card n ^ 2) := by
  -- proof: `(a, b) ↦ a + ζ b` is a bijection `Herm × Herm → Mat_N(F)`
  have := hF.finite'
  obtain ⟨ζ, hζ⟩ := hF.exists_ne
  have hσ := hF.involutive
  set H := {y : Matrix n n F | (y.map σ)ᵀ = y}
  have hcard : Nat.card (Matrix n n F) = (q ^ Fintype.card n ^ 2) ^ 2 := by
    rw [Module.natCard_eq_pow_finrank (K := F), Module.finrank_matrix, Module.finrank_self,
      hF.card_eq, ← pow_mul, ← pow_mul]
    congr 1; ring
  have hsurj : ∀ M : Matrix n n F, ∃ a ∈ H, ∃ b ∈ H, a + ζ • b = M := by
    intro M
    have he : ζ - σ ζ ≠ 0 := sub_ne_zero.2 (Ne.symm hζ)
    have he' : σ ζ - ζ ≠ 0 := sub_ne_zero.2 hζ
    set b := (ζ - σ ζ)⁻¹ • (M - (M.map σ)ᵀ) with hb
    have hbH : (b.map σ)ᵀ = b := by
      rw [hb, iota_smul, iota_sub, iota_iota σ hσ, map_inv₀, map_sub, hσ]
      match_scalars <;> field_simp <;> ring
    refine ⟨M - ζ • b, ?_, b, hbH, sub_add_cancel _ _⟩
    change ((M - ζ • b).map σ)ᵀ = M - ζ • b
    rw [iota_sub, iota_smul, hbH, hb]
    match_scalars <;> field_simp <;> ring
  have hle1 : H.ncard ^ 2 ≤ Nat.card (Matrix n n F) := by
    have h := ncard_herm_sq_le σ (⊤ : Submodule F (Matrix n n F)) hζ
    have e : {y | y ∈ (⊤ : Submodule F (Matrix n n F)) ∧ (y.map σ)ᵀ = y} = H := by
      ext; simp [H]
    rw [e, Nat.card_congr (Submodule.topEquiv : (⊤ : Submodule F (Matrix n n F)) ≃ₗ[F] _).toEquiv]
      at h
    exact h
  have hle2 : Nat.card (Matrix n n F) ≤ H.ncard ^ 2 := by
    rw [← Set.ncard_univ, sq, ← Set.ncard_prod]
    calc (Set.univ : Set (Matrix n n F)).ncard
        ≤ ((fun p : Matrix n n F × Matrix n n F => p.1 + ζ • p.2) '' (H ×ˢ H)).ncard := by
          apply Set.ncard_le_ncard _ (Set.toFinite _)
          intro M _
          obtain ⟨a, ha, b, hb, rfl⟩ := hsurj M
          exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
      _ ≤ (H ×ˢ H).ncard := Set.ncard_image_le (Set.toFinite _)
  have := le_antisymm hle1 hle2
  rw [hcard] at this
  exact Nat.pow_left_injective two_ne_zero this

/-- **Lower bound**. `(q² - q - N) q^{N²} ≤ (q² - q) |U_N(q)|`: sum the forward Cayley transform
over the `q² - q` elements `c ∉ F_q`; each hermitian `y` is excluded (`det(y - σ c) = 0`) for
at most `N` values of `c`. -/
theorem ncard_unitary_mat_ge (hF : IsFrobInvolution σ q) :
    (q ^ 2 - q - Fintype.card n) * q ^ (Fintype.card n ^ 2) ≤
      (q ^ 2 - q) * {x : Matrix n n F | x.map σ * xᵀ = 1}.ncard := by
  classical
  have := hF.finite'
  have := Fintype.ofFinite F
  have hσ := hF.involutive
  set N := Fintype.card n
  let U : Finset (Matrix n n F) := Finset.univ.filter fun x => x.map σ * xᵀ = 1
  let H : Finset (Matrix n n F) := Finset.univ.filter fun y => (y.map σ)ᵀ = y
  let C : Finset F := Finset.univ.filter fun c => σ c ≠ c
  have hU : {x : Matrix n n F | x.map σ * xᵀ = 1}.ncard = U.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext; simp [U]
  have hH : H.card = q ^ (N ^ 2) := by
    rw [← ncard_herm hF, ← Set.ncard_coe_finset]; congr 1; ext; simp [H]
  have hC : C.card = q ^ 2 - q := by
    rw [← hF.card_not_fixed, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h1 : ∀ c ∈ C, (H.filter fun y => (y - σ c • 1).det ≠ 0).card ≤ U.card := by
    intro c hc
    have hc' : σ c ≠ c := (Finset.mem_filter.1 hc).2
    have hy : ∀ y ∈ H.filter (fun y => (y - σ c • 1).det ≠ 0),
        (y.map σ)ᵀ = y ∧ (y - σ c • 1).det ≠ 0 := by
      intro y hy
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact hy
    refine Finset.card_le_card_of_injOn (fun y => cayley σ c y) ?_ ?_
    · intro y hy'
      obtain ⟨h1, h2⟩ := hy y hy'
      simp only [U, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq]
      exact (cayley_spec σ hσ h1 hc' h2).1
    · intro y hy' y' hy'' hyy
      obtain ⟨h1, h2⟩ := hy y hy'
      obtain ⟨h1', h2'⟩ := hy y' hy''
      have e := (cayley_spec σ hσ h1 hc' h2).2.2
      have e' := (cayley_spec σ hσ h1' hc' h2').2.2
      simp only at hyy
      rw [hyy, e'] at e
      exact e.symm
  have h2 : ∀ y ∈ H, q ^ 2 - q - N ≤ (C.filter fun c => (y - σ c • 1).det ≠ 0).card := by
    intro y _
    have hbad := card_bad_le y C σ σ.injective.injOn (fun c => ¬ (y - σ c • 1).det ≠ 0)
      (fun c _ hq => not_not.1 hq)
    have := Finset.card_filter_add_card_filter_not (s := C)
      (fun c => (y - σ c • 1).det ≠ 0)
    omega
  have hsum : ∑ c ∈ C, (H.filter fun y => (y - σ c • 1).det ≠ 0).card =
      ∑ y ∈ H, (C.filter fun c => (y - σ c • 1).det ≠ 0).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hU, ← hH]
  calc (q ^ 2 - q - N) * H.card = ∑ _y ∈ H, (q ^ 2 - q - N) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ y ∈ H, (C.filter fun c => (y - σ c • 1).det ≠ 0).card := Finset.sum_le_sum h2
    _ = ∑ c ∈ C, (H.filter fun y => (y - σ c • 1).det ≠ 0).card := hsum.symm
    _ ≤ ∑ _c ∈ C, U.card := Finset.sum_le_sum h1
    _ = (q ^ 2 - q) * U.card := by rw [Finset.sum_const, smul_eq_mul, hC]

/-- `|U_N(q)| = (q + 1) |SU_N(q)|`: `det : U_N → μ_{q+1}` is onto (`diag(λ, 1, …)`), its kernel
is `SU_N(q)`. Needs `N ≥ 1`. -/
theorem ncard_unitary_mat_eq [Nonempty n] (hF : IsFrobInvolution σ q) :
    {x : Matrix n n F | x.map σ * xᵀ = 1}.ncard =
      (q + 1) * Nat.card (SpecialLinearGroup.unitary σ : Subgroup (SpecialLinearGroup n F)) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty n›
  let D : F → Matrix n n F := fun l => diagonal fun i => if i = i₀ then l else 1
  have hDmul : ∀ l l', D l * D l' = D (l * l') := by
    intro l l'
    simp only [D, diagonal_mul_diagonal]
    congr 1; funext i; split_ifs <;> simp
  have hD1 : D 1 = 1 := by simp [D]
  have hDdet : ∀ l, (D l).det = l := by intro l; simp [D, det_diagonal, Finset.prod_ite_eq']
  have hDu : ∀ l, l * σ l = 1 → (D l).map σ * (D l)ᵀ = 1 := by
    intro l hl
    simp only [D, diagonal_map (map_zero σ), diagonal_transpose, diagonal_mul_diagonal]
    rw [← diagonal_one]; congr 1; funext i; split_ifs <;> simp [mul_comm, hl]
  let Φ : ↥(SpecialLinearGroup.unitary σ : Subgroup (SpecialLinearGroup n F)) ×
      {l : F // l * σ l = 1} → Matrix n n F :=
    fun p => (p.1 : SpecialLinearGroup n F).val * D p.2.val
  have hinj : Function.Injective Φ := by
    rintro ⟨g, l⟩ ⟨g', l'⟩ h
    have hl : l.val = l'.val := by
      have := congrArg det h
      simpa [Φ, det_mul, hDdet] using this
    have hl' : l = l' := Subtype.ext hl
    subst hl'
    have l0 : l.val ≠ 0 := by
      intro h0; have := l.2; rw [h0, zero_mul] at this; exact zero_ne_one this
    have hg : (g : SpecialLinearGroup n F).val = (g' : SpecialLinearGroup n F).val := by
      have := congrArg (· * D l.val⁻¹) h
      simpa only [Φ, mul_assoc, hDmul, mul_inv_cancel₀ l0, hD1, mul_one] using this
    exact Prod.ext (Subtype.ext (Subtype.ext hg)) rfl
  have hrange : Set.range Φ = {x : Matrix n n F | x.map σ * xᵀ = 1} := by
    ext x
    constructor
    · rintro ⟨⟨g, l⟩, rfl⟩
      change ((g : SpecialLinearGroup n F).val * D l.val).map σ *
        ((g : SpecialLinearGroup n F).val * D l.val)ᵀ = 1
      rw [Matrix.map_mul, transpose_mul, mul_assoc, ← mul_assoc ((D _).map σ), hDu l.val l.2,
        one_mul]
      exact g.2
    · intro hx
      have hl : x.det * σ x.det = 1 := by
        have := congrArg det hx
        rw [det_mul, det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det, det_one]
          at this
        rw [mul_comm]; exact this
      have hl0 : x.det ≠ 0 := by
        intro h; rw [h, zero_mul] at hl; exact zero_ne_one hl
      let g : SpecialLinearGroup n F := ⟨x * D x.det⁻¹, by rw [det_mul, hDdet, mul_inv_cancel₀ hl0]⟩
      have hg : g ∈ SpecialLinearGroup.unitary σ := by
        change (x * D x.det⁻¹).map σ * (x * D x.det⁻¹)ᵀ = 1
        have hl' : x.det⁻¹ * σ x.det⁻¹ = 1 := by rw [map_inv₀, ← mul_inv, hl, inv_one]
        rw [Matrix.map_mul, transpose_mul, mul_assoc, ← mul_assoc ((D _).map σ), hDu _ hl',
          one_mul, hx]
      refine ⟨(⟨g, hg⟩, ⟨x.det, hl⟩), ?_⟩
      change x * D x.det⁻¹ * D x.det = x
      rw [mul_assoc, hDmul, inv_mul_cancel₀ hl0, hD1, mul_one]
  rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_prod, hF.card_norm_eq_one, mul_comm]

/-- **Torus fibres**. `(x, λ) ↦ λ x` from `C_SU(g) × μ_{q+1}` to the unitary elements of the
centraliser of `g` in `Mat_N(F)` has fibres of size at most `N` (`λ^N = det(λ x)`), `N ≥ 1`:
`(q + 1) |C_SU(g)| ≤ N |U(C(g))|`. -/
theorem card_centralizer_unitary_mul_le [Nonempty n] (hF : IsFrobInvolution σ q)
    (g : SpecialLinearGroup.unitary σ) :
    (q + 1) * Nat.card (Subgroup.centralizer
        ({g} : Set (SpecialLinearGroup.unitary σ : Subgroup (SpecialLinearGroup n F)))) ≤
      Fintype.card n * {x | x ∈ Subalgebra.centralizer F {(g : SpecialLinearGroup n F).val} ∧
        x.map σ * xᵀ = 1}.ncard := by
  classical
  have := hF.finite'
  have := Fintype.ofFinite F
  set N := Fintype.card n
  have hN : 0 < N := Fintype.card_pos
  let C := Subgroup.centralizer
    ({g} : Set (SpecialLinearGroup.unitary σ : Subgroup (SpecialLinearGroup n F)))
  let μ := {l : F // l * σ l = 1}
  have : Fintype (C × μ) := Fintype.ofFinite _
  let t : Finset (Matrix n n F) := Finset.univ.filter fun x =>
    x ∈ Subalgebra.centralizer F {(g : SpecialLinearGroup n F).val} ∧ x.map σ * xᵀ = 1
  have ht : {x | x ∈ Subalgebra.centralizer F {(g : SpecialLinearGroup n F).val} ∧
      x.map σ * xᵀ = 1}.ncard = t.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext; simp [t]
  let π : C × μ → Matrix n n F := fun p =>
    p.2.val • p.1.1.1.1
  have hmaps : ∀ p ∈ (Finset.univ : Finset (C × μ)), π p ∈ t := by
    rintro ⟨⟨x, hx⟩, l⟩ -
    simp only [t, π, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Subgroup.mem_centralizer_singleton_iff] at hx
    refine ⟨?_, unitary_smul (SpecialLinearGroup.mem_unitary.1 x.2) ?_⟩
    · rw [Subalgebra.mem_centralizer_iff]
      rintro _ rfl
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      exact (congrArg (fun z : ↥(SpecialLinearGroup.unitary σ :
          Subgroup (SpecialLinearGroup n F)) =>
        ((z : SpecialLinearGroup n F)).val) hx).symm
    · rw [mul_comm]; exact l.2
  have hfib : ∀ M ∈ t, ((Finset.univ : Finset (C × μ)).filter fun p => π p = M).card ≤ N := by
    intro M _
    refine le_trans (Finset.card_le_card_of_injOn (fun p => p.2.val)
      (t := (Polynomial.nthRoots N M.det).toFinset) ?_ ?_) ?_
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hp
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots hN, ← hp]
      simp [π, N]
    · rintro ⟨x, l⟩ hp ⟨x', l'⟩ hp' hll
      simp only [Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hp hp' hll
      have hl : l = l' := Subtype.ext hll
      subst hl
      have l0 : l.val ≠ 0 := by
        intro h0; have := l.2; rw [h0, zero_mul] at this; exact zero_ne_one this
      have hxx := smul_right_injective _ l0 (hp.trans hp'.symm)
      exact Prod.ext (Subtype.ext (Subtype.ext (Subtype.ext hxx))) rfl
    · exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have key := Finset.card_le_mul_card_image_of_maps_to hmaps N hfib
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_prod, hF.card_norm_eq_one] at key
  rw [ht, mul_comm]
  exact key

/-- **`|SU_N(q)| ≤ 2 q^{N² - 1}`** for `q ≥ 2N`. -/
theorem card_unitary_le (hF : IsFrobInvolution σ q) (hn : 2 ≤ Fintype.card n)
    (hq : 2 * Fintype.card n ≤ q) :
    Nat.card (SpecialLinearGroup.unitary σ : Subgroup (SpecialLinearGroup n F)) ≤
      2 * q ^ (Fintype.card n ^ 2 - 1) := by
  have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  set N := Fintype.card n
  set S := Nat.card (SpecialLinearGroup.unitary σ : Subgroup (SpecialLinearGroup n F))
  have h1 := ncard_unitary_mem_mul_le hF (⊤ : Subalgebra F (Matrix n n F))
  have e1 : {x | x ∈ (⊤ : Subalgebra F (Matrix n n F)) ∧ x.map σ * xᵀ = 1} =
      {x : Matrix n n F | x.map σ * xᵀ = 1} := by ext; simp
  have e2 : {y | y ∈ (⊤ : Subalgebra F (Matrix n n F)) ∧ (y.map σ)ᵀ = y} =
      {y : Matrix n n F | (y.map σ)ᵀ = y} := by ext; simp
  rw [e1, e2, ncard_unitary_mat_eq hF, ncard_herm hF] at h1
  obtain ⟨a, ha⟩ : ∃ a, a = q + 1 - N := ⟨_, rfl⟩
  rw [← ha] at h1
  have h2 : a * S ≤ q ^ (N ^ 2) := by
    have : (q + 1) * (a * S) ≤ (q + 1) * q ^ (N ^ 2) := by
      calc (q + 1) * (a * S) = a * ((q + 1) * S) := by ring
        _ ≤ _ := h1
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hpow : q ^ (N ^ 2) = q * q ^ (N ^ 2 - 1) := by
    rw [← pow_succ']; congr 1
    have : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  have h3 : q * S ≤ q * (2 * q ^ (N ^ 2 - 1)) := by
    have hqa : q ≤ 2 * a := by omega
    calc q * S ≤ 2 * a * S := Nat.mul_le_mul_right _ hqa
      _ = 2 * (a * S) := by ring
      _ ≤ 2 * q ^ (N ^ 2) := Nat.mul_le_mul_left _ h2
      _ = q * (2 * q ^ (N ^ 2 - 1)) := by rw [hpow]; ring
  exact Nat.le_of_mul_le_mul_left h3 (by omega)

/-- **`q^{N² - 1} ≤ 3 |SU_N(q)|`** for `q ≥ 2N`. -/
theorem card_unitary_ge (hF : IsFrobInvolution σ q) (hn : 2 ≤ Fintype.card n)
    (hq : 2 * Fintype.card n ≤ q) :
    q ^ (Fintype.card n ^ 2 - 1) ≤
      3 * Nat.card (SpecialLinearGroup.unitary σ : Subgroup (SpecialLinearGroup n F)) := by
  have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  set N := Fintype.card n
  set S := Nat.card (SpecialLinearGroup.unitary σ : Subgroup (SpecialLinearGroup n F))
  have h1 := ncard_unitary_mat_ge (n := n) hF
  rw [ncard_unitary_mat_eq hF] at h1
  set Q := q ^ (N ^ 2 - 1)
  have hpow : q ^ (N ^ 2) = q * Q := by
    rw [← pow_succ']; congr 1
    have : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  have hq4 : 4 ≤ q := by omega
  have hqq : q + N ≤ q ^ 2 := by nlinarith
  obtain ⟨A, hA⟩ : ∃ A, A = q ^ 2 - q - N := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = q ^ 2 - q := ⟨_, rfl⟩
  rw [← hA, ← hB] at h1
  have hA' : A + q + N = q ^ 2 := by omega
  have hB' : B + q = q ^ 2 := by omega
  have key : B * (q + 1) ≤ 3 * A * q := by
    have f1 : 4 * (q * q) ≤ q * (q * q) := Nat.mul_le_mul_right _ hq4
    have f2 : 2 * N * q ≤ q * q := Nat.mul_le_mul_right _ hq
    have f3 : B * q + q * q = q * q * q := by
      have := congrArg (· * q) hB'; simp only [add_mul, sq] at this; linarith
    have f4 : A * q + q * q + N * q = q * q * q := by
      have := congrArg (· * q) hA'; simp only [add_mul, sq] at this; linarith
    nlinarith
  have hBpos : 0 < B * (q + 1) := by
    have : 0 < B := by nlinarith
    positivity
  have : B * (q + 1) * Q ≤ B * (q + 1) * (3 * S) :=
    calc B * (q + 1) * Q ≤ 3 * A * q * Q := Nat.mul_le_mul_right _ key
      _ = 3 * (A * q ^ (N ^ 2)) := by rw [hpow]; ring
      _ ≤ 3 * (B * ((q + 1) * S)) := Nat.mul_le_mul_left _ h1
      _ = B * (q + 1) * (3 * S) := by ring
  exact Nat.le_of_mul_le_mul_left this hBpos

/-- **Torus size `|C_SU(g)| ≤ 2N q^{N - 1}`** for `g` regular semisimple and `q ≥ 2N` (uses
`BDH.finrank_centralizer_le`). The centraliser is taken in `SU_N(q)`. -/
theorem card_centralizer_unitary_le (hF : IsFrobInvolution σ q) (hn : 2 ≤ Fintype.card n)
    (hq : 2 * Fintype.card n ≤ q) (g : SpecialLinearGroup.unitary σ)
    (hg : IsRegSS (g : SpecialLinearGroup n F).val) :
    Nat.card (Subgroup.centralizer
        ({g} : Set (SpecialLinearGroup.unitary σ : Subgroup (SpecialLinearGroup n F)))) ≤
      2 * Fintype.card n * q ^ (Fintype.card n - 1) := by
  have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  set N := Fintype.card n
  set R := Subalgebra.centralizer F {(g : SpecialLinearGroup n F).val}
  set Cc := Nat.card (Subgroup.centralizer
        ({g} : Set (SpecialLinearGroup.unitary σ : Subgroup (SpecialLinearGroup n F))))
  have h1 := card_centralizer_unitary_mul_le hF g
  have h2 := ncard_unitary_mem_mul_le hF R
  have h3 : {y | y ∈ R ∧ (y.map σ)ᵀ = y}.ncard ≤ q ^ N := by
    calc {y | y ∈ R ∧ (y.map σ)ᵀ = y}.ncard
        = {y | y ∈ Subalgebra.toSubmodule R ∧ (y.map σ)ᵀ = y}.ncard := rfl
      _ ≤ q ^ Module.finrank F (Subalgebra.toSubmodule R) := ncard_herm_le_pow_finrank hF _
      _ ≤ q ^ N := Nat.pow_le_pow_right (by omega) (by
          rw [Subalgebra.finrank_toSubmodule]; exact finrank_centralizer_le hg)
  set U := {x | x ∈ R ∧ x.map σ * xᵀ = 1}.ncard
  set H := {y | y ∈ R ∧ (y.map σ)ᵀ = y}.ncard
  obtain ⟨a, ha⟩ : ∃ a, a = q + 1 - N := ⟨_, rfl⟩
  rw [← ha] at h2
  have h4 : a * Cc ≤ N * q ^ N := by
    have : (q + 1) * (a * Cc) ≤ (q + 1) * (N * q ^ N) :=
      calc (q + 1) * (a * Cc) = a * ((q + 1) * Cc) := by ring
        _ ≤ a * (N * U) := Nat.mul_le_mul_left _ h1
        _ = N * (a * U) := by ring
        _ ≤ N * ((q + 1) * H) := Nat.mul_le_mul_left _ h2
        _ ≤ N * ((q + 1) * q ^ N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
        _ = (q + 1) * (N * q ^ N) := by ring
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hpow : q ^ N = q * q ^ (N - 1) := by rw [← pow_succ']; congr 1; omega
  have h5 : q * Cc ≤ q * (2 * N * q ^ (N - 1)) := by
    have hqa : q ≤ 2 * a := by omega
    calc q * Cc ≤ 2 * a * Cc := Nat.mul_le_mul_right _ hqa
      _ = 2 * (a * Cc) := by ring
      _ ≤ 2 * (N * q ^ N) := Nat.mul_le_mul_left _ h4
      _ = q * (2 * N * q ^ (N - 1)) := by rw [hpow]; ring
  exact Nat.le_of_mul_le_mul_left h5 (by omega)

omit [Fintype n] [DecidableEq n] in
private theorem charpoly_conj' [Fintype n] [DecidableEq n] (h g : SpecialLinearGroup n F) :
    (h * g * h⁻¹).val.charpoly = g.val.charpoly := by
  have e : (h * g * h⁻¹).val = (h * g).val * (h⁻¹).val := rfl
  rw [e, charpoly_mul_comm]
  have e' : (h⁻¹).val * (h * g).val = (h⁻¹ * (h * g)).val := rfl
  rw [e', inv_mul_cancel_left]

/-- **Lemma D for `SU_N(q)`** (as `BDH.card_SL_le`): `|SU| ≤ |C_SU(g)| N^N #tori`. -/
private theorem card_unitary_le_tori [Finite F] (g : SpecialLinearGroup.unitary σ)
    (hg : IsRegSS (g : SpecialLinearGroup n F).val) :
    Nat.card (SpecialLinearGroup.unitary σ : Subgroup (SpecialLinearGroup n F)) ≤
      Nat.card (Subgroup.centralizer
        ({g} : Set (SpecialLinearGroup.unitary σ : Subgroup (SpecialLinearGroup n F)))) *
      (Fintype.card n ^ Fintype.card n *
        (Set.range fun h : (SpecialLinearGroup.unitary σ : Subgroup (SpecialLinearGroup n F)) =>
          Subgroup.centralizer ({h * g * h⁻¹} :
            Set (SpecialLinearGroup.unitary σ : Subgroup (SpecialLinearGroup n F)))).ncard) := by
  classical
  have := Fintype.ofFinite F
  have : Fintype (SpecialLinearGroup.unitary σ : Subgroup (SpecialLinearGroup n F)) :=
    Fintype.ofFinite _
  set N := Fintype.card n
  let Ψ : ↥(SpecialLinearGroup.unitary σ : Subgroup (SpecialLinearGroup n F)) → _ :=
    fun h => h * g * h⁻¹
  let tor : ↥(SpecialLinearGroup.unitary σ : Subgroup (SpecialLinearGroup n F)) →
      Subgroup (SpecialLinearGroup.unitary σ : Subgroup (SpecialLinearGroup n F)) :=
    fun y => Subgroup.centralizer {y}
  let Y := (Finset.univ : Finset
    ↥(SpecialLinearGroup.unitary σ : Subgroup (SpecialLinearGroup n F))).image Ψ
  let T := (Finset.univ : Finset
    ↥(SpecialLinearGroup.unitary σ : Subgroup (SpecialLinearGroup n F))).image
    fun h => tor (h * g * h⁻¹)
  have hT : T.card = (Set.range fun h : (SpecialLinearGroup.unitary σ :
      Subgroup (SpecialLinearGroup n F)) => Subgroup.centralizer ({h * g * h⁻¹} :
        Set (SpecialLinearGroup.unitary σ : Subgroup (SpecialLinearGroup n F)))).ncard := by
    rw [← Set.ncard_coe_finset]
    simp [T, tor, Set.image_univ]
  have hTg : (Finset.univ.filter fun x => x ∈ tor g).card = Nat.card (tor g) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h1 := Finset.card_le_mul_card_image_of_maps_to (s := Finset.univ) (t := Y) (f := Ψ)
    (fun h _ => Finset.mem_image_of_mem Ψ (Finset.mem_univ h)) (Nat.card (tor g)) (by
      intro y hy
      obtain ⟨h₀, -, rfl⟩ := Finset.mem_image.1 hy
      rw [← hTg]
      refine Finset.card_le_card_of_injOn (fun h => h₀⁻¹ * h) ?_ ?_
      · intro h hh
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Ψ] at hh
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, tor,
          Subgroup.mem_centralizer_singleton_iff]
        calc h₀⁻¹ * h * g = h₀⁻¹ * (h * g * h⁻¹) * h := by group
          _ = h₀⁻¹ * (h₀ * g * h₀⁻¹) * h := by rw [hh]
          _ = g * (h₀⁻¹ * h) := by group
      · intro a _ b _ hab
        exact mul_left_cancel hab)
  have h2 := Finset.card_le_mul_card_image_of_maps_to (s := Y) (t := T) (f := fun y => tor y)
    (by
      intro y hy
      obtain ⟨h, -, rfl⟩ := Finset.mem_image.1 hy
      exact Finset.mem_image_of_mem _ (Finset.mem_univ h)) (N ^ N) (by
      intro T' hT'
      obtain ⟨h₁, -, rfl⟩ := Finset.mem_image.1 hT'
      have hg₁ : IsRegSS ((h₁ * g * h₁⁻¹ :
          ↥(SpecialLinearGroup.unitary σ : Subgroup (SpecialLinearGroup n F))) :
          SpecialLinearGroup n F).val := by
        unfold IsRegSS
        rw [show ((h₁ * g * h₁⁻¹ :
            ↥(SpecialLinearGroup.unitary σ : Subgroup (SpecialLinearGroup n F))) :
              SpecialLinearGroup n F) =
          (h₁ : SpecialLinearGroup n F) * g * (h₁ : SpecialLinearGroup n F)⁻¹ from rfl,
          charpoly_conj']
        exact hg
      refine le_trans ?_ (ncard_commute_charpoly_le hg₁ (g : SpecialLinearGroup n F).val.charpoly)
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard_of_injOn
        (fun y : ↥(SpecialLinearGroup.unitary σ : Subgroup (SpecialLinearGroup n F)) =>
          (y : SpecialLinearGroup n F).val) ?_ ?_
      · intro y hy
        simp only [Finset.coe_filter, Y, Finset.mem_image, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq] at hy
        obtain ⟨⟨h, rfl⟩, hy⟩ := hy
        have hmem : Ψ h ∈ tor (h₁ * g * h₁⁻¹) := by
          rw [← hy]; exact Subgroup.mem_centralizer_singleton_iff.2 rfl
        rw [Subgroup.mem_centralizer_singleton_iff] at hmem
        refine ⟨congrArg (fun z :
          ↥(SpecialLinearGroup.unitary σ : Subgroup (SpecialLinearGroup n F)) =>
          (z : SpecialLinearGroup n F).val) hmem, ?_⟩
        exact charpoly_conj' (h : SpecialLinearGroup n F) g
      · intro a _ b _ hab
        exact Subtype.ext (Subtype.ext hab))
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h1
  rw [hT] at h2
  exact h1.trans (Nat.mul_le_mul_left _ h2)

/-- **Lemma 5.1 for `SU_N(q)`**: for `g` regular semisimple and `q ≥ 2N`, there are at least
`q^{N² - N} / (6 N^{N + 1})` distinct tori `C(h g h⁻¹)`, `h ∈ SU_N(q)` (centralisers in
`SU_N(q)`). From `card_unitary_ge`, `card_centralizer_unitary_le` and Lemma D (`|G| ≤ |C(g)|
N^N #tori`, as `BDH.card_SL_le`). -/
theorem card_conjTori_unitary_ge (hF : IsFrobInvolution σ q) (hn : 2 ≤ Fintype.card n)
    (hq : 2 * Fintype.card n ≤ q) (g : SpecialLinearGroup.unitary σ)
    (hg : IsRegSS (g : SpecialLinearGroup n F).val) :
    q ^ (Fintype.card n ^ 2 - Fintype.card n) ≤
      6 * Fintype.card n ^ (Fintype.card n + 1) *
        (Set.range fun h : (SpecialLinearGroup.unitary σ : Subgroup (SpecialLinearGroup n F)) =>
          Subgroup.centralizer ({h * g * h⁻¹} :
            Set (SpecialLinearGroup.unitary σ : Subgroup (SpecialLinearGroup n F)))).ncard := by
  have := hF.finite'
  have hD := card_unitary_le_tori g hg
  have hge := card_unitary_ge hF hn hq
  have hC := card_centralizer_unitary_le hF hn hq g hg
  set N := Fintype.card n
  set T := (Set.range fun h : (SpecialLinearGroup.unitary σ : Subgroup (SpecialLinearGroup n F)) =>
          Subgroup.centralizer ({h * g * h⁻¹} :
            Set (SpecialLinearGroup.unitary σ : Subgroup (SpecialLinearGroup n F)))).ncard
  set S := Nat.card (SpecialLinearGroup.unitary σ : Subgroup (SpecialLinearGroup n F))
  set Cc := Nat.card (Subgroup.centralizer
        ({g} : Set (SpecialLinearGroup.unitary σ : Subgroup (SpecialLinearGroup n F))))
  have hpow : q ^ (N ^ 2 - 1) = q ^ (N - 1) * q ^ (N ^ 2 - N) := by
    rw [← pow_add]; congr 1
    have : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
    omega
  have : q ^ (N - 1) * q ^ (N ^ 2 - N) ≤ q ^ (N - 1) * (6 * N ^ (N + 1) * T) :=
    calc q ^ (N - 1) * q ^ (N ^ 2 - N) = q ^ (N ^ 2 - 1) := hpow.symm
      _ ≤ 3 * S := hge
      _ ≤ 3 * (Cc * (N ^ N * T)) := Nat.mul_le_mul_left _ hD
      _ ≤ 3 * ((2 * N * q ^ (N - 1)) * (N ^ N * T)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hC)
      _ = q ^ (N - 1) * (6 * N ^ (N + 1) * T) := by rw [pow_succ]; ring
  exact Nat.le_of_mul_le_mul_left this (by have := hF.two_le; positivity)

end Counts

end BDH
