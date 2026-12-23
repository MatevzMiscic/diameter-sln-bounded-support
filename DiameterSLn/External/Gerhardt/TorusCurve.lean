import DiameterSLn.External.BoundedRank.DimEst.Star

/-!
# Tori in the closure of a group: Laurent curves (T4) and cyclic closures (T5)

`F` is any field (infinite where needed); no textbook fact is used.

* **T4, Laurent curve lemma** (`laurentCurve_mem_tangentSpace`, `conjDiag_mem_tangentSpace`,
  `conjDiag_mem_tangentSpace'`). A curve with Laurent polynomial coordinates is written
  `γ(t) = c(t, t⁻¹)` with `c : 𝔸² → 𝔸^ι` polynomial. If `γ(t) ∈ \bar S` for infinitely many
  `t ∈ F^×`, then `γ'(1)` lies in the tangent space of `S` at `γ(1)`. In particular, if
  `P · diag(t^{e₁}, …, t^{e_N}) · P⁻¹ ∈ \bar S` for all `t ∈ F^×`, then
  `P · diag(e₁, …, e_N) · P⁻¹ ∈ T₁ S`.
* **T5, closure of a cyclic group** (`conjDiag_mem_zcl_powers`, `conjDiag_mem_zcl_sgSet`). If
  `w = P · diag(b) · P⁻¹` and `e ∈ ℤ^N` is such that `b^m = b^{m'}` implies `e·m = e·m'`
  (`m, m' ∈ ℕ^N`), then the one-parameter torus `t ↦ P · diag(t^e) · P⁻¹` lies in the closure of
  `{w^k : k ∈ ℕ}`. Proof by Dedekind's independence of characters (`linearIndependent_monoidHom`).
* `conjDiag_mem_tangentSpace_sgSet`: both together, for a subgroup `H ≤ SL_N(F)`.

Inverse matrices are given as a pair `P, Q` with `Q * P = 1` (or `P * Q = 1`).
-/

open MvPolynomial Matrix BDH BDH.StarAux

namespace Cited.Gerhardt

namespace TorusCurveAux

variable {F : Type*} [Field F]

/-- `∂ᵢΦ(1, …, 1) = ∑_d Φ_d · dᵢ`. -/
theorem eval_one_pderiv {σ : Type*} (Φ : MvPolynomial σ F) (i : σ) :
    eval (fun _ => (1 : F)) (pderiv i Φ) = ∑ d ∈ Φ.support, Φ.coeff d * (d i : F) := by
  conv_lhs => rw [Φ.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [pderiv_monomial, eval_monomial]
  simp

/-- `Φ(1, …, 1) = ∑_d Φ_d`. -/
theorem eval_one {σ : Type*} (Φ : MvPolynomial σ F) :
    eval (fun _ => (1 : F)) Φ = ∑ d ∈ Φ.support, Φ.coeff d := by
  rw [eval_eq]
  simp

/-- A polynomial `Φ(t, u)` vanishing at `(t, t⁻¹)` for infinitely many `t` satisfies
`∂_tΦ(1,1) = ∂_uΦ(1,1)`: the derivative of the Laurent polynomial `t ↦ Φ(t, t⁻¹)` at `1`
vanishes. -/
theorem hyperbola (Φ : MvPolynomial (Fin 2) F) {A : Set F} (hA : A.Infinite)
    (hA0 : ∀ t ∈ A, t ≠ 0) (hΦ : ∀ t ∈ A, eval ![t, t⁻¹] Φ = 0) :
    eval (fun _ => (1 : F)) (pderiv 0 Φ) = eval (fun _ => (1 : F)) (pderiv 1 Φ) := by
  classical
  set K := Φ.totalDegree
  -- `ψ(t) = t^K Φ(t, t⁻¹)`
  set ψ : Polynomial F := ∑ d ∈ Φ.support, Polynomial.C (Φ.coeff d) *
    Polynomial.X ^ (d 0 + (K - d 1)) with hψdef
  have hle : ∀ d ∈ Φ.support, d 1 ≤ K := fun d hd =>
    (Finsupp.le_degree 1 d).trans (le_totalDegree hd)
  have hψ : ψ = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine hA.mono fun t ht => ?_
    have ht0 := hA0 t ht
    have h := hΦ t ht
    rw [eval_eq'] at h
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    change Polynomial.eval t ψ = 0
    have : Polynomial.eval t ψ = t ^ K * ∑ d ∈ Φ.support, Φ.coeff d * (t ^ d 0 * t⁻¹ ^ d 1) := by
      rw [hψdef, Polynomial.eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have h1 : t ^ K = t ^ (K - d 1) * t ^ d 1 := by
        rw [← pow_add, Nat.sub_add_cancel (hle d hd)]
      rw [h1, pow_add, inv_pow]
      field_simp
    rw [this, h, mul_zero]
  have h0 := congrArg (Polynomial.eval (1 : F)) hψ
  have h1 := congrArg (fun p => Polynomial.eval (1 : F) (Polynomial.derivative p)) hψ
  simp only [hψdef, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, Polynomial.eval_zero,
    map_sum, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.derivative_X_pow, Polynomial.derivative_zero] at h0 h1
  rw [eval_one_pderiv, eval_one_pderiv, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  have : ∑ d ∈ Φ.support, (Φ.coeff d * ((d 0 + (K - d 1) : ℕ) : F)) =
      ∑ d ∈ Φ.support, (Φ.coeff d * (d 0 : F) - Φ.coeff d * (d 1 : F)) +
        (K : F) * ∑ d ∈ Φ.support, Φ.coeff d := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Nat.cast_add, Nat.cast_sub (hle d hd)]
    ring
  rw [this, h0, mul_zero, add_zero] at h1
  exact h1

/-- A polynomial vanishing on `S` vanishes on its Zariski closure. -/
theorem eval_eq_zero_of_mem_zcl {ι : Type*} {S : Set (ι → F)} {x : ι → F} (hx : x ∈ zcl S)
    {f : MvPolynomial ι F} (hf : f ∈ vanishingIdeal F S) : eval x f = 0 := by
  exact hx f hf

/-- The Laurent monomial `t ↦ tᵉ` as the polynomial `t^{e⁺} u^{e⁻}` evaluated at `(t, t⁻¹)`. -/
noncomputable def lmon (e : ℤ) : MvPolynomial (Fin 2) F := X 0 ^ e.toNat * X 1 ^ (-e).toNat

theorem eval_lmon (e : ℤ) {t : F} (ht : t ≠ 0) : eval ![t, t⁻¹] (lmon e) = t ^ e := by
  simp only [lmon, map_mul, map_pow, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  conv_rhs => rw [← Int.toNat_sub_toNat_neg e]
  rw [zpow_sub₀ ht, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]

theorem eval_one_lmon (e : ℤ) : eval (fun _ => (1 : F)) (lmon e) = 1 := by
  simp [lmon]

theorem differential_lmon (e : ℤ) :
    differential (lmon e) (fun _ => (1 : F)) ![1, -1] = (e : F) := by
  rw [differential_apply', Fin.sum_univ_two]
  simp only [lmon, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, map_add, map_mul,
    map_pow, map_nsmul, smul_eq_mul, eval_X, one_pow, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.single_apply]
  simp only [Fin.isValue, zero_ne_one, one_ne_zero, ite_true, ite_false, map_one, map_zero,
    mul_zero, add_zero, zero_add, mul_one, one_mul, nsmul_eq_mul]
  conv_rhs => rw [← Int.toNat_sub_toNat_neg e]
  push_cast
  ring_nf

/-- The curve `t ↦ P · diag(t^{e₁}, …, t^{e_N}) · Q`, as a polynomial map `(t, u) ↦ P ·
diag(t^{eᵢ⁺} u^{eᵢ⁻}) · Q` to be evaluated at `(t, t⁻¹)`. -/
noncomputable def diagCurve {n : Type*} [Fintype n] (P Q : Matrix n n F) (e : n → ℤ) :
    PolyMap F (Fin 2) (n × n) := fun q => ∑ i, C (P q.1 i * Q i q.2) * lmon (e i)

theorem diagCurve_eval {n : Type*} [Fintype n] [DecidableEq n] (P Q : Matrix n n F)
    (e : n → ℤ) {t : F} (ht : t ≠ 0) :
    (diagCurve P Q e).eval ![t, t⁻¹] = matPt (P * diagonal (fun i => t ^ e i) * Q) := by
  funext q
  simp only [PolyMap.eval, diagCurve, map_sum, map_mul, eval_C, eval_lmon _ ht, matPt]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem diagCurve_eval_one {n : Type*} [Fintype n] (P Q : Matrix n n F)
    (e : n → ℤ) : (diagCurve P Q e).eval (fun _ => 1) = matPt (P * Q) := by
  funext q
  simp [PolyMap.eval, diagCurve, eval_one_lmon, matPt, Matrix.mul_apply]

theorem diagCurve_differential {n : Type*} [Fintype n] [DecidableEq n] (P Q : Matrix n n F)
    (e : n → ℤ) :
    (fun q => differential (diagCurve P Q e q) (fun _ => 1) ![1, -1]) =
      matPt (P * diagonal (fun i => (e i : F)) * Q) := by
  funext q
  simp only [diagCurve, differential_sum', matPt]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : differential (C (P q.1 i * Q i q.2) * lmon (e i)) (fun _ => (1 : F)) ![1, -1] =
      P q.1 i * Q i q.2 * differential (lmon (e i)) (fun _ => (1 : F)) ![1, -1] := by
    simp only [differential_apply', Derivation.leibniz, derivation_C, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, eval_C, mul_zero, add_zero]
    ring
  rw [this, differential_lmon]
  ring

/-- The polynomial map `x ↦ P · diag(x) · Q`. -/
noncomputable def diagMap {n : Type*} [Fintype n] (P Q : Matrix n n F) : PolyMap F n (n × n) :=
  fun q => ∑ i, C (P q.1 i * Q i q.2) * X i

theorem diagMap_eval {n : Type*} [Fintype n] [DecidableEq n] (P Q : Matrix n n F) (x : n → F) :
    (diagMap P Q).eval x = matPt (P * diagonal x * Q) := by
  funext q
  simp only [PolyMap.eval, diagMap, map_sum, map_mul, eval_C, eval_X, matPt]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem conj_pow {n : Type*} [Fintype n] [DecidableEq n] {P Q : Matrix n n F} (hQP : Q * P = 1)
    (M : Matrix n n F) (k : ℕ) : (P * M * Q) ^ k = P * M ^ k * Q := by
  induction k with
  | zero => simpa using (mul_eq_one_comm.1 hQP).symm
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q P, hQP, Matrix.one_mul]

theorem prod_zpow_eq {α : Type*} (s : Finset α) {t : F} (ht : t ≠ 0) (a : α → ℤ) :
    ∏ i ∈ s, t ^ a i = t ^ ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add₀ ht]

end TorusCurveAux

open TorusCurveAux

variable {F : Type*} [Field F]

/-- **Laurent curve lemma (T4, general form).** Let `S ⊆ 𝔸^ι` and let `c : 𝔸² → 𝔸^ι` be a
polynomial map, so that `γ(t) = c(t, t⁻¹)` is a curve with Laurent polynomial coordinates (every
such curve has this form). If `γ(t) ∈ \bar S` for all `t` in an infinite set `A ⊆ F^×`, then the
velocity `γ'(1) = (∂_t c - ∂_u c)(1, 1)`, i.e. the differential of `c` at `(1, 1)` applied to
`(1, -1)`, lies in the tangent space of `S` at `γ(1) = c(1, 1)`.

*Proof.* For `f ∈ I(S)`, `Φ = f ∘ c` vanishes at `(t, t⁻¹)` for `t ∈ A`; then `t^K Φ(t, t⁻¹)`
(`K = deg Φ`) is a polynomial with infinitely many roots, hence `0`, and its derivative at `1`
gives `∂_tΦ(1,1) = ∂_uΦ(1,1)`. The chain rule turns this into `df_{γ(1)}(γ'(1)) = 0`. -/
theorem laurentCurve_mem_tangentSpace {ι : Type*} [Fintype ι] {S : Set (ι → F)}
    (c : PolyMap F (Fin 2) ι) {A : Set F} (hA : A.Infinite) (hA0 : ∀ t ∈ A, t ≠ 0)
    (hc : ∀ t ∈ A, c.eval ![t, t⁻¹] ∈ zcl S) :
    (fun j => differential (c j) (fun _ => 1) ![1, -1]) ∈
      tangentSpace S (c.eval (fun _ => 1)) := by
  simp only [tangentSpace, Submodule.mem_iInf, LinearMap.mem_ker]
  intro f hf
  rw [← differential_bind₁', differential_apply', Fin.sum_univ_two]
  have h := hyperbola (bind₁ c f) hA hA0 fun t ht => by
    rw [eval_bind₁']
    exact eval_eq_zero_of_mem_zcl (hc t ht) hf
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_neg, h]
  ring

/-- **Laurent curve lemma for conjugated diagonal tori (T4).** Let `P Q` be mutually inverse
matrices and `e ∈ ℤ^N`. If `P · diag(t^{e₁}, …, t^{e_N}) · Q ∈ \bar S` for all `t` in an
infinite set `A ⊆ F^×`, then `P · diag(e₁, …, e_N) · Q` lies in the tangent space of `S` at
`1`. (for `S = sgSet H` this is the Lie algebra `L` of `\bar H`.) -/
theorem conjDiag_mem_tangentSpace {n : Type*} [Fintype n] [DecidableEq n]
    {S : Set (n × n → F)} (P Q : Matrix n n F) (hPQ : P * Q = 1) (e : n → ℤ) {A : Set F}
    (hA : A.Infinite) (hA0 : ∀ t ∈ A, t ≠ 0)
    (h : ∀ t ∈ A, matPt (P * diagonal (fun i => t ^ e i) * Q) ∈ zcl S) :
    matPt (P * diagonal (fun i => (e i : F)) * Q) ∈ tangentSpace S (matPt (1 : Matrix n n F)) := by
  have := laurentCurve_mem_tangentSpace (S := S) (diagCurve P Q e) hA hA0 fun t ht => by
    rw [diagCurve_eval P Q e (hA0 t ht)]
    exact h t ht
  rwa [diagCurve_differential, diagCurve_eval_one, hPQ] at this

/-- T4 for the whole torus: if `P · diag(t^{e₁}, …, t^{e_N}) · Q ∈ \bar S` for every `t ∈ F^×`
(`F` infinite), then `P · diag(e) · Q ∈ T₁ S`. -/
theorem conjDiag_mem_tangentSpace' [Infinite F] {n : Type*} [Fintype n] [DecidableEq n]
    {S : Set (n × n → F)} (P Q : Matrix n n F) (hPQ : P * Q = 1) (e : n → ℤ)
    (h : ∀ t : F, t ≠ 0 → matPt (P * diagonal (fun i => t ^ e i) * Q) ∈ zcl S) :
    matPt (P * diagonal (fun i => (e i : F)) * Q) ∈ tangentSpace S (matPt (1 : Matrix n n F)) :=
  conjDiag_mem_tangentSpace P Q hPQ e (A := {t | t ≠ 0})
    ((Set.finite_singleton (0 : F)).infinite_compl.mono fun _ ht => ht) (fun _ ht => ht)
    fun t ht => h t ht

/-- **Closure of a cyclic group (T5).** Let `w = P · diag(b₁, …, b_N) · Q` with `Q P = 1`, and let
`e ∈ ℤ^N` be such that for all `m, m' ∈ ℕ^N`, `b^m = b^{m'}` implies `e·m = e·m'`
(`b^m = ∏ bᵢ^{mᵢ}`). Then `P · diag(t^{e₁}, …, t^{e_N}) · Q` lies in the Zariski closure of
`{w^k : k ∈ ℕ}` for every `t ∈ F^×`.

*Proof.* For `f` vanishing on all `w^k`, write `g(x) = f(P diag(x) Q) = ∑_m c_m x^m`. Since
`w^k = P diag(b^k) Q`, `∑_m c_m (b^m)^k = 0` for all `k`; grouping by the value `β = b^m`
and using the linear independence of the characters `k ↦ β^k` of `ℕ` (Dedekind,
`linearIndependent_monoidHom`) gives `∑_{b^m = β} c_m = 0` for every `β`. On each class
`{b^m = β}` the exponent `e·m` is constant, so `g(t^e) = ∑_m c_m t^{e·m} = 0`. -/
theorem conjDiag_mem_zcl_powers {n : Type*} [Fintype n] [DecidableEq n] (P Q : Matrix n n F)
    (hQP : Q * P = 1) (b : n → F) (e : n → ℤ)
    (hsep : ∀ m m' : n → ℕ, ∏ i, b i ^ m i = ∏ i, b i ^ m' i →
      ∑ i, e i * (m i : ℤ) = ∑ i, e i * (m' i : ℤ))
    {t : F} (ht : t ≠ 0) :
    matPt (P * diagonal (fun i => t ^ e i) * Q) ∈
      zcl {x | ∃ k : ℕ, x = matPt ((P * diagonal b * Q) ^ k)} := by
  classical
  intro f hf
  change eval _ f = 0
  set g := bind₁ (diagMap P Q) f
  have hk : ∀ k : ℕ, eval (fun i => b i ^ k) g = 0 := fun k => by
    rw [eval_bind₁', diagMap_eval]
    refine mem_vanishingIdeal'.1 hf _ ⟨k, ?_⟩
    rw [conj_pow hQP, diagonal_pow]
    rfl
  rw [← diagMap_eval, ← eval_bind₁']
  set s := g.support
  let β : (n →₀ ℕ) → F := fun d => ∏ i, b i ^ d i
  let σ : (n →₀ ℕ) → ℤ := fun d => ∑ i, e i * (d i : ℤ)
  have hk' : ∀ k : ℕ, ∑ d ∈ s, g.coeff d * β d ^ k = 0 := fun k => by
    rw [← hk k, eval_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [β, ← Finset.prod_pow, ← pow_mul, mul_comm k]
  have hg : eval (fun i => t ^ e i) g = ∑ d ∈ s, g.coeff d * t ^ σ d := by
    rw [eval_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [σ, ← prod_zpow_eq _ ht, ← zpow_natCast, ← _root_.zpow_mul]
  rw [hg]
  set T := s.image β
  have hmaps : ∀ d ∈ s, β d ∈ T := fun d hd => Finset.mem_image_of_mem β hd
  let a : F → F := fun γ => ∑ d ∈ s with β d = γ, g.coeff d
  -- Dedekind
  have ha : ∀ γ ∈ T, a γ = 0 := by
    have hli := (linearIndependent_monoidHom (Multiplicative ℕ) F).comp (powersHom F)
      (powersHom F).injective
    refine linearIndependent_iff'.1 hli T a ?_
    funext k
    simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, powersHom_apply,
      smul_eq_mul, Pi.zero_apply]
    rw [← hk' (Multiplicative.toAdd k), ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [(Finset.mem_filter.1 hd).2]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_eq_zero fun γ hγ => ?_
  obtain ⟨d₀, -, hd₀⟩ := Finset.mem_image.1 hγ
  have : ∑ d ∈ s with β d = γ, g.coeff d * t ^ σ d = a γ * t ^ σ d₀ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hσ : σ d = σ d₀ := hsep (⇑d) (⇑d₀) ((Finset.mem_filter.1 hd).2.trans hd₀.symm)
    rw [hσ]
  rw [this, ha γ hγ, zero_mul]

/-- T5 for a subgroup: if `g ∈ H ≤ SL_N(F)` equals `P · diag(b) · Q` (`Q P = 1`) and `e`
satisfies the separation hypothesis of `conjDiag_mem_zcl_powers`, then
`P · diag(t^e) · Q ∈ \bar H` for every `t ∈ F^×`. -/
theorem conjDiag_mem_zcl_sgSet {n : Type*} [Fintype n] [DecidableEq n]
    (H : Subgroup (Matrix.SpecialLinearGroup n F)) {g : Matrix.SpecialLinearGroup n F} (hg : g ∈ H)
    (P Q : Matrix n n F) (hQP : Q * P = 1) (b : n → F)
    (hgb : (g : Matrix n n F) = P * diagonal b * Q)
    (e : n → ℤ)
    (hsep : ∀ m m' : n → ℕ, ∏ i, b i ^ m i = ∏ i, b i ^ m' i →
      ∑ i, e i * (m i : ℤ) = ∑ i, e i * (m' i : ℤ))
    {t : F} (ht : t ≠ 0) :
    matPt (P * diagonal (fun i => t ^ e i) * Q) ∈ zcl (sgSet H) := by
  refine zcl_mono ?_ (conjDiag_mem_zcl_powers P Q hQP b e hsep ht)
  rintro x ⟨k, rfl⟩
  have hpow : (g : Matrix n n F) ^ k = ((g ^ k : Matrix.SpecialLinearGroup n F) : Matrix n n F) :=
    (Matrix.SpecialLinearGroup.coe_pow g k).symm
  rw [← hgb, hpow, matPt_mem_sgSet_iff]
  exact pow_mem hg k

/-- T4 + T5: under the hypotheses of `conjDiag_mem_zcl_sgSet` (`F` infinite), the vector
`P · diag(e₁, …, e_N) · Q` lies in the Lie algebra `T₁ \bar H` of the closure of `H`. -/
theorem conjDiag_mem_tangentSpace_sgSet [Infinite F] {n : Type*} [Fintype n] [DecidableEq n]
    (H : Subgroup (Matrix.SpecialLinearGroup n F)) {g : Matrix.SpecialLinearGroup n F} (hg : g ∈ H)
    (P Q : Matrix n n F) (hQP : Q * P = 1) (b : n → F)
    (hgb : (g : Matrix n n F) = P * diagonal b * Q)
    (e : n → ℤ)
    (hsep : ∀ m m' : n → ℕ, ∏ i, b i ^ m i = ∏ i, b i ^ m' i →
      ∑ i, e i * (m i : ℤ) = ∑ i, e i * (m' i : ℤ)) :
    matPt (P * diagonal (fun i => (e i : F)) * Q) ∈
      tangentSpace (sgSet H) (matPt (1 : Matrix n n F)) :=
  conjDiag_mem_tangentSpace' P Q (mul_eq_one_comm.1 hQP) e fun _ ht =>
    conjDiag_mem_zcl_sgSet H hg P Q hQP b hgb e hsep ht

end Cited.Gerhardt
