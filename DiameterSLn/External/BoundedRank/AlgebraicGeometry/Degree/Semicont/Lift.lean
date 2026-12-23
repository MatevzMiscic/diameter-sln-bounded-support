import Mathlib

/-!
# LIFT: points over a generic point of the base

Setting: `K` algebraically closed, `R` an integrally closed domain and `A ⊇ R` a domain, both
`K`-algebras; `r ≠ 0` in `A` integral over `R` with every `r ^ m x` integral (Zariski's main
theorem provides such `r`; `r = 1` if `A` is integral over `R`). Points are `K`-algebra maps
to `K`.

* `BDH.exists_lift`: there is `a ≠ 0` in `R` such that over every point `χ` of `R` with
  `χ a ≠ 0`, each root `t` of `χ(minpoly R θ)` (`θ` integral) is `ψ θ` for a point `ψ` of `A`
  over `χ`, and every point `ψ` over `χ` has `ψ r ≠ 0`.
* `BDH.exists_finset_card_eq_natDegree`: if moreover `minpoly R θ` is separable over `Frac R`,
  then over a generic `χ` there are `natDegree (minpoly R θ)` distinct points of `A`.
* `BDH.finite_values`: over such `χ`, each element of `A` takes finitely many values.
* `BDH.exists_pow_separable`: some `θ ^ (q ^ n)` has minimal polynomial separable over `Frac R`.

Ingredients: lying over in `R[θ] = R[T]/(minpoly R θ)` (`minpoly.equivAdjoin`,
`Ideal.exists_ideal_over_maximal_of_isIntegral`), residue fields `= K` for integral extensions
(`IsAlgClosed.ringHom_bijective_of_isIntegral`), the isomorphism `B[1/r] ≅ A[1/r]` for the
integral closure `B` (`Localization.awayMap`), separable contractions
(`Irreducible.hasSeparableContraction`).
-/

open Polynomial

namespace BDH

section ConstCoeff

variable {R B L : Type*} [CommRing R] [Nontrivial R] [CommRing B] [IsDomain B] [Algebra R B]
  [CommRing L]

/-- A nonzero integral element `r` of a domain has a "norm-like" nonzero `a ∈ R`: every ring map
that does not kill `a` does not kill `r`. (`a` is the constant coefficient of an integral equation
of `r` with the powers of `T` removed.) -/
theorem exists_ne_zero_map_ne_zero_of_isIntegral {r : B} (hr0 : r ≠ 0) (hr : IsIntegral R r) :
    ∃ a : R, a ≠ 0 ∧ ∀ f : B →+* L, f (algebraMap R B a) ≠ 0 → f r ≠ 0 := by
  obtain ⟨p, hpm, hp⟩ := hr
  obtain ⟨q, hpq, hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hpm.ne_zero 0
  refine ⟨q.coeff 0, fun h => hq (by simpa [X_dvd_iff] using h), fun f hfa hfr => hfa ?_⟩
  have hq0 : q.eval₂ (algebraMap R B) r = 0 := by
    rw [hpq, eval₂_mul, eval₂_pow] at hp
    simpa [hr0] using hp
  have h1 := congrArg f hq0
  rw [hom_eval₂, hfr, eval₂_at_zero] at h1
  simpa only [RingHom.comp_apply, map_zero] using h1

end ConstCoeff

section Extend

variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A] [Field L]

/-- **Extension through the localisation.** If `r` is integral and `r ^ m x` is integral for every
`x` (for some `m` depending on `x`), every ring map `B → L` on the integral closure `B` of `R` in
`A` that does not kill `r` extends to `A`. -/
theorem exists_ringHom_extend {r : A} (hr : IsIntegral R r)
    (hloc : ∀ x : A, ∃ m : ℕ, IsIntegral R (r ^ m * x)) (ev : integralClosure R A →+* L)
    (hev : ev ⟨r, hr⟩ ≠ 0) :
    ∃ ψ : A →+* L, ∀ b : integralClosure R A, ψ b = ev b := by
  let rB : integralClosure R A := ⟨r, hr⟩
  have hinj : Function.Injective (Localization.awayMap (integralClosure R A).val.toRingHom rB) :=
    IsLocalization.map_injective_of_injective _ _ _ Subtype.val_injective
  have hsurj : Function.Surjective
      (Localization.awayMap (integralClosure R A).val.toRingHom rB) := by
    rw [Localization.awayMap_surjective_iff]
    intro a
    obtain ⟨m, hm⟩ := hloc a
    exact ⟨⟨r ^ m * a, hm⟩, m, rfl⟩
  let e : Localization.Away rB ≃+* Localization.Away r := RingEquiv.ofBijective _ ⟨hinj, hsurj⟩
  let lift : Localization.Away rB →+* L :=
    IsLocalization.Away.lift rB (g := ev) (IsUnit.mk0 _ hev)
  refine ⟨lift.comp (e.symm.toRingHom.comp (algebraMap A (Localization.Away r))), fun b => ?_⟩
  have h1 : e (algebraMap _ (Localization.Away rB) b) = algebraMap A (Localization.Away r) b := by
    change Localization.awayMap _ rB _ = _
    exact IsLocalization.map_eq (M := Submonoid.powers rB) (S := Localization.Away rB)
      (T := Submonoid.powers r) (Q := Localization.Away r) _ b
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe]
  rw [← h1]
  simp only [RingHom.coe_coe, RingEquiv.symm_apply_apply]
  exact IsLocalization.lift_eq _ _

end Extend

section Residue

variable {K R B : Type*} [Field K] [IsAlgClosed K] [CommRing R] [Algebra K R] [CommRing B]
  [Algebra R B] [Algebra.IsIntegral R B]

/-- **Residue fields over a `K`-point.** If `B` is integral over `R`, `χ : R → K` a `K`-point and
`Q` a maximal ideal of `B` containing the image of `ker χ`, then `B / Q = K`: there is a ring map
`B → K` extending `χ` and killing `Q`. -/
theorem exists_ringHom_of_isMaximal (χ : R →ₐ[K] K) (Q : Ideal B) [Q.IsMaximal]
    (hQ : ∀ s, χ s = 0 → algebraMap R B s ∈ Q) :
    ∃ ev : B →+* K, (∀ s, ev (algebraMap R B s) = χ s) ∧ ∀ b ∈ Q, ev b = 0 := by
  let f : K →+* B ⧸ Q := (Ideal.Quotient.mk Q).comp ((algebraMap R B).comp (algebraMap K R))
  have hfχ : ∀ s, f (χ s) = Ideal.Quotient.mk Q (algebraMap R B s) := by
    intro s
    simp only [f, RingHom.comp_apply]
    rw [Ideal.Quotient.eq, ← map_sub]
    apply hQ
    simp
  have hfχ' : f.comp χ.toRingHom = (Ideal.Quotient.mk Q).comp (algebraMap R B) :=
    RingHom.ext hfχ
  have hint : f.IsIntegral := by
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨p, hpm, hp⟩ := Algebra.IsIntegral.isIntegral (R := R) b
    refine ⟨p.map χ.toRingHom, hpm.map _, ?_⟩
    rw [eval₂_map, hfχ', ← hom_eval₂, hp, map_zero]
  let e := RingEquiv.ofBijective f (IsAlgClosed.ringHom_bijective_of_isIntegral f hint)
  refine ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk Q), fun s => ?_, fun b hb => ?_⟩
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← hfχ s]
    exact e.symm_apply_apply _
  · simp [Ideal.Quotient.eq_zero_iff_mem.2 hb]

end Residue

section RootIdeal

variable {K R B : Type*} [Field K] [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra K R]
  [CommRing B] [IsDomain B] [Algebra R B] [Module.IsTorsionFree R B] [Algebra.IsIntegral R B]

/-- **Lying over a root.** If `B` is integral over the integrally closed domain `R`, `θ ∈ B`,
`χ : R → K` a `K`-point and `t` a root of `minpoly R θ` specialised at `χ`, there is a maximal
ideal of `B` containing `ker χ` and `θ - t`. (`R[θ] = R[T]/(minpoly R θ)` has the maximal ideal
`(ker χ, T - t)`; lie over it.) -/
theorem exists_isMaximal_of_root (χ : R →ₐ[K] K) (θ : B) {t : K}
    (ht : (minpoly R θ).eval₂ χ.toRingHom t = 0) :
    ∃ Q : Ideal B, Q.IsMaximal ∧ (∀ s, χ s = 0 → algebraMap R B s ∈ Q) ∧
      θ - algebraMap R B (algebraMap K R t) ∈ Q := by
  have hθ : IsIntegral R θ := Algebra.IsIntegral.isIntegral θ
  let C := Algebra.adjoin R ({θ} : Set B)
  let e := minpoly.equivAdjoin hθ
  let φ : C →+* K := (AdjoinRoot.lift χ.toRingHom t ht).comp (e.symm : C →+* AdjoinRoot _)
  have hφR : ∀ s, φ (algebraMap R C s) = χ s := by
    intro s
    change AdjoinRoot.lift χ.toRingHom t ht (e.symm (algebraMap R C s)) = χ s
    rw [AlgEquiv.commutes]
    exact AdjoinRoot.lift_of _
  have hθC : e (AdjoinRoot.root (minpoly R θ)) = ⟨θ, Algebra.self_mem_adjoin_singleton R θ⟩ :=
    Subtype.ext (by
      simp only [e, minpoly.equivAdjoin]
      exact AdjoinRoot.Minpoly.coe_toAdjoin_mk_X)
  have hφθ : φ ⟨θ, Algebra.self_mem_adjoin_singleton R θ⟩ = t := by
    change AdjoinRoot.lift χ.toRingHom t ht (e.symm _) = t
    rw [← hθC, AlgEquiv.symm_apply_apply]
    exact AdjoinRoot.lift_root _
  have hsurj : Function.Surjective φ := fun k =>
    ⟨algebraMap R C (algebraMap K R k), by rw [hφR]; simp⟩
  have hmax : (RingHom.ker φ).IsMaximal := RingHom.ker_isMaximal_of_surjective φ hsurj
  have : Algebra.IsIntegral C B := Algebra.IsIntegral.tower_top R
  obtain ⟨Q, hQmax, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := B) (RingHom.ker φ)
    (by
      intro c hc
      rw [RingHom.mem_ker] at hc
      have : c = 0 := Subtype.ext (by simpa using hc)
      simp [this])
  have hmem : ∀ c : C, φ c = 0 → (c : B) ∈ Q := by
    intro c hc
    have : c ∈ Q.under C := by rw [hQ]; exact hc
    exact this
  refine ⟨Q, hQmax, fun s hs => ?_, ?_⟩
  · have := hmem (algebraMap R C s) (by rw [hφR, hs])
    simpa using this
  · have := hmem (⟨θ, Algebra.self_mem_adjoin_singleton R θ⟩ - algebraMap R C (algebraMap K R t))
      (by rw [map_sub, hφθ, hφR]; simp)
    simpa using this

end RootIdeal

section Lift

variable {K R A : Type*} [Field K] [IsAlgClosed K] [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  [Algebra K R] [CommRing A] [IsDomain A] [Algebra K A] [Algebra R A] [IsScalarTower K R A]
  [FaithfulSMul R A]

/-- **LIFT.** Let `R` be an integrally closed domain and `A ⊇ R` a domain, both `K`-algebras, and
let `r ≠ 0` be integral over `R` with `r ^ m x` integral for all `x ∈ A` (`m` depending on `x`;
`r = 1` if `A` is integral over `R`). There is `a ≠ 0` in `R` such that over every `K`-point `χ`
of `R` with `χ a ≠ 0`:
* every root `t` of the specialisation `χ(minpoly R θ)`, for `θ ∈ A` integral over `R`, is the
  value `ψ θ` of a `K`-point `ψ` of `A` over `χ`;
* every point `ψ` of `A` over `χ` satisfies `ψ r ≠ 0`. -/
theorem exists_lift {r : A} (hr0 : r ≠ 0) (hr : IsIntegral R r)
    (hloc : ∀ x : A, ∃ m : ℕ, IsIntegral R (r ^ m * x)) :
    ∃ a : R, a ≠ 0 ∧ ∀ χ : R →ₐ[K] K, χ a ≠ 0 →
      (∀ θ : A, IsIntegral R θ → ∀ t : K, (minpoly R θ).eval₂ χ.toRingHom t = 0 →
        ∃ ψ : A →ₐ[K] K, (∀ s, ψ (algebraMap R A s) = χ s) ∧ ψ θ = t) ∧
      (∀ ψ : A →+* K, (∀ s, ψ (algebraMap R A s) = χ s) → ψ r ≠ 0) := by
  let B := integralClosure R A
  let rB : B := ⟨r, hr⟩
  have hrB0 : rB ≠ 0 := fun h => hr0 (congrArg Subtype.val h)
  obtain ⟨a, ha0, ha⟩ := exists_ne_zero_map_ne_zero_of_isIntegral (L := K) hrB0
    (Algebra.IsIntegral.isIntegral (R := R) rB)
  refine ⟨a, ha0, fun χ hχa => ⟨fun θ hθ t ht => ?_, fun ψ hψ => ?_⟩⟩
  · have : Module.IsTorsionFree R B :=
      Function.Injective.moduleIsTorsionFree (B.val.toLinearMap) Subtype.val_injective
        (fun s m => map_smul _ s m)
    let θB : B := ⟨θ, hθ⟩
    have hmin : minpoly R θB = minpoly R θ :=
      (minpoly.algHom_eq B.val Subtype.val_injective θB).symm
    obtain ⟨Q, hQmax, hQ, hθQ⟩ := exists_isMaximal_of_root χ θB (t := t) (by rwa [hmin])
    obtain ⟨ev, hevR, hevQ⟩ := exists_ringHom_of_isMaximal χ Q hQ
    have hevr : ev rB ≠ 0 := ha ev (by rw [hevR]; exact hχa)
    obtain ⟨ψ₀, hψ₀⟩ := exists_ringHom_extend hr hloc ev hevr
    have hψ₀R : ∀ s, ψ₀ (algebraMap R A s) = χ s := fun s => by
      rw [← hevR s]; exact hψ₀ (algebraMap R B s)
    refine ⟨{ ψ₀ with commutes' := fun k => ?_ }, hψ₀R, ?_⟩
    · change ψ₀ (algebraMap K A k) = k
      rw [IsScalarTower.algebraMap_apply K R A, hψ₀R]
      simp
    · change ψ₀ θB = t
      rw [hψ₀ θB]
      have := hevQ _ hθQ
      rw [map_sub, sub_eq_zero, hevR] at this
      simpa using this
  · exact ha (ψ.comp B.val.toRingHom) (by simpa using hψ a ▸ hχa)

end Lift

section Separable

variable {R : Type*} [CommRing R] [IsDomain R]

/-- **Clearing denominators in a Bézout identity.** If `g` is separable over the fraction field,
then `d ∈ (g, g')` for some `d ≠ 0` in `R`. -/
theorem exists_ne_zero_of_separable_map {g : R[X]}
    (hg : (g.map (algebraMap R (FractionRing R))).Separable) :
    ∃ d : R, d ≠ 0 ∧ ∃ U V : R[X], U * g + V * derivative g = C d := by
  obtain ⟨u, v, huv⟩ := hg
  obtain ⟨b₁, hb₁, hU⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) u
  obtain ⟨b₂, hb₂, hV⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) v
  refine ⟨b₁ * b₂, mul_ne_zero (nonZeroDivisors.ne_zero hb₁) (nonZeroDivisors.ne_zero hb₂),
    C b₂ * IsLocalization.integerNormalization (nonZeroDivisors R) u,
    C b₁ * IsLocalization.integerNormalization (nonZeroDivisors R) v, ?_⟩
  apply Polynomial.map_injective _ (IsFractionRing.injective R (FractionRing R))
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hU, hV,
    ← derivative_map, Algebra.smul_def, Polynomial.algebraMap_apply, map_mul]
  linear_combination (C (algebraMap R (FractionRing R) b₁) *
    C (algebraMap R (FractionRing R) b₂)) * huv

omit [IsDomain R] in
/-- A Bézout identity `U g + V g' = d` specialises to separability where `d` does not vanish. -/
theorem separable_map_of_eq {g U V : R[X]} {d : R} (h : U * g + V * derivative g = C d)
    {L : Type*} [Field L] (χ : R →+* L) (hd : χ d ≠ 0) : (g.map χ).Separable := by
  refine ⟨C (χ d)⁻¹ * U.map χ, C (χ d)⁻¹ * V.map χ, ?_⟩
  have h1 := congrArg (Polynomial.map χ) h
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at h1
  rw [derivative_map]
  calc C (χ d)⁻¹ * map χ U * map χ g + C (χ d)⁻¹ * map χ V * map χ (derivative g)
      = C (χ d)⁻¹ * (map χ U * map χ g + map χ V * map χ (derivative g)) := by ring
    _ = 1 := by rw [h1, ← C_mul, inv_mul_cancel₀ hd, C_1]

/-- **A power with separable minimal polynomial.** If `θ` is integral over the integrally closed
domain `R ⊇ K` inside a domain `A ⊇ R`, then some `θ ^ (q ^ n)` (`q` the exponential characteristic
of `K`) has a minimal polynomial over `R` that is separable over the fraction field of `R`. -/
theorem exists_pow_separable (K : Type*) [Field K] [IsIntegrallyClosed R] [Algebra K R]
    {A : Type*} [CommRing A] [IsDomain A] [Algebra R A] [FaithfulSMul R A] {θ : A}
    (hθ : IsIntegral R θ) :
    ∃ n : ℕ, ((minpoly R (θ ^ ringExpChar K ^ n)).map
      (algebraMap R (FractionRing R))).Separable := by
  let F := FractionRing R
  let L := FractionRing A
  have hinjRL : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R A L]
    exact (IsFractionRing.injective A L).comp (FaithfulSMul.algebraMap_injective R A)
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).mpr hinjRL
  let : Algebra F L := FractionRing.liftAlgebra R L
  have hθL : IsIntegral F (algebraMap A L θ) :=
    ((hθ.map (IsScalarTower.toAlgHom R A L)).tower_top : _)
  have : ExpChar F (ringExpChar K) :=
    expChar_of_injective_ringHom (f := (algebraMap R F).comp (algebraMap K R))
      (RingHom.injective _) _
  obtain ⟨g, hgsep, n, hgf⟩ := (minpoly.irreducible hθL).hasSeparableContraction (ringExpChar K)
  refine ⟨n, ?_⟩
  have hθ' : IsIntegral R (θ ^ ringExpChar K ^ n) := hθ.pow _
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions F L hθ']
  refine hgsep.of_dvd (minpoly.dvd F _ ?_)
  rw [map_pow, ← expand_aeval, hgf, minpoly.aeval]

end Separable

section Count

variable {K R A : Type*} [Field K] [IsAlgClosed K] [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  [Algebra K R] [CommRing A] [IsDomain A] [Algebra K A] [Algebra R A] [IsScalarTower K R A]
  [FaithfulSMul R A]

/-- **LIFT, counting form.** In the setting of `exists_lift`, if `θ ∈ A` is integral over `R` and
its minimal polynomial is separable over the fraction field of `R`, then over a generic `K`-point
`χ` of `R` (outside the zeros of some `h ≠ 0`) there are at least `natDegree (minpoly R θ)`
distinct `K`-points of `A`. -/
theorem exists_finset_card_eq_natDegree {r : A} (hr0 : r ≠ 0) (hr : IsIntegral R r)
    (hloc : ∀ x : A, ∃ m : ℕ, IsIntegral R (r ^ m * x)) {θ : A} (hθ : IsIntegral R θ)
    (hsep : ((minpoly R θ).map (algebraMap R (FractionRing R))).Separable) :
    ∃ h : R, h ≠ 0 ∧ ∀ χ : R →ₐ[K] K, χ h ≠ 0 →
      ∃ S : Finset (A →ₐ[K] K), S.card = (minpoly R θ).natDegree ∧
        ∀ ψ ∈ S, ∀ s, ψ (algebraMap R A s) = χ s := by
  classical
  obtain ⟨a, ha0, ha⟩ := exists_lift (K := K) hr0 hr hloc
  obtain ⟨d, hd0, U, V, hUV⟩ := exists_ne_zero_of_separable_map hsep
  refine ⟨a * d, mul_ne_zero ha0 hd0, fun χ hχ => ?_⟩
  rw [map_mul] at hχ
  have hsepχ := separable_map_of_eq hUV χ.toRingHom (right_ne_zero_of_mul hχ)
  set T := ((minpoly R θ).map χ.toRingHom).roots.toFinset
  have hT : T.card = (minpoly R θ).natDegree := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsepχ), IsAlgClosed.card_roots_eq_natDegree,
      (minpoly.monic hθ).natDegree_map]
  have key : ∀ t : K, t ∈ T → ∃ ψ : A →ₐ[K] K, (∀ s, ψ (algebraMap R A s) = χ s) ∧ ψ θ = t := by
    intro t ht
    have ht' : (minpoly R θ).eval₂ χ.toRingHom t = 0 := by
      rw [Multiset.mem_toFinset, mem_roots (hsepχ.ne_zero), IsRoot, eval_map] at ht
      exact ht
    exact (ha χ (left_ne_zero_of_mul hχ)).1 θ hθ t ht'
  rcases T.eq_empty_or_nonempty with hTe | ⟨t₀, ht₀⟩
  · exact ⟨∅, by rw [← hT, hTe]; rfl, by simp⟩
  have : Nonempty (A →ₐ[K] K) := ⟨(key t₀ ht₀).choose⟩
  choose! Ψ hΨ using key
  refine ⟨T.image Ψ, ?_, fun ψ hψ => ?_⟩
  · rw [Finset.card_image_of_injOn, hT]
    intro t₁ h₁ t₂ h₂ h
    rw [← (hΨ t₁ h₁).2, ← (hΨ t₂ h₂).2]
    exact congrArg (fun ψ : A →ₐ[K] K => ψ θ) h
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hψ
    exact (hΨ t ht).1

end Count

section Values

variable {K R A : Type*} [Field K] [CommRing R] [CommRing A] [Algebra R A]

/-- **Finitely many values.** Let `r` be integral over `R` with `r ^ m x` integral for all `x`.
Over a point `χ : R → K` at which every point `ψ` of `A` has `ψ r ≠ 0`, every `x ∈ A` takes only
finitely many values `ψ x`. -/
theorem finite_values {r : A} (hr : IsIntegral R r)
    (hloc : ∀ x : A, ∃ m : ℕ, IsIntegral R (r ^ m * x)) (χ : R →+* K)
    (hχ : ∀ ψ : A →+* K, ψ.comp (algebraMap R A) = χ → ψ r ≠ 0) (x : A) :
    {u | ∃ ψ : A →+* K, ψ.comp (algebraMap R A) = χ ∧ ψ x = u}.Finite := by
  classical
  obtain ⟨m, p, hpm, hp⟩ := hloc x
  obtain ⟨q, hqm, hq⟩ := hr
  refine (Set.Finite.image2 (fun u v => u / v ^ m) ((p.map χ).roots.toFinset.finite_toSet)
    ((q.map χ).roots.toFinset.finite_toSet)).subset ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  have hroot : ∀ (f : R[X]), f.Monic → ∀ y : A, f.eval₂ (algebraMap R A) y = 0 →
      ψ y ∈ ((f.map χ).roots.toFinset : Set K) := by
    intro f hf y hy
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (hf.map χ).ne_zero, IsRoot, eval_map,
      ← hψ, ← hom_eval₂, hy, map_zero]
  refine ⟨ψ (r ^ m * x), hroot p hpm _ hp, ψ r, hroot q hqm _ hq, ?_⟩
  have := hχ ψ hψ
  simp only [map_mul, map_pow]
  field_simp

end Values

end BDH
