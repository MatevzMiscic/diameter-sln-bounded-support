import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.LineFamily
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.Separable
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.Semicont.Lift

/-!
# Products: the factor count

Let `C` be irreducible of dimension `r`, and let `M` satisfy the leading-form condition `(x)^D ⊆
in(I(C)) + (M x)` (so `A = K[C]` is finite over `R = K[y]`, `y = M x`) and be separable (`Frac A`
separable over `K(y)`). Then for generic `b`: `dim_K K[x] / (I(C) + (M x − b)) ≤ #(C ∩ Esol M b)`.

Route (no generic freeness needed):
* `BDH.exists_primitive_integral`: there are `θ ∈ A` and `d ≠ 0` in `R` with `Frac A = Frac R (θ)`,
  `minpoly R θ` separable over `Frac R`, and `d · A ⊆ ∑_{l < n} R θ^l`, `n = deg minpoly R θ`.
* For `d(b) ≠ 0` the fibre algebra `K[x] / (I + (M x − b))` is spanned by `θ^l`, `l < n`
  (`BDH.finrank_fibre_le_of_span`), so it has dimension `≤ n`.
* LIFT (`BDH.exists_finset_card_eq_natDegree`) gives `n` distinct points over generic `b`.
-/

open MvPolynomial
open scoped IntermediateField

namespace BDH

/-! ### A primitive element in the ring, and a common denominator -/

section Primitive

variable {R A : Type*} [CommRing R] [IsDomain R] [CommRing A] [IsDomain A] [Algebra R A]

/-- A nonzero element `s` integral over `R` divides a nonzero element of `R`. -/
theorem exists_dvd_algebraMap_of_isIntegral {s : A} (hs0 : s ≠ 0) (hs : IsIntegral R s) :
    ∃ r₀ : R, r₀ ≠ 0 ∧ ∃ t : A, algebraMap R A r₀ = s * t := by
  obtain ⟨p, hpm, hp⟩ := hs
  obtain ⟨q, hpq, hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hpm.ne_zero 0
  have hq0 : q.eval₂ (algebraMap R A) s = 0 := by
    rw [hpq, Polynomial.eval₂_mul, Polynomial.eval₂_pow] at hp
    simpa [hs0] using hp
  obtain ⟨q', hq'⟩ := Polynomial.X_dvd_sub_C (p := q)
  refine ⟨q.coeff 0, fun h => hq (by simpa [Polynomial.X_dvd_iff] using h),
    -(q'.eval₂ (algebraMap R A) s), ?_⟩
  have := congrArg (Polynomial.eval₂ (algebraMap R A) s) hq'
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X,
    hq0] at this
  rw [mul_neg, ← this]
  ring

variable [IsIntegrallyClosed R] [FaithfulSMul R A] [Algebra.IsIntegral R A] [Module.Finite R A]
  {E L : Type*} [Field E] [Algebra R E] [IsFractionRing R E] [Field L] [Algebra A L]
  [IsFractionRing A L] [Algebra R L] [Algebra E L] [IsScalarTower R E L] [IsScalarTower R A L]

/-- **Primitive element with a common denominator.** If `Frac A / Frac R` is finite separable, there
are `θ ∈ A` with `minpoly R θ` separable over `Frac R`, and `d ≠ 0` in `R` with
`d · a ∈ ∑_{l < n} R θ^l` for all `a ∈ A`, `n = natDegree (minpoly R θ)`. -/
theorem exists_primitive_integral [Algebra.IsSeparable E L] [FiniteDimensional E L] :
    ∃ θ : A, ∃ d : R, d ≠ 0 ∧ ((minpoly R θ).map (algebraMap R E)).Separable ∧
      ∀ a : A, d • a ∈ Submodule.span R
        (Set.range fun l : Fin (minpoly R θ).natDegree => θ ^ (l : ℕ)) := by
  classical
  have hinjA : Function.Injective (algebraMap A L) := IsFractionRing.injective A L
  have hinjRE : Function.Injective (algebraMap R E) := IsFractionRing.injective R E
  have hinjRA : Function.Injective (algebraMap R A) := FaithfulSMul.algebraMap_injective R A
  obtain ⟨α, hα⟩ := Field.exists_primitive_element E L
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := A) α
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hsL : algebraMap A L s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
  obtain ⟨r₀, hr₀, t, hrt⟩ :=
    exists_dvd_algebraMap_of_isIntegral hs0 (Algebra.IsIntegral.isIntegral (R := R) s)
  obtain ⟨θ, hθdef⟩ : ∃ θ : A, θ = a * t := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : E, c = algebraMap R E r₀ := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := by
    rw [hcdef, ← map_zero (algebraMap R E)]
    exact fun h => hr₀ (hinjRE h)
  have hθL : algebraMap A L θ = algebraMap E L c * (algebraMap A L a / algebraMap A L s) := by
    rw [hcdef, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R A L, hrt,
      hθdef, map_mul, map_mul]
    field_simp
  have htop : E⟮algebraMap A L θ⟯ = ⊤ := by
    rw [eq_top_iff, ← hα, IntermediateField.adjoin_simple_le_iff]
    have hmem : algebraMap E L c⁻¹ * algebraMap A L θ ∈ E⟮algebraMap A L θ⟯ :=
      mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.mem_adjoin_simple_self _ _)
    have he : algebraMap E L c⁻¹ * algebraMap A L θ = algebraMap A L a / algebraMap A L s := by
      rw [hθL, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
    rw [← he]
    exact hmem
  have hθint : IsIntegral R θ := Algebra.IsIntegral.isIntegral θ
  have hmin : minpoly E (algebraMap A L θ) = (minpoly R θ).map (algebraMap R E) :=
    minpoly.isIntegrallyClosed_eq_field_fractions E L hθint
  have hsep : ((minpoly R θ).map (algebraMap R E)).Separable := by
    rw [← hmin]
    exact Algebra.IsSeparable.isSeparable E (algebraMap A L θ)
  set n := (minpoly R θ).natDegree with hn
  have hnE : (minpoly E (algebraMap A L θ)).natDegree = n := by
    rw [hmin, (minpoly.monic hθint).natDegree_map]
  set P := Submodule.span R (Set.range fun l : Fin n => θ ^ (l : ℕ)) with hP
  -- each element has its own denominator
  have hone : ∀ a : A, ∃ d : R, d ≠ 0 ∧ d • a ∈ P := by
    intro a
    have haL : algebraMap A L a ∈ E⟮algebraMap A L θ⟯ := by rw [htop]; trivial
    have hint : IsIntegral E (algebraMap A L θ) := Algebra.IsIntegral.isIntegral _
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at haL
    obtain ⟨q₀, hq₀⟩ := haL
    set g := minpoly E (algebraMap A L θ)
    set q := q₀ %ₘ g
    have hq : Polynomial.aeval (algebraMap A L θ) q = algebraMap A L a := by
      rw [Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval _ _)]
      exact hq₀
    have hqdeg : q.natDegree < n := by
      rw [← hnE]
      exact Polynomial.natDegree_modByMonic_lt _ (minpoly.monic hint) (minpoly.ne_one _ _)
    rw [Polynomial.aeval_eq_sum_range' hqdeg] at hq
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R)
      (Finset.range n) (fun l => q.coeff l)
    choose u hu using hb
    refine ⟨b, nonZeroDivisors.ne_zero b.2, ?_⟩
    have hsum : (b : R) • a = ∑ l ∈ (Finset.range n).attach,
        algebraMap R A (u l l.2) * θ ^ (l : ℕ) := by
      apply hinjA
      have hb' : ∀ l (hl : l ∈ Finset.range n), algebraMap A L (algebraMap R A (u l hl)) =
          algebraMap R L b * algebraMap E L (q.coeff l) := by
        intro l hl
        rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R E L, hu l hl,
          Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ← hq, map_sum,
        Finset.mul_sum, ← Finset.sum_attach]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, hb', map_pow, Algebra.smul_def]
      ring
    rw [hsum]
    refine Submodule.sum_mem _ fun l _ => ?_
    rw [← Algebra.smul_def]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨l, Finset.mem_range.1 l.2⟩, rfl⟩)
  -- a common denominator for a finite generating set
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := R) (M := A)
  choose dg hdg0 hdg using hone
  refine ⟨θ, ∏ g ∈ G, dg g, Finset.prod_ne_zero_iff.2 fun g _ => hdg0 g, hsep, fun x => ?_⟩
  have hx : x ∈ Submodule.span R (G : Set A) := by rw [hG]; trivial
  induction hx using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem dg (Finset.mem_coe.1 hg)
    rw [he, mul_comm, mul_smul]
    exact Submodule.smul_mem _ _ (hdg g)
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ _ hx

end Primitive

/-! ### The abstract count -/

section AbstractCount

variable {K R A : Type*} [Field K] [IsAlgClosed K] [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  [Algebra K R] [CommRing A] [IsDomain A] [Algebra K A] [Algebra R A] [IsScalarTower K R A]
  [FaithfulSMul R A] [Algebra.IsIntegral R A] [Module.Finite R A]
  {E L : Type*} [Field E] [Algebra R E] [IsFractionRing R E] [Field L] [Algebra A L]
  [IsFractionRing A L] [Algebra R L] [Algebra E L] [IsScalarTower R E L] [IsScalarTower R A L]

/-- **The abstract factor count.** If `Frac A / Frac R` is finite separable (`A` finite over `R`),
there are `θ ∈ A`, `n` and `d ≠ 0` in `R` such that `d · A ⊆ ∑_{l < n} R θ^l` and over every
`K`-point `χ` of `R` with `χ d ≠ 0` there are `n` distinct `K`-points of `A`. -/
theorem exists_span_and_points [Algebra.IsSeparable E L] [FiniteDimensional E L] :
    ∃ (θ : A) (n : ℕ) (d : R), d ≠ 0 ∧
      (∀ a : A, d • a ∈ Submodule.span R (Set.range fun l : Fin n => θ ^ (l : ℕ))) ∧
      ∀ χ : R →ₐ[K] K, χ d ≠ 0 → ∃ S : Finset (A →ₐ[K] K), S.card = n ∧
        ∀ ψ ∈ S, ∀ s, ψ (algebraMap R A s) = χ s := by
  obtain ⟨θ, d, hd0, hsepE, hspan⟩ := exists_primitive_integral (R := R) (A := A) (E := E) (L := L)
  have hsep : ((minpoly R θ).map (algebraMap R (FractionRing R))).Separable := by
    let φ : E →+* FractionRing R :=
      (IsLocalization.algEquiv (nonZeroDivisors R) E (FractionRing R)).toRingEquiv.toRingHom
    have hφ : φ.comp (algebraMap R E) = algebraMap R (FractionRing R) :=
      RingHom.ext fun x =>
        AlgEquiv.commutes (IsLocalization.algEquiv (nonZeroDivisors R) E (FractionRing R)) x
    have h := hsepE.map (f := φ)
    rwa [Polynomial.map_map, hφ] at h
  obtain ⟨h, hh0, hlift⟩ := exists_finset_card_eq_natDegree (K := K) (R := R) (A := A)
    (r := 1) one_ne_zero isIntegral_one
    (fun x => ⟨0, by simpa using Algebra.IsIntegral.isIntegral (R := R) x⟩)
    (Algebra.IsIntegral.isIntegral θ) hsep
  refine ⟨θ, (minpoly R θ).natDegree, d * h, mul_ne_zero hd0 hh0, fun a => ?_, fun χ hχ => ?_⟩
  · rw [mul_comm, mul_smul]
    exact Submodule.smul_mem _ _ (hspan a)
  · rw [map_mul] at hχ
    exact hlift χ (right_ne_zero_of_mul hχ)

end AbstractCount

/-! ### The fibre algebra and the points over `b` -/

section Fibre

variable {K : Type} [Field K] {ι : Type} [Fintype ι]

/-- Modulo `I + (M x − b)`, a polynomial in `y = M x` is its value at `b`. -/
theorem factor_noetherMap (I : Ideal (MvPolynomial ι K)) {r : ℕ} (M : Fin r → ι → K)
    (b : Fin r → K) (u : MvPolynomial (Fin r) K) :
    Ideal.Quotient.factor (le_sup_left : I ≤ I ⊔ esolIdeal M b) (noetherMap I M u) =
      algebraMap K _ (eval b u) := by
  have : (Ideal.Quotient.factor (le_sup_left : I ≤ I ⊔ esolIdeal M b)).comp (noetherMap I M) =
      (algebraMap K (MvPolynomial ι K ⧸ (I ⊔ esolIdeal M b))).comp (eval b) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp only [noetherMap, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        aeval_C, Ideal.Quotient.factor_mk, eval_C]
      rfl
    · simp only [noetherMap, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        aeval_X, Ideal.Quotient.factor_mk, eval_X]
      rw [IsScalarTower.algebraMap_apply K (MvPolynomial ι K), Ideal.Quotient.algebraMap_eq,
        MvPolynomial.algebraMap_eq, Ideal.Quotient.eq]
      exact Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)
  exact congrArg (fun f => f u) this

/-- **Dimension of the fibre.** If `d · a ∈ ∑_{l < n} R θ^l` for all `a ∈ K[x]/I` and `d(b) ≠ 0`,
then `dim_K K[x] / (I + (M x − b)) ≤ n`. -/
theorem finrank_fibre_le_of_span (I : Ideal (MvPolynomial ι K)) {r : ℕ} (M : Fin r → ι → K)
    {n : ℕ} (θ : MvPolynomial ι K ⧸ I) (d : MvPolynomial (Fin r) K)
    (hd : ∀ a, ∃ c : Fin n → MvPolynomial (Fin r) K,
      noetherMap I M d * a = ∑ l, noetherMap I M (c l) * θ ^ (l : ℕ))
    (b : Fin r → K) (hb : eval b d ≠ 0) :
    Module.finrank K (MvPolynomial ι K ⧸ (I ⊔ esolIdeal M b)) ≤ n := by
  set π := Ideal.Quotient.factor (le_sup_left : I ≤ I ⊔ esolIdeal M b)
  set v : Fin n → MvPolynomial ι K ⧸ (I ⊔ esolIdeal M b) := fun l => π (θ ^ (l : ℕ))
  have hspan : Submodule.span K (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    rintro q -
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨c, hc⟩ := hd (Ideal.Quotient.mk I p)
    have h1 := congrArg π hc
    simp only [map_mul, map_sum, factor_noetherMap, π] at h1
    rw [Ideal.Quotient.factor_mk] at h1
    have h3 : eval b d • Ideal.Quotient.mk (I ⊔ esolIdeal M b) p ∈
        Submodule.span K (Set.range v) := by
      rw [Algebra.smul_def, h1]
      exact Submodule.sum_mem _ fun l _ => by
        rw [← Algebra.smul_def]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    have := Submodule.smul_mem _ (eval b d)⁻¹ h3
    rwa [inv_smul_smul₀ hb] at this
  have := finrank_range_le_card (R := K) v
  rwa [Set.finrank, hspan, finrank_top, Fintype.card_fin] at this

omit [Fintype ι] in
/-- The point of `𝔸^ι` given by a `K`-point of `K[x]/I`. -/
noncomputable def quotPt (I : Ideal (MvPolynomial ι K)) (ψ : (MvPolynomial ι K ⧸ I) →ₐ[K] K) :
    ι → K :=
  fun j => ψ (Ideal.Quotient.mk I (X j))

omit [Fintype ι] in
theorem quotPt_eval (I : Ideal (MvPolynomial ι K)) (ψ : (MvPolynomial ι K ⧸ I) →ₐ[K] K)
    (f : MvPolynomial ι K) : eval (quotPt I ψ) f = ψ (Ideal.Quotient.mk I f) := by
  have : ψ.comp (Ideal.Quotient.mkₐ K I) = aeval (quotPt I ψ) := by
    refine MvPolynomial.algHom_ext fun j => ?_
    simp [quotPt]
  rw [← coe_aeval_eq_eval, ← this]
  rfl

omit [Fintype ι] in
theorem quotPt_injective (I : Ideal (MvPolynomial ι K)) :
    Function.Injective (quotPt (K := K) I) := by
  intro ψ ψ' h
  refine Ideal.Quotient.algHom_ext K (MvPolynomial.algHom_ext fun j => ?_)
  exact congrFun h j

end Fibre

/-! ### The factor count -/

section Count

variable {K : Type} [Field K] [IsAlgClosed K] {ι : Type} [Fintype ι]

omit [IsAlgClosed K] in
/-- `noetherMap I M = aeval (y mod I)`. -/
theorem noetherMap_eq_aeval (I : Ideal (MvPolynomial ι K)) {r : ℕ} (M : Fin r → ι → K)
    (u : MvPolynomial (Fin r) K) :
    noetherMap I M u = aeval (fun i => Ideal.Quotient.mk I (linForm M i)) u := by
  have : (Ideal.Quotient.mkₐ K I).comp (aeval (linForm M)) =
      aeval (fun i => Ideal.Quotient.mk I (linForm M i)) := by
    rw [comp_aeval]; rfl
  exact congrArg (fun f => f u) this

/-- **Factor count, algebraic form**. Let `I` be prime, `M` with `(x)^D ⊆ in(I) + (M x)`, the
forms `y = M x` algebraically independent and `Frac(K[x]/I)` finite separable over `K(y)`.
There is `g ≠ 0` such that for `g(b) ≠ 0` there is a finite set `S` of common zeros of `I` on
`Esol M b` with `dim_K K[x] / (I + (M x − b)) ≤ #S`. -/
theorem exists_finrank_fibre_le_card (I : Ideal (MvPolynomial ι K)) [I.IsPrime] {r : ℕ}
    (M : Fin r → ι → K) {D : ℕ}
    (hD : (Ideal.span (Set.range (X : ι → MvPolynomial ι K))) ^ D ≤
      leadIdeal I ⊔ Ideal.span (Set.range (linForm M)))
    (hind : AlgebraicIndependent K (projForm I M))
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin K (Set.range (projForm I M)))
      (FractionRing (MvPolynomial ι K ⧸ I)))
    (hfd : FiniteDimensional (IntermediateField.adjoin K (Set.range (projForm I M)))
      (FractionRing (MvPolynomial ι K ⧸ I))) :
    ∃ g : MvPolynomial (Fin r) K, g ≠ 0 ∧ ∀ b : Fin r → K, eval b g ≠ 0 →
      ∃ S : Finset (ι → K), (∀ x ∈ S, (∀ f ∈ I, eval x f = 0) ∧ x ∈ Esol M b) ∧
        Module.finrank K (MvPolynomial ι K ⧸ (I ⊔ esolIdeal M b)) ≤ S.card := by
  classical
  let instRA : Algebra (MvPolynomial (Fin r) K) (MvPolynomial ι K ⧸ I) :=
    (noetherMap I M).toAlgebra
  let : SMul (MvPolynomial (Fin r) K) (MvPolynomial ι K ⧸ I) := instRA.toSMul
  let : Module (MvPolynomial (Fin r) K) (MvPolynomial ι K ⧸ I) := instRA.toModule
  let instRL : Algebra (MvPolynomial (Fin r) K) (FractionRing (MvPolynomial ι K ⧸ I)) :=
    ((algebraMap (MvPolynomial ι K ⧸ I) (FractionRing (MvPolynomial ι K ⧸ I))).comp
      (noetherMap I M)).toAlgebra
  let : SMul (MvPolynomial (Fin r) K) (FractionRing (MvPolynomial ι K ⧸ I)) := instRL.toSMul
  let : Module (MvPolynomial (Fin r) K) (FractionRing (MvPolynomial ι K ⧸ I)) :=
    instRL.toModule
  have : IsScalarTower (MvPolynomial (Fin r) K) (MvPolynomial ι K ⧸ I)
      (FractionRing (MvPolynomial ι K ⧸ I)) :=
    IsScalarTower.of_algebraMap_eq (R := MvPolynomial (Fin r) K) (S := MvPolynomial ι K ⧸ I)
      (A := FractionRing (MvPolynomial ι K ⧸ I)) fun _ => rfl
  have hφ : ∀ u, algebraMap (MvPolynomial (Fin r) K) (MvPolynomial ι K ⧸ I) u =
      noetherMap I M u := fun _ => rfl
  have : IsScalarTower K (MvPolynomial (Fin r) K) (MvPolynomial ι K ⧸ I) :=
    IsScalarTower.of_algebraMap_eq (R := K) (S := MvPolynomial (Fin r) K)
      (A := MvPolynomial ι K ⧸ I) fun x => by
      rw [hφ, noetherMap_eq_aeval, AlgHom.commutes]
  have hy : AlgebraicIndependent K
      (fun i => (Ideal.Quotient.mk I (linForm M i) : MvPolynomial ι K ⧸ I)) :=
    AlgebraicIndependent.of_comp
      (IsScalarTower.toAlgHom K (MvPolynomial ι K ⧸ I) (FractionRing (MvPolynomial ι K ⧸ I))) hind
  have : FaithfulSMul (MvPolynomial (Fin r) K) (MvPolynomial ι K ⧸ I) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 fun u v huv => by
      rw [hφ, hφ, noetherMap_eq_aeval, noetherMap_eq_aeval] at huv
      exact hy huv
  have : Algebra.IsIntegral (MvPolynomial (Fin r) K) (MvPolynomial ι K ⧸ I) :=
    ⟨(isIntegral_of_lead_span M hD).2⟩
  have : Module.Finite (MvPolynomial (Fin r) K) (MvPolynomial ι K ⧸ I) :=
    (isIntegral_of_lead_span M hD).1
  have : FaithfulSMul (MvPolynomial (Fin r) K) (FractionRing (MvPolynomial ι K ⧸ I)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (by
      rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin r) K) (MvPolynomial ι K ⧸ I)
        (FractionRing (MvPolynomial ι K ⧸ I))]
      exact (IsFractionRing.injective (MvPolynomial ι K ⧸ I)
        (FractionRing (MvPolynomial ι K ⧸ I))).comp (FaithfulSMul.algebraMap_injective _ _))
  let : Algebra (FractionRing (MvPolynomial (Fin r) K)) (FractionRing (MvPolynomial ι K ⧸ I)) :=
    FractionRing.liftAlgebra _ _
  have : IsScalarTower (MvPolynomial (Fin r) K) (FractionRing (MvPolynomial (Fin r) K))
      (FractionRing (MvPolynomial ι K ⧸ I)) := FractionRing.isScalarTower_liftAlgebra _ _
  -- transfer separability and finiteness from `K(y) ⊆ L` to `Frac R`
  set F := IntermediateField.adjoin K (Set.range (projForm I M))
  set e : FractionRing (MvPolynomial (Fin r) K) ≃ₐ[K] F := hind.aevalEquivField
  have hRL : ∀ u : MvPolynomial (Fin r) K,
      algebraMap (MvPolynomial (Fin r) K) (FractionRing (MvPolynomial ι K ⧸ I)) u =
        aeval (projForm I M) u := by
    intro u
    rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin r) K) (MvPolynomial ι K ⧸ I)
      (FractionRing (MvPolynomial ι K ⧸ I)), hφ, noetherMap_eq_aeval]
    change IsScalarTower.toAlgHom K (MvPolynomial ι K ⧸ I) (FractionRing (MvPolynomial ι K ⧸ I))
      _ = _
    rw [← AlgHom.comp_apply, comp_aeval]
    rfl
  have hE : algebraMap (FractionRing (MvPolynomial (Fin r) K))
      (FractionRing (MvPolynomial ι K ⧸ I)) =
        (algebraMap F (FractionRing (MvPolynomial ι K ⧸ I))).comp
          (e : FractionRing (MvPolynomial (Fin r) K) →+* F) := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin r) K)) ?_
    refine RingHom.ext fun u => ?_
    simp only [RingHom.comp_apply]
    rw [← IsScalarTower.algebraMap_apply, hRL, IntermediateField.algebraMap_apply]
    change _ = ((hind.aevalEquivField (algebraMap _ _ u) : F) : FractionRing (MvPolynomial ι K ⧸ I))
    rw [AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe]
  have hcompat : (algebraMap (FractionRing (MvPolynomial (Fin r) K))
      (FractionRing (MvPolynomial ι K ⧸ I))).comp
        (e.symm : F ≃+* FractionRing (MvPolynomial (Fin r) K)) =
      (RingEquiv.refl (FractionRing (MvPolynomial ι K ⧸ I)) :
        FractionRing (MvPolynomial ι K ⧸ I) →+* FractionRing (MvPolynomial ι K ⧸ I)).comp
        (algebraMap F (FractionRing (MvPolynomial ι K ⧸ I))) := by
    rw [hE]
    refine RingHom.ext fun f => ?_
    simp
  have : Algebra.IsSeparable (FractionRing (MvPolynomial (Fin r) K))
      (FractionRing (MvPolynomial ι K ⧸ I)) :=
    Algebra.IsSeparable.of_equiv_equiv _ (RingEquiv.refl _) hcompat
  have : FiniteDimensional (FractionRing (MvPolynomial (Fin r) K))
      (FractionRing (MvPolynomial ι K ⧸ I)) :=
    Module.Finite.of_equiv_equiv _ (RingEquiv.refl _) hcompat
  obtain ⟨θ, n, d, hd0, hspan, hpts⟩ := exists_span_and_points (K := K)
    (R := MvPolynomial (Fin r) K) (A := MvPolynomial ι K ⧸ I)
    (E := FractionRing (MvPolynomial (Fin r) K)) (L := FractionRing (MvPolynomial ι K ⧸ I))
  refine ⟨d, hd0, fun b hb => ?_⟩
  obtain ⟨S, hScard, hS⟩ := hpts (aeval b) hb
  refine ⟨S.image (quotPt I), fun x hx => ?_, ?_⟩
  · obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.1 hx
    refine ⟨fun f hf => ?_, fun i => ?_⟩
    · rw [quotPt_eval, Ideal.Quotient.eq_zero_iff_mem.2 hf, map_zero]
    · have := hS ψ hψ (X i)
      rw [hφ, noetherMap_eq_aeval, aeval_X, aeval_X] at this
      rw [← this, ← quotPt_eval, eval_linForm]
  · rw [Finset.card_image_of_injective _ (quotPt_injective I), hScard]
    refine finrank_fibre_le_of_span I M θ d (fun a => ?_) b hb
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hspan a)
    refine ⟨c, ?_⟩
    rw [← hφ, ← Algebra.smul_def, ← hc]
    simp only [Algebra.smul_def, hφ]

end Count

end BDH
