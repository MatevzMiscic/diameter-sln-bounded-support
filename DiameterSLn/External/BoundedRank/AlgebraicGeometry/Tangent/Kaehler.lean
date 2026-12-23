import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Products

/-!
# Kähler differentials of a function field: `dim Ω_{L/K} = trdeg_K L`

For a finitely generated field extension `L / K` of a perfect field `K`, the `L`-dimension of the
module of Kähler differentials `Ω[L⁄K]` is the transcendence degree. Proof: a separating
transcendence basis `s` exists (`exists_isTranscendenceBasis_and_isSeparable_of_perfectField`);
then `K[s] → K(s) → L` is formally étale (a localisation followed by a separable algebraic
extension), so `L ⊗_{K[s]} Ω[K[s]⁄K] ≅ Ω[L⁄K]` (`tensorKaehlerEquivOfFormallyEtale`), and
`Ω[K[s]⁄K]` is free on the `dt`, `t ∈ s`.
-/

open MvPolynomial

namespace BDH

namespace TangentAux

/-- **`dim_L Ω[L⁄K] = trdeg_K L`** for `L / K` essentially of finite type, `K` perfect. -/
theorem finrank_kaehler_eq_trdeg (K L : Type) [Field K] [Field L] [Algebra K L] [PerfectField K]
    [Algebra.EssFiniteType K L] :
    (Module.finrank L Ω[L⁄K] : Cardinal) = Algebra.trdeg K L := by
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField K L
  have hrange : Set.range ((↑) : s → L) = (s : Set L) := Subtype.range_coe
  rw [← hrange] at hsep
  set P := MvPolynomial s K
  set F := IntermediateField.adjoin K (Set.range ((↑) : s → L))
  let e : FractionRing P ≃ₐ[K] F := hs.1.aevalEquivField
  let : Algebra P F := (e.toRingHom.comp (algebraMap P (FractionRing P))).toAlgebra
  let : Algebra P L := ((algebraMap F L).comp (algebraMap P F)).toAlgebra
  have : IsScalarTower P F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K P L := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap K L c = algebraMap F L (e (algebraMap P (FractionRing P) (algebraMap K P c)))
    rw [← IsScalarTower.algebraMap_apply, e.commutes]
    rfl
  let e' : FractionRing P ≃ₐ[P] F := { e with commutes' := fun _ => rfl }
  have : IsLocalization (nonZeroDivisors P) F :=
    IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors P) e'
  have : Algebra.FormallyEtale P F := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  have : Algebra.FormallyEtale F L := Algebra.FormallyEtale.of_isSeparable F L
  have : Algebra.FormallyEtale P L := Algebra.FormallyEtale.comp P F L
  let b := (Algebra.TensorProduct.basis L (KaehlerDifferential.mvPolynomialBasis K s)).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K P L)
  rw [Module.finrank_eq_card_basis b, ← hs.cardinalMk_eq_trdeg, Cardinal.mk_fintype]

/-- **`trdeg_K Frac(A) = dim A`** for a finitely generated `K`-domain `A` (Noether normalisation:
both equal the number of variables of a Noether normalisation). -/
theorem trdeg_fractionRing_eq_ringKrullDim (K A : Type) [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] :
    ∃ d : ℕ, Algebra.trdeg K (FractionRing A) = d ∧ ringKrullDim A = d := by
  obtain ⟨e, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg K A
  refine ⟨e, ?_, ?_⟩
  · let : Algebra (MvPolynomial (Fin e) K) A := g.toRingHom.toAlgebra
    have : IsScalarTower K (MvPolynomial (Fin e) K) A :=
      IsScalarTower.of_algebraMap_eq fun c => (g.commutes c).symm
    have : Algebra.IsIntegral (MvPolynomial (Fin e) K) A := ⟨hint⟩
    have : FaithfulSMul (MvPolynomial (Fin e) K) A :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
    have : FaithfulSMul A (FractionRing A) :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (IsFractionRing.injective A (FractionRing A))
    have : FaithfulSMul K A := (faithfulSMul_iff_algebraMap_injective _ _).2
      (algebraMap K A).injective
    have : Algebra.IsAlgebraic A (FractionRing A) :=
      IsLocalization.isAlgebraic _ (nonZeroDivisors A)
    have h1 := trdeg_add_eq K (MvPolynomial (Fin e) K) (A := A)
    have h2 := trdeg_add_eq K A (A := FractionRing A)
    rw [_root_.trdeg_eq_zero (R := MvPolynomial (Fin e) K) (A := A), add_zero] at h1
    rw [_root_.trdeg_eq_zero (R := A) (A := FractionRing A), add_zero] at h2
    rw [← h2, ← h1, MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fintype,
      Fintype.card_fin]
  · apply le_antisymm
    · refine (BDH.ringKrullDim_le_of_isIntegral g.toRingHom hint).trans ?_
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
        Nat.card_eq_fintype_card, Fintype.card_fin, zero_add]
    · refine le_trans ?_ (BDH.ringKrullDim_le_of_isIntegral_of_injective g.toRingHom hint hinj)
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
        Nat.card_eq_fintype_card, Fintype.card_fin, zero_add]

/-- **`dim_{Frac A} Ω[Frac A⁄K] = dim A`** for a finitely generated domain `A` over a perfect
field `K`. -/
theorem finrank_kaehler_fractionRing (K A : Type) [Field K] [PerfectField K] [CommRing A]
    [IsDomain A] [Algebra K A] [Algebra.FiniteType K A] :
    (Module.finrank (FractionRing A) Ω[FractionRing A⁄K] : WithBot ℕ∞) = ringKrullDim A := by
  obtain ⟨d, h1, h2⟩ := trdeg_fractionRing_eq_ringKrullDim K A
  have h3 := finrank_kaehler_eq_trdeg K (FractionRing A)
  rw [h1, Nat.cast_inj] at h3
  rw [h2, h3]

end TangentAux

end BDH
