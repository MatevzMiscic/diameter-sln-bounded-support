import DiameterSLn.External.BoundedRank.AlgebraicGeometry.GenericFibre.RelNoether
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Hyperplane

/-!
# Consequences of relative Noether normalisation (generic fibres)

Let `G : R →+* B` be injective, `a ∈ R`, and suppose every `b ∈ B` has a multiple `G(a)^N b`
integral over `G` (the output of `BDH.RelNoether.exists_relNoether`). Then:

* `BDH.RelNoether.isIntegral_awayMap`: `R[1/a] → B[1/a]` is integral (and injective).
* `BDH.RelNoether.exists_isPrime_map_le`: lying over: for a prime `P` of `R` with `a ∉ P` there is a
  prime of `B` containing `G(P) B`; in particular `G(P) B ≠ B`.
* `BDH.RelNoether.height_le_ringKrullDim`: for a prime `P` of `R` with `a ∉ P`,
  `ht P ≤ dim B`.
* `BDH.RelNoether.height_comap_C_add_le`: over a noetherian Jacobson ring `A`, a maximal ideal `M`
  of `A[t₁, …, t_s]` has `ht (M ∩ A) + s ≤ ht M`.
-/

open MvPolynomial

namespace BDH

namespace RelNoether

section Loc

variable {R B : Type*} [CommRing R] [CommRing B]

/-- After inverting `a`, the map `G` becomes integral. -/
theorem isIntegral_awayMap (G : R →+* B) (a : R) (h : ∀ b, IntAfter G (G a) b) :
    (Localization.awayMap G a).IsIntegral := by
  intro y
  obtain ⟨⟨b, m⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (G a)) y
  obtain ⟨k, hk⟩ := Submonoid.mem_powers_iff _ _ |>.1 m.2
  obtain ⟨N, hN⟩ := h b
  have h1 := hN.map (algebraMap B (Localization.Away (G a)))
  have hcomp : (algebraMap B (Localization.Away (G a))).comp G =
      (Localization.awayMap G a).comp (algebraMap R (Localization.Away a)) :=
    (IsLocalization.map_comp _).symm
  rw [hcomp] at h1
  have h2 := h1.of_comp
  let t : Submonoid.powers a := ⟨a ^ (N + k), Submonoid.pow_mem _ (Submonoid.mem_powers a) _⟩
  let u := Localization.awayMap G a (IsLocalization.mk' (Localization.Away a) (1 : R) t)
  have h3 : (Localization.awayMap G a).IsIntegralElem u :=
    (Localization.awayMap G a).isIntegralElem_map
  have hu : u * algebraMap B (Localization.Away (G a)) (G a) ^ (N + k) = 1 := by
    have := congrArg (Localization.awayMap G a)
      (IsLocalization.mk'_spec (Localization.Away a) (1 : R) t)
    rw [map_mul, map_one, ← RingHom.comp_apply, ← hcomp, RingHom.comp_apply,
      map_one] at this
    simpa [t] using this
  have heq : IsLocalization.mk' (Localization.Away (G a)) b m =
      algebraMap B _ (G a ^ N * b) * u := by
    rw [IsLocalization.mk'_eq_iff_eq_mul, ← hk]
    simp only [map_mul, map_pow]
    linear_combination (-(algebraMap B (Localization.Away (G a)) b)) * hu
  change (Localization.awayMap G a).IsIntegralElem (IsLocalization.mk' _ b m)
  rw [heq]
  exact h2.mul _ h3

/-- After inverting `a`, the map `G` stays injective. -/
theorem awayMap_injective (G : R →+* B) (hG : Function.Injective G) (a : R) :
    Function.Injective (Localization.awayMap G a) := by
  rw [Localization.awayMap_injective_iff]
  intro x hx
  refine ⟨0, ?_⟩
  rw [pow_zero, one_mul]
  exact hG (by rw [hx, map_zero])

/-- **Lying over.** If `P` is a prime of `R` not containing `a`, some prime of `B` contains
`G(P)`. -/
theorem exists_isPrime_map_le (G : R →+* B) (hG : Function.Injective G) (a : R)
    (h : ∀ b, IntAfter G (G a) b) (P : Ideal R) [P.IsPrime] (haP : a ∉ P) :
    ∃ Q : Ideal B, Q.IsPrime ∧ P.map G ≤ Q := by
  let Ra := Localization.Away a
  let Ba := Localization.Away (G a)
  have hdisj : Disjoint (Submonoid.powers a : Set R) (P : Set R) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact haP (‹P.IsPrime›.mem_of_pow_mem n hn)
  let P' := P.map (algebraMap R Ra)
  have hP' : P'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers a) Ra P
    ‹_› hdisj
  let := (Localization.awayMap G a).toAlgebra
  have : Algebra.IsIntegral Ra Ba := ⟨isIntegral_awayMap G a h⟩
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P' (⊥ : Ideal Ba) (by
    change Ideal.comap (Localization.awayMap G a) ⊥ ≤ _
    rw [Ideal.comap_bot_of_injective _ (awayMap_injective G hG a)]
    exact bot_le)
  refine ⟨Q.comap (algebraMap B Ba), Ideal.comap_isPrime _ _, ?_⟩
  rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap]
  have hcomp : (algebraMap B Ba).comp G = (Localization.awayMap G a).comp (algebraMap R Ra) :=
    (IsLocalization.map_comp _).symm
  rw [hcomp, ← Ideal.comap_comap]
  change P ≤ Ideal.comap (algebraMap R Ra) (Ideal.under Ra Q)
  rw [hQP]
  exact Ideal.le_comap_map

/-- The Krull dimension of a localisation is at most that of the ring. -/
theorem ringKrullDim_localization_le {S : Type*} [CommRing S] [Algebra B S] (M : Submonoid B)
    [IsLocalization M S] : ringKrullDim S ≤ ringKrullDim B := by
  refine Order.krullDim_le_of_strictMono
    (fun p => (⟨p.asIdeal.comap (algebraMap B S), Ideal.comap_isPrime _ _⟩ : PrimeSpectrum B))
    ?_
  intro p q hpq
  refine lt_of_le_of_ne (Ideal.comap_mono hpq.le) fun heq => hpq.ne ?_
  ext1
  have h1 := IsLocalization.map_under M S p.asIdeal
  have h2 := IsLocalization.map_under M S q.asIdeal
  have heq' : p.asIdeal.under B = q.asIdeal.under B :=
    congrArg PrimeSpectrum.asIdeal heq
  rw [← h1, ← h2, heq']

/-- **Dimension.** If `P` is a prime of `R` not containing `a`, then `ht P ≤ dim B`. -/
theorem height_le_ringKrullDim (G : R →+* B) (hG : Function.Injective G) (a : R)
    (h : ∀ b, IntAfter G (G a) b) (P : Ideal R) [P.IsPrime] (haP : a ∉ P) :
    (P.height : WithBot ℕ∞) ≤ ringKrullDim B := by
  let Ra := Localization.Away a
  have hdisj : Disjoint (Submonoid.powers a : Set R) (P : Set R) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact haP (‹P.IsPrime›.mem_of_pow_mem n hn)
  have hP' : (P.map (algebraMap R Ra)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers a) Ra P ‹_› hdisj
  have h1 := IsLocalization.height_map_of_disjoint (Submonoid.powers a) (S := Ra) P hdisj
  have h2 := Ideal.height_le_ringKrullDim_of_ne_top hP'.ne_top
  rw [h1] at h2
  have h3 := ringKrullDim_le_of_isIntegral_of_injective (Localization.awayMap G a)
    (isIntegral_awayMap G a h) (awayMap_injective G hG a)
  have h4 := ringKrullDim_localization_le (S := Localization.Away (G a))
    (Submonoid.powers (G a))
  exact h2.trans (h3.trans h4)

end Loc

section Height

variable {A : Type*} [CommRing A] [IsNoetherianRing A] [IsJacobsonRing A]

/-- Over a noetherian Jacobson ring, a maximal ideal `M` of `A[t₁, …, t_s]` has height at least
`ht (M ∩ A) + s`. -/
theorem height_comap_C_add_le : ∀ (s : ℕ) (M : Ideal (MvPolynomial (Fin s) A)) [M.IsMaximal],
    (M.comap (MvPolynomial.C : A →+* _)).height + s ≤ M.height := by
  intro s
  induction s with
  | zero =>
    intro M _
    let e : A ≃+* MvPolynomial (Fin 0) A := (MvPolynomial.isEmptyRingEquiv A (Fin 0)).symm
    have he : (e : A →+* MvPolynomial (Fin 0) A) = MvPolynomial.C := by
      ext c
      simp [e]
    rw [← he, Ideal.comap_coe, RingEquiv.height_comap]
    simp
  | succ s ih =>
    intro M _
    let e := (finSuccEquiv A s).toRingEquiv
    let M' := M.map e
    have : M'.IsMaximal := Ideal.map_isMaximal_of_equiv e
    let p := M'.under (MvPolynomial (Fin s) A)
    have : p.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing M'
    have : M'.LiesOver p := ⟨rfl⟩
    have h1 := Polynomial.height_eq_height_add_one p M'
    have h2 := ih p
    have hM' : M'.height = M.height := e.height_map M
    have hsymm : ∀ c : A, e.symm (Polynomial.C (MvPolynomial.C c)) = MvPolynomial.C c := by
      intro c
      rw [RingEquiv.symm_apply_eq]
      exact ((finSuccEquiv A s).commutes c).symm
    have hpC : p.comap (MvPolynomial.C : A →+* _) = M.comap (MvPolynomial.C : A →+* _) := by
      ext c
      change Polynomial.C (MvPolynomial.C c) ∈ M' ↔ MvPolynomial.C c ∈ M
      have hM'e : M' = M.comap (e.symm : Polynomial (MvPolynomial (Fin s) A) →+* _) :=
        Ideal.map_comap_of_equiv e
      rw [hM'e, Ideal.mem_comap, RingEquiv.coe_toRingHom, hsymm]
    rw [← hM', h1, ← hpC]
    push_cast
    rw [← add_assoc]
    exact add_le_add_left h2 1

end Height

end RelNoether

end BDH
