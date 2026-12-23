import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.Semicont.ZMT
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.Semicont.Lift

/-!
# Semicontinuity of the number of points of finite fibres, algebraic form

`BDH.exists_ne_zero_card_le_of_finite_fibre`: `R ⊆ A` integrally closed domain inside a finitely
generated `K`-domain, `P` a finite nonempty set of `K`-points of `A` over a `K`-point `χ₀` of `R`
containing every prime of `A` over `ker χ₀`. Then over a generic `K`-point `χ` of `R` the points
of `A` over `χ` have finitely many values on each element of `A`, and there are at least `#P` of
them.
-/

open Polynomial

namespace BDH

section Abstract

/-- Two different points of a finite set are separated by an element vanishing at all the
others. -/
theorem exists_separating {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (P : Finset (A →ₐ[K] K)) (ψ : A →ₐ[K] K) :
    ∃ δ : A, ψ δ ≠ 0 ∧ ∀ ψ' ∈ P, ψ' ≠ ψ → ψ' δ = 0 := by
  classical
  have ha : ∀ ψ' : A →ₐ[K] K, ψ' ≠ ψ → ∃ a : A, ψ' a ≠ ψ a := fun ψ' h => by
    by_contra hc
    push Not at hc
    exact h (AlgHom.ext hc)
  choose! a ha using ha
  refine ⟨∏ ψ' ∈ P.erase ψ, (a ψ' - algebraMap K A (ψ' (a ψ'))), ?_, fun ψ' hψ' hne => ?_⟩
  · rw [map_prod, Finset.prod_ne_zero_iff]
    intro ψ' hψ'
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_ne_zero]
    exact fun h => ha ψ' (Finset.ne_of_mem_erase hψ') h.symm
  · rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne, hψ'⟩) (by simp)

variable {K R A : Type*} [Field K] [IsAlgClosed K] [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  [Algebra K R] [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]

/-- **SG′, algebraic form.** -/
theorem exists_ne_zero_card_le_of_finite_fibre [algRA : Algebra R A]
    (htower : ∀ k : K, algebraMap R A (algebraMap K R k) = algebraMap K A k)
    (hinj : Function.Injective (algebraMap R A)) (χ₀ : R →ₐ[K] K) (P : Finset (A →ₐ[K] K))
    (hP : ∀ ψ ∈ P, ∀ s, ψ (algebraMap R A s) = χ₀ s) (hPne : P.Nonempty)
    (hover : ∀ Q : Ideal A, Q.IsPrime → Q.comap (algebraMap R A) = RingHom.ker χ₀ →
      ∃ ψ ∈ P, Q = RingHom.ker ψ) :
    ∃ h : R, h ≠ 0 ∧ ∀ χ : R →ₐ[K] K, χ h ≠ 0 →
      (∀ x : A, {u | ∃ ψ : A →+* K, ψ.comp (algebraMap R A) = χ.toRingHom ∧ ψ x = u}.Finite) ∧
      ∃ S : Finset (A →ₐ[K] K), P.card ≤ S.card ∧ ∀ ψ ∈ S, ∀ s, ψ (algebraMap R A s) = χ s := by
  classical
  have : IsScalarTower K R A := IsScalarTower.of_algebraMap_eq (fun k => (htower k).symm)
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).2 hinj
  have : Algebra.FiniteType R A := Algebra.FiniteType.of_restrictScalars_finiteType K R A
  have hker : ∀ ψ : A →ₐ[K] K, (RingHom.ker ψ).IsMaximal := fun ψ =>
    RingHom.ker_isMaximal_of_surjective _ (fun k => ⟨algebraMap K A k, by simp⟩)
  -- Zariski's main theorem at each point of `P`
  have hzmp : ∀ z : P, ∃ r : A, (z : A →ₐ[K] K) r ≠ 0 ∧ IsIntegral R r ∧
      ∀ a : A, ∃ m : ℕ, IsIntegral R (r ^ m * a) := by
    intro z
    have := hker z.1
    obtain ⟨r, hr, h1, h2⟩ := exists_zmp_of_finite_primesOver (RingHom.ker χ₀)
      ((fun ψ : A →ₐ[K] K => RingHom.ker ψ) '' (P : Set (A →ₐ[K] K)))
      (P.finite_toSet.image _) (by rintro _ ⟨ψ, -, rfl⟩; exact hker ψ)
      (fun Q hQ hQp => by
        obtain ⟨ψ, hψ, rfl⟩ := hover Q hQ hQp
        exact ⟨ψ, hψ, rfl⟩)
      (RingHom.ker (z : A →ₐ[K] K))
      (by
        ext s
        rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker, hP z.1 z.2])
    exact ⟨r, by simpa [RingHom.mem_ker] using hr, h1, h2⟩
  choose r hrz hrint hloc using hzmp
  -- an integral element separating the points of `P`
  have hδ : ∀ z : P, ∃ δ : A, (z : A →ₐ[K] K) δ ≠ 0 ∧ ∀ w : P, w ≠ z → (w : A →ₐ[K] K) δ = 0 := by
    intro z
    obtain ⟨δ, h1, h2⟩ := exists_separating P z.1
    exact ⟨δ, h1, fun w hw => h2 w.1 w.2 (fun h => hw (Subtype.ext h))⟩
  choose δ hδz hδw using hδ
  have hm : ∀ z : P, ∃ m : ℕ, IsIntegral R (r z ^ m * δ z) := fun z => hloc z _
  choose m hmint using hm
  let e : P → A := fun z => r z ^ m z * δ z
  have hez : ∀ z : P, (z : A →ₐ[K] K) (e z) ≠ 0 := fun z => by
    simp only [e, map_mul, map_pow]
    exact mul_ne_zero (pow_ne_zero _ (hrz z)) (hδz z)
  have hew : ∀ z w : P, w ≠ z → (w : A →ₐ[K] K) (e z) = 0 := fun z w hwz => by
    simp only [e, map_mul, hδw z w hwz, mul_zero]
  let c : P → K := fun z => Infinite.natEmbedding K (Fintype.equivFin P z)
  have hc : Function.Injective c :=
    (Infinite.natEmbedding K).injective.comp (Fin.val_injective.comp (Fintype.equivFin P).injective)
  let θ : A := ∑ z : P, algebraMap K A (c z / (z : A →ₐ[K] K) (e z)) * e z
  have hθval : ∀ w : P, (w : A →ₐ[K] K) θ = c w := by
    intro w
    simp only [θ, map_sum, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    rw [Finset.sum_eq_single w (fun z _ hzw => by rw [hew z w (Ne.symm hzw), mul_zero])
      (fun h => absurd (Finset.mem_univ w) h)]
    exact div_mul_cancel₀ _ (hez w)
  have hθ : IsIntegral R θ := by
    refine IsIntegral.sum _ fun z _ => IsIntegral.mul ?_ (hmint z)
    rw [← htower]
    exact isIntegral_algebraMap
  -- a power with separable minimal polynomial, still separating `P`
  obtain ⟨n, hsep⟩ := exists_pow_separable K hθ
  set θ' := θ ^ ringExpChar K ^ n
  have hθ' : IsIntegral R θ' := hθ.pow _
  have hθ'inj : Function.Injective fun w : P => (w : A →ₐ[K] K) θ' := by
    intro w₁ w₂ h
    simp only [θ', map_pow, hθval, ← iterateFrobenius_def] at h
    exact hc ((iterateFrobenius K (ringExpChar K) n).injective h)
  -- `#P ≤ deg g`
  set g := minpoly R θ'
  have hN : P.card ≤ g.natDegree := by
    have hroot : ∀ w : P, (w : A →ₐ[K] K) θ' ∈ (g.map χ₀.toRingHom).roots.toFinset := by
      intro w
      rw [Multiset.mem_toFinset, mem_roots ((minpoly.monic hθ').map _).ne_zero, IsRoot,
        eval_map]
      have h1 : ((w : A →ₐ[K] K) : A →+* K).comp (algebraMap R A) = χ₀.toRingHom :=
        RingHom.ext fun s => hP w.1 w.2 s
      have h2 := congrArg (w : A →ₐ[K] K) (minpoly.aeval R θ')
      rw [aeval_def, map_zero] at h2
      rw [← h1]
      change eval₂ (((w : A →ₐ[K] K) : A →+* K).comp (algebraMap R A))
        (((w : A →ₐ[K] K) : A →+* K) θ') g = 0
      rw [← hom_eval₂]
      exact h2
    calc P.card = Fintype.card P := (Fintype.card_coe P).symm
      _ = (Finset.univ.image fun w : P => (w : A →ₐ[K] K) θ').card :=
          (Finset.card_image_of_injective _ hθ'inj).symm
      _ ≤ (g.map χ₀.toRingHom).roots.toFinset.card :=
          Finset.card_le_card (fun t ht => by
            obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 ht
            exact hroot w)
      _ ≤ (g.map χ₀.toRingHom).roots.card := Multiset.toFinset_card_le _
      _ ≤ (g.map χ₀.toRingHom).natDegree := card_roots' _
      _ ≤ g.natDegree := natDegree_map_le
  -- LIFT and finiteness
  obtain ⟨z₀⟩ : Nonempty P := hPne.to_subtype
  have hr0 : r z₀ ≠ 0 := fun h => hrz z₀ (by rw [h, map_zero])
  obtain ⟨h₁, h₁0, hcount⟩ :=
    exists_finset_card_eq_natDegree (K := K) hr0 (hrint z₀) (hloc z₀) hθ' hsep
  obtain ⟨a, ha0, ha⟩ := exists_lift (K := K) hr0 (hrint z₀) (hloc z₀)
  refine ⟨h₁ * a, mul_ne_zero h₁0 ha0, fun χ hχ => ⟨fun x => ?_, ?_⟩⟩
  · rw [map_mul] at hχ
    exact finite_values (hrint z₀) (hloc z₀) χ.toRingHom
      (fun ψ hψ => (ha χ (right_ne_zero_of_mul hχ)).2 ψ
        (fun s => by rw [← RingHom.comp_apply, hψ]; rfl)) x
  · rw [map_mul] at hχ
    obtain ⟨S, hScard, hS⟩ := hcount χ (left_ne_zero_of_mul hχ)
    exact ⟨S, hScard ▸ hN, hS⟩

end Abstract

end BDH
