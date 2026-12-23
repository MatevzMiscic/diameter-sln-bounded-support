import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Products

/-!
# Hyperplane sections

Proof of the textbook fact `HyperplaneSectionThm` of `External/BoundedRank/Textbook.lean` from
Mathlib.

* `le_height_of_isMaximal_mvPolynomial`: maximal ideals of `K[X₀, …, X_{n-1}]` have height `≥ n`
  (induction on `n`, `Polynomial.height_eq_height_add_one`, Jacobson rings).
* `ringKrullDim_le_height_of_isMaximal`: in an affine domain `A`, every maximal ideal has height
  `≥ dim A` (Noether normalisation `K[t₁, …, t_s] ↪ A`, going-down over the integrally closed
  `K[t]`, `Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown`).
* `ringKrullDim_le_ringKrullDim_quotient_add_one`: in an affine domain `A`, a prime `P` minimal
  over a principal ideal `(f)` has `dim A ≤ dim (A ⧸ P) + 1`. Choose (Jacobson) a maximal
  `M ⊇ P` containing no other minimal prime of `(f)`; then `dim A ≤ ht M ≤ ht (M ⧸ P) + 1` by
  Krull's height theorem.
* `vdim_le_vdim_add_one_of_isIrredComponent_inter_zeroSet`: the geometric form, for a component
  of `X ∩ {g = 0}` with `X` irreducible (Nullstellensatz).
* `hyperplaneSectionThm`: the lower bound above with `g = ∑ aᵢ Xᵢ - b`, and the upper bound
  `dim C < dim X` since `C ⊊ X`.
-/

open MvPolynomial

namespace BDH

section Algebra

variable {K : Type*} [Field K]

/-- Every maximal ideal of `K[X₀, …, X_{n-1}]` has height at least `n`. -/
theorem le_height_of_isMaximal_mvPolynomial (n : ℕ) (M : Ideal (MvPolynomial (Fin n) K))
    [M.IsMaximal] : (n : ℕ∞) ≤ M.height := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := (finSuccEquiv K n).toRingEquiv
    let M' := M.map e
    have : M'.IsMaximal := Ideal.map_isMaximal_of_equiv e
    let p := M'.under (MvPolynomial (Fin n) K)
    have : p.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing M'
    have : M'.LiesOver p := ⟨rfl⟩
    have h1 := Polynomial.height_eq_height_add_one p M'
    have h2 := ih p
    rw [← e.height_map M]
    change _ ≤ M'.height
    rw [h1]
    push_cast
    exact add_le_add_left h2 1

/-- In a finitely generated `K`-algebra which is a domain, every maximal ideal has height at least
the Krull dimension (Noether normalisation and going-down). -/
theorem ringKrullDim_le_height_of_isMaximal {A : Type*} [CommRing A] [IsDomain A] [Algebra K A]
    [Algebra.FiniteType K A] (M : Ideal A) [M.IsMaximal] : ringKrullDim A ≤ M.height := by
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg K A
  let R := MvPolynomial (Fin s) K
  let : Algebra R A := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral R A := ⟨hint⟩
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).2 hinj
  have : IsIntegrallyClosed R := UniqueFactorizationMonoid.instIsIntegrallyClosed
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let p := M.under R
  have : p.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal g.toRingHom hint M
  have h1 := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p M
  have h2 := le_height_of_isMaximal_mvPolynomial s p
  have h3 := ringKrullDim_le_of_isIntegral g.toRingHom hint
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card, Fintype.card_fin] at h3
  calc ringKrullDim A ≤ s := h3
    _ ≤ (p.height : WithBot ℕ∞) := by exact_mod_cast h2
    _ ≤ M.height := by rw [h1]; exact_mod_cast le_self_add

/-- If `P ≤ M` are primes, `f ∈ P`, and every prime `Q ≤ M` containing `f` contains `P`, then
`ht M ≤ ht (M / P) + 1` (Krull's height theorem). -/
private theorem height_le_height_map_add_one {R : Type*} [CommRing R] [IsNoetherianRing R]
    {P M : Ideal R} [P.IsPrime] [M.IsPrime] (hPM : P ≤ M) {f : R} (hf : f ∈ P)
    (hQ : ∀ Q : Ideal R, Q.IsPrime → f ∈ Q → Q ≤ M → P ≤ Q) :
    M.height ≤ (M.map (Ideal.Quotient.mk P)).height + 1 := by
  classical
  have : (M.map (Ideal.Quotient.mk P)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  obtain ⟨s, hs, hcard⟩ :=
    (M.map (Ideal.Quotient.mk P)).exists_finset_card_eq_height_of_isNoetherianRing
  let lift : R ⧸ P → R := Function.surjInv Ideal.Quotient.mk_surjective
  have hlift : ∀ y, Ideal.Quotient.mk P (lift y) = y :=
    Function.surjInv_eq Ideal.Quotient.mk_surjective
  let t : Finset R := insert f (s.image lift)
  have hmin : M ∈ (Ideal.span (t : Set R)).minimalPrimes := by
    refine ⟨⟨inferInstance, ?_⟩, fun Q ⟨hQp, hQt⟩ hQM => ?_⟩
    · rw [Ideal.span_le]
      intro x hx
      simp only [t, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
        Finset.mem_coe] at hx
      rcases hx with rfl | ⟨y, hy, rfl⟩
      · exact hPM hf
      · have : y ∈ M.map (Ideal.Quotient.mk P) := hs.1.2 (Ideal.subset_span hy)
        rw [← hlift y] at this
        rwa [Ideal.mem_quotient_iff_mem hPM] at this
    · have hfQ : f ∈ Q := hQt (Ideal.subset_span (by simp [t]))
      have hPQ := hQ Q hQp hfQ hQM
      have hQ' : (Q.map (Ideal.Quotient.mk P)).IsPrime :=
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
      have h1 : Ideal.span (s : Set (R ⧸ P)) ≤ Q.map (Ideal.Quotient.mk P) := by
        rw [Ideal.span_le]
        intro y hy
        rw [← hlift y]
        have hyt : lift y ∈ (t : Set R) := by
          rw [Finset.coe_insert, Finset.coe_image]
          exact Set.mem_insert_of_mem _ ⟨y, hy, rfl⟩
        exact Ideal.mem_map_of_mem _ (hQt (Ideal.subset_span hyt))
      have h2 := hs.2 ⟨hQ', h1⟩ (Ideal.map_mono hQM)
      intro x hx
      have := h2 (Ideal.mem_map_of_mem (Ideal.Quotient.mk P) hx)
      rwa [Ideal.mem_quotient_iff_mem hPQ] at this
  have := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
  calc M.height ≤ t.card := this
    _ ≤ s.card + 1 := by
      exact_mod_cast (Finset.card_insert_le _ _).trans (by simpa using Finset.card_image_le)
    _ = _ := by rw [hcard]

/-- **Dimension of a principal section of an affine domain.** Let `A` be a finitely generated
algebra over a field `K` which is a domain, `f ∈ A`, and `P` a prime minimal over `(f)`. Then
`dim A ≤ dim (A ⧸ P) + 1`. -/
theorem ringKrullDim_le_ringKrullDim_quotient_add_one {A : Type*} [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] {f : A} {P : Ideal A}
    (hP : P ∈ (Ideal.span {f}).minimalPrimes) :
    ringKrullDim A ≤ ringKrullDim (A ⧸ P) + 1 := by
  classical
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := K)
  have hPp : P.IsPrime := hP.1.1
  have hfP : f ∈ P := hP.1.2 (Ideal.mem_span_singleton_self f)
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing A (Ideal.span {f})
  let S := hfin.toFinset.erase P
  have hnot : ¬ S.inf id ≤ P := by
    intro h
    obtain ⟨Q, hQS, hQP⟩ := (Ideal.IsPrime.inf_le' hPp).1 h
    rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hQS
    exact hQS.1 (le_antisymm hQP (hP.2 hQS.2.1 hQP))
  obtain ⟨a, haS, haP⟩ := SetLike.not_le_iff_exists.1 hnot
  have hjac : P.jacobson = P := IsJacobsonRing.out ‹_› hPp.isRadical
  obtain ⟨M, ⟨hPM, hM⟩, haM⟩ : ∃ M : Ideal A, (P ≤ M ∧ M.IsMaximal) ∧ a ∉ M := by
    rw [← hjac, Ideal.jacobson, Ideal.mem_sInf] at haP
    push Not at haP
    exact haP
  have hkey : ∀ Q : Ideal A, Q.IsPrime → f ∈ Q → Q ≤ M → P ≤ Q := by
    intro Q hQ hfQ hQM
    obtain ⟨Q₀, hQ₀, hQ₀Q⟩ := Ideal.exists_minimalPrimes_le
      ((Ideal.span_singleton_le_iff_mem _).2 hfQ)
    by_cases h : Q₀ = P
    · exact h ▸ hQ₀Q
    · exfalso
      have : a ∈ Q₀ := (Finset.inf_le (Finset.mem_erase.2 ⟨h, hfin.mem_toFinset.2 hQ₀⟩) :
        S.inf id ≤ id Q₀) haS
      exact haM (hQM (hQ₀Q this))
  have h1 := ringKrullDim_le_height_of_isMaximal (K := K) M
  have h2 := height_le_height_map_add_one hPM hfP hkey
  have hMP : (M.map (Ideal.Quotient.mk P)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have h3 := Ideal.height_le_ringKrullDim_of_ne_top hMP.ne_top
  calc ringKrullDim A ≤ M.height := h1
    _ ≤ (((M.map (Ideal.Quotient.mk P)).height + 1 : ℕ∞) : WithBot ℕ∞) := by exact_mod_cast h2
    _ ≤ _ := by push_cast; exact add_le_add_left h3 1

end Algebra

section Geometry

variable {K : Type} [Field K] {ι : Type} [Fintype ι]

omit [Fintype ι] in
private theorem mem_vI'' {S : Set (ι → K)} {f : MvPolynomial ι K} :
    f ∈ vanishingIdeal K S ↔ ∀ x ∈ S, eval x f = 0 := by
  simp [mem_vanishingIdeal_iff, aeval_eq_eval]

/-- The affine linear polynomial `∑ aᵢ Xᵢ - b` cutting out `hyperplane a b`. -/
private noncomputable def hypPoly (a : ι → K) (b : K) : MvPolynomial ι K :=
  ∑ i, C (a i) * X i - C b

private theorem eval_hypPoly (a : ι → K) (b : K) (x : ι → K) :
    eval x (hypPoly a b) = ∑ i, a i * x i - b := by
  simp [hypPoly]

omit [Fintype ι] in
/-- A closed set cut by a hypersurface `{g = 0}` is the zero locus of `I(X) + (g)`. -/
private theorem inter_zeroSet_eq {X : Set (ι → K)} (hX : IsZariskiClosed X)
    (g : MvPolynomial ι K) :
    X ∩ zeroSet g = zeroLocus K (vanishingIdeal K X ⊔ Ideal.span {g}) := by
  ext x
  simp only [Set.mem_inter_iff, zeroSet, Set.mem_ofPred_eq, mem_zeroLocus_iff, aeval_eq_eval]
  constructor
  · rintro ⟨hxX, hxg⟩ f hf
    have hle : vanishingIdeal K X ⊔ Ideal.span {g} ≤ RingHom.ker (eval x) := by
      refine sup_le (fun h hh => RingHom.mem_ker.2 (mem_vI''.1 hh x hxX)) ?_
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
      exact hxg
    exact RingHom.mem_ker.1 (hle hf)
  · intro h
    refine ⟨?_, h _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self g))⟩
    rw [← hX]
    refine (mem_zeroLocus_iff).2 fun f hf => ?_
    rw [aeval_eq_eval]
    exact h f (Ideal.mem_sup_left hf)

private theorem hyperplane_eq_zeroSet (a : ι → K) (b : K) :
    hyperplane a b = zeroSet (hypPoly a b) := by
  ext x
  simp [hyperplane, zeroSet, eval_hypPoly, sub_eq_zero]

/-- A prime minimal over `I + (f)` maps to a prime minimal over `(f̄)` in `R ⧸ I`. -/
private theorem map_mem_minimalPrimes {R : Type*} [CommRing R] {I P : Ideal R} {f : R}
    (hP : P ∈ (I ⊔ Ideal.span {f}).minimalPrimes) :
    P.map (Ideal.Quotient.mk I) ∈ (Ideal.span {Ideal.Quotient.mk I f}).minimalPrimes := by
  have hPp := hP.1.1
  have hIP : I ≤ P := le_sup_left.trans hP.1.2
  have hk : RingHom.ker (Ideal.Quotient.mk I) ≤ P := by rwa [Ideal.mk_ker]
  refine ⟨⟨Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hk, ?_⟩,
    fun Q' hQ' hQ'P => ?_⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ (hP.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self f)))
  · have := hQ'.1
    have h1 : I ⊔ Ideal.span {f} ≤ Q'.comap (Ideal.Quotient.mk I) := by
      refine sup_le (fun x hx => ?_) ?_
      · rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hx]
        exact Q'.zero_mem
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        exact hQ'.2 (Ideal.mem_span_singleton_self _)
    have h2 : Q'.comap (Ideal.Quotient.mk I) ≤ P := by
      intro x hx
      have := hQ'P hx
      rwa [Ideal.mem_quotient_iff_mem hIP] at this
    have h3 := hP.2 ⟨Ideal.comap_isPrime _ _, h1⟩ h2
    rw [Ideal.map_le_iff_le_comap]
    exact h3

variable [IsAlgClosed K]

omit [Fintype ι] in
/-- The ideal of a component of `X ∩ {g = 0}` is a minimal prime over `I(X) + (g)`. -/
private theorem vI_mem_minimalPrimes [Finite ι] {X C : Set (ι → K)} (hX : IsZariskiClosed X)
    (g : MvPolynomial ι K) (hC : IsIrredComponent C (X ∩ zeroSet g)) :
    vanishingIdeal K C ∈ (vanishingIdeal K X ⊔ Ideal.span {g}).minimalPrimes := by
  set J := vanishingIdeal K X ⊔ Ideal.span {g}
  have hW : X ∩ zeroSet g = zeroLocus K J := inter_zeroSet_eq hX g
  have hWc : IsZariskiClosed (X ∩ zeroSet g) :=
    isZariskiClosed_inter hX (isZariskiClosed_zeroSet _)
  have hvW : vanishingIdeal K (X ∩ zeroSet g) = J.radical := by
    rw [hW, vanishingIdeal_zeroLocus_eq_radical]
  rw [← Ideal.radical_minimalPrimes, ← hvW]
  refine ⟨⟨hC.1.2, vanishingIdeal_anti_mono hC.2.1⟩, fun Q hQ hQC => ?_⟩
  have := hQ.1
  have hirr : IsIrreducibleVariety (zeroLocus K Q) :=
    ⟨by rw [IsZariskiClosed, IsPrime.vanishingIdeal_zeroLocus (K := K) Q],
      by rw [IsPrime.vanishingIdeal_zeroLocus (K := K) Q]; exact hQ.1⟩
  have h := hC.2.2 (zeroLocus K Q) hirr
    (by rw [← hC.1.1]; exact zeroLocus_anti_mono hQC)
    (by rw [← hWc]; exact zeroLocus_anti_mono hQ.2)
  rw [← h, IsPrime.vanishingIdeal_zeroLocus (K := K) Q]

omit [Fintype ι] in
/-- **Hypersurface sections, lower bound** (Krull's principal ideal theorem in geometric form).
If `X` is irreducible and `C` is an irreducible component of `X ∩ {g = 0}`, then
`dim X ≤ dim C + 1`. -/
theorem vdim_le_vdim_add_one_of_isIrredComponent_inter_zeroSet [Finite ι] {X C : Set (ι → K)}
    (hX : IsIrreducibleVariety X) (g : MvPolynomial ι K)
    (hC : IsIrredComponent C (X ∩ zeroSet g)) : vdim X ≤ vdim C + 1 := by
  have hP := map_mem_minimalPrimes (vI_mem_minimalPrimes hX.1 g hC)
  have := hX.2
  have h := ringKrullDim_le_ringKrullDim_quotient_add_one (K := K) hP
  have hle : vanishingIdeal K X ≤ vanishingIdeal K C :=
    vanishingIdeal_anti_mono (hC.2.1.trans Set.inter_subset_left)
  rw [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hle)] at h
  exact h

end Geometry

/-- **Hyperplane sections**: if `X` is irreducible and not contained in the affine hyperplane `H`,
every irreducible component of `X ∩ H` has dimension `dim X - 1`. -/
theorem hyperplaneSectionThm : HyperplaneSectionThm := by
  intro K _ _ ι _ X a b hX hXH C hC
  have hCX : C ⊆ X := hC.2.1.trans Set.inter_subset_left
  have hCH : C ⊆ hyperplane a b := hC.2.1.trans Set.inter_subset_right
  have hne : C ≠ X := fun h => hXH (h ▸ hCH)
  have hlt := vdim_lt_of_ssubset hX hC.1.1 hCX hne
  have hle := vdim_le_vdim_add_one_of_isIrredComponent_inter_zeroSet hX (hypPoly a b)
    (hyperplane_eq_zeroSet a b ▸ hC)
  obtain ⟨c, -, hc⟩ := exists_vdim_eq_nat (IsIrreducibleVariety.nonempty hC.1)
  obtain ⟨x, -, hx⟩ := exists_vdim_eq_nat (IsIrreducibleVariety.nonempty hX)
  rw [hc, hx] at hlt hle ⊢
  have h1 : c < x := by exact_mod_cast hlt
  have h2 : x ≤ c + 1 := by exact_mod_cast hle
  have : x = c + 1 := by omega
  rw [this]
  norm_cast

end BDH
