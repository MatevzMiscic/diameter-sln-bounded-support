import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Tangent.Kaehler

/-!
# Generic linear projections are separable

For an irreducible variety `X ⊆ K^ι` of dimension `r` (`K` algebraically closed) and a matrix
`M : Fin r → ι → K`, let `yᵢ = ∑ⱼ M i j xⱼ` in the function field `L = Frac K[X]`. Outside the zero
set of a nonzero polynomial in the entries of `M`, the `yᵢ` are algebraically independent over `K`
and `L` is a finite separable extension of `K(y)` (`exists_ne_zero_isSeparable_proj`).

Proof. `Ω[L⁄K]` has dimension `r` (`TangentAux.finrank_kaehler_fractionRing`) and is spanned by the
`dxⱼ` (`span_D_coord`); so some `r` of the `dxⱼ` form a basis. Fix a basis `b` of `Ω[L⁄K]`; the
condition "`dy₁, …, dy_r` is a basis" is `det_b (dy) ≠ 0`, the value at `M` of a polynomial `P` with
coefficients in `L`, nonzero at a selection matrix. A `K`-linear form `f : L → K` with
`f (P M₀) ≠ 0` turns `P` into a nonzero polynomial `h` over `K` with `h(M) = f (P(M))`
(`eval_descend`). If `dy` is a basis, `Ω[L⁄K(y)] = 0` (the surjection `Ω[L⁄K] → Ω[L⁄K(y)]` kills
every `dyᵢ`), so `L / K(y)` is formally unramified, hence separable
(`Algebra.FormallyUnramified.iff_isSeparable`), algebraic and finite; and the `yᵢ` are then a
transcendence basis since `trdeg_K L = r`.
-/

open MvPolynomial

namespace BDH

namespace SepAux

variable {K : Type} [Field K] {ι : Type} [Fintype ι]

/-- The coordinate `xⱼ` in the fraction field of `K[x]/I`. -/
noncomputable def coordFF (I : Ideal (MvPolynomial ι K)) (j : ι) :
    FractionRing (MvPolynomial ι K ⧸ I) :=
  algebraMap _ _ (Ideal.Quotient.mk I (X j))

omit [Fintype ι] in
/-- The `dxⱼ` span `Ω[Frac(K[x]/I)⁄K]`. -/
theorem span_D_coord (I : Ideal (MvPolynomial ι K)) [I.IsPrime] :
    Submodule.span (FractionRing (MvPolynomial ι K ⧸ I))
      (Set.range fun j => KaehlerDifferential.D K (FractionRing (MvPolynomial ι K ⧸ I))
        (coordFF I j)) = ⊤ := by
  set A := MvPolynomial ι K ⧸ I
  set L := FractionRing A
  set W := Submodule.span L (Set.range fun j => KaehlerDifferential.D K L (coordFF I j))
  have hA : ∀ p : MvPolynomial ι K,
      KaehlerDifferential.D K L (algebraMap A L (Ideal.Quotient.mk I p)) ∈ W := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      have : algebraMap A L (Ideal.Quotient.mk I (C a)) = algebraMap K L a := by
        rw [IsScalarTower.algebraMap_apply K A L]; rfl
      rw [this, Derivation.map_algebraMap]; exact zero_mem _
    | add p q hp hq => rw [map_add, map_add, Derivation.map_add]; exact add_mem hp hq
    | mul_X p j hp =>
      rw [map_mul, map_mul, Derivation.leibniz]
      refine add_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ hp)
      exact Submodule.subset_span ⟨j, rfl⟩
  rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨l, rfl⟩
  obtain ⟨a, s, -, rfl⟩ := IsFractionRing.div_surjective (A := A) l
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective s
  rw [SetLike.mem_coe, Derivation.leibniz_div]
  exact Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ (hA p))
    (Submodule.smul_mem _ _ (hA q)))

/-- Apply a `K`-linear form `f : L → K` to the coefficients of a polynomial over `L`. -/
noncomputable def descend {L : Type} [Field L] [Algebra K L] {σ : Type} (f : L →ₗ[K] K)
    (P : MvPolynomial σ L) : MvPolynomial σ K :=
  ∑ u ∈ P.support, monomial u (f (P.coeff u))

theorem eval_descend {L : Type} [Field L] [Algebra K L] {σ : Type} (f : L →ₗ[K] K)
    (P : MvPolynomial σ L) (m : σ → K) :
    eval m (descend f P) = f (eval (fun s => algebraMap K L (m s)) P) := by
  classical
  conv_rhs => rw [P.as_sum]
  simp only [descend, map_sum, eval_monomial]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [show (u.prod fun n e => algebraMap K L (m n) ^ e) = algebraMap K L (u.prod fun n e => m n ^ e)
    by simp [map_finsuppProd], mul_comm (P.coeff u), ← Algebra.smul_def, f.map_smul, smul_eq_mul,
    mul_comm]

end SepAux

open SepAux

/-- The linear forms `yᵢ = ∑ⱼ M i j xⱼ` in the function field `Frac(K[x]/I)`. -/
noncomputable def projForm {K : Type} [Field K] {ι : Type} [Fintype ι]
    (I : Ideal (MvPolynomial ι K)) {τ : Type} (M : τ → ι → K) (i : τ) :
    FractionRing (MvPolynomial ι K ⧸ I) :=
  algebraMap _ _ (Ideal.Quotient.mk I (∑ j, C (M i j) * X j))

theorem projForm_eq_sum {K : Type} [Field K] {ι : Type} [Fintype ι]
    (I : Ideal (MvPolynomial ι K)) {τ : Type} (M : τ → ι → K) (i : τ) :
    projForm I M i = ∑ j, M i j • coordFF I j := by
  simp only [projForm, coordFF, map_sum, map_mul, Algebra.smul_def]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial ι K ⧸ I)]
  rfl

/-- **SEP** for a prime ideal: if `dim K[x]/I = r`, then for `M` outside a hypersurface the linear
forms `y = M x` are algebraically independent and `Frac(K[x]/I)` is a finite separable extension of
`K(y)`, with `Ω[Frac(K[x]/I)⁄K(y)] = 0`. -/
theorem exists_ne_zero_isSeparable_proj_ideal {K : Type} [Field K] [IsAlgClosed K] {ι : Type}
    [Fintype ι] (I : Ideal (MvPolynomial ι K)) [I.IsPrime] {r : ℕ}
    (hr : ringKrullDim (MvPolynomial ι K ⧸ I) = r) :
    ∃ h : MvPolynomial (Fin r × ι) K, h ≠ 0 ∧ ∀ M : Fin r → ι → K,
      eval (fun p => M p.1 p.2) h ≠ 0 →
      AlgebraicIndependent K (projForm I M) ∧
      Algebra.IsSeparable (IntermediateField.adjoin K (Set.range (projForm I M)))
        (FractionRing (MvPolynomial ι K ⧸ I)) ∧
      FiniteDimensional (IntermediateField.adjoin K (Set.range (projForm I M)))
        (FractionRing (MvPolynomial ι K ⧸ I)) ∧
      Subsingleton Ω[FractionRing (MvPolynomial ι K ⧸ I)⁄
        IntermediateField.adjoin K (Set.range (projForm I M))] := by
  classical
  set A := MvPolynomial ι K ⧸ I
  set L := FractionRing A
  set V := Ω[L⁄K]
  have hfinr : Module.finrank L V = r := by
    have h := TangentAux.finrank_kaehler_fractionRing K A
    rw [hr] at h
    exact_mod_cast h
  have hspan := span_D_coord (K := K) I
  set dx : ι → V := fun j => KaehlerDifferential.D K L (coordFF I j)
  -- `dy` in terms of `dx`
  have hdy : ∀ (M : Fin r → ι → K) (i : Fin r),
      KaehlerDifferential.D K L (projForm I M i) = ∑ j, M i j • dx j := by
    intro M i
    rw [projForm_eq_sum, map_sum]
    simp only [Derivation.map_smul, dx]
  -- a selection of `r` of the `dxⱼ` that is linearly independent
  obtain ⟨b, hbt, hbspan, hbli⟩ := exists_linearIndependent L (Set.range dx)
  have hbfin : b.Finite := (Set.finite_range dx).subset hbt
  let := hbfin.fintype
  have hbtop : Submodule.span L b = ⊤ := hbspan.trans hspan
  have hcard : Fintype.card b = r := by
    rw [← hfinr, Module.finrank_eq_card_basis (Module.Basis.mk hbli (by
      rw [Subtype.range_coe]; exact hbtop.ge))]
  let e : Fin r ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  have hsel : ∀ i, ∃ j, dx j = (e i : V) := fun i => hbt (e i).2
  choose sel hsel using hsel
  let M₀ : Fin r → ι → K := fun i j => if j = sel i then 1 else 0
  have hM₀ : ∀ i, KaehlerDifferential.D K L (projForm I M₀ i) = (e i : V) := by
    intro i
    rw [hdy, ← hsel i]
    simp [M₀, ite_smul]
  -- a basis of `Ω` and the determinant polynomial
  have : FiniteDimensional L V := Module.Finite.of_basis (Module.Basis.mk hbli (by
      rw [Subtype.range_coe]; exact hbtop.ge))
  let bV : Module.Basis (Fin r) L V := Module.finBasisOfFinrankEq L V hfinr
  let P : MvPolynomial (Fin r × ι) L :=
    (Matrix.of fun k i => ∑ j, C (bV.repr (dx j) k) * X (i, j)).det
  have hP : ∀ M : Fin r → ι → K,
      eval (fun p => algebraMap K L (M p.1 p.2)) P =
        bV.det (fun i => KaehlerDifferential.D K L (projForm I M i)) := by
    intro M
    rw [Module.Basis.det_apply, RingHom.map_det]
    congr 1
    ext k i
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Module.Basis.toMatrix_apply, hdy, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      eval_mul, eval_C, eval_X]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← algebraMap_smul L (M i j) (dx j), map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  have hunit : ∀ M : Fin r → ι → K, eval (fun p => algebraMap K L (M p.1 p.2)) P ≠ 0 →
      Submodule.span L (Set.range fun i => KaehlerDifferential.D K L (projForm I M i)) = ⊤ := by
    intro M hM
    rw [hP] at hM
    exact ((Module.Basis.is_basis_iff_det bV).2 (isUnit_iff_ne_zero.2 hM)).2
  have hP0 : eval (fun p => algebraMap K L (M₀ p.1 p.2)) P ≠ 0 := by
    rw [hP]
    have hli : LinearIndependent L (fun i => KaehlerDifferential.D K L (projForm I M₀ i)) := by
      have : (fun i => KaehlerDifferential.D K L (projForm I M₀ i)) = ((↑) : b → V) ∘ e :=
        funext hM₀
      rw [this]; exact hbli.comp e e.injective
    refine isUnit_iff_ne_zero.1 ((Module.Basis.is_basis_iff_det bV).1 ⟨hli, ?_⟩)
    exact hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin]; exact hfinr.symm)
  obtain ⟨f, hf⟩ : ∃ f : L →ₗ[K] K, f (eval (fun p => algebraMap K L (M₀ p.1 p.2)) P) ≠ 0 := by
    by_contra! H
    exact hP0 ((Module.forall_dual_apply_eq_zero_iff K _).1 H)
  refine ⟨descend f P, fun h0 => ?_, fun M hM => ?_⟩
  · have := eval_descend f P (fun p => M₀ p.1 p.2)
    rw [h0, map_zero] at this
    exact hf this.symm
  rw [eval_descend] at hM
  have hspanM := hunit M (fun h => hM (by rw [h, map_zero]))
  set F := IntermediateField.adjoin K (Set.range (projForm I M))
  have hzero : KaehlerDifferential.map K F L L = 0 := by
    refine LinearMap.ext_on_range hspanM fun i => ?_
    rw [KaehlerDifferential.map_D, LinearMap.zero_apply, Algebra.algebraMap_self_apply]
    have hmem : projForm I M i ∈ F := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    exact (KaehlerDifferential.D F L).map_algebraMap (⟨_, hmem⟩ : F)
  have hsub : Subsingleton Ω[L⁄F] := by
    refine subsingleton_of_forall_eq 0 fun ω => ?_
    obtain ⟨ω', rfl⟩ := KaehlerDifferential.map_surjective K F L ω
    rw [hzero, LinearMap.zero_apply]
  have : Algebra.EssFiniteType F L := Algebra.EssFiniteType.of_comp K F L
  have : Algebra.FormallyUnramified F L := ⟨hsub⟩
  have hsep : Algebra.IsSeparable F L := (Algebra.FormallyUnramified.iff_isSeparable F L).1 this
  have : Algebra.IsAlgebraic F L := inferInstance
  have hfd : FiniteDimensional F L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range (projForm I M))) L :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 this
  obtain ⟨d, hd1, hd2⟩ := TangentAux.trdeg_fractionRing_eq_ringKrullDim K A
  have hdr : d = r := by
    have := hd2.symm.trans hr
    exact_mod_cast this
  refine ⟨(Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K _ ?_).1, hsep, hfd,
    hsub⟩
  rw [hd1, Cardinal.mk_fintype, Fintype.card_fin, hdr]

/-- **SEP**. For an irreducible variety `X ⊆ K^ι` of dimension `r` over an algebraically closed
field `K`, there is a nonzero polynomial `h` in the entries of `M : Fin r → ι → K` such that
whenever `h(M) ≠ 0` the linear forms `yᵢ = ∑ⱼ M i j xⱼ` are algebraically independent in the
function field `L = Frac K[X]`, and `L` is a finite separable extension of `K(y)` with
`Ω[L⁄K(y)] = 0`. The field structure on `L` comes from the primality `hX.2` of `I(X)`; under
`haveI := hX.2` the conclusion is that of `exists_ne_zero_isSeparable_proj_ideal`. -/
theorem exists_ne_zero_isSeparable_proj {K : Type} [Field K] [IsAlgClosed K] {ι : Type}
    [Fintype ι] {X : Set (ι → K)} (hX : IsIrreducibleVariety X) {r : ℕ} (hr : vdim X = r) :
    haveI := hX.2
    ∃ h : MvPolynomial (Fin r × ι) K, h ≠ 0 ∧ ∀ M : Fin r → ι → K,
      eval (fun p => M p.1 p.2) h ≠ 0 →
      AlgebraicIndependent K (projForm (vanishingIdeal K X) M) ∧
      Algebra.IsSeparable
        (IntermediateField.adjoin K (Set.range (projForm (vanishingIdeal K X) M)))
        (FractionRing (MvPolynomial ι K ⧸ vanishingIdeal K X)) ∧
      FiniteDimensional
        (IntermediateField.adjoin K (Set.range (projForm (vanishingIdeal K X) M)))
        (FractionRing (MvPolynomial ι K ⧸ vanishingIdeal K X)) ∧
      Subsingleton Ω[FractionRing (MvPolynomial ι K ⧸ vanishingIdeal K X)⁄
        IntermediateField.adjoin K (Set.range (projForm (vanishingIdeal K X) M))] := by
  have := hX.2
  exact exists_ne_zero_isSeparable_proj_ideal (vanishingIdeal K X) hr

end BDH
