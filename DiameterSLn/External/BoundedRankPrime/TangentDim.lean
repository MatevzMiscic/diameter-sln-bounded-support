import DiameterSLn.External.BoundedRankPrime.Defs
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Tangent.GenericSmooth

/-!
# [BDH21] helper H1: the tangent space is at least as large as the dimension

Proof (as for `BDH.TangentAux.exists_finrank_tangentSpace_eq_vdim`): with `I(C) = (g_r)` and
`A = K[x]/I(C)`, `T_x C` is the kernel of the Jacobian `J(x)`, and the generic kernel (over
`Frac A`) has dimension `dim C`. The rank of `J(x)` is at most the generic rank: a nonzero
`r × r` minor of `J(x)` is the image of a minor of `J` over `A`, which is then nonzero.
-/

namespace BDH21

open BDH MvPolynomial Module BDH.TangentAux

section Minor

open Matrix

variable {K : Type*} [Field K] {σ ι : Type*} [Finite σ] [Fintype ι]

/-- A square matrix over a field of full rank has nonzero determinant. -/
private theorem det_ne_zero_of_rank_eq {m : Type*} [Fintype m] [DecidableEq m]
    {Q : Matrix m m K} (h : Q.rank = Fintype.card m) : Q.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have h1 := LinearMap.finrank_range_add_finrank_ker Q.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h1
  change Q.rank + _ = _ at h1
  have h2 : finrank K (LinearMap.ker Q.mulVecLin) = 0 := by omega
  rw [Submodule.finrank_eq_zero] at h2
  exact hv0 ((Submodule.eq_bot_iff _).1 h2 v hv)

/-- **Minors.** A matrix of rank `r` over a field has an `r × r` submatrix with nonzero
determinant. -/
private theorem exists_submatrix_det_ne_zero (M : Matrix σ ι K) :
    ∃ (f : Fin M.rank → σ) (g : Fin M.rank → ι), (M.submatrix f g).det ≠ 0 := by
  classical
  have := Fintype.ofFinite σ
  obtain ⟨κ₁, f, hf, hsp₁, hli₁⟩ := exists_linearIndependent' K M.row
  have : Finite κ₁ := Finite.of_injective f hf
  have := Fintype.ofFinite κ₁
  have hc₁ : Fintype.card κ₁ = M.rank := by
    rw [M.rank_eq_finrank_span_row, ← hsp₁, finrank_span_eq_card hli₁]
  set N := M.submatrix f id with hN
  have hNrow : N.row = M.row ∘ f := rfl
  have hNr : N.rank = Fintype.card κ₁ := (hNrow ▸ hli₁).rank_matrix
  obtain ⟨κ₂, g, hg, hsp₂, hli₂⟩ := exists_linearIndependent' K (Nᵀ).row
  have : Finite κ₂ := Finite.of_injective g hg
  have := Fintype.ofFinite κ₂
  have hc₂ : Fintype.card κ₂ = M.rank := by
    rw [← hc₁, ← hNr, ← N.rank_transpose, (Nᵀ).rank_eq_finrank_span_row, ← hsp₂,
      finrank_span_eq_card hli₂]
  set P := M.submatrix f g with hP
  have hProw : (Pᵀ).row = (Nᵀ).row ∘ g := rfl
  have hPr : (Pᵀ).rank = Fintype.card κ₂ := (hProw ▸ hli₂).rank_matrix
  let e₁ : Fin M.rank ≃ κ₁ := (Fintype.equivFinOfCardEq hc₁).symm
  let e₂ : Fin M.rank ≃ κ₂ := (Fintype.equivFinOfCardEq hc₂).symm
  refine ⟨f ∘ e₁, g ∘ e₂, det_ne_zero_of_rank_eq ?_⟩
  have : M.submatrix (f ∘ e₁) (g ∘ e₂) = P.submatrix e₁ e₂ := rfl
  rw [this, Matrix.rank_submatrix, ← P.rank_transpose, hPr, hc₂, Fintype.card_fin]

/-- **The rank of a specialisation is at most the generic rank.** -/
private theorem rank_map_le_generic {A : Type*} [CommRing A] [IsDomain A] (J : Matrix σ ι A)
    (φ : A →+* K) : (J.map φ).rank ≤ (J.map (algebraMap A (FractionRing A))).rank := by
  classical
  obtain ⟨f, g, hfg⟩ := exists_submatrix_det_ne_zero (J.map φ)
  have h1 : φ (J.submatrix f g).det ≠ 0 := by
    rw [RingHom.map_det]; exact hfg
  have h2 : (J.submatrix f g).det ≠ 0 := fun h => h1 (by rw [h, map_zero])
  have h3 : ((J.map (algebraMap A (FractionRing A))).submatrix f g).det ≠ 0 := by
    change ((J.submatrix f g).map (algebraMap A (FractionRing A))).det ≠ 0
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).2 h2
  have h4 := Matrix.rank_of_det_ne_zero h3
  rw [Fintype.card_fin] at h4
  rw [← h4]
  exact Matrix.rank_submatrix_le _ _ _

end Minor

variable {L : Type} [Field L] {ι : Type} [Fintype ι]

/-- **H1(a)**. For `C` irreducible over an algebraically closed field and every `x ∈ C`,
`dim C ≤ dim T_x C`. -/
theorem vdim_le_finrank_tangentSpace [IsAlgClosed L] {C : Set (ι → L)}
    (hC : IsIrreducibleVariety C) {x : ι → L} (hx : x ∈ C) :
    vdim C ≤ (finrank L (tangentSpace C x) : WithBot ℕ∞) := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (vanishingIdeal L C) : (vanishingIdeal L C).FG)
  let g : s → MvPolynomial ι L := Subtype.val
  have hg : Ideal.span (Set.range g) = vanishingIdeal L C := by
    rw [Subtype.range_coe]
    exact hs
  set A := MvPolynomial ι L ⧸ Ideal.span (Set.range g)
  have : (Ideal.span (Set.range g)).IsPrime := hg ▸ hC.2
  have : Algebra.FiniteType L A := inferInstance
  set JA := (jacMat g).map (Ideal.Quotient.mk (Ideal.span (Set.range g)))
  have hker : ∀ a ∈ Ideal.span (Set.range g), eval x a = 0 := fun a ha => by
    rw [hg] at ha
    exact StarAux.mem_vanishingIdeal'.1 ha x hx
  let φ : A →+* L := Ideal.Quotient.lift _ (eval x) hker
  have hφ : JA.map φ = (jacMat g).map (eval x) := by
    ext r i
    exact Ideal.Quotient.lift_mk (Ideal.span (Set.range g)) (eval x) hker
  have hrank : ((jacMat g).map (eval x)).rank ≤
      (JA.map (algebraMap A (FractionRing A))).rank := hφ ▸ rank_map_le_generic JA φ
  have h1 := LinearMap.finrank_range_add_finrank_ker ((jacMat g).map (eval x)).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker
    (JA.map (algebraMap A (FractionRing A))).mulVecLin
  have h3 : Module.finrank (FractionRing A)
      (LinearMap.ker (JA.map (algebraMap A (FractionRing A))).mulVecLin) =
      Module.finrank (FractionRing A) Ω[FractionRing A⁄L] :=
    TangentAux.finrank_ker_jac_eq_finrank_kaehler g
  have h4 : (Module.finrank (FractionRing A) Ω[FractionRing A⁄L] : WithBot ℕ∞) =
      ringKrullDim A := TangentAux.finrank_kaehler_fractionRing L A
  rw [Module.finrank_fintype_fun_eq_card] at h1 h2
  change Matrix.rank _ + _ = _ at h1
  change (JA.map (algebraMap A (FractionRing A))).rank + _ = _ at h2
  have h5 : Module.finrank (FractionRing A) Ω[FractionRing A⁄L] ≤
      Module.finrank L (LinearMap.ker ((jacMat g).map (eval x)).mulVecLin) := by omega
  rw [TangentAux.tangentSpace_eq_ker g hg hx, vdim, ← hg, ← h4]
  exact_mod_cast h5

/-- `T_x C ⊆ T_x X` for `C ⊆ X`: more polynomials vanish on `C`. -/
private theorem tangentSpace_mono {C X : Set (ι → L)} (h : C ⊆ X) (x : ι → L) :
    tangentSpace C x ≤ tangentSpace X x := by
  intro v hv
  simp only [tangentSpace, Submodule.mem_iInf] at hv ⊢
  intro f hf
  exact hv f (vanishingIdeal_anti_mono h hf)

/-- **H1(b)**. For an irreducible component `C` of `X` and `x ∈ C`, `dim C ≤ dim T_x X`. -/
theorem vdim_component_le_finrank_tangentSpace [IsAlgClosed L] {X C : Set (ι → L)}
    (hC : IsIrredComponent C X) {x : ι → L} (hx : x ∈ C) :
    vdim C ≤ (finrank L (tangentSpace X x) : WithBot ℕ∞) :=
  (vdim_le_finrank_tangentSpace hC.1 hx).trans
    (by exact_mod_cast Submodule.finrank_mono (tangentSpace_mono hC.2.1 x))

end BDH21
