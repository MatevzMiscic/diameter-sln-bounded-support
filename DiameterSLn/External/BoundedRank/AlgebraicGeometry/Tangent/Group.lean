import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Tangent.GenericSmooth
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.IdentityComponent

/-!
# Closed subgroups of `SL_n` are smooth (`TangentDimThm`)

Humphreys, Linear Algebraic Groups, §5.5 and §7.3; Borel, I.1.2 and AG.17.

* Translations `y ↦ P y Q` by invertible matrices preserving a set `Y` map tangent spaces of `Y`
  isomorphically (`finrank_tangentSpace_le`); they preserve dimensions and irreducibility
  (`translate_vdim`, `translate_isIrreducibleVariety`).
* The identity component `H₀` (`identityComponentThm`) has a smooth point
  (`exists_finrank_tangentSpace_eq_vdim`), hence by homogeneity `dim T_1 H₀ = dim H₀`.
* `T_1 H = T_1 H₀`: multiply `f ∈ I(H₀)` by `u` vanishing on the other components of `H` with
  `u(1) ≠ 0`. `dim H = dim H₀`: every component of `H` is a translate of `H₀`.
-/

open MvPolynomial Matrix

namespace BDH

namespace TangentAux

open StarAux

section Translate

variable {K : Type} [Field K] {n : Type} [Fintype n]

/-- A translation `y ↦ P y Q` preserving `Y` maps `T_p Y` into `T_{PpQ} Y`. -/
theorem mul_mem_tangentSpace {Y : Set (n × n → K)} (P Q : Matrix n n K)
    (hY : ∀ y ∈ Y, matPt (P * toMat y * Q) ∈ Y) {p v : n × n → K}
    (hv : v ∈ tangentSpace Y p) :
    matPt (P * toMat v * Q) ∈ tangentSpace Y (matPt (P * toMat p * Q)) := by
  classical
  simp only [tangentSpace, Submodule.mem_iInf, LinearMap.mem_ker] at hv ⊢
  intro f hf
  have hf' : bind₁ (conjPM P Q) f ∈ vanishingIdeal K Y := mem_vanishingIdeal'.2 fun x hx => by
    rw [eval_bind₁', conjPM_eval]
    exact mem_vanishingIdeal'.1 hf _ (hY x hx)
  have := hv _ hf'
  rwa [differential_bind₁', differential_conjPM, conjPM_eval] at this

variable [DecidableEq n]

/-- The linear map `v ↦ P v Q` on `n × n → K`. -/
noncomputable def mulLin (P Q : Matrix n n K) : (n × n → K) →ₗ[K] (n × n → K) where
  toFun v := matPt (P * toMat v * Q)
  map_add' v w := by
    have : toMat (v + w) = toMat v + toMat w := rfl
    rw [this, Matrix.mul_add, Matrix.add_mul]
    rfl
  map_smul' c v := by
    have : toMat (c • v) = c • toMat v := rfl
    rw [this, Matrix.mul_smul, Matrix.smul_mul]
    rfl

/-- Translations by invertible matrices preserving `Y` do not decrease `dim T_p Y`. -/
theorem finrank_tangentSpace_le {Y : Set (n × n → K)} (P Q P' Q' : Matrix n n K)
    (hP : P' * P = 1) (hQ : Q * Q' = 1) (hY : ∀ y ∈ Y, matPt (P * toMat y * Q) ∈ Y)
    (p : n × n → K) :
    Module.finrank K (tangentSpace Y p) ≤
      Module.finrank K (tangentSpace Y (matPt (P * toMat p * Q))) := by
  let f := (mulLin P Q).restrict (p := tangentSpace Y p)
    (q := tangentSpace Y (matPt (P * toMat p * Q))) fun v hv => mul_mem_tangentSpace P Q hY hv
  refine LinearMap.finrank_le_finrank_of_injective (f := f) fun v w hvw => ?_
  have h : matPt (P * toMat (v : n × n → K) * Q) = matPt (P * toMat (w : n × n → K) * Q) :=
    congrArg Subtype.val hvw
  have h' := congrArg (fun M => P' * M * Q') (matPt_injective h)
  simp only [← Matrix.mul_assoc, hP, Matrix.one_mul] at h'
  simp only [Matrix.mul_assoc, hQ, Matrix.mul_one] at h'
  exact Subtype.ext (congrArg matPt h')

variable [Infinite K]

/-- The substitution `f ↦ f(P' y)`. -/
noncomputable def substHom (P' : Matrix n n K) :
    MvPolynomial (n × n) K →ₐ[K] MvPolynomial (n × n) K :=
  bind₁ (conjPM P' 1)

omit [Infinite K] in
theorem eval_substHom (P' : Matrix n n K) (y : n × n → K) (f : MvPolynomial (n × n) K) :
    eval y (substHom P' f) = eval (matPt (P' * toMat y)) f := by
  rw [substHom, eval_bind₁', conjPM_eval, Matrix.mul_one]

/-- The substitution by an invertible matrix, as a ring isomorphism. -/
noncomputable def substEquiv (P P' : Matrix n n K) (h1 : P' * P = 1) (h2 : P * P' = 1) :
    MvPolynomial (n × n) K ≃+* MvPolynomial (n × n) K :=
  (AlgEquiv.ofAlgHom (substHom P') (substHom P)
    (AlgHom.ext fun f => MvPolynomial.funext fun y => by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, eval_substHom, toMat_matPt',
        ← Matrix.mul_assoc]
      rw [h2, Matrix.one_mul, matPt_toMat'])
    (AlgHom.ext fun f => MvPolynomial.funext fun y => by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, eval_substHom, toMat_matPt',
        ← Matrix.mul_assoc]
      rw [h1, Matrix.one_mul, matPt_toMat'])).toRingEquiv

omit [Infinite K] in
/-- The vanishing ideal of the translate `P S = {y | P' y ∈ S}`. -/
theorem vanishingIdeal_translate (P P' : Matrix n n K) (h1 : P' * P = 1) (h2 : P * P' = 1)
    (S : Set (n × n → K)) :
    vanishingIdeal K {y | matPt (P' * toMat y) ∈ S} =
      (vanishingIdeal K S).comap (substHom P) := by
  ext f
  rw [Ideal.mem_comap, mem_vanishingIdeal', mem_vanishingIdeal']
  constructor
  · intro h s hs
    rw [eval_substHom]
    apply h
    change matPt (P' * toMat (matPt (P * toMat s))) ∈ S
    rwa [toMat_matPt', ← Matrix.mul_assoc, h1, Matrix.one_mul, matPt_toMat']
  · intro h y hy
    have := h _ hy
    rwa [eval_substHom, toMat_matPt', ← Matrix.mul_assoc, h2, Matrix.one_mul,
      matPt_toMat'] at this

/-- Translates have the same dimension. -/
theorem translate_vdim (P P' : Matrix n n K) (h1 : P' * P = 1) (h2 : P * P' = 1)
    (S : Set (n × n → K)) : vdim {y | matPt (P' * toMat y) ∈ S} = vdim S := by
  rw [vdim, vdim, vanishingIdeal_translate P P' h1 h2 S]
  symm
  refine ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv _ _ (substEquiv P P' h1 h2) ?_)
  rw [Ideal.map_comap_of_equiv]
  rfl

omit [Infinite K] in
/-- Translates of irreducible varieties are irreducible varieties. -/
theorem translate_isIrreducibleVariety (P P' : Matrix n n K) (h1 : P' * P = 1) (h2 : P * P' = 1)
    {S : Set (n × n → K)} (hS : IsIrreducibleVariety S) :
    IsIrreducibleVariety {y | matPt (P' * toMat y) ∈ S} := by
  refine ⟨?_, ?_⟩
  · have := isZariskiClosed_preimage (conjPM P' 1) hS.1
    simpa [conjPM_eval] using this
  · rw [vanishingIdeal_translate P P' h1 h2 S]
    have := hS.2
    exact Ideal.comap_isPrime _ _

end Translate

section Group

open IdCompAux

variable {K : Type} [Field K] {n : Type} [Fintype n] [DecidableEq n]

/-- **Homogeneity**: `dim T_1 H = dim T_h H` for `h ∈ H`. -/
theorem finrank_tangentSpace_sgSet_eq (H : Subgroup (SpecialLinearGroup n K))
    {h : SpecialLinearGroup n K} (hh : h ∈ H) :
    Module.finrank K (tangentSpace (sgSet H) (matPt (1 : Matrix n n K))) =
      Module.finrank K (tangentSpace (sgSet H) (matPt (h : Matrix n n K))) := by
  have hstab : ∀ g ∈ H, ∀ y ∈ sgSet H, matPt ((g : Matrix n n K) * toMat y * 1) ∈ sgSet H := by
    intro g hg y hy
    rw [Matrix.mul_one]
    have := mul_mem_sgSet H ((matPt_mem_sgSet_iff H g).2 hg) hy
    rwa [toMat_matPt'] at this
  apply le_antisymm
  · have := finrank_tangentSpace_le (h : Matrix n n K) 1
      ((h⁻¹ : SpecialLinearGroup n K) : Matrix n n K) 1 (sl_inv_mul h) (Matrix.mul_one 1)
      (hstab h hh) (matPt (1 : Matrix n n K))
    rwa [toMat_matPt', Matrix.mul_one, Matrix.mul_one] at this
  · have := finrank_tangentSpace_le ((h⁻¹ : SpecialLinearGroup n K) : Matrix n n K) 1
      (h : Matrix n n K) 1 (sl_mul_inv h) (Matrix.mul_one 1)
      (hstab h⁻¹ (H.inv_mem hh)) (matPt (h : Matrix n n K))
    rwa [toMat_matPt', Matrix.mul_one, sl_inv_mul] at this

end Group

end TangentAux

open TangentAux StarAux IdCompAux in
/-- **(I5b) Closed subgroups of `SL_n` are smooth**: `dim T_1 H = dim H`. -/
theorem tangentDimThm : TangentDimThm := by
  intro K _ _ n _ _ H hX
  obtain ⟨H₀, hle, hirr, hmax⟩ := identityComponentThm K n H hX
  set e := matPt (1 : Matrix n n K) with he
  have hsub : sgSet H₀ ⊆ sgSet H := by
    intro y hy
    obtain ⟨h, hh, rfl⟩ := (mem_sgSet_iff H₀ y).1 hy
    exact (matPt_mem_sgSet_iff H h).2 (hle hh)
  -- (1) the identity component is smooth at `1`
  have h1 : (Module.finrank K (tangentSpace (sgSet H₀) e) : WithBot ℕ∞) = vdim (sgSet H₀) := by
    obtain ⟨x, hx, hdim⟩ := exists_finrank_tangentSpace_eq_vdim hirr
    obtain ⟨h, hh, rfl⟩ := (mem_sgSet_iff H₀ x).1 hx
    rw [finrank_tangentSpace_sgSet_eq H₀ hh]
    exact hdim
  -- (2) `dim H = dim H₀`: every component of `H` is a translate of a subset of `H₀`
  have h3 : vdim (sgSet H) = vdim (sgSet H₀) := by
    refine le_antisymm ((vdim_le_iff_components hX _).2 fun C hC => ?_) (vdim_mono hsub)
    obtain ⟨c, hc⟩ := IsIrreducibleVariety.nonempty hC.1
    obtain ⟨k, hk, rfl⟩ := (mem_sgSet_iff H c).1 (hC.2.1 hc)
    set T := {y | matPt ((k : Matrix n n K) * toMat y) ∈ C}
    have hTirr : IsIrreducibleVariety T :=
      translate_isIrreducibleVariety ((k⁻¹ : SpecialLinearGroup n K) : Matrix n n K)
        (k : Matrix n n K) (sl_mul_inv k) (sl_inv_mul k) hC.1
    have hTX : T ⊆ sgSet H := by
      intro y hy
      have := mul_mem_sgSet H ((matPt_mem_sgSet_iff H k⁻¹).2 (H.inv_mem hk)) (hC.2.1 hy)
      rwa [toMat_matPt', toMat_matPt', ← Matrix.mul_assoc, sl_inv_mul, Matrix.one_mul,
        matPt_toMat'] at this
    have hTe : e ∈ T := by
      change matPt ((k : Matrix n n K) * toMat (matPt 1)) ∈ C
      rwa [toMat_matPt', Matrix.mul_one]
    have hT0 := hmax T hTirr hTX hTe
    rw [← translate_vdim ((k⁻¹ : SpecialLinearGroup n K) : Matrix n n K) (k : Matrix n n K)
      (sl_mul_inv k) (sl_inv_mul k) C]
    exact vdim_mono hT0
  -- (3) `T_1 H = T_1 H₀`
  have h2 : tangentSpace (sgSet H) e = tangentSpace (sgSet H₀) e := by
    classical
    apply le_antisymm
    · intro v hv
      simp only [tangentSpace, Submodule.mem_iInf, LinearMap.mem_ker] at hv ⊢
      intro f hf
      have hfin := finite_setOf_isIrredComponent hX
      -- a polynomial vanishing on the components other than `H₀`, nonzero at `1`
      have hU : ∀ C, IsIrredComponent C (sgSet H) → C ≠ sgSet H₀ →
          ∃ u ∈ vanishingIdeal K C, eval e u ≠ 0 := by
        intro C hC hne
        by_contra hcon
        push Not at hcon
        have heC : e ∈ C := mem_of_isZariskiClosed hC.1.1 hcon
        exact hne (hC.2.2 _ hirr (hmax C hC.1 hC.2.1 heC) hsub).symm
      let U : Set (n × n → K) → MvPolynomial (n × n) K := fun C =>
        if h : IsIrredComponent C (sgSet H) ∧ C ≠ sgSet H₀ then (hU C h.1 h.2).choose else 1
      have hUe : ∀ C, eval e (U C) ≠ 0 := by
        intro C
        by_cases h : IsIrredComponent C (sgSet H) ∧ C ≠ sgSet H₀
        · simp only [U]
          split_ifs
          exact (hU C h.1 h.2).choose_spec.2
        · simp [U, h]
      have hUC : ∀ C, IsIrredComponent C (sgSet H) → C ≠ sgSet H₀ →
          U C ∈ vanishingIdeal K C := by
        intro C hC hne
        have h : IsIrredComponent C (sgSet H) ∧ C ≠ sgSet H₀ := ⟨hC, hne⟩
        simp only [U]
        split_ifs
        exact (hU C hC hne).choose_spec.1
      set u := ∏ C ∈ hfin.toFinset, U C
      have hue : eval e u ≠ 0 := by
        rw [map_prod]
        exact Finset.prod_ne_zero_iff.2 fun C _ => hUe C
      have huf : u * f ∈ vanishingIdeal K (sgSet H) := by
        refine mem_vanishingIdeal'.2 fun y hy => ?_
        rw [eq_sUnion_isIrredComponent hX] at hy
        obtain ⟨C, hC, hyC⟩ := hy
        by_cases hC0 : C = sgSet H₀
        · subst hC0
          rw [map_mul, mem_vanishingIdeal'.1 hf y hyC, mul_zero]
        · rw [map_mul, map_prod, Finset.prod_eq_zero (i := C) (hfin.mem_toFinset.2 hC)
            (mem_vanishingIdeal'.1 (hUC C hC hC0) y hyC), zero_mul]
      have := hv _ huf
      rw [differential_mul', mem_vanishingIdeal'.1 hf e (one_mem_sgSet' H₀), zero_mul,
        add_zero] at this
      exact (mul_eq_zero.1 this).resolve_left hue
    · intro v hv
      simp only [tangentSpace, Submodule.mem_iInf, LinearMap.mem_ker] at hv ⊢
      exact fun f hf => hv f (vanishingIdeal_anti_mono hsub hf)
  rw [h2, h3, h1]

end BDH
