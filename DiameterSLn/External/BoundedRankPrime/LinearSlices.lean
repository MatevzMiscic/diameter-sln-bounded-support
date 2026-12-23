import DiameterSLn.External.BoundedRankPrime.Defs

/-!
# [BDH21] helper H2: linear automorphisms and slices

Used in Prop 3.2 (translates `a · V`) and Cor 3.5 (`deg V_j ≤ deg V`).

A linear automorphism `e` acts on polynomials by `f ↦ f ∘ e`, a ring automorphism `ψ_e`, and
`I(e(S)) = ψ_e⁻¹(I(S))`; this gives closedness, dimension and irreducibility. Degree: (I4b)
(`DegreeImageThm`) for `e` and `e⁻¹`. Slices: the slice is the projection of `V ∩ L` with `L`
linear, so its degree is bounded by (I4a) and (I4b) (as `BDH.varietyDegree_sliceHead_le`, whose
private helpers are copied here); its coordinate ring is a quotient of that of `V`.
-/

namespace BDH21

open BDH MvPolynomial

variable {L : Type} [Field L] {ι : Type} [Fintype ι]

section Helpers

variable {σ τ : Type}

private theorem eval_bind₁' (g : PolyMap L σ τ) (x : σ → L) (f : MvPolynomial τ L) :
    eval x (bind₁ g f) = eval (g.eval x) f := by
  rw [← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
  erw [aeval_bind₁]
  rfl

/-- The preimage of a closed set under a polynomial map is closed (copy of a private lemma of
`External/BoundedRank/DimEst/Slices.lean`). -/
private theorem isZariskiClosed_preimage_polyMap {Y : Set (τ → L)}
    (hY : IsZariskiClosed Y) (g : PolyMap L σ τ) : IsZariskiClosed (g.eval ⁻¹' Y) := by
  obtain ⟨P, hP⟩ := isZariskiClosed_iff.1 hY
  refine isZariskiClosed_iff.2 ⟨bind₁ g '' P, fun x => ?_⟩
  simp only [Set.mem_preimage, hP, Set.forall_mem_image, eval_bind₁']

/-- A closed set cut by one more polynomial is closed (copy from `Slices.lean`). -/
private theorem isZariskiClosed_inter_zeroSet {X : Set (σ → L)}
    (hX : IsZariskiClosed X) (Q : MvPolynomial σ L) : IsZariskiClosed (X ∩ zeroSet Q) := by
  obtain ⟨P, hP⟩ := isZariskiClosed_iff.1 hX
  refine isZariskiClosed_iff.2 ⟨insert Q P, fun x => ?_⟩
  simp only [Set.mem_inter_iff, hP, zeroSet, Set.mem_ofPred_eq, Set.forall_mem_insert]
  tauto

private theorem vdim_le_card' [Fintype σ] (S : Set (σ → L)) :
    vdim S ≤ (Fintype.card σ : WithBot ℕ∞) := by
  refine (ringKrullDim_quotient_le _).trans ?_
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card]

/-- Abstract degree bound for slices (copy of the private lemma of `Slices.lean`): cut a closed
`Y` by polynomials of degree `≤ 1`, then project by a polynomial map of `mdeg ≤ 1` onto a closed
set `T`; then `deg T ≤ deg Y`. -/
private theorem varietyDegree_le_of_linear_cut_proj [IsAlgClosed L]
    (hHyp : DegreeHypersurfaceThm) (hImg : DegreeImageThm) {κ τ' ι' : Type} [Fintype κ]
    [Finite τ'] [Fintype ι'] {Y : Set (κ → L)} (hY : IsZariskiClosed Y)
    (Q : τ' → MvPolynomial κ L) (hQ : ∀ t, (Q t).totalDegree ≤ 1) (f : PolyMap L κ ι')
    (hf : f.mdeg ≤ 1) {T : Set (ι' → L)} (hTc : IsZariskiClosed T)
    (himg : f.eval '' {x ∈ Y | ∀ t, eval x (Q t) = 0} = T) :
    varietyDegree T ≤ varietyDegree Y := by
  classical
  have := Fintype.ofFinite τ'
  have step : ∀ s : Finset τ', IsZariskiClosed {x ∈ Y | ∀ t ∈ s, eval x (Q t) = 0} ∧
      varietyDegree {x ∈ Y | ∀ t ∈ s, eval x (Q t) = 0} ≤ varietyDegree Y := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h0 : {x ∈ Y | ∀ t ∈ (∅ : Finset τ'), eval x (Q t) = 0} = Y := by ext; simp
      rw [h0]
      exact ⟨hY, le_rfl⟩
    | insert t s _ ih =>
      have heq : {x ∈ Y | ∀ t' ∈ insert t s, eval x (Q t') = 0} =
          {x ∈ Y | ∀ t' ∈ s, eval x (Q t') = 0} ∩ zeroSet (Q t) := by
        ext x
        simp only [Finset.mem_insert, forall_eq_or_imp, Set.mem_ofPred_eq, Set.mem_inter_iff,
          zeroSet]
        tauto
      rw [heq]
      refine ⟨isZariskiClosed_inter_zeroSet ih.1 _, ?_⟩
      have h := hHyp L κ _ (Q t) ih.1
      have h1 : max 1 (Q t).totalDegree = 1 := max_eq_left (hQ t)
      rw [h1, Nat.cast_one, mul_one] at h
      exact h.trans ih.2
  obtain ⟨hc, hd⟩ := step Finset.univ
  have hset : {x ∈ Y | ∀ t ∈ (Finset.univ : Finset τ'), eval x (Q t) = 0} =
      {x ∈ Y | ∀ t, eval x (Q t) = 0} := by simp
  rw [hset] at hc hd
  have hzcl : zcl (f.eval '' {x ∈ Y | ∀ t, eval x (Q t) = 0}) = T := by
    rw [himg]; exact hTc
  have h := hImg L κ ι' _ f hc _ (vdim_le_card' _)
  rw [max_eq_left hf, Nat.cast_one, one_pow, mul_one, hzcl] at h
  exact h.trans hd

end Helpers

section Linear

open Classical in
/-- The polynomial map of a linear map `g : 𝔸^ι → 𝔸^ι`. -/
private noncomputable def linPoly (g : (ι → L) →ₗ[L] (ι → L)) : PolyMap L ι ι :=
  fun i => ∑ j, C (g (fun k => if j = k then 1 else 0) i) * X j

private theorem linPoly_eval (g : (ι → L) →ₗ[L] (ι → L)) (x : ι → L) :
    (linPoly g).eval x = g x := by
  classical
  funext i
  conv_rhs => rw [LinearMap.pi_apply_eq_sum_univ g x]
  simp [PolyMap.eval, linPoly, Finset.sum_apply, mul_comm]

private theorem linPoly_mdeg (g : (ι → L) →ₗ[L] (ι → L)) : (linPoly g).mdeg ≤ 1 := by
  refine Finset.sup_le fun i _ => (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_X j).le

/-- Substitution `f ↦ f ∘ g`. -/
private noncomputable def linSubst (g : (ι → L) →ₗ[L] (ι → L)) :
    MvPolynomial ι L →+* MvPolynomial ι L :=
  (bind₁ (linPoly g)).toRingHom

private theorem eval_linSubst (g : (ι → L) →ₗ[L] (ι → L)) (x : ι → L) (f : MvPolynomial ι L) :
    eval x (linSubst g f) = eval (g x) f := by
  rw [linSubst, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, eval_bind₁', linPoly_eval]

/-- `f ↦ f ∘ e`, a ring automorphism of `L[x]` (`L` infinite). -/
private noncomputable def linEquiv [Infinite L] (e : (ι → L) ≃ₗ[L] (ι → L)) :
    MvPolynomial ι L ≃+* MvPolynomial ι L :=
  RingEquiv.ofRingHom (linSubst (e : (ι → L) →ₗ[L] (ι → L)))
    (linSubst (e.symm : (ι → L) →ₗ[L] (ι → L)))
    (RingHom.ext fun f => MvPolynomial.funext fun x => by
      simp only [RingHom.comp_apply, RingHom.id_apply, eval_linSubst, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply])
    (RingHom.ext fun f => MvPolynomial.funext fun x => by
      simp only [RingHom.comp_apply, RingHom.id_apply, eval_linSubst, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply])

private theorem linEquiv_apply [Infinite L] (e : (ι → L) ≃ₗ[L] (ι → L)) (f : MvPolynomial ι L) :
    linEquiv e f = linSubst (e : (ι → L) →ₗ[L] (ι → L)) f := rfl

/-- `I(e(S)) = ψ_e⁻¹ (I(S))`. -/
private theorem vanishingIdeal_image [Infinite L] (e : (ι → L) ≃ₗ[L] (ι → L)) (S : Set (ι → L)) :
    vanishingIdeal L (e '' S) = (vanishingIdeal L S).comap (linEquiv e) := by
  ext f
  simp only [Ideal.mem_comap, StarAux.mem_vanishingIdeal', Set.forall_mem_image, linEquiv_apply,
    eval_linSubst, LinearEquiv.coe_coe]

private theorem image_eq_preimage (e : (ι → L) ≃ₗ[L] (ι → L)) (S : Set (ι → L)) :
    e '' S = (linPoly (e.symm : (ι → L) →ₗ[L] (ι → L))).eval ⁻¹' S := by
  ext x
  simp only [Set.mem_preimage, linPoly_eval, LinearEquiv.coe_coe]
  exact e.toEquiv.image_eq_preimage_symm S ▸ Iff.rfl

omit [Fintype ι] in
private theorem isZariskiClosed_image [Finite ι] (e : (ι → L) ≃ₗ[L] (ι → L)) {S : Set (ι → L)}
    (hS : IsZariskiClosed S) : IsZariskiClosed (e '' S) := by
  have := Fintype.ofFinite ι
  rw [image_eq_preimage]
  exact isZariskiClosed_preimage_polyMap hS _

omit [Fintype ι] in
private theorem isIrreducibleVariety_image [Finite ι] [Infinite L] (e : (ι → L) ≃ₗ[L] (ι → L))
    {S : Set (ι → L)} (hS : IsIrreducibleVariety S) : IsIrreducibleVariety (e '' S) := by
  have := Fintype.ofFinite ι
  refine ⟨isZariskiClosed_image e hS.1, ?_⟩
  rw [vanishingIdeal_image]
  have := hS.2
  exact Ideal.comap_isPrime _ _

omit [Fintype ι] in
private theorem symm_image_image' (e : (ι → L) ≃ₗ[L] (ι → L)) (S : Set (ι → L)) :
    e.symm '' (e '' S) = S :=
  e.toEquiv.symm_image_image S

omit [Fintype ι] in
private theorem image_symm_image' (e : (ι → L) ≃ₗ[L] (ι → L)) (S : Set (ι → L)) :
    e '' (e.symm '' S) = S :=
  e.toEquiv.image_symm_image S

omit [Fintype ι] in
private theorem isIrredComponent_image [Finite ι] [Infinite L] (e : (ι → L) ≃ₗ[L] (ι → L))
    {C V : Set (ι → L)} (h : IsIrredComponent C V) : IsIrredComponent (e '' C) (e '' V) := by
  refine ⟨isIrreducibleVariety_image e h.1, Set.image_mono h.2.1, fun C' hC' h1 h2 => ?_⟩
  have h1' : C ⊆ e.symm '' C' := by
    have := Set.image_mono (f := e.symm) h1
    rwa [symm_image_image'] at this
  have h2' : e.symm '' C' ⊆ V := by
    have := Set.image_mono (f := e.symm) h2
    rwa [symm_image_image'] at this
  have := h.2.2 _ (isIrreducibleVariety_image e.symm hC') h1' h2'
  rw [← this, image_symm_image']

private theorem varietyDegree_image_le [IsAlgClosed L] (hT : TextbookFacts)
    (e : (ι → L) ≃ₗ[L] (ι → L)) {V : Set (ι → L)} (hV : IsZariskiClosed V) :
    varietyDegree (e '' V) ≤ varietyDegree V := by
  obtain ⟨-, -, -, -, hImg, -⟩ := hT
  have h := hImg L ι ι V (linPoly (e : (ι → L) →ₗ[L] (ι → L))) hV _ (vdim_le_card' _)
  have himg : (linPoly (e : (ι → L) →ₗ[L] (ι → L))).eval '' V = e '' V := by
    ext x; simp [linPoly_eval]
  rw [max_eq_left (linPoly_mdeg _), Nat.cast_one, one_pow, mul_one, himg,
    show zcl (e '' V) = e '' V from isZariskiClosed_image e hV] at h
  exact h

/-- **H2(a)**. A linear automorphism of `𝔸^ι` maps closed sets to closed sets and preserves
dimension, degree and irreducible components. -/
theorem linearEquiv_image (hT : TextbookFacts) [IsAlgClosed L] (e : (ι → L) ≃ₗ[L] (ι → L))
    {V : Set (ι → L)} (hV : IsZariskiClosed V) :
    IsZariskiClosed (e '' V) ∧ vdim (e '' V) = vdim V ∧
      varietyDegree (e '' V) = varietyDegree V ∧
      ∀ C, IsIrredComponent C V ↔ IsIrredComponent (e '' C) (e '' V) := by
  refine ⟨isZariskiClosed_image e hV, ?_, ?_, fun C => ⟨isIrredComponent_image e, fun h => ?_⟩⟩
  · rw [vdim, vdim, vanishingIdeal_image]
    refine ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv _ _ (linEquiv e) ?_)
    exact (Ideal.map_comap_of_surjective _ (linEquiv e).surjective _).symm
  · refine le_antisymm (varietyDegree_image_le hT e hV) ?_
    have := varietyDegree_image_le hT e.symm (isZariskiClosed_image e hV)
    rwa [symm_image_image'] at this
  · have := isIrredComponent_image e.symm h
    rwa [symm_image_image', symm_image_image'] at this

end Linear

section Slice

variable {s : ℕ}

/-- The point of `𝔸^{s × ι}` equal to `z` off slot `j` and to `v` in slot `j`. -/
private noncomputable def slotPoly (j : Fin s) (z : Fin s × ι → L) : PolyMap L ι (Fin s × ι) :=
  fun p => if p.1 = j then X p.2 else C (z p)

omit [Fintype ι] in
private theorem slotPoly_eval (j : Fin s) (z : Fin s × ι → L) (v : ι → L) :
    (slotPoly j z).eval v = fun p => if p.1 = j then v p.2 else z p := by
  funext p
  by_cases h : p.1 = j <;> simp [PolyMap.eval, slotPoly, h]

omit [Fintype ι] in
private theorem slotSlice_eq (V : Set (Fin s × ι → L)) (j : Fin s) (z : Fin s × ι → L) :
    slotSlice V j z = (slotPoly j z).eval ⁻¹' V := by
  ext v
  simp only [slotSlice, Set.mem_preimage, slotPoly_eval, Set.mem_ofPred_eq]

/-- **H2(b)**. A slot slice of a closed set is closed, of dimension and degree at most those of
the set (BDH: `V_j = π_j(V ∩ L)`, Bézout and Lemma 2.4). -/
theorem slotSlice_spec (hT : TextbookFacts) [IsAlgClosed L] {s : ℕ}
    {V : Set (Fin s × ι → L)} (hV : IsZariskiClosed V) (j : Fin s) (z : Fin s × ι → L) :
    IsZariskiClosed (slotSlice V j z) ∧ vdim (slotSlice V j z) ≤ vdim V ∧
      varietyDegree (slotSlice V j z) ≤ varietyDegree V := by
  classical
  have hc : IsZariskiClosed (slotSlice V j z) := by
    rw [slotSlice_eq]; exact isZariskiClosed_preimage_polyMap hV _
  refine ⟨hc, ?_, ?_⟩
  · -- the coordinate ring of the slice is a quotient of that of `V`
    set ρ : MvPolynomial (Fin s × ι) L →ₐ[L] MvPolynomial ι L := bind₁ (slotPoly j z)
    have hρ : ∀ f, ρ (bind₁ (fun i : ι => (X (j, i) : MvPolynomial (Fin s × ι) L)) f) = f := by
      intro f
      have : ρ.comp (bind₁ (fun i : ι => (X (j, i) : MvPolynomial (Fin s × ι) L))) =
          AlgHom.id L _ := by
        apply MvPolynomial.algHom_ext
        intro i
        simp [ρ, slotPoly]
      exact congrArg (fun φ : MvPolynomial ι L →ₐ[L] MvPolynomial ι L => φ f) this
    have hker : ∀ f ∈ vanishingIdeal L V,
        (Ideal.Quotient.mk (vanishingIdeal L (slotSlice V j z))).comp ρ.toRingHom f = 0 := by
      intro f hf
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, StarAux.mem_vanishingIdeal']
      intro v hv
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, eval_bind₁']
      rw [slotSlice_eq, Set.mem_preimage] at hv
      exact StarAux.mem_vanishingIdeal'.1 hf _ hv
    let π := Ideal.Quotient.lift _ _ hker
    have hπ : Function.Surjective π := by
      intro y
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
      refine ⟨Ideal.Quotient.mk _ (bind₁ (fun i : ι => (X (j, i) : MvPolynomial _ L)) f), ?_⟩
      simp only [π, Ideal.Quotient.lift_mk, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, hρ]
    exact ringKrullDim_le_of_surjective π hπ
  · obtain ⟨-, -, -, hHyp, hImg, -⟩ := hT
    refine varietyDegree_le_of_linear_cut_proj hHyp hImg hV
      (fun t : {p : Fin s × ι // p.1 ≠ j} => X t.1 - C (z t.1))
      (fun t => (totalDegree_sub_C_le _ _).trans (totalDegree_X _).le)
      (fun i : ι => X (j, i)) (Finset.sup_le fun i _ => (totalDegree_X _).le) hc ?_
    have hproj : ∀ x : Fin s × ι → L,
        PolyMap.eval (fun i : ι => (X (j, i) : MvPolynomial (Fin s × ι) L)) x =
          fun i => x (j, i) := fun x => funext fun i => by simp [PolyMap.eval]
    ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, map_sub, eval_X, eval_C, sub_eq_zero, hproj,
      slotSlice]
    constructor
    · rintro ⟨x, ⟨hx, hxz⟩, rfl⟩
      convert hx using 1
      funext p
      by_cases h : p.1 = j
      · obtain ⟨a, b⟩ := p
        simp only at h
        subst h
        simp
      · simp only [h, ite_false]
        exact (hxz ⟨p, h⟩).symm
    · intro hv
      refine ⟨_, ⟨hv, fun t => by simp [t.2]⟩, ?_⟩
      funext i
      simp

end Slice

end BDH21
