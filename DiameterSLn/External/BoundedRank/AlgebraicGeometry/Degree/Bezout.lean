import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.Hypersurface

/-!
# Bézout's inequality and `DegreeHypersurfaceThm`

* `BDH.varietyDegree_le_image_diagPt`: the easy direction of affine invariance for the diagonal
  embedding `j x = (x, x)`, `deg Y ≤ deg j(Y)` for `Y` closed.
* `BDH.varietyDegree_inter_le_mul` (D11, Heintz Thm 1): `deg (V ∩ W) ≤ deg V · deg W`, assuming
  `DegreeProdThm`.
* `BDH.degreeHypersurfaceThm_of_prod` (D12): `DegreeHypersurfaceThm` from `DegreeProdThm`.

Proof of `deg Y ≤ deg j(Y)`. The ideal of `j(S)` is the preimage of the ideal of `S` under the
surjection `ρ = rename (Sum.elim id id) : K[ι ⊕ ι] → K[ι]`, so `j` preserves closedness,
irreducibility and dimension, and maps components of `Y` to components of `j(Y)` (a closed
irreducible `C'` between `j(C)` and `j(Y)` is `j(j⁻¹ C')`, and the ideal of `j⁻¹ C'` is the
preimage of that of `C'` under `rename Sum.inl`). For a component `C` of dimension `r` and a
finite section `C ∩ Esol M b` by `r` independent equations, the equations `M` on the first block
of `ι ⊕ ι` (zero on the second) are independent and cut `j(C)` in `j(C ∩ Esol M b)`.

Bézout: `j(V ∩ W) = (V × W) ∩ Δ` with `Δ = range j` a linear subspace, so
`deg (V ∩ W) ≤ deg ((V × W) ∩ Δ) ≤ deg (V × W) ≤ deg V · deg W` (LSk and `DegreeProdThm`).
-/

open MvPolynomial Module

namespace BDH

section Diag

variable {K : Type*} [Field K] {ι : Type*}

/-- The diagonal embedding `x ↦ (x, x)` of `𝔸^ι` into `𝔸^(ι ⊕ ι)`. -/
def diagPt (x : ι → K) : ι ⊕ ι → K := Sum.elim x x

omit [Field K] in
theorem diagPt_injective : Function.Injective (diagPt : (ι → K) → ι ⊕ ι → K) :=
  fun _ _ h => funext fun i => congrFun h (Sum.inl i)

/-- The diagonal embedding as a linear map. -/
def diagLin : (ι → K) →ₗ[K] (ι ⊕ ι → K) where
  toFun := diagPt
  map_add' x y := by ext (i | i) <;> rfl
  map_smul' c x := by ext (i | i) <;> rfl

private theorem mem_vI_diag {S : Set (ι → K)} {f : MvPolynomial ι K} :
    f ∈ vanishingIdeal K S ↔ ∀ x ∈ S, eval x f = 0 := by
  simp [mem_vanishingIdeal_iff, aeval_eq_eval]

private theorem mem_of_closed_diag {Z : Set (ι → K)} (hZ : IsZariskiClosed Z) {x : ι → K}
    (h : ∀ f ∈ vanishingIdeal K Z, eval x f = 0) : x ∈ Z := by
  rw [← hZ]
  exact mem_zeroLocus_iff.2 fun f hf => by rw [aeval_eq_eval]; exact h f hf

/-- The pull-back of polynomials along `j`. -/
noncomputable def diagHom : MvPolynomial (ι ⊕ ι) K →ₐ[K] MvPolynomial ι K :=
  rename (Sum.elim id id)

theorem eval_diagHom (x : ι → K) (f : MvPolynomial (ι ⊕ ι) K) :
    eval x (diagHom f) = eval (diagPt x) f := by
  rw [diagHom, eval_rename]
  have : x ∘ Sum.elim id id = diagPt x := by
    funext k
    rcases k with i | i <;> rfl
  rw [this]

theorem diagHom_surjective : Function.Surjective (diagHom : MvPolynomial (ι ⊕ ι) K → _) := by
  intro p
  refine ⟨rename Sum.inl p, ?_⟩
  rw [diagHom, rename_rename]
  exact rename_id_apply p

theorem eval_rename_inl (z : ι ⊕ ι → K) (f : MvPolynomial ι K) :
    eval z (rename Sum.inl f) = eval (fun i => z (Sum.inl i)) f := by
  rw [eval_rename]; rfl

/-- The ideal of `j(S)` is the preimage of the ideal of `S` under `diagHom`. -/
theorem vanishingIdeal_image_diagPt (S : Set (ι → K)) :
    vanishingIdeal K (diagPt '' S) = (vanishingIdeal K S).comap diagHom := by
  ext f
  rw [Ideal.mem_comap, mem_vI_diag, mem_vI_diag]
  simp only [Set.forall_mem_image, eval_diagHom]

/-- The ideal of `j⁻¹(T)` for `T` inside the diagonal. -/
theorem vanishingIdeal_preimage_diagPt {T : Set (ι ⊕ ι → K)} (hT : T ⊆ Set.range diagPt) :
    vanishingIdeal K (diagPt ⁻¹' T) = (vanishingIdeal K T).comap (rename Sum.inl) := by
  ext f
  rw [Ideal.mem_comap, mem_vI_diag, mem_vI_diag]
  constructor
  · intro h z hz
    obtain ⟨x, rfl⟩ := hT hz
    rw [eval_rename_inl]
    exact h x hz
  · intro h x hx
    have := h _ hx
    rwa [eval_rename_inl] at this

theorem isZariskiClosed_image_diagPt {S : Set (ι → K)} (hS : IsZariskiClosed S) :
    IsZariskiClosed (diagPt '' S) := by
  refine Set.Subset.antisymm (fun z hz => ?_) (zeroLocus_vanishingIdeal_le _)
  have hz' : ∀ f ∈ vanishingIdeal K (diagPt '' S), eval z f = 0 := fun f hf => by
    have := mem_zeroLocus_iff.1 hz f hf
    rwa [aeval_eq_eval] at this
  have hdiag : z = diagPt (fun i => z (Sum.inl i)) := by
    funext k
    rcases k with i | i
    · rfl
    · have := hz' (X (Sum.inl i) - X (Sum.inr i)) (mem_vI_diag.2 fun w hw => by
        obtain ⟨x, -, rfl⟩ := hw
        simp [diagPt])
      simp only [map_sub, eval_X, sub_eq_zero] at this
      exact this.symm
  refine ⟨_, mem_of_closed_diag hS fun f hf => ?_, hdiag.symm⟩
  rw [← eval_rename_inl]
  refine hz' _ (mem_vI_diag.2 fun w hw => ?_)
  obtain ⟨x, hx, rfl⟩ := hw
  rw [eval_rename_inl]
  exact mem_vI_diag.1 hf x hx

theorem isIrreducibleVariety_image_diagPt {C : Set (ι → K)} (hC : IsIrreducibleVariety C) :
    IsIrreducibleVariety (diagPt '' C) := by
  refine ⟨isZariskiClosed_image_diagPt hC.1, ?_⟩
  rw [vanishingIdeal_image_diagPt]
  have := hC.2
  exact Ideal.comap_isPrime _ _

/-- `j` preserves dimension. -/
theorem vdim_image_diagPt (S : Set (ι → K)) : vdim (diagPt '' S) = vdim S := by
  unfold vdim
  rw [vanishingIdeal_image_diagPt]
  let φ : MvPolynomial (ι ⊕ ι) K →+* MvPolynomial ι K ⧸ vanishingIdeal K S :=
    (Ideal.Quotient.mk _).comp (diagHom : MvPolynomial (ι ⊕ ι) K →ₐ[K] _).toRingHom
  have hφ : Function.Surjective φ :=
    Ideal.Quotient.mk_surjective.comp diagHom_surjective
  have hker : RingHom.ker φ = (vanishingIdeal K S).comap diagHom := by
    ext f
    simp [φ, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  rw [← hker]
  exact ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hφ)

/-- `j` maps components to components. -/
theorem isIrredComponent_image_diagPt {C Y : Set (ι → K)} (hC : IsIrredComponent C Y) :
    IsIrredComponent (diagPt '' C) (diagPt '' Y) := by
  refine ⟨isIrreducibleVariety_image_diagPt hC.1, Set.image_mono hC.2.1, ?_⟩
  intro C' hC' hCC' hC'Y
  have hrange : C' ⊆ Set.range diagPt := hC'Y.trans (Set.image_subset_range _ _)
  set S' := diagPt ⁻¹' C' with hS'
  have hS'prime : (vanishingIdeal K S').IsPrime := by
    rw [vanishingIdeal_preimage_diagPt hrange]
    have := hC'.2
    exact Ideal.comap_isPrime _ _
  have hS'closed : IsZariskiClosed S' := by
    refine Set.Subset.antisymm (fun x hx => ?_) (zeroLocus_vanishingIdeal_le _)
    have hx' : ∀ f ∈ vanishingIdeal K S', eval x f = 0 := fun f hf => by
      have := mem_zeroLocus_iff.1 hx f hf
      rwa [aeval_eq_eval] at this
    change diagPt x ∈ C'
    refine mem_of_closed_diag hC'.1 fun g hg => ?_
    rw [← eval_diagHom]
    refine hx' _ (mem_vI_diag.2 fun y hy => ?_)
    rw [eval_diagHom]
    exact mem_vI_diag.1 hg _ hy
  have hCS : C ⊆ S' := fun x hx => hCC' ⟨x, hx, rfl⟩
  have hSY : S' ⊆ Y := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := hC'Y hx
    rwa [← diagPt_injective hxy]
  have hEq : S' = C := hC.2.2 S' ⟨hS'closed, hS'prime⟩ hCS hSY
  rw [← hEq, hS', Set.image_preimage_eq_of_subset hrange]

end Diag

section Degree

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

/-- The section of `j(C)` by the equations `M` on the first block. -/
private theorem image_diagPt_inter_esol {r : ℕ} (C : Set (ι → K)) (M : Fin r → ι → K)
    (b : Fin r → K) :
    diagPt '' C ∩ Esol (fun k => Sum.elim (M k) 0) b = diagPt '' (C ∩ Esol M b) := by
  have key : ∀ x : ι → K, diagPt x ∈ Esol (fun k => Sum.elim (M k) 0) b ↔ x ∈ Esol M b := by
    intro x
    simp [Esol, diagPt, Fintype.sum_sum_type]
  ext z
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hz⟩
    exact ⟨x, ⟨hx, (key x).1 hz⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hxE⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, (key x).2 hxE⟩

/-- `deg C ≤ deg j(C)` for `C` irreducible. -/
theorem irredDegree_le_image_diagPt {C : Set (ι → K)} (hC : IsIrreducibleVariety C) :
    irredDegree C ≤ irredDegree (diagPt '' C) := by
  obtain ⟨r, -, hr⟩ := exists_vdim_eq_nat (BDH.IsIrreducibleVariety.nonempty hC)
  have hr' : vdim (diagPt '' C) = r := by rw [vdim_image_diagPt, hr]
  rw [irredDegree_eq_iSup_esol hr]
  refine iSup_le fun M => iSup_le fun b => iSup_le fun hM => iSup_le fun hfin => ?_
  let M' : Fin r → ι ⊕ ι → K := fun k => Sum.elim (M k) 0
  have hM' : LinearIndependent K M' := by
    refine LinearIndependent.of_comp (LinearMap.funLeft K K (Sum.inl : ι → ι ⊕ ι)) ?_
    convert hM using 1
    funext k
    funext i
    rfl
  have hsec := image_diagPt_inter_esol C M b
  have hfin' : (diagPt '' C ∩ Esol M' b).Finite := by
    rw [hsec]; exact hfin.image _
  calc (C ∩ Esol M b).encard = (diagPt '' (C ∩ Esol M b)).encard :=
        (diagPt_injective.encard_image _).symm
    _ = (diagPt '' C ∩ Esol M' b).encard := by rw [hsec]
    _ ≤ irredDegree (diagPt '' C) := le_irredDegree_of_esol hr' hM' hfin'

/-- **Affine invariance, easy direction**, for the diagonal embedding: `deg Y ≤ deg j(Y)`. -/
theorem varietyDegree_le_image_diagPt [IsAlgClosed K] {Y : Set (ι → K)}
    (hY : IsZariskiClosed Y) : varietyDegree Y ≤ varietyDegree (diagPt '' Y) := by
  have hjY := isZariskiClosed_image_diagPt hY
  rw [varietyDegree_eq_sum_components hY, varietyDegree_eq_sum_components hjY]
  have hA := finite_setOf_isIrredComponent hY
  have hB := finite_setOf_isIrredComponent hjY
  have hinj : Set.InjOn (fun C : Set (ι → K) => diagPt '' C) {C | IsIrredComponent C Y} :=
    fun C _ D _ h => Set.image_injective.2 diagPt_injective h
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ hA, finsum_mem_eq_finite_toFinset_sum _ hB]
  calc ∑ C ∈ hA.toFinset, varietyDegree C
      ≤ ∑ C ∈ hA.toFinset, varietyDegree (diagPt '' C) := by
        refine Finset.sum_le_sum fun C hC => ?_
        rw [Set.Finite.mem_toFinset] at hC
        rw [varietyDegree_of_isIrreducibleVariety hC.1,
          varietyDegree_of_isIrreducibleVariety (isIrreducibleVariety_image_diagPt hC.1)]
        exact irredDegree_le_image_diagPt hC.1
    _ = ∑ D ∈ hA.toFinset.image (fun C => diagPt '' C), varietyDegree D :=
        (Finset.sum_image fun C hC D hD h => hinj (by simpa using hC) (by simpa using hD) h).symm
    _ ≤ ∑ D ∈ hB.toFinset, varietyDegree D := by
        refine Finset.sum_le_sum_of_subset fun D hD => ?_
        rw [Finset.mem_image] at hD
        obtain ⟨C, hC, rfl⟩ := hD
        rw [Set.Finite.mem_toFinset] at hC ⊢
        exact isIrredComponent_image_diagPt hC

end Degree

section Bezout

variable {K : Type} [Field K] {ι : Type}

/-- `j(V ∩ W) = (V × W) ∩ Δ`. -/
private theorem image_diagPt_inter (V W : Set (ι → K)) :
    diagPt '' (V ∩ W) =
      prodSet V W ∩ ((LinearMap.range (diagLin (K := K) (ι := ι))).toAffineSubspace :
        Set (ι ⊕ ι → K)) := by
  ext z
  simp only [Set.mem_image, Set.mem_inter_iff, Submodule.mem_toAffineSubspace,
    SetLike.mem_coe, LinearMap.mem_range, prodSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨hV, hW⟩, rfl⟩
    exact ⟨⟨hV, hW⟩, x, rfl⟩
  · rintro ⟨⟨hV, hW⟩, x, rfl⟩
    exact ⟨x, ⟨hV, hW⟩, rfl⟩

/-- **D11, Bézout's inequality** (Heintz 1983, Thm 1), from `DegreeProdThm`. -/
theorem varietyDegree_inter_le_mul (hProd : DegreeProdThm) [IsAlgClosed K] [Fintype ι]
    {V W : Set (ι → K)} (hV : IsZariskiClosed V) (hW : IsZariskiClosed W) :
    varietyDegree (V ∩ W) ≤ varietyDegree V * varietyDegree W := by
  calc varietyDegree (V ∩ W) ≤ varietyDegree (diagPt '' (V ∩ W)) :=
        varietyDegree_le_image_diagPt (isZariskiClosed_inter hV hW)
    _ = varietyDegree (prodSet V W ∩
          ((LinearMap.range (diagLin (K := K) (ι := ι))).toAffineSubspace :
            Set (ι ⊕ ι → K))) := by rw [image_diagPt_inter]
    _ ≤ varietyDegree (prodSet V W) :=
        varietyDegree_inter_affineSubspace_le (isZariskiClosed_prodSet hV hW) _
    _ ≤ varietyDegree V * varietyDegree W := hProd K ι ι V W hV hW

/-- **D12**: `DegreeHypersurfaceThm` from `DegreeProdThm` (Bézout and HYP). -/
theorem degreeHypersurfaceThm_of_prod (hProd : DegreeProdThm) : DegreeHypersurfaceThm := by
  intro K _ _ ι _ V P hV
  calc varietyDegree (V ∩ zeroSet P) ≤ varietyDegree V * varietyDegree (zeroSet P) :=
        varietyDegree_inter_le_mul hProd hV (isZariskiClosed_zeroSet P)
    _ ≤ varietyDegree V * (max 1 P.totalDegree : ℕ) := by
        gcongr
        exact varietyDegree_zeroSet_le P

end Bezout

end BDH
