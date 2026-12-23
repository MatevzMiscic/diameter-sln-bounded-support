import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Products
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.Sections

/-!
# The parts of the product theorem independent of D4 and D8

* (a) Components of products (§1.5 step 7): `BDH.isIrredComponent_prodSet_iff` (the components of
  `X × Y` are the `C × D`), and the reduction `BDH.varietyDegree_prodSet_le_of_irred` of
  `deg (X × Y) ≤ deg X · deg Y` to irreducible factors.
* (b) Points vs dimension (§1.5 step 3, last part): `BDH.card_algHom_le_finrank` (a finite
  `K`-algebra has at most `finrank` points), `BDH.encard_le_finrank_quotient`, and
  `BDH.encard_inter_Esol_le_finrank` (`#(X ∩ Esol M b) ≤ dim K[x] / (I(X) + (Mx − b))`).
* (c) Block fibre (§1.5 step 4): `BDH.finrank_quotient_sum_le` and
  `BDH.finrank_block_le` (`dim K[x, y] / (I(X × Y) + (M_b z − b)) ≤ dim₁ · dim₂` for the block
  matrix `BDH.blockMat M₁ M₂`).
* (d) PID count (§1.5 step 3): over a PID `R`, `BDH.finrank_quotient_torsion_le`
  (`rank (N / torsion) ≤ dim_{R/m} N / m N`) and `BDH.exists_ne_zero_finrank_quotient_eq`
  (equality off `V(a)`, `a ≠ 0`); for `R = K[λ][1/c]` and points `t` with `c(t) ≠ 0`
  (`BDH.evalAway`, `BDH.ptIdeal`): `BDH.finrank_torsion_le_finrank_fibre` and
  `BDH.exists_ne_zero_finrank_fibre_eq` (dimensions over `K`).
-/

open MvPolynomial Module

namespace BDH

/-! ### (a) Components of products -/

section ProdComponents

variable {K : Type} [Field K] {ι κ : Type}

omit [Field K] in
theorem prodSet_mono {C C' : Set (ι → K)} {D D' : Set (κ → K)} (hC : C ⊆ C') (hD : D ⊆ D') :
    prodSet C D ⊆ prodSet C' D' :=
  fun _ hz => ⟨hC hz.1, hD hz.2⟩

omit [Field K] in
theorem sumElim_mem_prodSet {C : Set (ι → K)} {D : Set (κ → K)} {x : ι → K} {y : κ → K} :
    Sum.elim x y ∈ prodSet C D ↔ x ∈ C ∧ y ∈ D := Iff.rfl

omit [Field K] in
/-- Inclusion of products of nonempty sets. -/
theorem prodSet_subset_prodSet_iff {C C' : Set (ι → K)} {D D' : Set (κ → K)} (hC : C.Nonempty)
    (hD : D.Nonempty) : prodSet C D ⊆ prodSet C' D' ↔ C ⊆ C' ∧ D ⊆ D' := by
  refine ⟨fun h => ⟨fun x hx => ?_, fun y hy => ?_⟩, fun h => prodSet_mono h.1 h.2⟩
  · obtain ⟨y, hy⟩ := hD
    exact (h (sumElim_mem_prodSet.2 ⟨hx, hy⟩)).1
  · obtain ⟨x, hx⟩ := hC
    exact (h (sumElim_mem_prodSet.2 ⟨hx, hy⟩)).2

/-- An irreducible set inside a finite union of closed sets lies in one of them. -/
private theorem irred_subset_biUnion' {σ : Type} {α : Type*} (s : Finset α)
    {X : α → Set (σ → K)} (hX : ∀ i ∈ s, IsZariskiClosed (X i)) {Z : Set (σ → K)}
    (hZ : IsIrreducibleVariety Z) (hZs : Z ⊆ ⋃ i ∈ s, X i) : ∃ i ∈ s, Z ⊆ X i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := IsIrreducibleVariety.nonempty hZ
    simpa using hZs hx
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert] at hZs
    rcases IsIrreducibleVariety.subset_or_subset_of_subset_union hZ
      (hX a (Finset.mem_insert_self _ _))
      (isZariskiClosed_biUnion s fun i hi => hX i (Finset.mem_insert_of_mem hi)) hZs with h | h
    · exact ⟨a, Finset.mem_insert_self _ _, h⟩
    · obtain ⟨i, hi, h'⟩ := ih (fun i hi => hX i (Finset.mem_insert_of_mem hi)) h
      exact ⟨i, Finset.mem_insert_of_mem hi, h'⟩

variable [IsAlgClosed K] [Finite ι] [Finite κ]

/-- An irreducible closed subset of `X × Y` lies in `C × D` for components `C`, `D`. -/
theorem exists_isIrredComponent_prodSet_superset {X : Set (ι → K)} {Y : Set (κ → K)}
    (hX : IsZariskiClosed X) (hY : IsZariskiClosed Y) {Z : Set (ι ⊕ κ → K)}
    (hZ : IsIrreducibleVariety Z) (hZXY : Z ⊆ prodSet X Y) :
    ∃ C D, IsIrredComponent C X ∧ IsIrredComponent D Y ∧ Z ⊆ prodSet C D := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  let SX := (finite_setOf_isIrredComponent hX).toFinset
  let SY := (finite_setOf_isIrredComponent hY).toFinset
  have hcov : prodSet X Y ⊆ ⋃ p ∈ SX ×ˢ SY, prodSet p.1 p.2 := by
    intro z hz
    have h1 := (eq_sUnion_isIrredComponent hX).subset hz.1
    have h2 := (eq_sUnion_isIrredComponent hY).subset hz.2
    obtain ⟨C, hC, hxC⟩ := h1
    obtain ⟨D, hD, hyD⟩ := h2
    refine Set.mem_iUnion₂.2 ⟨(C, D), ?_, hxC, hyD⟩
    simp [SX, SY, Finset.mem_product, Set.Finite.mem_toFinset, hC, hD]
  obtain ⟨p, hp, hZp⟩ := irred_subset_biUnion' (SX ×ˢ SY)
    (fun p hp => by
      rw [Finset.mem_product] at hp
      exact isZariskiClosed_prodSet
        ((Set.Finite.mem_toFinset (finite_setOf_isIrredComponent hX)).1 hp.1).1.1
        ((Set.Finite.mem_toFinset (finite_setOf_isIrredComponent hY)).1 hp.2).1.1) hZ
    (hZXY.trans hcov)
  rw [Finset.mem_product] at hp
  exact ⟨p.1, p.2, (Set.Finite.mem_toFinset (finite_setOf_isIrredComponent hX)).1 hp.1,
    (Set.Finite.mem_toFinset (finite_setOf_isIrredComponent hY)).1 hp.2, hZp⟩

/-- **The irreducible components of `X × Y`** are exactly the products `C × D` of components. -/
theorem isIrredComponent_prodSet_iff {X : Set (ι → K)} {Y : Set (κ → K)}
    (hX : IsZariskiClosed X) (hY : IsZariskiClosed Y) {Z : Set (ι ⊕ κ → K)} :
    IsIrredComponent Z (prodSet X Y) ↔
      ∃ C D, IsIrredComponent C X ∧ IsIrredComponent D Y ∧ Z = prodSet C D := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  constructor
  · intro hZ
    obtain ⟨C, D, hC, hD, hsub⟩ :=
      exists_isIrredComponent_prodSet_superset hX hY hZ.1 hZ.2.1
    exact ⟨C, D, hC, hD, (hZ.2.2 _ (irredProdThm K ι κ C D hC.1 hD.1) hsub
      (prodSet_mono hC.2.1 hD.2.1)).symm⟩
  · rintro ⟨C, D, hC, hD, rfl⟩
    refine ⟨irredProdThm K ι κ C D hC.1 hD.1, prodSet_mono hC.2.1 hD.2.1,
      fun Z' hZ' hCD hZ'XY => ?_⟩
    obtain ⟨C', D', hC', hD', hsub⟩ := exists_isIrredComponent_prodSet_superset hX hY hZ' hZ'XY
    have hne1 := IsIrreducibleVariety.nonempty hC.1
    have hne2 := IsIrreducibleVariety.nonempty hD.1
    obtain ⟨h1, h2⟩ := (prodSet_subset_prodSet_iff hne1 hne2).1 (hCD.trans hsub)
    have e1 : C' = C := hC.2.2 C' hC'.1 h1 hC'.2.1
    have e2 : D' = D := hD.2.2 D' hD'.1 h2 hD'.2.1
    subst e1 e2
    exact Set.Subset.antisymm hsub hCD

omit [Field K] [IsAlgClosed K] [Finite ι] [Finite κ] in
/-- `C × D = C' × D'` for nonempty factors forces `C = C'`, `D = D'`. -/
theorem prodSet_injOn {C C' : Set (ι → K)} {D D' : Set (κ → K)} (hC : C.Nonempty)
    (hD : D.Nonempty) (hC' : C'.Nonempty) (hD' : D'.Nonempty) (h : prodSet C D = prodSet C' D') :
    C = C' ∧ D = D' := by
  obtain ⟨a1, a2⟩ := (prodSet_subset_prodSet_iff hC hD).1 h.subset
  obtain ⟨b1, b2⟩ := (prodSet_subset_prodSet_iff hC' hD').1 h.symm.subset
  exact ⟨a1.antisymm b1, a2.antisymm b2⟩

omit [Finite ι] [Finite κ] in
/-- **Reduction of the product theorem to irreducible factors.** -/
theorem varietyDegree_prodSet_le_of_irred [Fintype ι] [Fintype κ]
    (h : ∀ (C : Set (ι → K)) (D : Set (κ → K)), IsIrreducibleVariety C → IsIrreducibleVariety D →
      irredDegree (prodSet C D) ≤ irredDegree C * irredDegree D)
    {X : Set (ι → K)} {Y : Set (κ → K)} (hX : IsZariskiClosed X) (hY : IsZariskiClosed Y) :
    varietyDegree (prodSet X Y) ≤ varietyDegree X * varietyDegree Y := by
  classical
  let SX := (finite_setOf_isIrredComponent hX).toFinset
  let SY := (finite_setOf_isIrredComponent hY).toFinset
  have hcomp : {Z | IsIrredComponent Z (prodSet X Y)} =
      ↑((SX ×ˢ SY).image fun p => prodSet p.1 p.2) := by
    ext Z
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_product, Prod.exists, SX, SY, Set.Finite.mem_toFinset]
    rw [isIrredComponent_prodSet_iff hX hY]
    constructor
    · rintro ⟨C, D, hC, hD, rfl⟩; exact ⟨C, D, ⟨hC, hD⟩, rfl⟩
    · rintro ⟨C, D, ⟨hC, hD⟩, rfl⟩; exact ⟨C, D, hC, hD, rfl⟩
  have hinj : Set.InjOn (fun p : Set (ι → K) × Set (κ → K) => prodSet p.1 p.2) ↑(SX ×ˢ SY) := by
    rintro ⟨C, D⟩ hp ⟨C', D'⟩ hp' e
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, SX, SY,
      Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp hp'
    obtain ⟨e1, e2⟩ := prodSet_injOn (IsIrreducibleVariety.nonempty hp.1.1)
      (IsIrreducibleVariety.nonempty hp.2.1) (IsIrreducibleVariety.nonempty hp'.1.1)
      (IsIrreducibleVariety.nonempty hp'.2.1) e
    rw [e1, e2]
  rw [varietyDegree_eq_sum_components (isZariskiClosed_prodSet hX hY), hcomp,
    finsum_mem_coe_finset, Finset.sum_image hinj, varietyDegree_eq_sum_components hX,
    varietyDegree_eq_sum_components hY,
    finsum_mem_eq_finite_toFinset_sum _ (finite_setOf_isIrredComponent hX),
    finsum_mem_eq_finite_toFinset_sum _ (finite_setOf_isIrredComponent hY),
    Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_le_sum fun C hC => Finset.sum_le_sum fun D hD => ?_
  have hC' := ((Set.Finite.mem_toFinset _).1 hC).1
  have hD' := ((Set.Finite.mem_toFinset _).1 hD).1
  rw [varietyDegree_of_isIrreducibleVariety (irredProdThm K ι κ C D hC' hD'),
    varietyDegree_of_isIrreducibleVariety hC', varietyDegree_of_isIrreducibleVariety hD']
  exact h C D hC' hD'

end ProdComponents

/-! ### (b) Points versus dimension -/

section Points

variable {K : Type*} [Field K]

/-- **A finite-dimensional `K`-algebra has at most `finrank` points** (Dedekind's independence of
characters). -/
theorem card_algHom_le_finrank (B : Type*) [CommRing B] [Algebra K B] [Module.Finite K B] :
    Finite (B →ₐ[K] K) ∧ Nat.card (B →ₐ[K] K) ≤ finrank K B := by
  let v : (B →ₐ[K] K) → (B →ₗ[K] K) := fun φ => φ.toLinearMap
  have hli : LinearIndependent K v := by
    refine LinearIndependent.of_comp (LinearMap.ltoFun K B K K) ?_
    have h0 := linearIndependent_monoidHom B K
    have hinj : Function.Injective fun φ : B →ₐ[K] K => (φ : B →* K) := fun φ ψ e =>
      AlgHom.ext fun x => DFunLike.congr_fun e x
    exact (h0.comp _ hinj)
  have hfin : Finite (B →ₐ[K] K) := hli.finite
  refine ⟨hfin, ?_⟩
  have := Fintype.ofFinite (B →ₐ[K] K)
  rw [Nat.card_eq_fintype_card]
  have h1 := hli.fintype_card_le_finrank
  rwa [Module.finrank_linearMap_self] at h1

variable {ι : Type*}

/-- Evaluation at a common zero `x` of `J`, as a point of `K[x] / J`. -/
noncomputable def evalQuot (J : Ideal (MvPolynomial ι K)) (x : ι → K)
    (hx : ∀ f ∈ J, eval x f = 0) : (MvPolynomial ι K ⧸ J) →ₐ[K] K :=
  Ideal.Quotient.liftₐ J (aeval x) fun f hf => by rw [aeval_eq_eval]; exact hx f hf

@[simp] theorem evalQuot_mk (J : Ideal (MvPolynomial ι K)) (x : ι → K)
    (hx : ∀ f ∈ J, eval x f = 0) (f : MvPolynomial ι K) :
    evalQuot J x hx (Ideal.Quotient.mk J f) = eval x f := by
  simp [evalQuot]

/-- **Common zeros versus dimension.** If `K[x] / J` is finite-dimensional, then any set of common
zeros of `J` is finite with at most `finrank K (K[x] / J)` points. -/
theorem encard_le_finrank_quotient (J : Ideal (MvPolynomial ι K))
    [Module.Finite K (MvPolynomial ι K ⧸ J)] (S : Set (ι → K))
    (hS : ∀ x ∈ S, ∀ f ∈ J, eval x f = 0) :
    S.Finite ∧ S.encard ≤ finrank K (MvPolynomial ι K ⧸ J) := by
  obtain ⟨hfin, hcard⟩ := card_algHom_le_finrank (K := K) (MvPolynomial ι K ⧸ J)
  let e : S → ((MvPolynomial ι K ⧸ J) →ₐ[K] K) := fun x => evalQuot J x.1 (hS x.1 x.2)
  have he : Function.Injective e := by
    intro x y hxy
    refine Subtype.ext (funext fun i => ?_)
    have := DFunLike.congr_fun hxy (Ideal.Quotient.mk J (X i))
    simpa [e] using this
  have hSfin : S.Finite := by
    have := Finite.of_injective e he
    exact Set.toFinite S
  refine ⟨hSfin, ?_⟩
  rw [← hSfin.cast_ncard_eq, ← Nat.card_coe_set_eq]
  exact_mod_cast (Nat.card_le_card_of_injective e he).trans hcard

variable [Fintype ι] {r : ℕ}

/-- The ideal of the affine equations `∑ j, M i j * x j = b i`. -/
noncomputable def esolIdeal (M : Fin r → ι → K) (b : Fin r → K) : Ideal (MvPolynomial ι K) :=
  Ideal.span (Set.range fun i => ∑ j, C (M i j) * X j - C (b i))

theorem esolIdeal_le_ker {M : Fin r → ι → K} {b : Fin r → K} {x : ι → K} (hx : x ∈ Esol M b) :
    ∀ f ∈ esolIdeal M b, eval x f = 0 := by
  intro f hf
  have : esolIdeal M b ≤ RingHom.ker (eval x) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    simp [SetLike.mem_coe, RingHom.mem_ker, map_sum, hx i]
  exact this hf

/-- **Points of a linear section versus dimension**:
`#(X ∩ Esol M b) ≤ dim_K K[x] / (I(X) + (M x − b))` when the right side is finite-dimensional. -/
theorem encard_inter_Esol_le_finrank (X : Set (ι → K)) (M : Fin r → ι → K) (b : Fin r → K)
    [Module.Finite K (MvPolynomial ι K ⧸ (vanishingIdeal K X ⊔ esolIdeal M b))] :
    (X ∩ Esol M b).Finite ∧
      (X ∩ Esol M b).encard ≤
        finrank K (MvPolynomial ι K ⧸ (vanishingIdeal K X ⊔ esolIdeal M b)) := by
  refine encard_le_finrank_quotient _ _ fun x hx f hf => ?_
  have hle : vanishingIdeal K X ⊔ esolIdeal M b ≤ RingHom.ker (eval x) := by
    refine sup_le (fun g hg => ?_) (fun g hg => esolIdeal_le_ker hx.2 g hg)
    rw [RingHom.mem_ker, ← aeval_eq_eval]
    exact (mem_vanishingIdeal_iff.1 hg) x hx.1
  exact hle hf

end Points

/-! ### (c) The block fibre -/

section Block

variable {K : Type*} [Field K] {ι κ : Type*}

/-- **Block quotients.** If `J ⊆ K[x, y]` contains `I₁ · 1` and `1 · I₂`, then
`dim K[x, y] / J ≤ dim K[x] / I₁ · dim K[y] / I₂` (the quotient is a quotient of the tensor
product). -/
theorem finrank_quotient_sum_le (I₁ : Ideal (MvPolynomial ι K)) (I₂ : Ideal (MvPolynomial κ K))
    (J : Ideal (MvPolynomial (ι ⊕ κ) K)) (h₁ : I₁.map (rename Sum.inl) ≤ J)
    (h₂ : I₂.map (rename Sum.inr) ≤ J) [Module.Finite K (MvPolynomial ι K ⧸ I₁)]
    [Module.Finite K (MvPolynomial κ K ⧸ I₂)] :
    Module.Finite K (MvPolynomial (ι ⊕ κ) K ⧸ J) ∧
      finrank K (MvPolynomial (ι ⊕ κ) K ⧸ J) ≤
        finrank K (MvPolynomial ι K ⧸ I₁) * finrank K (MvPolynomial κ K ⧸ I₂) := by
  let φ₁ : (MvPolynomial ι K ⧸ I₁) →ₐ[K] (MvPolynomial (ι ⊕ κ) K ⧸ J) :=
    Ideal.Quotient.liftₐ I₁ ((Ideal.Quotient.mkₐ K J).comp (rename Sum.inl)) fun a ha => by
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact h₁ (Ideal.mem_map_of_mem _ ha)
  let φ₂ : (MvPolynomial κ K ⧸ I₂) →ₐ[K] (MvPolynomial (ι ⊕ κ) K ⧸ J) :=
    Ideal.Quotient.liftₐ I₂ ((Ideal.Quotient.mkₐ K J).comp (rename Sum.inr)) fun a ha => by
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact h₂ (Ideal.mem_map_of_mem _ ha)
  let Ψ := Algebra.TensorProduct.productMap φ₁ φ₂
  have hsurj : Function.Surjective Ψ := by
    have hr : Ψ.range = ⊤ := by
      rw [Algebra.TensorProduct.productMap_range, eq_top_iff]
      rintro q -
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      induction p using MvPolynomial.induction_on with
      | C a =>
        rw [← MvPolynomial.algebraMap_eq, ← Ideal.Quotient.mkₐ_eq_mk K, AlgHom.commutes]
        exact Subalgebra.algebraMap_mem _ a
      | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
      | mul_X p s hp =>
        rw [map_mul]
        refine Subalgebra.mul_mem _ hp ?_
        rcases s with i | j
        · exact Algebra.mem_sup_left ⟨Ideal.Quotient.mk I₁ (X i), by
            change ((Ideal.Quotient.mkₐ K J).comp (rename Sum.inl)) (X _) = _
            simp⟩
        · exact Algebra.mem_sup_right ⟨Ideal.Quotient.mk I₂ (X j), by
            change ((Ideal.Quotient.mkₐ K J).comp (rename Sum.inr)) (X _) = _
            simp⟩
    exact (AlgHom.range_eq_top _).1 hr
  have hfin : Module.Finite K (MvPolynomial (ι ⊕ κ) K ⧸ J) :=
    Module.Finite.of_surjective Ψ.toLinearMap hsurj
  refine ⟨hfin, ?_⟩
  have := LinearMap.finrank_le_finrank_of_surjective (f := Ψ.toLinearMap) hsurj
  rwa [Module.finrank_tensorProduct] at this

/-- `I(X) · 1 ⊆ I(X × Y)`. -/
theorem map_vanishingIdeal_inl_le (X : Set (ι → K)) (Y : Set (κ → K)) :
    (vanishingIdeal K X).map (rename Sum.inl) ≤ vanishingIdeal K (prodSet X Y) := by
  rw [Ideal.map_le_iff_le_comap]
  intro f hf
  rw [Ideal.mem_comap, mem_vanishingIdeal_iff]
  intro z hz
  rw [aeval_eq_eval, eval_rename, ← aeval_eq_eval]
  exact (mem_vanishingIdeal_iff.1 hf) _ hz.1

/-- `1 · I(Y) ⊆ I(X × Y)`. -/
theorem map_vanishingIdeal_inr_le (X : Set (ι → K)) (Y : Set (κ → K)) :
    (vanishingIdeal K Y).map (rename Sum.inr) ≤ vanishingIdeal K (prodSet X Y) := by
  rw [Ideal.map_le_iff_le_comap]
  intro f hf
  rw [Ideal.mem_comap, mem_vanishingIdeal_iff]
  intro z hz
  rw [aeval_eq_eval, eval_rename, ← aeval_eq_eval]
  exact (mem_vanishingIdeal_iff.1 hf) _ hz.2

variable [Fintype ι] [Fintype κ] {r₁ r₂ : ℕ}

/-- The block-diagonal matrix `diag(M₁, M₂)` acting on `𝔸^ι × 𝔸^κ`. -/
def blockMat (M₁ : Fin r₁ → ι → K) (M₂ : Fin r₂ → κ → K) : Fin (r₁ + r₂) → ι ⊕ κ → K :=
  Fin.append (fun i => Sum.elim (M₁ i) 0) (fun i => Sum.elim 0 (M₂ i))

/-- The block section is the product of the sections. -/
theorem Esol_blockMat (M₁ : Fin r₁ → ι → K) (M₂ : Fin r₂ → κ → K) (b₁ : Fin r₁ → K)
    (b₂ : Fin r₂ → K) :
    Esol (blockMat M₁ M₂) (Fin.append b₁ b₂) = prodSet (Esol M₁ b₁) (Esol M₂ b₂) := by
  ext z
  simp only [Esol, prodSet, Set.mem_ofPred_eq, Fin.forall_fin_add, blockMat, Fin.append_left,
    Fin.append_right, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add]

theorem map_esolIdeal_inl_le (M₁ : Fin r₁ → ι → K) (M₂ : Fin r₂ → κ → K) (b₁ : Fin r₁ → K)
    (b₂ : Fin r₂ → K) :
    (esolIdeal M₁ b₁).map (rename Sum.inl) ≤ esolIdeal (blockMat M₁ M₂) (Fin.append b₁ b₂) := by
  rw [esolIdeal, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  refine Ideal.subset_span ⟨Fin.castAdd r₂ i, ?_⟩
  simp [blockMat, Fintype.sum_sum_type, map_sum]

theorem map_esolIdeal_inr_le (M₁ : Fin r₁ → ι → K) (M₂ : Fin r₂ → κ → K) (b₁ : Fin r₁ → K)
    (b₂ : Fin r₂ → K) :
    (esolIdeal M₂ b₂).map (rename Sum.inr) ≤ esolIdeal (blockMat M₁ M₂) (Fin.append b₁ b₂) := by
  rw [esolIdeal, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  refine Ideal.subset_span ⟨Fin.natAdd r₁ i, ?_⟩
  simp [blockMat, Fintype.sum_sum_type, map_sum]

/-- **The block fibre**: for the block matrix `diag(M₁, M₂)`, `dim K[x, y] / (I(X × Y) + (M_b z −
b)) ≤ dim K[x] / (I(X) + (M₁ x − b₁)) · dim K[y] / (I(Y) + (M₂ y − b₂))`, and the left side is
finite-dimensional when both factors are. -/
theorem finrank_block_le (X : Set (ι → K)) (Y : Set (κ → K)) (M₁ : Fin r₁ → ι → K)
    (M₂ : Fin r₂ → κ → K) (b₁ : Fin r₁ → K) (b₂ : Fin r₂ → K)
    [Module.Finite K (MvPolynomial ι K ⧸ (vanishingIdeal K X ⊔ esolIdeal M₁ b₁))]
    [Module.Finite K (MvPolynomial κ K ⧸ (vanishingIdeal K Y ⊔ esolIdeal M₂ b₂))] :
    Module.Finite K (MvPolynomial (ι ⊕ κ) K ⧸
        (vanishingIdeal K (prodSet X Y) ⊔ esolIdeal (blockMat M₁ M₂) (Fin.append b₁ b₂))) ∧
      finrank K (MvPolynomial (ι ⊕ κ) K ⧸
          (vanishingIdeal K (prodSet X Y) ⊔ esolIdeal (blockMat M₁ M₂) (Fin.append b₁ b₂))) ≤
        finrank K (MvPolynomial ι K ⧸ (vanishingIdeal K X ⊔ esolIdeal M₁ b₁)) *
          finrank K (MvPolynomial κ K ⧸ (vanishingIdeal K Y ⊔ esolIdeal M₂ b₂)) := by
  refine finrank_quotient_sum_le _ _ _ ?_ ?_
  · rw [Ideal.map_sup]
    exact sup_le_sup (map_vanishingIdeal_inl_le X Y) (map_esolIdeal_inl_le M₁ M₂ b₁ b₂)
  · rw [Ideal.map_sup]
    exact sup_le_sup (map_vanishingIdeal_inr_le X Y) (map_esolIdeal_inr_le M₁ M₂ b₁ b₂)

end Block

/-! ### (d) Counting over a principal ideal domain -/

section PID

open Submodule

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  {N : Type*} [AddCommGroup N] [Module R N] [Module.Finite R N]

omit [IsPrincipalIdealRing R] in
/-- For a finite free module `F` and a maximal ideal `m`: `dim_{R/m} F / m F = rank F`. -/
theorem finrank_quotient_smul_top_of_free {F : Type*} [AddCommGroup F] [Module R F]
    [Module.Free R F] [Module.Finite R F] (m : Ideal R) [m.IsMaximal] :
    finrank (R ⧸ m) (F ⧸ m • (⊤ : Submodule R F)) = finrank R F := by
  let := Ideal.Quotient.field m
  let e : TensorProduct R (R ⧸ m) F ≃ₗ[R ⧸ m] F ⧸ m • (⊤ : Submodule R F) :=
    (TensorProduct.quotTensorEquivQuotSMul F m).extendScalarsOfSurjective
      Ideal.Quotient.mk_surjective
  rw [← e.finrank_eq, Module.finrank_baseChange]

/-- The map `N / m N → F / m F`, `F = N / torsion`. -/
private noncomputable def fibreMap (m : Ideal R) :
    (N ⧸ m • (⊤ : Submodule R N)) →ₗ[R]
      ((N ⧸ torsion R N) ⧸ m • (⊤ : Submodule R (N ⧸ torsion R N))) :=
  Submodule.mapQ _ _ (torsion R N).mkQ (by
    rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top)

omit [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R N] in
private theorem fibreMap_mk (m : Ideal R) (x : N) :
    fibreMap m (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (Submodule.Quotient.mk x : N ⧸ torsion R N) := rfl

omit [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R N] in
private theorem fibreMap_surjective (m : Ideal R) : Function.Surjective (fibreMap (N := N) m) := by
  intro y
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ f
  exact ⟨Submodule.Quotient.mk x, rfl⟩

omit [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R N] in
private theorem fibreMap_injective (m : Ideal R) (hT : torsion R N ≤ m • ⊤) :
    Function.Injective (fibreMap (N := N) m) := by
  refine (injective_iff_map_eq_zero (fibreMap (N := N) m)).2 fun y hy => ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [fibreMap_mk, Submodule.Quotient.mk_eq_zero] at hy
  have hmap : m • (⊤ : Submodule R (N ⧸ torsion R N)) =
      (m • (⊤ : Submodule R N)).map (torsion R N).mkQ := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
  rw [hmap] at hy
  obtain ⟨z, hz, hzx⟩ := hy
  rw [Submodule.Quotient.mk_eq_zero]
  have hxz : x - z ∈ torsion R N := by
    rw [← Submodule.Quotient.eq]
    exact hzx.symm
  have := Submodule.add_mem _ (hT hxz) hz
  simpa using this

/-- **Rank versus special fibres**: `rank (N / torsion) ≤ dim_{R/m} N / m N` for every maximal
ideal `m`. -/
theorem finrank_quotient_torsion_le (m : Ideal R) [m.IsMaximal] :
    finrank R (N ⧸ torsion R N) ≤ finrank (R ⧸ m) (N ⧸ m • (⊤ : Submodule R N)) := by
  let := Ideal.Quotient.field m
  have : Module.Free R (N ⧸ torsion R N) := Module.free_of_finite_type_torsion_free'
  have : Module.Finite (R ⧸ m) (N ⧸ m • (⊤ : Submodule R N)) := inferInstance
  rw [← finrank_quotient_smul_top_of_free m]
  exact LinearMap.finrank_le_finrank_of_surjective
    (f := (fibreMap (N := N) m).extendScalarsOfSurjective Ideal.Quotient.mk_surjective)
    (fibreMap_surjective m)

/-- **Generic fibres have dimension the rank**: there is `a ≠ 0` such that
`dim_{R/m} N / m N = rank (N / torsion)` for every maximal ideal `m ∌ a`. -/
theorem exists_ne_zero_finrank_quotient_eq :
    ∃ a : R, a ≠ 0 ∧ ∀ (m : Ideal R) [m.IsMaximal], a ∉ m →
      finrank (R ⧸ m) (N ⧸ m • (⊤ : Submodule R N)) = finrank R (N ⧸ torsion R N) := by
  have : Module.Finite R (torsion R N) := inferInstance
  obtain ⟨a, ha, hnzd⟩ := Submodule.annihilator_top_inter_nonZeroDivisors
    (R := R) (M := torsion R N) Submodule.torsion_isTorsion
  refine ⟨a, nonZeroDivisors.ne_zero hnzd, fun m _ ham => ?_⟩
  let := Ideal.Quotient.field m
  have : Module.Free R (N ⧸ torsion R N) := Module.free_of_finite_type_torsion_free'
  have hT : torsion R N ≤ m • ⊤ := by
    intro t ht
    obtain ⟨b, y, hy, hby⟩ := Ideal.IsMaximal.exists_inv ‹m.IsMaximal› ham
    have hat : a • t = 0 := by
      have := Submodule.mem_annihilator.1 (SetLike.mem_coe.1 ha) ⟨t, ht⟩ Submodule.mem_top
      exact congrArg Subtype.val this
    have : t = y • t := by
      calc t = (b * a + y) • t := by rw [hby, one_smul]
        _ = y • t := by rw [add_smul, mul_smul, hat, smul_zero, zero_add]
    rw [this]
    exact Submodule.smul_mem_smul hy Submodule.mem_top
  rw [← finrank_quotient_smul_top_of_free m]
  exact (LinearEquiv.ofBijective
    ((fibreMap (N := N) m).extendScalarsOfSurjective (S := R ⧸ m) Ideal.Quotient.mk_surjective)
    ⟨fibreMap_injective m hT, fibreMap_surjective m⟩).finrank_eq

end PID

/-! ### (d′) The concrete case `R = K[λ][1/c]` -/

section Away

open Polynomial

variable {K : Type*} [Field K]

/-- A localisation of a principal ideal ring is a principal ideal ring. -/
theorem isPrincipalIdealRing_of_isLocalization {A : Type*} [CommRing A] [IsPrincipalIdealRing A]
    (M : Submonoid A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization M S] :
    IsPrincipalIdealRing S := by
  refine ⟨fun J => ⟨?_⟩⟩
  obtain ⟨p, hp⟩ := (IsPrincipalIdealRing.principal (J.under A)).principal
  refine ⟨algebraMap A S p, ?_⟩
  rw [← IsLocalization.map_under M S J, hp]
  change Ideal.map (algebraMap A S) (Ideal.span {p}) = Ideal.span {algebraMap A S p}
  rw [Ideal.map_span, Set.image_singleton]

/-- Evaluation at a point `t` with `c(t) ≠ 0`, on `K[λ][1/c]`. -/
noncomputable def evalAway (c : K[X]) (t : K) (ht : c.eval t ≠ 0) :
    Localization.Away c →ₐ[K] K :=
  { IsLocalization.Away.lift c (g := evalRingHom t) (isUnit_iff_ne_zero.2 ht) with
    commutes' := fun r => by
      change IsLocalization.Away.lift c _ (algebraMap K (Localization.Away c) r) = r
      rw [IsScalarTower.algebraMap_apply K K[X] (Localization.Away c),
        IsLocalization.Away.lift_eq]
      simp }

@[simp] theorem evalAway_algebraMap (c : K[X]) (t : K) (ht : c.eval t ≠ 0) (p : K[X]) :
    evalAway c t ht (algebraMap K[X] (Localization.Away c) p) = p.eval t := by
  exact IsLocalization.Away.lift_eq c (g := evalRingHom t) (isUnit_iff_ne_zero.2 ht) p

theorem evalAway_surjective (c : K[X]) (t : K) (ht : c.eval t ≠ 0) :
    Function.Surjective (evalAway c t ht) :=
  fun r => ⟨algebraMap K _ r, (evalAway c t ht).commutes r⟩

/-- The maximal ideal of the point `t` in `K[λ][1/c]`. -/
noncomputable def ptIdeal (c : K[X]) (t : K) (ht : c.eval t ≠ 0) :
    Ideal (Localization.Away c) :=
  RingHom.ker (evalAway c t ht)

instance ptIdeal_isMaximal (c : K[X]) (t : K) (ht : c.eval t ≠ 0) :
    (ptIdeal c t ht).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (evalAway_surjective c t ht)

/-- If `K → R / m` is onto, dimensions over `R / m` and over `K` agree. -/
theorem finrank_eq_finrank_quotient {R : Type*} [CommRing R] [Algebra K R] (m : Ideal R)
    [m.IsMaximal] (hs : Function.Surjective (algebraMap K (R ⧸ m))) (V : Type*)
    [AddCommGroup V] [Module (R ⧸ m) V] [Module K V] [IsScalarTower K (R ⧸ m) V] :
    finrank K V = finrank (R ⧸ m) V := by
  let := Ideal.Quotient.field m
  have hb : Function.Bijective (Algebra.ofId K (R ⧸ m)) :=
    ⟨(algebraMap K (R ⧸ m)).injective, hs⟩
  have h1 : finrank K (R ⧸ m) = 1 := by
    rw [← (AlgEquiv.ofBijective _ hb).toLinearEquiv.finrank_eq, finrank_self]
  rw [← Module.finrank_mul_finrank K (R ⧸ m) V, h1, one_mul]

theorem algebraMap_quotient_ptIdeal_surjective (c : K[X]) (t : K) (ht : c.eval t ≠ 0) :
    Function.Surjective (algebraMap K (Localization.Away c ⧸ ptIdeal c t ht)) := by
  intro q
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨evalAway c t ht a, ?_⟩
  rw [IsScalarTower.algebraMap_apply K (Localization.Away c), Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq, ptIdeal, RingHom.mem_ker, map_sub, AlgHom.commutes]
  simp

variable (c : K[X]) {N : Type*} [AddCommGroup N] [Module (Localization.Away c) N]
  [Module.Finite (Localization.Away c) N] [Module K N] [IsScalarTower K (Localization.Away c) N]

/-- **PID count, special point**: over `R = K[λ][1/c]`, the rank `ρ` of `N / torsion` is at most
`dim_K N / m_t N` at every point `t` with `c(t) ≠ 0`. -/
theorem finrank_torsion_le_finrank_fibre (hc : c ≠ 0) (t : K) (ht : c.eval t ≠ 0) :
    finrank (Localization.Away c) (N ⧸ Submodule.torsion (Localization.Away c) N) ≤
      finrank K (N ⧸ ptIdeal c t ht • (⊤ : Submodule (Localization.Away c) N)) := by
  have := Localization.Away.isDomain hc
  have := isPrincipalIdealRing_of_isLocalization (Submonoid.powers c) (Localization.Away c)
  rw [finrank_eq_finrank_quotient (ptIdeal c t ht) (algebraMap_quotient_ptIdeal_surjective c t ht)]
  exact finrank_quotient_torsion_le _

/-- **PID count, generic point**: there is a nonzero polynomial `p` such that `dim_K N / m_t N =
ρ` for every point `t` with `c(t) ≠ 0` and `p(t) ≠ 0`. -/
theorem exists_ne_zero_finrank_fibre_eq (hc : c ≠ 0) :
    ∃ p : K[X], p ≠ 0 ∧ ∀ (t : K) (ht : c.eval t ≠ 0), p.eval t ≠ 0 →
      finrank K (N ⧸ ptIdeal c t ht • (⊤ : Submodule (Localization.Away c) N)) =
        finrank (Localization.Away c) (N ⧸ Submodule.torsion (Localization.Away c) N) := by
  have := Localization.Away.isDomain hc
  have := isPrincipalIdealRing_of_isLocalization (Submonoid.powers c) (Localization.Away c)
  obtain ⟨a, ha, hgen⟩ := exists_ne_zero_finrank_quotient_eq (R := Localization.Away c) (N := N)
  obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj (Submonoid.powers c) a
  simp only at hps
  have hp : p ≠ 0 := by
    rintro rfl
    rw [map_zero] at hps
    exact ha ((IsLocalization.map_units (Localization.Away c) s).mul_left_eq_zero.1 hps)
  refine ⟨p, hp, fun t ht hpt => ?_⟩
  have ham : a ∉ ptIdeal c t ht := by
    intro hm
    rw [ptIdeal, RingHom.mem_ker] at hm
    have := congrArg (evalAway c t ht) hps
    rw [map_mul, hm, zero_mul, evalAway_algebraMap] at this
    exact hpt this.symm
  rw [finrank_eq_finrank_quotient (ptIdeal c t ht) (algebraMap_quotient_ptIdeal_surjective c t ht)]
  exact hgen _ ham

end Away

end BDH
