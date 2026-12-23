import DiameterSLn.External.BoundedRank.DimEst.VarDefs

/-!
# Elementary facts about varieties

Facts that follow from the definitions of `External/BoundedRank/DimEst/VarDefs.lean` and from
Mathlib (Nullstellensatz, Hilbert basis theorem, `MvPolynomial.ringKrullDim_of_isNoetherianRing`,
Artinian rings) without real algebraic geometry. They are proved here; they are not hypotheses of
any theorem. The textbook facts (fibre dimension, Krull, Bézout, …) are in
`External/BoundedRank/Textbook.lean`.
-/

open MvPolynomial

namespace BDH

variable {K : Type*} [Field K] {ι κ : Type*}

/-! ### Auxiliary facts -/

private theorem mem_vI {S : Set (ι → K)} {f : MvPolynomial ι K} :
    f ∈ vanishingIdeal K S ↔ ∀ x ∈ S, eval x f = 0 := by
  simp [mem_vanishingIdeal_iff, aeval_eq_eval]

private theorem mem_of_closed {Z : Set (ι → K)} (hZ : IsZariskiClosed Z) {x : ι → K}
    (h : ∀ f ∈ vanishingIdeal K Z, eval x f = 0) : x ∈ Z := by
  rw [← hZ]
  exact mem_zeroLocus_iff.2 fun f hf => by rw [aeval_eq_eval]; exact h f hf

private theorem vI_zcl (S : Set (ι → K)) : vanishingIdeal K (zcl S) = vanishingIdeal K S :=
  le_antisymm (vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le S))
    (le_vanishingIdeal_zeroLocus _)

private theorem isZariskiClosed_zeroLocus (I : Ideal (MvPolynomial ι K)) :
    IsZariskiClosed (zeroLocus K I) :=
  le_antisymm (zeroLocus_anti_mono (le_vanishingIdeal_zeroLocus I))
    (zeroLocus_vanishingIdeal_le _)

private theorem eq_of_vI_eq {X Y : Set (ι → K)} (hX : IsZariskiClosed X) (hY : IsZariskiClosed Y)
    (h : vanishingIdeal K X = vanishingIdeal K Y) : X = Y := by
  rw [← hX, ← hY, h]

private theorem isZariskiClosed_iInter {α : Sort*} (Z : α → Set (ι → K))
    (hZ : ∀ i, IsZariskiClosed (Z i)) : IsZariskiClosed (⋂ i, Z i) := by
  rw [isZariskiClosed_iff]
  refine ⟨⋃ i, (vanishingIdeal K (Z i) : Set (MvPolynomial ι K)), fun x => ?_⟩
  simp only [Set.mem_iInter, Set.mem_iUnion, SetLike.mem_coe, forall_exists_index]
  constructor
  · intro h f i hf
    exact mem_vI.1 hf x (h i)
  · intro h i
    exact mem_of_closed (hZ i) fun f hf => h f i hf

private theorem eval_bind₁ (φ : PolyMap K ι κ) (x : ι → K) (p : MvPolynomial κ K) :
    eval x (bind₁ φ p) = eval (φ.eval x) p := by
  induction p using MvPolynomial.induction_on <;> simp_all [PolyMap.eval]

private theorem isZariskiClosed_preimage (φ : PolyMap K ι κ) {Z : Set (κ → K)}
    (hZ : IsZariskiClosed Z) : IsZariskiClosed {x | φ.eval x ∈ Z} := by
  rw [isZariskiClosed_iff]
  refine ⟨bind₁ φ '' (vanishingIdeal K Z : Set _), fun x => ?_⟩
  simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, forall_exists_index, and_imp]
  constructor
  · rintro h f p hp rfl
    rw [eval_bind₁]
    exact mem_vI.1 hp _ h
  · intro h
    exact mem_of_closed hZ fun f hf => by rw [← eval_bind₁]; exact h _ f hf rfl

private theorem isZariskiClosed_singleton (x : ι → K) : IsZariskiClosed ({x} : Set (ι → K)) := by
  rw [isZariskiClosed_iff]
  refine ⟨Set.range fun i => X i - C (x i), fun y => ?_⟩
  simp only [Set.mem_singleton_iff, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
    map_sub, eval_X, eval_C, sub_eq_zero]
  exact ⟨fun h => h ▸ fun _ => rfl, funext⟩

/-! ### Closure and closed sets -/

theorem subset_zcl (S : Set (ι → K)) : S ⊆ zcl S := zeroLocus_vanishingIdeal_le S

theorem zcl_mono {S T : Set (ι → K)} (h : S ⊆ T) : zcl S ⊆ zcl T :=
  zeroLocus_anti_mono (vanishingIdeal_anti_mono h)

theorem isZariskiClosed_zcl (S : Set (ι → K)) : IsZariskiClosed (zcl S) :=
  isZariskiClosed_zeroLocus _

theorem zcl_eq_self_iff {S : Set (ι → K)} : zcl S = S ↔ IsZariskiClosed S := Iff.rfl

theorem zcl_subset_of_subset {S Z : Set (ι → K)} (hZ : IsZariskiClosed Z) (h : S ⊆ Z) :
    zcl S ⊆ Z := by
  rw [← hZ]
  exact zcl_mono h

theorem isZariskiClosed_empty : IsZariskiClosed (∅ : Set (ι → K)) := by
  rw [isZariskiClosed_iff]
  exact ⟨{1}, fun x => by simp⟩

theorem isZariskiClosed_univ : IsZariskiClosed (Set.univ : Set (ι → K)) := by
  rw [isZariskiClosed_iff]
  exact ⟨∅, fun x => by simp⟩

theorem isZariskiClosed_inter {X Y : Set (ι → K)} (hX : IsZariskiClosed X)
    (hY : IsZariskiClosed Y) :
    IsZariskiClosed (X ∩ Y) := by
  rw [Set.inter_eq_iInter]
  exact isZariskiClosed_iInter _ (by rintro (_ | _) <;> assumption)

theorem isZariskiClosed_union {X Y : Set (ι → K)} (hX : IsZariskiClosed X)
    (hY : IsZariskiClosed Y) : IsZariskiClosed (X ∪ Y) := by
  rw [isZariskiClosed_iff]
  refine ⟨{h | ∃ f ∈ vanishingIdeal K X, ∃ g ∈ vanishingIdeal K Y, h = f * g}, fun x => ?_⟩
  constructor
  · rintro hx _ ⟨f, hf, g, hg, rfl⟩
    rcases hx with hx | hx
    · simp [mem_vI.1 hf x hx]
    · simp [mem_vI.1 hg x hx]
  · intro h
    by_contra hx
    simp only [Set.mem_union, not_or] at hx
    obtain ⟨f, hf, hfx⟩ : ∃ f ∈ vanishingIdeal K X, eval x f ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hx.1 (mem_of_closed hX hc)
    obtain ⟨g, hg, hgx⟩ : ∃ g ∈ vanishingIdeal K Y, eval x g ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hx.2 (mem_of_closed hY hc)
    have := h (f * g) ⟨f, hf, g, hg, rfl⟩
    rw [map_mul] at this
    exact mul_ne_zero hfx hgx this

theorem isZariskiClosed_of_finite {S : Set (ι → K)} (hS : S.Finite) : IsZariskiClosed S := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact isZariskiClosed_empty
  | @insert a s _ _ ih =>
    rw [Set.insert_eq]
    exact isZariskiClosed_union (isZariskiClosed_singleton a) ih

theorem isZariskiClosed_zeroSet (P : MvPolynomial ι K) : IsZariskiClosed (zeroSet P) := by
  rw [isZariskiClosed_iff]
  exact ⟨{P}, fun x => by simp [zeroSet]⟩

theorem isZariskiClosed_fib {X : Set (ι → K)} (hX : IsZariskiClosed X) (f : PolyMap K ι κ)
    (y : κ → K) : IsZariskiClosed (fib X f y) :=
  isZariskiClosed_inter hX (isZariskiClosed_preimage f (isZariskiClosed_singleton y))

theorem isZariskiClosed_prodSet {X : Set (ι → K)} {Y : Set (κ → K)} (hX : IsZariskiClosed X)
    (hY : IsZariskiClosed Y) : IsZariskiClosed (prodSet X Y) := by
  have h1 := isZariskiClosed_preimage (K := K)
    (fun i => MvPolynomial.X (Sum.inl i) : PolyMap K (ι ⊕ κ) ι) hX
  have h2 := isZariskiClosed_preimage (K := K)
    (fun j => MvPolynomial.X (Sum.inr j) : PolyMap K (ι ⊕ κ) κ) hY
  convert isZariskiClosed_inter h1 h2 using 1
  ext z
  have e1 : PolyMap.eval (fun i => MvPolynomial.X (Sum.inl i) : PolyMap K (ι ⊕ κ) ι) z =
      fun i => z (Sum.inl i) := funext fun i => by simp [PolyMap.eval]
  have e2 : PolyMap.eval (fun j => MvPolynomial.X (Sum.inr j) : PolyMap K (ι ⊕ κ) κ) z =
      fun j => z (Sum.inr j) := funext fun j => by simp [PolyMap.eval]
  simp [prodSet, e1, e2]

theorem isZariskiClosed_powSet {V : Set (ι → K)} (hV : IsZariskiClosed V) (ℓ : ℕ) :
    IsZariskiClosed (powSet ℓ V) := by
  have h := isZariskiClosed_iInter _ fun i : Fin ℓ =>
    isZariskiClosed_preimage (K := K) (fun j => X (i, j) : PolyMap K (Fin ℓ × ι) ι) hV
  convert h using 1
  ext z
  have e : ∀ i : Fin ℓ, PolyMap.eval (fun j => X (i, j) : PolyMap K (Fin ℓ × ι) ι) z =
      fun j => z (i, j) := fun i => funext fun j => by simp [PolyMap.eval]
  simp [powSet, e]

theorem IsIrreducibleVariety.nonempty {V : Set (ι → K)} (hV : IsIrreducibleVariety V) :
    V.Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  rintro rfl
  exact hV.2.ne_top vanishingIdeal_empty

/-- The closure of the image of an irreducible set under a polynomial map is irreducible. -/
theorem isIrreducibleVariety_zcl_image {X : Set (ι → K)} (hX : IsIrreducibleVariety X)
    (f : PolyMap K ι κ) : IsIrreducibleVariety (zcl (f.eval '' X)) := by
  refine ⟨isZariskiClosed_zcl _, ?_⟩
  rw [vI_zcl]
  have : vanishingIdeal K (f.eval '' X) = Ideal.comap (bind₁ f) (vanishingIdeal K X) := by
    ext g
    simp only [Ideal.mem_comap, mem_vI, Set.forall_mem_image, eval_bind₁]
  rw [this]
  have := hX.2
  exact Ideal.comap_isPrime _ _

/-! ### Dimension -/

private theorem wb_nat_ne_top (n : ℕ) : (n : WithBot ℕ∞) ≠ ⊤ := by
  have : (n : WithBot ℕ∞) = ((n : ℕ∞) : WithBot ℕ∞) := rfl
  rw [this, ← WithBot.coe_top, ne_eq, WithBot.coe_inj]
  exact ENat.natCast_ne_top n

private theorem ringKrullDim_mvPolynomial [Finite ι] :
    ringKrullDim (MvPolynomial ι K) = (Nat.card ι : WithBot ℕ∞) := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add]

private theorem vdim_le_card [Finite ι] (S : Set (ι → K)) : vdim S ≤ (Nat.card ι : WithBot ℕ∞) :=
  (ringKrullDim_quotient_le _).trans ringKrullDim_mvPolynomial.le

theorem vdim_zcl (S : Set (ι → K)) : vdim (zcl S) = vdim S := by
  rw [vdim, vdim, vI_zcl]

theorem vdim_mono {S T : Set (ι → K)} (h : S ⊆ T) : vdim S ≤ vdim T :=
  ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective (vanishingIdeal_anti_mono h))

private theorem vI_eq_top_iff {S : Set (ι → K)} : vanishingIdeal K S = ⊤ ↔ S = ∅ := by
  constructor
  · intro h
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have := mem_vI.1 (h ▸ Submodule.mem_top : (1 : MvPolynomial ι K) ∈ vanishingIdeal K S) x hx
    simp at this
  · rintro rfl
    exact vanishingIdeal_empty

theorem vdim_eq_bot_iff {S : Set (ι → K)} : vdim S = ⊥ ↔ S = ∅ := by
  rw [vdim, ringKrullDim_eq_bot_iff_subsingleton, Ideal.Quotient.subsingleton_iff, vI_eq_top_iff]

theorem vdim_singleton (x : ι → K) : vdim ({x} : Set (ι → K)) = 0 := by
  let _ := Ideal.Quotient.field (vanishingIdeal K ({x} : Set (ι → K)))
  exact ringKrullDim_eq_zero_of_field _

theorem vanishingIdeal_univ_eq_bot [Infinite K] : vanishingIdeal K (Set.univ : Set (ι → K)) = ⊥ := by
  ext p
  simp only [mem_vI, Set.mem_univ, true_implies, Ideal.mem_bot]
  constructor
  · intro h
    exact MvPolynomial.funext fun x => by simp [h x]
  · rintro rfl x
    simp

theorem vdim_univ [Fintype ι] [Infinite K] :
    vdim (Set.univ : Set (ι → K)) = (Fintype.card ι : WithBot ℕ∞) := by
  rw [vdim, vanishingIdeal_univ_eq_bot, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
    ringKrullDim_mvPolynomial, Nat.card_eq_fintype_card]

private theorem zero_le_vdim {S : Set (ι → K)} (hS : S.Nonempty) : (0 : WithBot ℕ∞) ≤ vdim S := by
  rw [vdim, zero_le_ringKrullDim_iff_nontrivial, Ideal.Quotient.nontrivial_iff, ne_eq,
    vI_eq_top_iff]
  exact hS.ne_empty

/-- The dimension of a nonempty set is a natural number at most `|ι|`. -/
theorem exists_vdim_eq_nat [Fintype ι] {S : Set (ι → K)} (hS : S.Nonempty) :
    ∃ d : ℕ, d ≤ Fintype.card ι ∧ vdim S = d := by
  have h1 := zero_le_vdim hS
  have h2 := vdim_le_card (K := K) S
  rw [Nat.card_eq_fintype_card] at h2
  induction h : vdim S using WithBot.recBotCoe with
  | bot => rw [h] at h1; exact absurd h1 (by simp)
  | coe v =>
    rw [h] at h2
    induction v using ENat.recTopCoe with
    | top => exact absurd (top_le_iff.1 h2) (wb_nat_ne_top _)
    | coe d =>
      refine ⟨d, ?_, rfl⟩
      exact_mod_cast h2

private theorem lt_of_add_one_le' {a b : WithBot ℕ∞} (h : a + 1 ≤ b) (hb : b ≠ ⊥) (hb' : b ≠ ⊤) :
    a < b := by
  induction a using WithBot.recBotCoe with
  | bot => exact bot_lt_iff_ne_bot.2 hb
  | coe v =>
    induction v using ENat.recTopCoe with
    | top => exact absurd (top_le_iff.1 (le_trans (by simp) h)) hb'
    | coe d =>
      refine lt_of_lt_of_le ?_ h
      exact_mod_cast Nat.lt_succ_self d

/-- A proper closed subset of an irreducible variety has smaller dimension (BDH). -/
theorem vdim_lt_of_ssubset [Finite ι] {X Z : Set (ι → K)} (hX : IsIrreducibleVariety X)
    (hZ : IsZariskiClosed Z) (hZX : Z ⊆ X) (hne : Z ≠ X) : vdim Z < vdim X := by
  have hle : vanishingIdeal K X ≤ vanishingIdeal K Z := vanishingIdeal_anti_mono hZX
  obtain ⟨f, hfZ, hfX⟩ : ∃ f ∈ vanishingIdeal K Z, f ∉ vanishingIdeal K X := by
    by_contra hc
    push Not at hc
    exact hne (eq_of_vI_eq hZ hX.1 (le_antisymm hc hle))
  have := hX.2
  have hr : Ideal.Quotient.mk (vanishingIdeal K X) f ∈
      nonZeroDivisors (MvPolynomial ι K ⧸ vanishingIdeal K X) :=
    mem_nonZeroDivisors_of_ne_zero (by rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem])
  have h := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hle)
    (Ideal.Quotient.factor_surjective hle) hr
    (by rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]; exact hfZ)
  refine lt_of_add_one_le' h ?_ ?_
  · rw [ne_eq, vdim_eq_bot_iff]
    exact (IsIrreducibleVariety.nonempty hX).ne_empty
  · exact ne_top_of_le_ne_top (wb_nat_ne_top _) (vdim_le_card X)

/-- A closed set of dimension `≤ 0` over an algebraically closed field is finite. -/
theorem finite_of_vdim_le_zero [Finite ι] [IsAlgClosed K] {X : Set (ι → K)}
    (hX : IsZariskiClosed X) (h : vdim X ≤ 0) : X.Finite := by
  set A := MvPolynomial ι K ⧸ vanishingIdeal K X
  have : Ring.KrullDimLE 0 A := Ring.krullDimLE_iff.2 (by exact_mod_cast h)
  have : IsArtinianRing A := isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.2 ⟨inferInstance,
    inferInstance⟩
  have hlift : ∀ x ∈ X, ∀ a ∈ vanishingIdeal K X, eval x a = 0 := fun x hx a ha => mem_vI.1 ha x hx
  let g : X → PrimeSpectrum A := fun x =>
    ⟨RingHom.ker (Ideal.Quotient.lift _ (eval x.1) (hlift x.1 x.2)), RingHom.ker_isPrime _⟩
  have hg : Function.Injective g := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    ext i
    have hmem : Ideal.Quotient.mk (vanishingIdeal K X) (MvPolynomial.X i - C (x i)) ∈
        (g ⟨x, hx⟩).asIdeal := by
      simp [g, RingHom.mem_ker]
    rw [hxy] at hmem
    simpa [g, RingHom.mem_ker, sub_eq_zero, eq_comm] using hmem
  exact Set.finite_coe_iff.1 (Finite.of_injective g hg)

/-! ### Irreducible components -/

private theorem isIrreducibleVariety_zeroLocus [Finite ι] [IsAlgClosed K]
    (P : Ideal (MvPolynomial ι K)) [P.IsPrime] : IsIrreducibleVariety (zeroLocus K P) :=
  ⟨isZariskiClosed_zeroLocus P, by rw [IsPrime.vanishingIdeal_zeroLocus (K := K) P]; infer_instance⟩

private theorem isIrredComponent_zeroLocus [Finite ι] [IsAlgClosed K] {W : Set (ι → K)}
    (hW : IsZariskiClosed W) {P : Ideal (MvPolynomial ι K)}
    (hP : P ∈ (vanishingIdeal K W).minimalPrimes) : IsIrredComponent (zeroLocus K P) W := by
  have := hP.1.1
  refine ⟨isIrreducibleVariety_zeroLocus P, ?_, fun C' hC' h1 h2 => ?_⟩
  · rw [← hW]; exact zeroLocus_anti_mono hP.1.2
  · have := hC'.2
    have hle : vanishingIdeal K C' ≤ P := by
      rw [← IsPrime.vanishingIdeal_zeroLocus (K := K) P]; exact vanishingIdeal_anti_mono h1
    have heq : vanishingIdeal K C' = P :=
      le_antisymm hle (hP.2 ⟨hC'.2, vanishingIdeal_anti_mono h2⟩ hle)
    rw [← hC'.1, heq]

private theorem mem_minimalPrimes_of_isIrredComponent [Finite ι] [IsAlgClosed K]
    {C W : Set (ι → K)} (hW : IsZariskiClosed W) (hC : IsIrredComponent C W) :
    vanishingIdeal K C ∈ (vanishingIdeal K W).minimalPrimes := by
  refine ⟨⟨hC.1.2, vanishingIdeal_anti_mono hC.2.1⟩, fun Q hQ hQC => ?_⟩
  have := hQ.1
  have h := hC.2.2 (zeroLocus K Q) (isIrreducibleVariety_zeroLocus Q)
    (by rw [← hC.1.1]; exact zeroLocus_anti_mono hQC)
    (by rw [← hW]; exact zeroLocus_anti_mono hQ.2)
  rw [← h, IsPrime.vanishingIdeal_zeroLocus (K := K) Q]

private theorem setOf_isIrredComponent_eq [Finite ι] [IsAlgClosed K] {W : Set (ι → K)}
    (hW : IsZariskiClosed W) :
    {C | IsIrredComponent C W} = zeroLocus K '' (vanishingIdeal K W).minimalPrimes := by
  ext C
  constructor
  · intro hC
    exact ⟨_, mem_minimalPrimes_of_isIrredComponent hW hC, hC.1.1⟩
  · rintro ⟨P, hP, rfl⟩
    exact isIrredComponent_zeroLocus hW hP

private theorem injOn_zeroLocus [Finite ι] [IsAlgClosed K] (I : Ideal (MvPolynomial ι K)) :
    Set.InjOn (zeroLocus K) I.minimalPrimes := by
  intro P hP Q hQ h
  have := hP.1.1
  have := hQ.1.1
  rw [← IsPrime.vanishingIdeal_zeroLocus (K := K) P,
    ← IsPrime.vanishingIdeal_zeroLocus (K := K) Q, h]

/-- A closed set has finitely many irreducible components. -/
theorem finite_setOf_isIrredComponent [Finite ι] [IsAlgClosed K] {W : Set (ι → K)}
    (hW : IsZariskiClosed W) : {C | IsIrredComponent C W}.Finite := by
  rw [setOf_isIrredComponent_eq hW]
  exact (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _).image _

/-- A closed set is the union of its irreducible components. -/
theorem eq_sUnion_isIrredComponent [Finite ι] [IsAlgClosed K] {W : Set (ι → K)}
    (hW : IsZariskiClosed W) : W = ⋃₀ {C | IsIrredComponent C W} := by
  refine Set.Subset.antisymm (fun x hx => ?_) (Set.sUnion_subset fun C hC => hC.2.1)
  have hle : vanishingIdeal K W ≤ vanishingIdeal K ({x} : Set (ι → K)) :=
    vanishingIdeal_anti_mono (Set.singleton_subset_iff.2 hx)
  obtain ⟨P, hP, hPx⟩ := Ideal.exists_minimalPrimes_le hle
  refine ⟨zeroLocus K P, isIrredComponent_zeroLocus hW hP, ?_⟩
  exact zeroLocus_anti_mono hPx (zeroLocus_vanishingIdeal_le _ (Set.mem_singleton x))

/-- Every irreducible closed subset of `W` lies in an irreducible component of `W`. -/
theorem exists_isIrredComponent_superset [Finite ι] [IsAlgClosed K] {W C : Set (ι → K)}
    (hC : IsIrreducibleVariety C) (hCW : C ⊆ W) : ∃ C', IsIrredComponent C' W ∧ C ⊆ C' := by
  classical
  have := Fintype.ofFinite ι
  let S : Set (Set (ι → K)) := {C' | IsIrreducibleVariety C' ∧ C ⊆ C' ∧ C' ⊆ W}
  let T : Set ℕ := {n | ∃ C' ∈ S, vdim C' = n}
  have hT : BddAbove T := ⟨Fintype.card ι, by
    rintro n ⟨C', hC', hn⟩
    obtain ⟨d, hd, hd'⟩ := exists_vdim_eq_nat (IsIrreducibleVariety.nonempty hC'.1)
    rw [hd'] at hn
    have : d = n := by exact_mod_cast hn
    omega⟩
  have hTne : T.Nonempty := by
    obtain ⟨d, -, hd⟩ := exists_vdim_eq_nat (IsIrreducibleVariety.nonempty hC)
    exact ⟨d, C, ⟨hC, le_rfl, hCW⟩, hd⟩
  obtain ⟨C', ⟨hC'1, hC'2, hC'3⟩, hC'd⟩ := Nat.sSup_mem hTne hT
  refine ⟨C', ⟨hC'1, hC'3, fun C'' hC'' h1 h2 => ?_⟩, hC'2⟩
  by_contra hne
  have hlt := vdim_lt_of_ssubset hC'' hC'1.1 h1 (Ne.symm hne)
  obtain ⟨d, -, hd⟩ := exists_vdim_eq_nat (IsIrreducibleVariety.nonempty hC'')
  have hdT : d ≤ sSup T := le_csSup hT ⟨C'', ⟨hC'', h1.trans' hC'2, h2⟩, hd⟩
  rw [hC'd, hd] at hlt
  have : sSup T < d := by exact_mod_cast hlt
  omega

/-- The dimension of a closed set is the largest dimension of a component. -/
theorem vdim_le_iff_components [Finite ι] [IsAlgClosed K] {W : Set (ι → K)}
    (hW : IsZariskiClosed W) (e : WithBot ℕ∞) :
    vdim W ≤ e ↔ ∀ C, IsIrredComponent C W → vdim C ≤ e := by
  refine ⟨fun h C hC => (vdim_mono hC.2.1).trans h, fun h => ?_⟩
  rw [vdim, ringKrullDim_quotient, Order.krullDim]
  refine iSup_le fun l => ?_
  obtain ⟨P, hP, hPl⟩ := Ideal.exists_minimalPrimes_le (J := l.head.1.asIdeal) l.head.2
  have := hP.1.1
  have hC := h _ (isIrredComponent_zeroLocus hW hP)
  rw [vdim, IsPrime.vanishingIdeal_zeroLocus (K := K) P, ringKrullDim_quotient] at hC
  let l' : LTSeries (PrimeSpectrum.zeroLocus (R := MvPolynomial ι K) (P : Set _)) :=
    { length := l.length
      toFun := fun i => ⟨(l i).1, fun a ha =>
        (l.monotone (Fin.zero_le i)) (hPl ha)⟩
      step := fun i => l.step i }
  exact (Order.LTSeries.length_le_krullDim l').trans hC

/-! ### Degree -/

private theorem varietyDegree_eq_of_minimalPrimes [Fintype ι] {V : Set (ι → K)}
    {P : Ideal (MvPolynomial ι K)} (h : (vanishingIdeal K V).minimalPrimes = {P}) :
    varietyDegree V = irredDegree (zeroLocus K P) := by
  classical
  unfold varietyDegree
  have : (finite_minimalPrimes_vanishingIdeal V).toFinset = {P} := by
    ext Q; simp [h]
  rw [this, Finset.sum_singleton]

theorem varietyDegree_empty [Fintype ι] : varietyDegree (∅ : Set (ι → K)) = 0 := by
  unfold varietyDegree
  refine Finset.sum_eq_zero fun P hP => absurd ((Set.Finite.mem_toFinset _).1 hP) ?_
  rw [vanishingIdeal_empty, Ideal.minimalPrimes_top]
  exact Set.notMem_empty P

private theorem irredDegree_univ [Fintype ι] [Infinite K] :
    irredDegree (Set.univ : Set (ι → K)) = 1 := by
  have hd : ringKrullDim (MvPolynomial ι K ⧸ vanishingIdeal K (Set.univ : Set (ι → K))) =
      (Fintype.card ι : WithBot ℕ∞) := vdim_univ
  refine le_antisymm (iSup_le fun E => iSup_le fun hE => iSup_le fun _ => ?_) ?_
  · rw [hd] at hE
    have h0 : Module.finrank K E.direction = 0 := by
      have : ((Fintype.card ι + Module.finrank K E.direction : ℕ) : WithBot ℕ∞) =
          ((Fintype.card ι : ℕ) : WithBot ℕ∞) := by exact_mod_cast hE
      have := Nat.cast_injective this
      omega
    have hbot : E.direction = ⊥ := Submodule.finrank_eq_zero.1 h0
    rw [AffineSubspace.direction_eq_bot_iff] at hbot
    rw [Set.univ_inter, Set.encard_le_one_iff]
    exact fun a b ha hb => hbot ha hb
  · have hE : ((AffineSubspace.mk' (0 : ι → K) ⊥ : AffineSubspace K (ι → K)) : Set (ι → K)) =
        {0} := by
      ext x; simp [AffineSubspace.mem_mk']
    refine le_iSup_of_le (AffineSubspace.mk' (0 : ι → K) ⊥)
      (le_iSup_of_le ?_ (le_iSup_of_le ?_ ?_))
    · rw [hd, AffineSubspace.direction_mk', finrank_bot]
      simp
    · rw [hE]
      exact (Set.finite_singleton _).inter_of_right _
    · rw [hE, Set.univ_inter, Set.encard_singleton]

theorem varietyDegree_univ [Fintype ι] [Infinite K] :
    varietyDegree (Set.univ : Set (ι → K)) = 1 := by
  have h : (vanishingIdeal K (Set.univ : Set (ι → K))).minimalPrimes = {⊥} := by
    rw [vanishingIdeal_univ_eq_bot]
    exact Ideal.minimalPrimes_eq_subsingleton_self
  rw [varietyDegree_eq_of_minimalPrimes h, zeroLocus_bot, Set.top_eq_univ, irredDegree_univ]

theorem varietyDegree_of_isIrreducibleVariety [Fintype ι] {V : Set (ι → K)}
    (hV : IsIrreducibleVariety V) : varietyDegree V = irredDegree V := by
  have := hV.2
  rw [varietyDegree_eq_of_minimalPrimes Ideal.minimalPrimes_eq_subsingleton_self, hV.1]

/-- The degree of a closed set is the sum of the degrees of its components. -/
theorem varietyDegree_eq_sum_components [Fintype ι] [IsAlgClosed K] {W : Set (ι → K)}
    (hW : IsZariskiClosed W) :
    varietyDegree W = ∑ᶠ C ∈ {C | IsIrredComponent C W}, varietyDegree C := by
  rw [setOf_isIrredComponent_eq hW, finsum_mem_image (injOn_zeroLocus _),
    finsum_mem_eq_finite_toFinset_sum _ (finite_minimalPrimes_vanishingIdeal W), varietyDegree]
  refine Finset.sum_congr rfl fun P hP => ?_
  have := ((Set.Finite.mem_toFinset _).1 hP).1.1
  rw [varietyDegree_of_isIrreducibleVariety (isIrreducibleVariety_zeroLocus P)]

private theorem subset_or_subset_of_subset_union {C X Y : Set (ι → K)}
    (hC : IsIrreducibleVariety C) (hX : IsZariskiClosed X) (hY : IsZariskiClosed Y)
    (hCXY : C ⊆ X ∪ Y) : C ⊆ X ∨ C ⊆ Y := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨x, hxC, hx1⟩ := Set.not_subset.1 hcon.1
  obtain ⟨y, hyC, hy2⟩ := Set.not_subset.1 hcon.2
  obtain ⟨f, hf, hfx⟩ : ∃ f ∈ vanishingIdeal K X, eval x f ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hx1 (mem_of_closed hX hc)
  obtain ⟨g, hg, hgy⟩ : ∃ g ∈ vanishingIdeal K Y, eval y g ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hy2 (mem_of_closed hY hc)
  have hfg : f * g ∈ vanishingIdeal K C := mem_vI.2 fun z hz => by
    rcases hCXY hz with hz | hz
    · simp [mem_vI.1 hf z hz]
    · simp [mem_vI.1 hg z hz]
  rcases hC.2.mem_or_mem hfg with h' | h'
  · exact hfx (mem_vI.1 h' x hxC)
  · exact hgy (mem_vI.1 h' y hyC)

private theorem isIrredComponent_of_union {X Y C : Set (ι → K)} (hX : IsZariskiClosed X)
    (hY : IsZariskiClosed Y) (hC : IsIrredComponent C (X ∪ Y)) :
    IsIrredComponent C X ∨ IsIrredComponent C Y := by
  have hsub := subset_or_subset_of_subset_union hC.1 hX hY hC.2.1
  rcases hsub with h | h
  · exact Or.inl ⟨hC.1, h, fun C' h1 h2 h3 => hC.2.2 C' h1 h2 (h3.trans Set.subset_union_left)⟩
  · exact Or.inr ⟨hC.1, h, fun C' h1 h2 h3 => hC.2.2 C' h1 h2 (h3.trans Set.subset_union_right)⟩

/-- `deg (X ∪ Y) ≤ deg X + deg Y` (BDH). -/
theorem varietyDegree_union_le [Fintype ι] [IsAlgClosed K] {X Y : Set (ι → K)}
    (hX : IsZariskiClosed X) (hY : IsZariskiClosed Y) :
    varietyDegree (X ∪ Y) ≤ varietyDegree X + varietyDegree Y := by
  classical
  have hXY := isZariskiClosed_union hX hY
  have fX := finite_setOf_isIrredComponent hX
  have fY := finite_setOf_isIrredComponent hY
  have fXY := finite_setOf_isIrredComponent hXY
  rw [varietyDegree_eq_sum_components hX, varietyDegree_eq_sum_components hY,
    varietyDegree_eq_sum_components hXY, finsum_mem_eq_finite_toFinset_sum _ fX,
    finsum_mem_eq_finite_toFinset_sum _ fY, finsum_mem_eq_finite_toFinset_sum _ fXY]
  have hsub : fXY.toFinset ⊆ fX.toFinset ∪ fY.toFinset := by
    intro C hC
    rw [Set.Finite.mem_toFinset] at hC
    rcases isIrredComponent_of_union hX hY hC with h | h
    · exact Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 h)
    · exact Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 h)
  calc _ ≤ ∑ C ∈ fX.toFinset ∪ fY.toFinset, varietyDegree C :=
        Finset.sum_le_sum_of_subset hsub
    _ ≤ ∑ C ∈ fX.toFinset ∪ fY.toFinset, varietyDegree C +
          ∑ C ∈ fX.toFinset ∩ fY.toFinset, varietyDegree C := le_self_add
    _ = _ := Finset.sum_union_inter

private theorem subsingleton_of_finite {H : Set (ι → K)} (hH : IsIrreducibleVariety H)
    (hfin : H.Finite) : H.Subsingleton := by
  intro p hp q hq
  by_contra hpq
  have hsplit : H ⊆ {p} ∪ (H \ {p}) := fun z hz => by
    by_cases hzp : z = p
    · exact Or.inl hzp
    · exact Or.inr ⟨hz, hzp⟩
  rcases subset_or_subset_of_subset_union hH (isZariskiClosed_singleton p)
    (isZariskiClosed_of_finite hfin.sdiff) hsplit with h | h
  · exact hpq (h hq).symm
  · exact (h hp).2 rfl

/-- A finite set has degree its cardinality. -/
theorem varietyDegree_of_finite [Fintype ι] [IsAlgClosed K] {S : Set (ι → K)} (hS : S.Finite) :
    varietyDegree S = S.encard := by
  classical
  have hirr : ∀ x : ι → K, IsIrreducibleVariety ({x} : Set (ι → K)) :=
    fun x => ⟨isZariskiClosed_singleton x, inferInstance⟩
  have hcomp : {C | IsIrredComponent C S} = (fun x => ({x} : Set (ι → K))) '' S := by
    ext C
    constructor
    · intro hC
      obtain ⟨x, hx⟩ := IsIrreducibleVariety.nonempty hC.1
      exact ⟨x, hC.2.1 hx,
        ((subsingleton_of_finite hC.1 (hS.subset hC.2.1)).eq_singleton_of_mem hx).symm⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨hirr x, Set.singleton_subset_iff.2 hx, fun C' hC' h1 h2 => ?_⟩
      exact (subsingleton_of_finite hC' (hS.subset h2)).eq_singleton_of_mem
        (Set.singleton_subset_iff.1 h1)
  rw [varietyDegree_eq_sum_components (isZariskiClosed_of_finite hS), hcomp,
    finsum_mem_image Set.singleton_injective.injOn,
    finsum_mem_eq_finite_toFinset_sum _ hS, hS.encard_eq_coe_toFinset_card]
  simp only [varietyDegree_of_isIrreducibleVariety (hirr _), irredDegree_singleton,
    Finset.sum_const, nsmul_eq_mul, mul_one]

/-! ### Matrices -/

section Matrices

theorem toMat_matPt {n : Type*} (M : Matrix n n K) : toMat (matPt M) = M := rfl

theorem matPt_toMat {n : Type*} (x : n × n → K) : matPt (toMat x) = x := rfl

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem isZariskiClosed_SLvar : IsZariskiClosed (SLvar n K) := by
  have : SLvar n K =
      zeroSet ((Matrix.of fun i j => (X (i, j) : MvPolynomial (n × n) K)).det - 1) := by
    ext x
    simp only [SLvar, zeroSet, Set.mem_ofPred_eq, map_sub, map_one, sub_eq_zero, RingHom.map_det]
    congr! 2
    ext i j
    simp [toMat]
  rw [this]
  exact isZariskiClosed_zeroSet _

theorem slPt_injective {F L : Type*} [Field F] [Field L] [Algebra F L] :
    Function.Injective (slPt (n := n) L (F := F)) := by
  intro g h hgh
  ext i j
  have := congrFun hgh (i, j)
  simp only [slPt, matPt, slMap, Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
    Matrix.map_apply] at this
  exact (algebraMap F L).injective this

theorem slPt_mem_SLvar {F L : Type*} [Field F] [Field L] [Algebra F L]
    (g : Matrix.SpecialLinearGroup n F) : slPt L g ∈ SLvar n L :=
  (slMap n F L g).2

end Matrices

end BDH

