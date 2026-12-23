import DiameterSLn.External.BoundedRank.Textbook
import DiameterSLn.External.BoundedRank.DimEst.VarBasic

/-!
# Products of varieties

Proofs of the textbook facts `IrredProdThm` and `DimProdThm` of `External/BoundedRank/Textbook.lean`
from Mathlib.

* `IrredProdThm`: the point argument (any field). If `f g` vanishes on `X × Y` but neither `f` nor
  `g` does, specialise the second block of variables at points `y₁, y₂` where `f`, resp. `g`, is
  nonzero; the product of the two specialisations does not vanish on `X` (primality of `I(X)`),
  which gives `x₀ ∈ X` such that `f(x₀, ·) g(x₀, ·)` does not vanish on `Y`, a contradiction.
* `DimProdThm`: `≥` by chains of primes (products of irreducible closed sets, using
  `IrredProdThm` and the Nullstellensatz); `≤` by Noether normalisation `K[t₁, …, t_m] ↪ K[Y]` of
  the second factor: `K[X × Y]` is integral over `K[X][t₁, …, t_m]`, whose dimension is
  `dim X + m`, and `m ≤ dim Y` by going-up.
-/

open MvPolynomial

namespace BDH

section Aux

variable {K : Type*} [Field K] {ι κ : Type*}

private theorem mem_vI' {S : Set (ι → K)} {f : MvPolynomial ι K} :
    f ∈ vanishingIdeal K S ↔ ∀ x ∈ S, eval x f = 0 := by
  simp [mem_vanishingIdeal_iff, aeval_eq_eval]

/-- Substitute the point `y` for the second block of variables. -/
private noncomputable def substR (y : κ → K) : MvPolynomial (ι ⊕ κ) K →ₐ[K] MvPolynomial ι K :=
  aeval (Sum.elim X fun j => C (y j))

/-- Substitute the point `x` for the first block of variables. -/
private noncomputable def substL (x : ι → K) : MvPolynomial (ι ⊕ κ) K →ₐ[K] MvPolynomial κ K :=
  aeval (Sum.elim (fun i => C (x i)) X)

private theorem eval_substR (x : ι → K) (y : κ → K) (f : MvPolynomial (ι ⊕ κ) K) :
    eval x (substR y f) = eval (Sum.elim x y) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [substR]
  | add p q hp hq => simp_all
  | mul_X p s hp => cases s <;> simp_all [substR]

private theorem eval_substL (x : ι → K) (y : κ → K) (f : MvPolynomial (ι ⊕ κ) K) :
    eval y (substL x f) = eval (Sum.elim x y) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [substL]
  | add p q hp hq => simp_all
  | mul_X p s hp => cases s <;> simp_all [substL]

private theorem exists_eval_ne_zero {S : Set (ι → K)} {f : MvPolynomial ι K}
    (hf : f ∉ vanishingIdeal K S) : ∃ x ∈ S, eval x f ≠ 0 := by
  by_contra h
  push Not at h
  exact hf (mem_vI'.2 h)

end Aux

/-- **Products of irreducible varieties are irreducible** (the point argument; any field). -/
theorem irredProdThm : IrredProdThm := by
  intro K _ _ ι κ _ _ X Y hX hY
  refine ⟨isZariskiClosed_prodSet hX.1 hY.1, ?_⟩
  obtain ⟨a, ha⟩ := IsIrreducibleVariety.nonempty hX
  obtain ⟨b, hb⟩ := IsIrreducibleVariety.nonempty hY
  have hXp := hX.2
  have hYp := hY.2
  refine Ideal.isPrime_iff.2 ⟨fun htop => ?_, fun {f g} hfg => ?_⟩
  · have h1 : (1 : MvPolynomial (ι ⊕ κ) K) ∈ vanishingIdeal K (prodSet X Y) :=
      htop ▸ Submodule.mem_top
    have := mem_vI'.1 h1 (Sum.elim a b) ⟨ha, hb⟩
    simp at this
  · by_contra hc
    push Not at hc
    obtain ⟨hf, hg⟩ := hc
    obtain ⟨z₁, hz₁, hf₁⟩ := exists_eval_ne_zero hf
    obtain ⟨z₂, hz₂, hg₂⟩ := exists_eval_ne_zero hg
    have e₁ : Sum.elim (fun i => z₁ (Sum.inl i)) (fun j => z₁ (Sum.inr j)) = z₁ :=
      Sum.elim_comp_inl_inr z₁
    have e₂ : Sum.elim (fun i => z₂ (Sum.inl i)) (fun j => z₂ (Sum.inr j)) = z₂ :=
      Sum.elim_comp_inl_inr z₂
    have hF : substR (fun j => z₁ (Sum.inr j)) f ∉ vanishingIdeal K X := fun h => by
      have := mem_vI'.1 h _ hz₁.1
      rw [eval_substR, e₁] at this
      exact hf₁ this
    have hG : substR (fun j => z₂ (Sum.inr j)) g ∉ vanishingIdeal K X := fun h => by
      have := mem_vI'.1 h _ hz₂.1
      rw [eval_substR, e₂] at this
      exact hg₂ this
    have hFG : substR (fun j => z₁ (Sum.inr j)) f * substR (fun j => z₂ (Sum.inr j)) g ∉
        vanishingIdeal K X := fun h => (hXp.mem_or_mem h).elim hF hG
    obtain ⟨x₀, hx₀, hne⟩ := exists_eval_ne_zero hFG
    rw [map_mul, eval_substR, eval_substR] at hne
    have hF' : substL x₀ f ∉ vanishingIdeal K Y := fun h => by
      have := mem_vI'.1 h _ hz₁.2
      rw [eval_substL] at this
      exact left_ne_zero_of_mul hne this
    have hG' : substL x₀ g ∉ vanishingIdeal K Y := fun h => by
      have := mem_vI'.1 h _ hz₂.2
      rw [eval_substL] at this
      exact right_ne_zero_of_mul hne this
    have hFG' : substL x₀ f * substL x₀ g ∉ vanishingIdeal K Y :=
      fun h => (hYp.mem_or_mem h).elim hF' hG'
    obtain ⟨y₀, hy₀, hne'⟩ := exists_eval_ne_zero hFG'
    rw [← map_mul, eval_substL] at hne'
    exact hne' (mem_vI'.1 hfg _ ⟨hx₀, hy₀⟩)

/-! ### Dimension of a product -/

section KrullDim

/-- Integral ring maps do not increase the Krull dimension (incomparability). -/
theorem ringKrullDim_le_of_isIntegral {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.IsIntegral) : ringKrullDim S ≤ ringKrullDim R := by
  let := f.toAlgebra
  have : Algebra.IsIntegral R S := ⟨hf⟩
  refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S)) ?_
  intro P Q hPQ
  exact Ideal.IsIntegral.under_lt_under (R := R) (I := P.asIdeal) (J := Q.asIdeal) hPQ

/-- Injective integral ring maps do not decrease the Krull dimension (going-up). -/
theorem ringKrullDim_le_of_isIntegral_of_injective {R S : Type*} [CommRing R]
    [CommRing S] (f : R →+* S) (hf : f.IsIntegral) (hinj : Function.Injective f) :
    ringKrullDim R ≤ ringKrullDim S := by
  let := f.toAlgebra
  have : Algebra.IsIntegral R S := ⟨hf⟩
  refine iSup_le fun l => ?_
  obtain ⟨P, -, hP, hPl⟩ := Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal
    (⊥ : Ideal S) (by
      change Ideal.comap f ⊥ ≤ _
      rw [Ideal.comap_bot_of_injective f hinj]
      exact bot_le)
  have : P.LiesOver l.head.asIdeal := ⟨hPl.symm⟩
  obtain ⟨L, hL, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
  rw [← hL]
  exact Order.LTSeries.length_le_krullDim L

end KrullDim

section Prod

variable {K : Type} [Field K] {ι κ : Type}

omit [Field K] in
private theorem prodSet_left_injective {A A' : Set (ι → K)} {B : Set (κ → K)}
    (hB : B.Nonempty) (h : prodSet A B = prodSet A' B) : A = A' := by
  obtain ⟨b, hb⟩ := hB
  ext x
  have := congrArg (fun S => Sum.elim x b ∈ S) h
  simp only [eq_iff_iff] at this
  exact ⟨fun hx => (this.1 ⟨hx, hb⟩).1, fun hx => (this.2 ⟨hx, hb⟩).1⟩

omit [Field K] in
private theorem prodSet_right_injective {A : Set (ι → K)} {B B' : Set (κ → K)}
    (hA : A.Nonempty) (h : prodSet A B = prodSet A B') : B = B' := by
  obtain ⟨a, ha⟩ := hA
  ext y
  have := congrArg (fun S => Sum.elim a y ∈ S) h
  simp only [eq_iff_iff] at this
  exact ⟨fun hy => (this.1 ⟨ha, hy⟩).2, fun hy => (this.2 ⟨ha, hy⟩).2⟩

omit [Field K] in
private theorem prodSet_mono {A A' : Set (ι → K)} {B B' : Set (κ → K)} (hA : A ⊆ A')
    (hB : B ⊆ B') : prodSet A B ⊆ prodSet A' B' := fun _ hz => ⟨hA hz.1, hB hz.2⟩

variable [IsAlgClosed K]

private theorem irr_zeroLocus [Finite ι] (P : PrimeSpectrum (MvPolynomial ι K)) :
    IsIrreducibleVariety (zeroLocus K P.asIdeal) := by
  have hP := P.2
  refine ⟨?_, ?_⟩
  · rw [IsZariskiClosed, IsPrime.vanishingIdeal_zeroLocus (K := K) P.asIdeal]
  · rw [IsPrime.vanishingIdeal_zeroLocus (K := K) P.asIdeal]; exact hP

private theorem vI_zeroLocus [Finite ι] (P : PrimeSpectrum (MvPolynomial ι K)) :
    vanishingIdeal K (zeroLocus K P.asIdeal) = P.asIdeal := by
  have hP := P.2
  exact IsPrime.vanishingIdeal_zeroLocus (K := K) P.asIdeal

variable [Finite ι] [Finite κ]

/-- The prime ideal of `V(P) × V(Q)`. -/
private noncomputable def prodPrime (P : PrimeSpectrum (MvPolynomial ι K))
    (Q : PrimeSpectrum (MvPolynomial κ K)) : PrimeSpectrum (MvPolynomial (ι ⊕ κ) K) :=
  letI := Fintype.ofFinite ι
  letI := Fintype.ofFinite κ
  ⟨vanishingIdeal K (prodSet (zeroLocus K P.asIdeal) (zeroLocus K Q.asIdeal)),
    (irredProdThm K ι κ _ _ (irr_zeroLocus P) (irr_zeroLocus Q)).2⟩

private theorem prodPrime_le {P P' : PrimeSpectrum (MvPolynomial ι K)}
    {Q Q' : PrimeSpectrum (MvPolynomial κ K)} (hP : P ≤ P') (hQ : Q ≤ Q') :
    prodPrime P Q ≤ prodPrime P' Q' :=
  vanishingIdeal_anti_mono (prodSet_mono (zeroLocus_anti_mono hP) (zeroLocus_anti_mono hQ))

private theorem prodPrime_lt_left {P P' : PrimeSpectrum (MvPolynomial ι K)}
    (Q : PrimeSpectrum (MvPolynomial κ K)) (h : P < P') :
    prodPrime P Q < prodPrime P' Q := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  refine lt_of_le_of_ne (prodPrime_le h.le le_rfl) fun heq => h.ne ?_
  have h1 : prodSet (zeroLocus K P.asIdeal) (zeroLocus K Q.asIdeal) =
      prodSet (zeroLocus K P'.asIdeal) (zeroLocus K Q.asIdeal) := by
    have := congrArg PrimeSpectrum.asIdeal heq
    rw [← (irredProdThm K ι κ _ _ (irr_zeroLocus P) (irr_zeroLocus Q)).1,
      ← (irredProdThm K ι κ _ _ (irr_zeroLocus P') (irr_zeroLocus Q)).1]
    exact congrArg (zeroLocus K) this
  have h2 := prodSet_left_injective (IsIrreducibleVariety.nonempty (irr_zeroLocus Q)) h1
  ext1
  rw [← vI_zeroLocus P, ← vI_zeroLocus P', h2]

private theorem prodPrime_lt_right (P : PrimeSpectrum (MvPolynomial ι K))
    {Q Q' : PrimeSpectrum (MvPolynomial κ K)} (h : Q < Q') :
    prodPrime P Q < prodPrime P Q' := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  refine lt_of_le_of_ne (prodPrime_le le_rfl h.le) fun heq => h.ne ?_
  have h1 : prodSet (zeroLocus K P.asIdeal) (zeroLocus K Q.asIdeal) =
      prodSet (zeroLocus K P.asIdeal) (zeroLocus K Q'.asIdeal) := by
    have := congrArg PrimeSpectrum.asIdeal heq
    rw [← (irredProdThm K ι κ _ _ (irr_zeroLocus P) (irr_zeroLocus Q)).1,
      ← (irredProdThm K ι κ _ _ (irr_zeroLocus P) (irr_zeroLocus Q')).1]
    exact congrArg (zeroLocus K) this
  have h2 := prodSet_right_injective (IsIrreducibleVariety.nonempty (irr_zeroLocus P)) h1
  ext1
  rw [← vI_zeroLocus Q, ← vI_zeroLocus Q', h2]

private theorem prodPrime_mem {V : Set (ι → K)} {W : Set (κ → K)} (hV : IsZariskiClosed V)
    (hW : IsZariskiClosed W) {P : PrimeSpectrum (MvPolynomial ι K)}
    {Q : PrimeSpectrum (MvPolynomial κ K)}
    (hP : P ∈ PrimeSpectrum.zeroLocus (vanishingIdeal K V : Set (MvPolynomial ι K)))
    (hQ : Q ∈ PrimeSpectrum.zeroLocus (vanishingIdeal K W : Set (MvPolynomial κ K))) :
    prodPrime P Q ∈
      PrimeSpectrum.zeroLocus (vanishingIdeal K (prodSet V W) : Set (MvPolynomial (ι ⊕ κ) K)) := by
  rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe] at *
  refine vanishingIdeal_anti_mono (prodSet_mono ?_ ?_)
  · rw [← hV]; exact zeroLocus_anti_mono hP
  · rw [← hW]; exact zeroLocus_anti_mono hQ

/-- `dim (V × W) ≥ dim V + dim W`, by chains of products of irreducible closed sets. -/
private theorem vdim_prodSet_ge {V : Set (ι → K)} {W : Set (κ → K)} (hV : IsZariskiClosed V)
    (hW : IsZariskiClosed W) {n m : ℕ} (hn : vdim V = n) (hm : vdim W = m) :
    ((n + m : ℕ) : WithBot ℕ∞) ≤ vdim (prodSet V W) := by
  rw [vdim, ringKrullDim_quotient] at hn hm ⊢
  obtain ⟨p, hp⟩ := Order.le_krullDim_iff.1 hn.symm.le
  obtain ⟨q, hq⟩ := Order.le_krullDim_iff.1 hm.symm.le
  let f : PrimeSpectrum.zeroLocus (vanishingIdeal K V : Set (MvPolynomial ι K)) →
      PrimeSpectrum.zeroLocus (vanishingIdeal K (prodSet V W) : Set (MvPolynomial (ι ⊕ κ) K)) :=
    fun P => ⟨prodPrime P.1 q.head.1, prodPrime_mem hV hW P.2 q.head.2⟩
  let g : PrimeSpectrum.zeroLocus (vanishingIdeal K W : Set (MvPolynomial κ K)) →
      PrimeSpectrum.zeroLocus (vanishingIdeal K (prodSet V W) : Set (MvPolynomial (ι ⊕ κ) K)) :=
    fun Q => ⟨prodPrime p.last.1 Q.1, prodPrime_mem hV hW p.last.2 Q.2⟩
  have hf : StrictMono f := fun P P' h => prodPrime_lt_left (P := P.1) (P' := P'.1) _ h
  have hg : StrictMono g := fun Q Q' h => prodPrime_lt_right _ (Q := Q.1) (Q' := Q'.1) h
  let L := (p.map f hf).smash (q.map g hg) rfl
  have hL : L.length = n + m := by simp [L, RelSeries.smash, hp, hq]
  rw [← hL]
  exact Order.LTSeries.length_le_krullDim L

end Prod

section Upper

variable {K : Type} [Field K] {ι κ : Type}

/-- The pull-back `K[V] → K[V × W]` along the first projection. -/
private noncomputable def jL (V : Set (ι → K)) (W : Set (κ → K)) :
    (MvPolynomial ι K ⧸ vanishingIdeal K V) →+*
      (MvPolynomial (ι ⊕ κ) K ⧸ vanishingIdeal K (prodSet V W)) :=
  Ideal.quotientMap _ (rename Sum.inl).toRingHom fun f hf => by
    rw [Ideal.mem_comap, mem_vI']
    intro z hz
    change eval z (rename Sum.inl f) = 0
    rw [eval_rename]
    exact mem_vI'.1 hf _ hz.1

/-- The pull-back `K[W] → K[V × W]` along the second projection. -/
private noncomputable def jR (V : Set (ι → K)) (W : Set (κ → K)) :
    (MvPolynomial κ K ⧸ vanishingIdeal K W) →+*
      (MvPolynomial (ι ⊕ κ) K ⧸ vanishingIdeal K (prodSet V W)) :=
  Ideal.quotientMap _ (rename Sum.inr).toRingHom fun f hf => by
    rw [Ideal.mem_comap, mem_vI']
    intro z hz
    change eval z (rename Sum.inr f) = 0
    rw [eval_rename]
    exact mem_vI'.1 hf _ hz.2

/-- If `K[W]` is integral over `K[t₁, …, t_m]` (via `ψ`), then `K[V × W]` is integral over
`K[V][t₁, …, t_m]`. -/
private theorem isIntegral_psi (V : Set (ι → K)) (W : Set (κ → K)) {t : ℕ}
    (ψ : MvPolynomial (Fin t) K →+* (MvPolynomial κ K ⧸ vanishingIdeal K W)) (hψ : ψ.IsIntegral)
    (hψC : ∀ c : K, ψ (C c) = Ideal.Quotient.mk _ (C c)) :
    (eval₂Hom (jL V W) (fun k => jR V W (ψ (MvPolynomial.X k)))).IsIntegral := by
  set Ψ := eval₂Hom (jL V W) (fun k => jR V W (ψ (MvPolynomial.X k)))
  have hcomp : Ψ.comp (MvPolynomial.map (algebraMap K (MvPolynomial ι K ⧸ vanishingIdeal K V))) =
      (jR V W).comp ψ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [Ψ, hψC, jL, jR, Ideal.quotientMap_mk]
    · intro k
      simp [Ψ]
  intro a
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction p using MvPolynomial.induction_on with
  | C c =>
    have : (Ideal.Quotient.mk _ (C c) :
        MvPolynomial (ι ⊕ κ) K ⧸ vanishingIdeal K (prodSet V W)) =
        Ψ (C (Ideal.Quotient.mk _ (C c))) := by
      simp [Ψ, jL, Ideal.quotientMap_mk]
    rw [this]
    exact Ψ.isIntegralElem_map
  | add p q hp hq =>
    rw [map_add]
    exact RingHom.IsIntegralElem.add _ hp hq
  | mul_X p s hp =>
    rw [map_mul]
    refine RingHom.IsIntegralElem.mul _ hp ?_
    cases s with
    | inl i =>
      have : (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl i)) :
          MvPolynomial (ι ⊕ κ) K ⧸ vanishingIdeal K (prodSet V W)) =
          Ψ (C (Ideal.Quotient.mk _ (MvPolynomial.X i))) := by
        simp [Ψ, jL, Ideal.quotientMap_mk]
      rw [this]
      exact Ψ.isIntegralElem_map
    | inr j =>
      obtain ⟨P, hmon, hev⟩ := hψ (Ideal.Quotient.mk _ (MvPolynomial.X j))
      have : (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr j)) :
          MvPolynomial (ι ⊕ κ) K ⧸ vanishingIdeal K (prodSet V W)) =
          jR V W (Ideal.Quotient.mk _ (MvPolynomial.X j)) := by
        simp [jR, Ideal.quotientMap_mk]
      rw [this]
      refine ⟨P.map (MvPolynomial.map (algebraMap K _)), hmon.map _, ?_⟩
      rw [Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, hev, map_zero]

/-- `dim (V × W) ≤ dim V + dim W`, by Noether normalisation of `K[W]`. -/
private theorem vdim_prodSet_le [Finite ι] [Finite κ] (V : Set (ι → K)) {W : Set (κ → K)}
    (hW : W.Nonempty) {m : ℕ} (hm : vdim W = m) : vdim (prodSet V W) ≤ vdim V + m := by
  have : Nontrivial (MvPolynomial κ K ⧸ vanishingIdeal K W) := by
    rw [Ideal.Quotient.nontrivial_iff]
    intro h
    obtain ⟨b, hb⟩ := hW
    have := mem_vI'.1 (h ▸ Submodule.mem_top : (1 : MvPolynomial κ K) ∈ vanishingIdeal K W) b hb
    simp at this
  obtain ⟨t, ψ, hinj, hint⟩ :=
    exists_integral_inj_algHom_of_fg K (MvPolynomial κ K ⧸ vanishingIdeal K W)
  have ht : (t : WithBot ℕ∞) ≤ m := by
    have h := ringKrullDim_le_of_isIntegral_of_injective ψ.toRingHom hint hinj
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_eq_fintype_card, Fintype.card_fin] at h
    rw [← hm]
    exact h
  have h := ringKrullDim_le_of_isIntegral _
    (isIntegral_psi V W ψ.toRingHom hint fun c => ψ.commutes c)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, Nat.card_eq_fintype_card,
    Fintype.card_fin] at h
  calc vdim (prodSet V W) ≤ vdim V + t := h
    _ ≤ vdim V + m := add_le_add_right ht _

end Upper

/-- **Dimension of a product**: `dim (X × Y) = dim X + dim Y` (both sides `⊥` if a factor is
empty). -/
theorem dimProdThm : DimProdThm := by
  intro K _ _ ι κ _ _ X Y hX hY
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · have : prodSet (∅ : Set (ι → K)) Y = ∅ := by
      ext z
      simp [prodSet]
    rw [this, vdim_eq_bot_iff.2 rfl, vdim_eq_bot_iff.2 rfl, WithBot.bot_add]
  rcases Y.eq_empty_or_nonempty with rfl | hYne
  · have : prodSet X (∅ : Set (κ → K)) = ∅ := by
      ext z
      simp [prodSet]
    rw [this, vdim_eq_bot_iff.2 rfl, vdim_eq_bot_iff.2 rfl, WithBot.add_bot]
  obtain ⟨n, -, hn⟩ := exists_vdim_eq_nat hXne
  obtain ⟨m, -, hm⟩ := exists_vdim_eq_nat hYne
  refine le_antisymm ?_ ?_
  · rw [hm]
    exact vdim_prodSet_le X hYne hm
  · have := vdim_prodSet_ge hX hY hn hm
    rw [hn, hm]
    exact_mod_cast this

end BDH
