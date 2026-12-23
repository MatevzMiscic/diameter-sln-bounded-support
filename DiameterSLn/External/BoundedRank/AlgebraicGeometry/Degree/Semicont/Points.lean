import DiameterSLn.External.BoundedRank.AlgebraicGeometry.FibreLower
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.Sections

/-!
# Points of a variety as `K`-points of its coordinate ring

For `X ⊆ 𝔸^σ` closed and `Φ : 𝔸^σ → 𝔸^τ`, with `A = K[σ]/I(X)` and `R = K[τ]`:

* `BDH.fibComor X Φ : R →ₐ[K] A`, the comorphism;
* `BDH.ptEv x hx : A →ₐ[K] K`, evaluation at a point `x ∈ X`, and `BDH.ptOf ψ`, the point of a
  `K`-point `ψ` of `A`;
* `BDH.fibComor_injective`: if a fibre is finite and nonempty and `dim X = |τ|`, the comorphism is
  injective (via `fibreDimLowerThm`);
* `BDH.exists_eq_ker_ptEv`: every prime of `A` over the maximal ideal of `y₀` is the ideal of a
  point of the fibre over `y₀` (Nullstellensatz).
-/

open MvPolynomial

namespace BDH

section Points

variable {K : Type} [Field K] {σ τ : Type}

/-- The comorphism `K[τ] → K[X]` of a polynomial map `Φ`. -/
noncomputable def fibComor (X : Set (σ → K)) (Φ : PolyMap K σ τ) :
    MvPolynomial τ K →ₐ[K] MvPolynomial σ K ⧸ vanishingIdeal K X :=
  (Ideal.Quotient.mkₐ K _).comp (aeval Φ)

private theorem mem_vI_pt {S : Set (σ → K)} {f : MvPolynomial σ K} :
    f ∈ vanishingIdeal K S ↔ ∀ x ∈ S, eval x f = 0 := by
  simp [mem_vanishingIdeal_iff, aeval_eq_eval]

/-- Evaluation at a point of `X`, as a `K`-point of the coordinate ring. -/
noncomputable def ptEv {X : Set (σ → K)} (x : σ → K) (hx : x ∈ X) :
    (MvPolynomial σ K ⧸ vanishingIdeal K X) →ₐ[K] K :=
  Ideal.Quotient.liftₐ _ (aeval x) (fun f hf => by
    rw [aeval_eq_eval]
    exact mem_vI_pt.1 hf x hx)

theorem ptEv_mk {X : Set (σ → K)} (x : σ → K) (hx : x ∈ X) (f : MvPolynomial σ K) :
    ptEv x hx (Ideal.Quotient.mk _ f) = eval x f := by
  simp [ptEv]

theorem eval_aeval_polyMap (Φ : PolyMap K σ τ) (x : σ → K) (g : MvPolynomial τ K) :
    eval x (aeval Φ g) = eval (Φ.eval x) g := by
  induction g using MvPolynomial.induction_on <;> simp_all [PolyMap.eval]

theorem ptEv_fibComor {X : Set (σ → K)} (Φ : PolyMap K σ τ) (x : σ → K) (hx : x ∈ X)
    (g : MvPolynomial τ K) : ptEv x hx (fibComor X Φ g) = eval (Φ.eval x) g := by
  change ptEv x hx (Ideal.Quotient.mk _ (aeval Φ g)) = _
  rw [ptEv_mk, eval_aeval_polyMap]

/-- The point of a `K`-point of the coordinate ring. -/
noncomputable def ptOf {X : Set (σ → K)} (ψ : (MvPolynomial σ K ⧸ vanishingIdeal K X) →ₐ[K] K) :
    σ → K :=
  fun i => ψ (Ideal.Quotient.mk _ (MvPolynomial.X i))

theorem apply_mk_eq_eval {X : Set (σ → K)} (ψ : (MvPolynomial σ K ⧸ vanishingIdeal K X) →ₐ[K] K)
    (f : MvPolynomial σ K) : ψ (Ideal.Quotient.mk _ f) = eval (ptOf ψ) f := by
  have : ψ.comp (Ideal.Quotient.mkₐ K (vanishingIdeal K X)) = aeval (ptOf ψ) :=
    MvPolynomial.algHom_ext fun i => by simp [ptOf]
  have h := congrArg (fun φ : MvPolynomial σ K →ₐ[K] K => φ f) this
  simpa [aeval_eq_eval] using h

theorem ptOf_mem {X : Set (σ → K)} (hX : IsZariskiClosed X)
    (ψ : (MvPolynomial σ K ⧸ vanishingIdeal K X) →ₐ[K] K) : ptOf ψ ∈ X := by
  have h : ptOf ψ ∈ zeroLocus K (vanishingIdeal K X) := by
    intro f hf
    rw [aeval_eq_eval, ← apply_mk_eq_eval, Ideal.Quotient.eq_zero_iff_mem.2 hf, map_zero]
  rwa [hX] at h

theorem ptOf_injective {X : Set (σ → K)} :
    Function.Injective (ptOf : ((MvPolynomial σ K ⧸ vanishingIdeal K X) →ₐ[K] K) → σ → K) := by
  intro ψ₁ ψ₂ h
  ext a
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [apply_mk_eq_eval, apply_mk_eq_eval, h]

theorem polyMap_eval_ptOf {X : Set (σ → K)} (Φ : PolyMap K σ τ)
    (ψ : (MvPolynomial σ K ⧸ vanishingIdeal K X) →ₐ[K] K) {y : τ → K}
    (hψ : ∀ g, ψ (fibComor X Φ g) = eval y g) : Φ.eval (ptOf ψ) = y := by
  funext j
  have := hψ (MvPolynomial.X j)
  change ψ (Ideal.Quotient.mk _ (aeval Φ (MvPolynomial.X j))) = _ at this
  rw [apply_mk_eq_eval] at this
  simpa [PolyMap.eval] using this

theorem ptOf_ptEv {X : Set (σ → K)} (x : σ → K) (hx : x ∈ X) : ptOf (ptEv x hx) = x := by
  funext i
  simp [ptOf, ptEv_mk]

theorem ker_ptEv_isMaximal {X : Set (σ → K)} (x : σ → K) (hx : x ∈ X) :
    (RingHom.ker (ptEv x hx)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (fun k => ⟨algebraMap K _ k, by simp⟩)

variable [IsAlgClosed K]

private theorem vI_univ_pt : vanishingIdeal K (Set.univ : Set (τ → K)) = ⊥ := by
  ext p
  simp only [mem_vI_pt, Set.mem_univ, true_implies, Ideal.mem_bot]
  constructor
  · intro h
    exact MvPolynomial.funext fun x => by simp [h x]
  · rintro rfl x
    simp

omit [IsAlgClosed K] in
/-- A finite irreducible set is a point. -/
private theorem subset_singleton_of_finite [Finite σ] {C : Set (σ → K)}
    (hC : IsIrreducibleVariety C) (hfin : C.Finite) {c : σ → K} (hc : c ∈ C) : C ⊆ {c} := by
  have h := IsIrreducibleVariety.subset_or_subset_of_subset_union hC
    (isZariskiClosed_of_finite (Set.finite_singleton c))
    (isZariskiClosed_of_finite (hfin.subset Set.sdiff_subset)) (fun x hx => by
      by_cases h : x = c
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩)
  rcases h with h | h
  · exact h
  · exact absurd rfl (h hc).2

/-- **Step 1.** If `dim X = |τ|` and some fibre of `Φ` is finite and nonempty, then `Φ(X)` is dense
in `𝔸^τ`: the comorphism `K[τ] → K[X]` is injective. -/
theorem fibComor_injective [Finite σ] [Fintype τ] {X : Set (σ → K)} (hX : IsIrreducibleVariety X)
    (hdim : vdim X = Fintype.card τ) (Φ : PolyMap K σ τ) {y₀ : τ → K}
    (hfin : (fib X Φ y₀).Finite) (hne : (fib X Φ y₀).Nonempty) :
    Function.Injective (fibComor X Φ) := by
  have := Fintype.ofFinite σ
  rw [injective_iff_map_eq_zero]
  intro g hg
  by_contra hg0
  set Y := zcl (Φ.eval '' X)
  have hYg : Y ⊆ zeroSet g := by
    refine zcl_subset_of_subset (isZariskiClosed_zeroSet g) ?_
    rintro _ ⟨x, hx, rfl⟩
    change eval (Φ.eval x) g = 0
    rw [← ptEv_fibComor Φ x hx, hg, map_zero]
  obtain ⟨y, hy⟩ := exists_eval_ne_zero_of_poly_ne_zero hg0
  have hYne : Y ≠ Set.univ := fun h => hy (hYg (h ▸ Set.mem_univ y))
  have huniv : IsIrreducibleVariety (Set.univ : Set (τ → K)) :=
    ⟨isZariskiClosed_univ, by rw [vI_univ_pt]; infer_instance⟩
  have hlt : vdim Y < vdim (Set.univ : Set (τ → K)) :=
    vdim_lt_of_ssubset huniv (isZariskiClosed_zcl _) (Set.subset_univ _) hYne
  rw [vdim_univ] at hlt
  obtain ⟨x₀, hx₀⟩ := hne
  have hsing : IsIrreducibleVariety ({x₀} : Set (σ → K)) :=
    ⟨isZariskiClosed_of_finite (Set.finite_singleton _), inferInstance⟩
  have hy₀ : Φ.eval x₀ = y₀ := hx₀.2
  obtain ⟨C, hC, hxC⟩ := exists_isIrredComponent_superset hsing
    (W := fib X Φ (Φ.eval x₀)) (by rw [hy₀]; exact Set.singleton_subset_iff.2 hx₀)
  have hCfin : C.Finite := hfin.subset (by rw [← hy₀]; exact hC.2.1)
  have hCdim : vdim C ≤ 0 :=
    (vdim_mono (subset_singleton_of_finite hC.1 hCfin (hxC rfl))).trans (vdim_singleton x₀).le
  have h1 := fibreDimLowerThm K σ τ X Φ hX x₀ hx₀.1 C hC
  have h2 : vdim X ≤ vdim Y := by
    calc vdim X ≤ vdim C + vdim Y := h1
      _ ≤ 0 + vdim Y := add_le_add_left hCdim _
      _ = vdim Y := zero_add _
  exact absurd (h2.trans_lt hlt) (by rw [hdim]; exact lt_irrefl _)

/-- **Step 2.** Every prime of `K[X]` containing the image of the maximal ideal of `y₀` is the
ideal of a point of the (finite) fibre over `y₀` (Nullstellensatz). -/
theorem exists_eq_ker_ptEv [Finite σ] {X : Set (σ → K)} (hX : IsZariskiClosed X)
    (Φ : PolyMap K σ τ) {y₀ : τ → K} (hfin : (fib X Φ y₀).Finite)
    (Q : Ideal (MvPolynomial σ K ⧸ vanishingIdeal K X)) [hQ : Q.IsPrime]
    (hQy : ∀ g, eval y₀ g = 0 → fibComor X Φ g ∈ Q) :
    ∃ x, ∃ hx : x ∈ fib X Φ y₀, Q = RingHom.ker (ptEv x hx.1) := by
  classical
  let f : (σ → K) → Ideal (MvPolynomial σ K ⧸ vanishingIdeal K X) := fun x =>
    if hx : x ∈ X then RingHom.ker (ptEv x hx) else ⊤
  have hinf : hfin.toFinset.inf f ≤ Q := by
    intro a ha
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective a
    let J : Ideal (MvPolynomial σ K) :=
      vanishingIdeal K X ⊔ Ideal.span (Set.range fun j => Φ j - C (y₀ j))
    have hzero : zeroLocus K J ⊆ fib X Φ y₀ := by
      intro x hx
      have hxX : x ∈ X := by
        rw [← hX]
        intro p hp
        exact hx p (Ideal.mem_sup_left hp)
      refine ⟨hxX, funext fun j => ?_⟩
      have := hx _ (Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩))
      simpa [aeval_eq_eval, PolyMap.eval, sub_eq_zero] using this
    have hFJ : F ∈ vanishingIdeal K (zeroLocus K J) := by
      rw [mem_vI_pt]
      intro x hx
      have hxf := hzero hx
      have := (Finset.inf_le (f := f) (hfin.mem_toFinset.2 hxf)) ha
      simp only [f, hxf.1, ↓reduceDIte, RingHom.mem_ker, ptEv_mk] at this
      exact this
    rw [vanishingIdeal_zeroLocus_eq_radical] at hFJ
    obtain ⟨n, hn⟩ := hFJ
    have hJQ : J.map (Ideal.Quotient.mk _) ≤ Q := by
      rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      have := hQy (MvPolynomial.X j - C (y₀ j)) (by simp)
      simpa [fibComor] using this
    exact hQ.mem_of_pow_mem n (by
      rw [← map_pow]
      exact hJQ (Ideal.mem_map_of_mem _ hn))
  obtain ⟨x, hx, hxQ⟩ := hQ.inf_le'.1 hinf
  have hx' := hfin.mem_toFinset.1 hx
  refine ⟨x, hx', ?_⟩
  simp only [f, hx'.1, ↓reduceDIte] at hxQ
  exact ((ker_ptEv_isMaximal x hx'.1).eq_of_le hQ.ne_top hxQ).symm

end Points

end BDH
