import DiameterSLn.External.BoundedRankPrime.TangentDim

/-!
# [BDH21] Lemma 5.3: carving a fibre

BDH. `mdeg⁺ = max 1 mdeg`.

Proof. Write `Φ = f⁻¹(f x₀) ∩ X` and `S = Φ \ E`. For `y ∈ S`, every irreducible closed `C` with `y
∈ C ⊆ Φ` has `T_y C ⊆ T_y X ∩ ker Df_y = 0` (each `f_j - f_j(x₀)` vanishes on `C`), so `dim C ≤ 0`
by H1 and `C = {y}`: the point `{y}` is an irreducible component of `Φ`. Hence `S` is finite (a
closed set has finitely many components), closed, of dimension `≤ 0`, and its components are
components of `Φ`, so `deg S ≤ deg Φ ≤ deg X · mdeg⁺(f)^{|κ|}` by (I4c). (which needs `E` closed;
the argument above needs neither.)
-/

namespace BDH21

open BDH MvPolynomial

variable {L : Type} [Field L]

private theorem vdim_le_card'' {σ : Type} [Fintype σ] (S : Set (σ → L)) :
    vdim S ≤ (Fintype.card σ : WithBot ℕ∞) := by
  refine (ringKrullDim_quotient_le _).trans ?_
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card]

private theorem isIrreducibleVariety_singleton {ι : Type} (y : ι → L) :
    IsIrreducibleVariety ({y} : Set (ι → L)) :=
  ⟨isZariskiClosed_of_finite (Set.finite_singleton y), inferInstance⟩

/-- At a point of the fibre where `Df` is non-singular on `X`, the point is an irreducible
component of the fibre. -/
private theorem isIrredComponent_singleton_fib [IsAlgClosed L] {ι κ : Type} [Fintype ι]
    {X : Set (ι → L)} (f : PolyMap L ι κ) (c : κ → L) {y : ι → L} (hy : y ∈ fib X f c)
    (hns : IsNonsingAt X f y) : IsIrredComponent {y} (fib X f c) := by
  refine ⟨isIrreducibleVariety_singleton y, Set.singleton_subset_iff.2 hy,
    fun D hD hyD hDΦ => ?_⟩
  have hyD : y ∈ D := Set.singleton_subset_iff.1 hyD
  have hT : tangentSpace D y = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v hv => hns v ?_ fun j => ?_
    · simp only [tangentSpace, Submodule.mem_iInf] at hv ⊢
      intro g hg
      exact hv g (vanishingIdeal_anti_mono (hDΦ.trans fun z hz => hz.1) hg)
    · have hmem : f j - C (c j) ∈ vanishingIdeal L D := by
        rw [mem_vanishingIdeal_iff]
        intro z hz
        have := congrFun (hDΦ hz).2 j
        simp only [PolyMap.eval] at this
        simp [aeval_eq_eval, this]
      simp only [tangentSpace, Submodule.mem_iInf, LinearMap.mem_ker] at hv
      have h := hv _ hmem
      have hd : differential (f j - C (c j)) y = differential (f j) y := by
        simp [differential]
      rwa [hd] at h
  have hfin : D.Finite := by
    refine finite_of_vdim_le_zero hD.1 ?_
    have := vdim_le_finrank_tangentSpace hD hyD
    rwa [hT, finrank_bot, Nat.cast_zero] at this
  exact ((StarAux.subsingleton_of_finite hD hfin).eq_singleton_of_mem hyD)

/-- **Lemma 5.3** (BDH). Let `f : X → 𝔸^κ` with non-singular derivative on `X \ E`. For `x₀ ∈ X \
E`, `closure(f⁻¹(f x₀) \ E)` has dimension `≤ 0` and degree `≤ deg X · mdeg⁺(f)^{|κ|}`. -/
theorem carve_fibre (hT : TextbookFacts) [IsAlgClosed L] {ι κ : Type} [Fintype ι] [Fintype κ]
    {X : Set (ι → L)} (hX : IsZariskiClosed X) (f : PolyMap L ι κ) (E : Set (ι → L))
    (hns : ∀ x ∈ X, x ∉ E → IsNonsingAt X f x) {x₀ : ι → L} (hx₀ : x₀ ∈ X) (hE : x₀ ∉ E) :
    vdim (zcl (fib X f (f.eval x₀) \ E)) ≤ 0 ∧
      varietyDegree (zcl (fib X f (f.eval x₀) \ E)) ≤
        varietyDegree X * (max 1 f.mdeg : ℕ) ^ Fintype.card κ := by
  set Φ := fib X f (f.eval x₀)
  set S := Φ \ E
  have hΦ : IsZariskiClosed Φ := isZariskiClosed_fib hX f _
  have hcomp : ∀ y ∈ S, IsIrredComponent {y} Φ := fun y hy =>
    isIrredComponent_singleton_fib f _ hy.1 (hns y hy.1.1 hy.2)
  have hSfin : S.Finite :=
    ((finite_setOf_isIrredComponent hΦ).preimage Set.singleton_injective.injOn).subset
      fun y hy => hcomp y hy
  have hScl : IsZariskiClosed S := isZariskiClosed_of_finite hSfin
  have hzcl : zcl S = S := zcl_eq_self_iff.2 hScl
  -- the components of `S` are points of `S`, hence components of `Φ`
  have hcompS : ∀ D, IsIrredComponent D S → ∃ y ∈ S, D = {y} := fun D hD => by
    obtain ⟨y, hy⟩ := IsIrreducibleVariety.nonempty hD.1
    exact ⟨y, hD.2.1 hy, (StarAux.subsingleton_of_finite hD.1
      (hSfin.subset hD.2.1)).eq_singleton_of_mem hy⟩
  rw [hzcl]
  refine ⟨(vdim_le_iff_components hScl 0).2 fun D hD => ?_, ?_⟩
  · obtain ⟨y, -, rfl⟩ := hcompS D hD
    exact (vdim_singleton y).le
  · have hsub : {D | IsIrredComponent D S} ⊆ {D | IsIrredComponent D Φ} := fun D hD => by
      obtain ⟨y, hy, rfl⟩ := hcompS D hD
      exact hcomp y hy
    have hfΦ := finite_setOf_isIrredComponent hΦ
    have h1 : varietyDegree S ≤ varietyDegree Φ := by
      rw [varietyDegree_eq_sum_components hScl, varietyDegree_eq_sum_components hΦ,
        finsum_mem_eq_finite_toFinset_sum _ (hfΦ.subset hsub),
        finsum_mem_eq_finite_toFinset_sum _ hfΦ]
      exact Finset.sum_le_sum_of_subset (Set.Finite.toFinset_subset_toFinset.2 hsub)
    exact h1.trans (hT.2.2.2.2.2.1 L ι κ X f _ hX _ (vdim_le_card'' _))

end BDH21
