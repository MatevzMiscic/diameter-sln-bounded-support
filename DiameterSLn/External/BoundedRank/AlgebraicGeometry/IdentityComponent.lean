import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Products
import DiameterSLn.External.BoundedRank.DimEst.Star

/-!
# The identity component of a closed subgroup of `SL_n` (`IdentityComponentThm`)

Humphreys, Linear Algebraic Groups, §7.3; Borel, Linear Algebraic Groups, I.1.2. Let
`X = sgSet H` and `X₁` an irreducible component of `X` through `1`. For every irreducible closed
`C ⊆ X` through `1`, the closure of `X₁ · C` is irreducible (`irredProdThm` and
`isIrreducibleVariety_zcl_image`), lies in `X` and contains `X₁ ∪ C`, so it equals `X₁` by
maximality; hence `C ⊆ X₁`. In particular `X₁ · X₁ ⊆ X₁`, and likewise `X₁⁻¹ ⊆ X₁` (inversion is
the adjugate on `SL_n`, a polynomial map). So `X₁` is the point set of a subgroup `H₀ ≤ H`.
-/

open MvPolynomial Matrix

namespace BDH

namespace IdCompAux

open StarAux

variable {K : Type} [Field K] {n : Type} [Fintype n] [DecidableEq n]

/-- The multiplication map `𝔸^(n×n) × 𝔸^(n×n) → 𝔸^(n×n)`. -/
noncomputable def mulPM : PolyMap K ((n × n) ⊕ (n × n)) (n × n) :=
  pmat ((Matrix.of fun i j => X (Sum.inl (i, j))) * (Matrix.of fun i j => X (Sum.inr (i, j))))

set_option linter.unusedDecidableInType false in
theorem mulPM_eval (z : (n × n) ⊕ (n × n) → K) :
    (mulPM : PolyMap K _ (n × n)).eval z =
      matPt (toMat (fun p => z (Sum.inl p)) * toMat (fun p => z (Sum.inr p))) := by
  rw [mulPM, pmat_eval, Matrix.map_mul]
  congr 2 <;> ext i j <;> simp [toMat]

/-- The adjugate map (inversion on `SL_n`). -/
noncomputable def invPM : PolyMap K (n × n) (n × n) := pmat (Xmat.adjugate)

theorem invPM_eval (x : n × n → K) :
    (invPM : PolyMap K (n × n) (n × n)).eval x = matPt (toMat x).adjugate := by
  rw [invPM, pmat_eval]
  have := RingHom.map_adjugate (MvPolynomial.eval x)
    (Xmat : Matrix n n (MvPolynomial (n × n) K))
  rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Xmat_map] at this
  rw [this]

theorem isIrreducibleVariety_singleton {ι : Type} (x : ι → K) :
    IsIrreducibleVariety ({x} : Set (ι → K)) := by
  refine ⟨isZariskiClosed_of_finite (Set.finite_singleton x), ?_⟩
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one]
    intro h
    have := mem_vanishingIdeal'.1 h x rfl
    simp at this
  · intro f g h
    have := mem_vanishingIdeal'.1 h x rfl
    rw [map_mul, mul_eq_zero] at this
    rcases this with h | h
    · left
      exact mem_vanishingIdeal'.2 fun y hy => by rw [hy]; exact h
    · right
      exact mem_vanishingIdeal'.2 fun y hy => by rw [hy]; exact h

theorem mul_mem_sgSet (H : Subgroup (SpecialLinearGroup n K)) {a b : n × n → K}
    (ha : a ∈ sgSet H) (hb : b ∈ sgSet H) : matPt (toMat a * toMat b) ∈ sgSet H := by
  obtain ⟨g, hg, rfl⟩ := (mem_sgSet_iff H a).1 ha
  obtain ⟨h, hh, rfl⟩ := (mem_sgSet_iff H b).1 hb
  have := (matPt_mem_sgSet_iff H (g * h)).2 (H.mul_mem hg hh)
  simpa [toMat_matPt'] using this

theorem adj_mem_sgSet (H : Subgroup (SpecialLinearGroup n K)) {a : n × n → K}
    (ha : a ∈ sgSet H) : matPt (toMat a).adjugate ∈ sgSet H := by
  obtain ⟨g, hg, rfl⟩ := (mem_sgSet_iff H a).1 ha
  have := (matPt_mem_sgSet_iff H g⁻¹).2 (H.inv_mem hg)
  simpa [toMat_matPt', SpecialLinearGroup.coe_inv] using this

end IdCompAux

open IdCompAux StarAux in
theorem identityComponentThm : IdentityComponentThm := by
  intro K _ _ n _ _ H hX
  set X := sgSet H with hXdef
  obtain ⟨X₁, hX₁, h1⟩ := exists_isIrredComponent_superset
    (isIrreducibleVariety_singleton (matPt (1 : Matrix n n K)))
    (Set.singleton_subset_iff.2 (one_mem_sgSet' H))
  have h1 : matPt (1 : Matrix n n K) ∈ X₁ := h1 rfl
  obtain ⟨hX₁irr, hX₁X, hX₁max⟩ := hX₁
  -- every irreducible closed `C ⊆ X` through `1` lies in `X₁`, and `X₁ · C ⊆ X₁`
  have key : ∀ C : Set (n × n → K), IsIrreducibleVariety C → C ⊆ X →
      matPt (1 : Matrix n n K) ∈ C →
      C ⊆ X₁ ∧ ∀ a ∈ X₁, ∀ b ∈ C, matPt (toMat a * toMat b) ∈ X₁ := by
    intro C hC hCX hC1
    set E := zcl ((mulPM : PolyMap K _ (n × n)).eval '' prodSet X₁ C) with hE
    have hEirr : IsIrreducibleVariety E :=
      isIrreducibleVariety_zcl_image (irredProdThm K _ _ X₁ C hX₁irr hC) _
    have himg : ∀ a ∈ X₁, ∀ b ∈ C, matPt (toMat a * toMat b) ∈ E := by
      intro a ha b hb
      refine subset_zcl _ ⟨Sum.elim a b, ⟨ha, hb⟩, ?_⟩
      rw [mulPM_eval]
      rfl
    have hEX : E ⊆ X := by
      refine zcl_subset_of_subset hX ?_
      rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
      rw [mulPM_eval]
      exact mul_mem_sgSet H (hX₁X hz1) (hCX hz2)
    have hX₁E : X₁ ⊆ E := by
      intro a ha
      have := himg a ha _ hC1
      rwa [toMat_matPt', Matrix.mul_one, matPt_toMat'] at this
    have hEq : E = X₁ := hX₁max E hEirr hX₁E hEX
    refine ⟨fun b hb => ?_, fun a ha b hb => hEq ▸ himg a ha b hb⟩
    have := himg _ h1 b hb
    rw [toMat_matPt', Matrix.one_mul, matPt_toMat'] at this
    exact hEq ▸ this
  have hmul := (key X₁ hX₁irr hX₁X h1).2
  -- `X₁` is stable under inversion
  have hinv : ∀ a ∈ X₁, matPt (toMat a).adjugate ∈ X₁ := by
    set F := zcl ((invPM : PolyMap K (n × n) (n × n)).eval '' X₁)
    have hFirr : IsIrreducibleVariety F := isIrreducibleVariety_zcl_image hX₁irr _
    have hF : ∀ a ∈ X₁, matPt (toMat a).adjugate ∈ F := fun a ha =>
      subset_zcl _ ⟨a, ha, invPM_eval a⟩
    have hFX : F ⊆ X := by
      refine zcl_subset_of_subset hX ?_
      rintro _ ⟨a, ha, rfl⟩
      rw [invPM_eval]
      exact adj_mem_sgSet H (hX₁X ha)
    have hF1 : matPt (1 : Matrix n n K) ∈ F := by
      have := hF _ h1
      rwa [toMat_matPt', Matrix.adjugate_one] at this
    intro a ha
    exact (key F hFirr hFX hF1).1 (hF a ha)
  let H₀ : Subgroup (SpecialLinearGroup n K) :=
    { carrier := {g | matPt (g : Matrix n n K) ∈ X₁}
      mul_mem' := by
        intro a b ha hb
        have := hmul _ ha _ hb
        simpa [toMat_matPt'] using this
      one_mem' := by simpa using h1
      inv_mem' := by
        intro a ha
        have := hinv _ ha
        simpa [toMat_matPt', SpecialLinearGroup.coe_inv] using this }
  have hH₀ : sgSet H₀ = X₁ := by
    ext x
    constructor
    · intro hx
      obtain ⟨g, hg, rfl⟩ := (mem_sgSet_iff H₀ x).1 hx
      exact hg
    · intro hx
      obtain ⟨g, -, rfl⟩ := (mem_sgSet_iff H x).1 (hX₁X hx)
      exact (matPt_mem_sgSet_iff H₀ g).2 hx
  refine ⟨H₀, fun g hg => (matPt_mem_sgSet_iff H g).1 (hX₁X hg), hH₀ ▸ hX₁irr, ?_⟩
  intro C hC hCX hC1
  rw [hH₀]
  exact (key C hC hCX hC1).1

end BDH
