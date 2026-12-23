import DiameterSLn.External.BajpaiDona.Model
import DiameterSLn.External.BoundedRank.DimEst.AdIrred

/-!
# Bajpai–Dona, type A: `M₀` is an `F_V`-form of `M`

**(a) Linear algebra.** `k` a field, `F ≤ k` a subfield, `V` a finite-dimensional `k`-space with a
nondegenerate bilinear form `β`, and `S ⊆ V` with `β(S, S) ⊆ F` and `span_k S = V`. Let
`V₀ = span_F S`. Then:
* `linearIndependent_of_formSpan`: an `F`-independent family in `V₀` is `k`-independent;
* `formSpan_finiteDimensional`, `formBasis` (`k`-basis of `V` made of an `F`-basis of `V₀`),
  `formBasis_eq`, `formBasis_repr`, `finrank_formSpan` (`dim_F V₀ = dim_k V`);
* `liftBaseChange_formSpan_bijective`: the natural map `k ⊗_F V₀ → V`, `c ⊗ x ↦ c x`, is bijective.

*Proof of independence (kernel argument).* Let `Σ c_i v_i = 0` with `c_{i₀} = 1`.
Choose an `F`-linear `λ : k → F` with `λ(1) = 1`. Since `β(v_i, s) ∈ F` for `s ∈ S`,
`β(Σ λ(c_i) v_i, s) = λ(Σ c_i β(v_i, s)) = 0`; as `span_k S = V` and `β` is nondegenerate,
`Σ λ(c_i) v_i = 0`, an `F`-relation with coefficient `λ(1) = 1` at `i₀`. (This is "the kernel of a
matrix with entries in `F` is defined over `F`", with `λ` producing the `F`-rational kernel
vector.)

**(b) Instantiation.** `Γ ≤ SL_N(k)` with `BDH.AdIrred Γ` and `τ(γ) ∈ F` for `γ ∈ Γ`;
`S = ρ(Γ) m₀`, `m₀ = [E_ij]`. Then `β(ρ(g)m₀, ρ(g')m₀) = τ(g⁻¹g') ∈ F` (L11.3), and
`span_k S = M` (`span_orbit_eq_top`): the preimage `W̃ ⊆ Mat_N` of `span_k S` is `Γ`-invariant and
contains the non-scalar `E_ij`, so `W̃ ⊇ sl_N` by `AdIrred`. `M₀ = span_F S` is `ρ(Γ)`-stable
(`rho_mem_M0`), and `modelBasis` is a `k`-basis of `M` formed by an `F`-basis `modelBasis₀` of
`M₀`, in which every `ρ(γ)`, `γ ∈ Γ`, has entries in `F` (`rhoMat_modelBasis_mem`).
-/

open Module

namespace Cited.BajpaiDona

section LinearAlgebra

variable {k : Type*} [Field k] (F : Subfield k) {V : Type*} [AddCommGroup V] [Module k V]

/-- `V₀ = span_F S`. -/
abbrev formSpan (S : Set V) : Submodule F V := Submodule.span F S

variable {F}

theorem form_mem_of_mem_formSpan (β : V →ₗ[k] V →ₗ[k] k) {S : Set V}
    (hS : ∀ s ∈ S, ∀ s' ∈ S, β s s' ∈ F) {x : V} (hx : x ∈ formSpan F S) {s : V} (hs : s ∈ S) :
    β x s ∈ F := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS y hy s hs
  | zero => simp [F.zero_mem]
  | add y z _ _ hy hz => simpa using F.add_mem hy hz
  | smul a y _ hy =>
    rw [Subfield.smul_def, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact F.mul_mem a.2 hy

/-- **L11.4, injectivity.** An `F`-independent family in `V₀ = span_F S` is `k`-independent. -/
theorem linearIndependent_of_formSpan (β : V →ₗ[k] V →ₗ[k] k) (hβ : β.Nondegenerate) {S : Set V}
    (hS : ∀ s ∈ S, ∀ s' ∈ S, β s s' ∈ F) (hspan : Submodule.span k S = ⊤) {ι : Type*}
    {v : ι → V} (hv : ∀ i, v i ∈ formSpan F S) (hli : LinearIndependent F v) :
    LinearIndependent k v := by
  classical
  obtain ⟨lam, hlam⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap F k)
    (by rw [LinearMap.ker_eq_bot]; exact (algebraMap F k).injective)
  have hlam1 : ∀ a : F, lam (a : k) = a := fun a => LinearMap.congr_fun hlam a
  have hlamF : ∀ (a : F) (c : k), lam (c * a) = lam c * a := by
    intro a c
    have : c * a = a • c := by rw [Subfield.smul_def, smul_eq_mul, mul_comm]
    rw [this, LinearMap.map_smul, smul_eq_mul, mul_comm]
  rw [linearIndependent_iff'] at hli ⊢
  intro s g hg i₀ hi₀
  by_contra hne
  set c : ι → k := fun i => (g i₀)⁻¹ * g i
  have hc : ∑ i ∈ s, c i • v i = 0 := by
    simp only [c, mul_smul, ← Finset.smul_sum, hg, smul_zero]
  have hci₀ : c i₀ = 1 := inv_mul_cancel₀ hne
  set w : V := ∑ i ∈ s, lam (c i) • v i
  have hw : ∀ y ∈ S, β w y = 0 := by
    intro y hy
    let a : ι → F := fun i => ⟨β (v i) y, form_mem_of_mem_formSpan β hS (hv i) hy⟩
    have e1 : β w y = ∑ i ∈ s, ((lam (c i) * a i : F) : k) := by
      simp only [w, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Subfield.smul_def, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
      rfl
    have e2 : ∑ i ∈ s, lam (c i) * a i = 0 := by
      have : lam (β (∑ i ∈ s, c i • v i) y) = ∑ i ∈ s, lam (c i) * a i := by
        simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smul, LinearMap.smul_apply,
          smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ => hlamF (a i) (c i)
      rw [← this, hc, map_zero, LinearMap.zero_apply, map_zero]
    rw [e1, ← AddSubmonoidClass.coe_finsetSum, e2, ZeroMemClass.coe_zero]
  have hw0 : w = 0 := by
    refine hβ.1 w fun y => ?_
    have hy : y ∈ Submodule.span k S := hspan ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y hy => exact hw y hy
    | zero => simp
    | add y z _ _ hy hz => simp [hy, hz]
    | smul a y _ hy => simp [hy]
  have := hli s (fun i => lam (c i)) hw0 i₀ hi₀
  rw [hci₀, show (1 : k) = ((1 : F) : k) from rfl, hlam1] at this
  exact one_ne_zero this

/-- `V₀ = span_F S` is finite-dimensional over `F`. -/
theorem formSpan_finiteDimensional [FiniteDimensional k V] (β : V →ₗ[k] V →ₗ[k] k)
    (hβ : β.Nondegenerate) {S : Set V}
    (hS : ∀ s ∈ S, ∀ s' ∈ S, β s s' ∈ F) (hspan : Submodule.span k S = ⊤) :
    FiniteDimensional F (formSpan F S) := by
  let b := Basis.ofVectorSpace F (formSpan F S)
  have hli : LinearIndependent k fun i => ((b i : formSpan F S) : V) :=
    linearIndependent_of_formSpan β hβ hS hspan (fun i => (b i).2)
      (b.linearIndependent.map' (formSpan F S).subtype (Submodule.ker_subtype _))
  have : Finite (Basis.ofVectorSpaceIndex F (formSpan F S)) := hli.finite
  exact FiniteDimensional.of_finite_basis b (Set.toFinite _)

/-- **L11.4, surjectivity half of the basis statement.** An `F`-basis `b₀` of `V₀ = span_F S` is
a `k`-basis of `V`. -/
noncomputable def formBasisOf (β : V →ₗ[k] V →ₗ[k] k) (hβ : β.Nondegenerate) {S : Set V}
    (hS : ∀ s ∈ S, ∀ s' ∈ S, β s s' ∈ F) (hspan : Submodule.span k S = ⊤) {ι : Type*}
    (b₀ : Basis ι F (formSpan F S)) : Basis ι k V :=
  Basis.mk (v := fun i => ((b₀ i : formSpan F S) : V))
    (linearIndependent_of_formSpan β hβ hS hspan (fun i => (b₀ i).2)
      (b₀.linearIndependent.map' (formSpan F S).subtype (Submodule.ker_subtype _)))
    (by
      rw [← hspan, Submodule.span_le]
      intro s hs
      have h2 := Submodule.mem_map_of_mem (f := (formSpan F S).subtype)
        (b₀.mem_span ⟨s, Submodule.subset_span hs⟩)
      rw [Submodule.map_span, ← Set.range_comp] at h2
      exact Submodule.span_le_restrictScalars F k _ h2)

theorem formBasisOf_apply (β : V →ₗ[k] V →ₗ[k] k) (hβ : β.Nondegenerate) {S : Set V}
    (hS : ∀ s ∈ S, ∀ s' ∈ S, β s s' ∈ F) (hspan : Submodule.span k S = ⊤) {ι : Type*}
    (b₀ : Basis ι F (formSpan F S)) (i : ι) :
    formBasisOf β hβ hS hspan b₀ i = (b₀ i : V) := by
  simp [formBasisOf]

/-- The `k`-coordinates in `formBasisOf b₀` of a vector of `V₀` are its `F`-coordinates in
`b₀`. -/
theorem formBasisOf_repr (β : V →ₗ[k] V →ₗ[k] k) (hβ : β.Nondegenerate) {S : Set V}
    (hS : ∀ s ∈ S, ∀ s' ∈ S, β s s' ∈ F) (hspan : Submodule.span k S = ⊤) {ι : Type*}
    (b₀ : Basis ι F (formSpan F S)) (x : formSpan F S) (a : ι) :
    (formBasisOf β hβ hS hspan b₀).repr (x : V) a = (b₀.repr x a : k) := by
  have h : ((formBasisOf β hβ hS hspan b₀).repr.toLinearMap.restrictScalars F) ∘ₗ
      (formSpan F S).subtype =
      (Finsupp.mapRange.linearMap (Algebra.linearMap F k)) ∘ₗ b₀.repr.toLinearMap := by
    refine b₀.ext fun i => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply,
      LinearMap.coe_restrictScalars, LinearEquiv.coe_coe, Basis.repr_self,
      Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, Algebra.linearMap_apply, map_one]
    rw [← formBasisOf_apply β hβ hS hspan b₀ i, Basis.repr_self]
  have := congrArg (fun f => f x a) h
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply,
    LinearMap.coe_restrictScalars, LinearEquiv.coe_coe, Finsupp.mapRange.linearMap_apply,
    Finsupp.mapRange_apply, Algebra.linearMap_apply] at this
  exact this

/-- **L11.4.** `dim_F V₀ = dim_k V`. -/
theorem finrank_formSpan (β : V →ₗ[k] V →ₗ[k] k) (hβ : β.Nondegenerate) {S : Set V}
    (hS : ∀ s ∈ S, ∀ s' ∈ S, β s s' ∈ F) (hspan : Submodule.span k S = ⊤) :
    finrank F (formSpan F S) = finrank k V := by
  let b₀ := Basis.ofVectorSpace F (formSpan F S)
  rw [finrank_eq_nat_card_basis b₀, finrank_eq_nat_card_basis (formBasisOf β hβ hS hspan b₀)]

/-- **L11.4, `M₀ ⊗_F k ≅ M`.** The natural map `k ⊗_F V₀ → V`, `c ⊗ x ↦ c x`, is bijective. -/
theorem liftBaseChange_formSpan_bijective (β : V →ₗ[k] V →ₗ[k] k) (hβ : β.Nondegenerate)
    {S : Set V} (hS : ∀ s ∈ S, ∀ s' ∈ S, β s s' ∈ F) (hspan : Submodule.span k S = ⊤) :
    Function.Bijective (LinearMap.liftBaseChange k (formSpan F S).subtype) := by
  let b₀ := Basis.ofVectorSpace F (formSpan F S)
  let B := Algebra.TensorProduct.basis k b₀
  let B' := formBasisOf β hβ hS hspan b₀
  have h : LinearMap.liftBaseChange k (formSpan F S).subtype =
      (B.equiv B' (Equiv.refl _)).toLinearMap := by
    refine B.ext fun i => ?_
    rw [LinearEquiv.coe_coe, Basis.equiv_apply, Algebra.TensorProduct.basis_apply,
      LinearMap.liftBaseChange_tmul, one_smul, Equiv.refl_apply, formBasisOf_apply]
    rfl
  rw [h]
  exact (B.equiv B' (Equiv.refl _)).bijective

end LinearAlgebra

section Model

open Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {i j : n} (hij : i ≠ j)

/-- The orbit `ρ(Γ) m₀`, `m₀ = [E_ij]`. -/
def orbit (Γ : Subgroup (SpecialLinearGroup n k)) : Set (Model n k) :=
  (fun γ => (rho γ : Module.End k (Model n k)) (m0 hij)) '' (Γ : Set (SpecialLinearGroup n k))

variable {hij} {Γ : Subgroup (SpecialLinearGroup n k)}

theorem rho_image_orbit_subset {γ : SpecialLinearGroup n k} (hγ : γ ∈ Γ) :
    (rho γ : Module.End k (Model n k)) '' orbit hij Γ ⊆ orbit hij Γ := by
  rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
  refine ⟨γ * g, Γ.mul_mem hγ hg, ?_⟩
  simp only [map_mul, Units.val_mul, Module.End.mul_apply]

/-- `β(ρ(Γ)m₀, ρ(Γ)m₀) ⊆ F` if `τ(Γ) ⊆ F` (L11.3, `beta_rho_m0`). -/
theorem beta_orbit_mem {F : Subfield k} (hτ : ∀ γ ∈ Γ, tau i j γ ∈ F) :
    ∀ s ∈ orbit hij Γ, ∀ s' ∈ orbit hij Γ, beta s s' ∈ F := by
  rintro _ ⟨g, hg, rfl⟩ _ ⟨g', hg', rfl⟩
  rw [beta_rho_m0]
  exact hτ _ (Γ.mul_mem (Γ.inv_mem hg) hg')

/-- **L11.4, surjectivity.** If `AdIrred Γ`, then `ρ(Γ) m₀` spans `M` over `k`. -/
theorem span_orbit_eq_top (hΓ : BDH.AdIrred (Γ : Set (SpecialLinearGroup n k))) :
    Submodule.span k (orbit hij Γ) = ⊤ := by
  set W := Submodule.span k (orbit hij Γ)
  have hWρ : ∀ γ ∈ Γ, ∀ x ∈ W, (rho γ : Module.End k (Model n k)) x ∈ W := by
    intro γ hγ x hx
    have h := Submodule.mem_map_of_mem (f := (rho γ : Module.End k (Model n k))) hx
    rw [Submodule.map_span] at h
    exact Submodule.span_mono (rho_image_orbit_subset hγ) h
  -- `W̃ ⊆ Mat_N`, the preimage of `W` in `sl_N`
  let Wt : Submodule k (Matrix n n k) := (W.comap (scalSub n k).mkQ).map (slSub n k).subtype
  have hinv : ∀ γ ∈ (Γ : Set (SpecialLinearGroup n k)), ∀ Z ∈ Wt,
      (γ : Matrix n n k) * Z * ((γ⁻¹ : SpecialLinearGroup n k) : Matrix n n k) ∈ Wt := by
    rintro γ hγ _ ⟨Z, hZ, rfl⟩
    exact ⟨conjSl γ Z, hWρ γ hγ _ hZ, rfl⟩
  have hE : single i j (1 : k) ∈ Wt := by
    refine ⟨⟨single i j 1, mem_slSub.2 (trace_single_eq_of_ne _ _ _ hij)⟩, ?_, rfl⟩
    refine Submodule.subset_span ⟨1, Γ.one_mem, ?_⟩
    simp only [map_one, Units.val_one, Module.End.one_apply]
    rfl
  rcases hΓ Wt hinv with hsc | hsl
  · exfalso
    obtain ⟨c, hc⟩ := hsc _ hE
    have := congrFun (congrFun hc i) j
    simp [hij] at this
  · refine eq_top_iff.2 fun m _ => ?_
    obtain ⟨Z, hZ, rfl⟩ := mkM_surjective m
    obtain ⟨Z', hZ', e⟩ := hsl Z hZ
    have : Z' = ⟨Z, mem_slSub.2 hZ⟩ := Subtype.ext e
    subst this
    exact hZ'

variable (hij) (F : Subfield k)

variable (Γ) in
/-- `M₀ = span_F ρ(Γ) m₀`. -/
abbrev M0 : Submodule F (Model n k) := formSpan F (orbit hij Γ)

/-- `M₀` is `ρ(Γ)`-stable. -/
theorem rho_mem_M0 {γ : SpecialLinearGroup n k} (hγ : γ ∈ Γ) {x : Model n k}
    (hx : x ∈ M0 hij Γ F) : (rho γ : Module.End k (Model n k)) x ∈ M0 hij Γ F := by
  have h := Submodule.mem_map_of_mem
    (f := (rho γ : Module.End k (Model n k)).restrictScalars F) hx
  rw [Submodule.map_span] at h
  exact Submodule.span_mono (rho_image_orbit_subset hγ) h

variable (hΓ : BDH.AdIrred (Γ : Set (SpecialLinearGroup n k))) (hτ : ∀ γ ∈ Γ, tau i j γ ∈ F)
include hΓ hτ

theorem M0_finiteDimensional : FiniteDimensional F (M0 hij Γ F) :=
  formSpan_finiteDimensional beta beta_nondegenerate (beta_orbit_mem hτ) (span_orbit_eq_top hΓ)

/-- **L11.4.** `dim_F M₀ = dim_k M`. -/
theorem finrank_M0 : finrank F (M0 hij Γ F) = finrank k (Model n k) :=
  finrank_formSpan beta beta_nondegenerate (beta_orbit_mem hτ) (span_orbit_eq_top hΓ)

/-- **L11.4, `M₀ ⊗_F k ≅ M`.** -/
theorem liftBaseChange_M0_bijective :
    Function.Bijective (LinearMap.liftBaseChange k (M0 hij Γ F).subtype) :=
  liftBaseChange_formSpan_bijective beta beta_nondegenerate (beta_orbit_mem hτ)
    (span_orbit_eq_top hΓ)

/-- An `F`-basis of `M₀`, indexed by `Fin (dim_F M₀)`. -/
noncomputable def modelBasis₀ : Basis (Fin (finrank F (M0 hij Γ F))) F (M0 hij Γ F) :=
  haveI := M0_finiteDimensional hij F hΓ hτ
  Module.finBasis F (M0 hij Γ F)

/-- The `k`-basis of `M` formed by the `F`-basis `modelBasis₀` of `M₀`. -/
noncomputable def modelBasis : Basis (Fin (finrank F (M0 hij Γ F))) k (Model n k) :=
  formBasisOf beta beta_nondegenerate (beta_orbit_mem hτ) (span_orbit_eq_top hΓ)
    (modelBasis₀ hij F hΓ hτ)

theorem modelBasis_apply (a : Fin (finrank F (M0 hij Γ F))) :
    modelBasis hij F hΓ hτ a = (modelBasis₀ hij F hΓ hτ a : Model n k) :=
  formBasisOf_apply _ _ _ _ _ a

/-- **L11.4, `F`-rationality of `ρ(Γ)`.** In the basis `modelBasis`, every `ρ(γ)`, `γ ∈ Γ`, has
entries in `F`. -/
theorem rhoMat_modelBasis_mem {γ : SpecialLinearGroup n k} (hγ : γ ∈ Γ)
    (a b : Fin (finrank F (M0 hij Γ F))) :
    (rhoMat (modelBasis hij F hΓ hτ) γ : Matrix _ _ k) a b ∈ F := by
  rw [rhoMat_apply, modelBasis_apply]
  have hx := rho_mem_M0 hij F hγ (modelBasis₀ hij F hΓ hτ b).2
  have e := formBasisOf_repr beta beta_nondegenerate (beta_orbit_mem hτ) (span_orbit_eq_top hΓ)
    (modelBasis₀ hij F hΓ hτ) ⟨_, hx⟩ a
  rw [modelBasis, e]
  exact SetLike.coe_mem _

end Model

end Cited.BajpaiDona
