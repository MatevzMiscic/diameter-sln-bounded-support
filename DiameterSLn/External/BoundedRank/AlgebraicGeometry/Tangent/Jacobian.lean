import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Tangent.Kaehler
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Tangent.GenericRank

/-!
# The Jacobian criterion at the generic point

For `A = K[x_i : i ∈ ι] / (g_r : r ∈ σ)` a domain with fraction field `L`, the kernel of the
Jacobian matrix `(∂ g_r / ∂ x_i)` over `L` is the `L`-dual of `Ω[L⁄K]`
(the presentation `Algebra.Presentation.differentials` of `Ω[A⁄K]` and the formally étale base
change `L ⊗_A Ω[A⁄K] ≅ Ω[L⁄K]`), so its dimension is `dim A` (`Kaehler.lean`).
-/

open MvPolynomial KaehlerDifferential TensorProduct

namespace BDH

namespace TangentAux

section Generic

variable {K : Type} [Field K] {ι σ : Type} [Fintype ι]

/-- The Jacobian matrix `(∂ g_r / ∂ x_i)`. -/
noncomputable def jacMat (g : σ → MvPolynomial ι K) : Matrix σ ι (MvPolynomial ι K) :=
  Matrix.of fun r i => pderiv i (g r)

set_option maxHeartbeats 1000000 in
-- Instance problems for modules over the fraction field of a quotient ring are slow.
/-- The kernel of the Jacobian matrix over the fraction field is dual to `Ω[L⁄K]`. -/
theorem finrank_ker_jac_eq_finrank_kaehler (g : σ → MvPolynomial ι K)
    [IsDomain (MvPolynomial ι K ⧸ Ideal.span (Set.range g))] :
    Module.finrank (FractionRing (MvPolynomial ι K ⧸ Ideal.span (Set.range g))) (LinearMap.ker
      (((jacMat g).map (Ideal.Quotient.mk (Ideal.span (Set.range g)))).map
        (algebraMap (MvPolynomial ι K ⧸ Ideal.span (Set.range g))
          (FractionRing (MvPolynomial ι K ⧸ Ideal.span (Set.range g))))).mulVecLin) =
    Module.finrank (FractionRing (MvPolynomial ι K ⧸ Ideal.span (Set.range g)))
      Ω[FractionRing (MvPolynomial ι K ⧸ Ideal.span (Set.range g))⁄K] := by
  set A := MvPolynomial ι K ⧸ Ideal.span (Set.range g)
  set L := FractionRing A
  set JL := ((jacMat g).map (Ideal.Quotient.mk (Ideal.span (Set.range g)))).map (algebraMap A L)
  let pres : Algebra.Presentation K A ι σ := Algebra.Presentation.naive (v := g)
  have hpres := pres.differentialsSolution_isPresentation
  let iso := tensorKaehlerEquivOfFormallyEtale K A L
  let mp : Ω[A⁄K] →ₗ[A] Ω[L⁄K] := KaehlerDifferential.map K K A L
  let a : ι → A := fun i => Ideal.Quotient.mk _ (X i)
  have hval : ∀ i, pres.val i = a i := fun i => rfl
  -- the relations, explicitly
  let relI : σ → ι →₀ A := fun r => pres.differentialsRelations.relation r
  have hcoeff : ∀ r i,
      relI r i = Ideal.Quotient.mk (Ideal.span (Set.range g)) (pderiv i (g r)) := by
    intro r i
    erw [Finsupp.mapRange_apply, mvPolynomialBasis_repr_apply]
    all_goals rfl
  have hrel : ∀ (N : Type) [AddCommGroup N] [Module A N] (w : ι → N) (r : σ),
      Finsupp.linearCombination A w (relI r) =
        ∑ i, Ideal.Quotient.mk (Ideal.span (Set.range g)) (pderiv i (g r)) • w i := by
    intro N _ _ w r
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    exact Finset.sum_congr rfl fun i _ => by rw [hcoeff]
  -- the relations hold in `Ω[A⁄K]`
  have hπ : ∀ r, ∑ i, Ideal.Quotient.mk (Ideal.span (Set.range g)) (pderiv i (g r)) •
      D K A (a i) = 0 := by
    intro r
    rw [← hrel]
    exact pres.differentialsSolution.linearCombination_var_relation r
  -- the kernel of the Jacobian
  have hker : ∀ w : ι → L, w ∈ LinearMap.ker JL.mulVecLin ↔
      ∀ r, ∑ i, Ideal.Quotient.mk (Ideal.span (Set.range g)) (pderiv i (g r)) • w i = 0 := by
    intro w
    simp only [LinearMap.mem_ker, funext_iff, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      JL, jacMat, Matrix.map_apply, Matrix.of_apply, Algebra.smul_def, Pi.zero_apply]
    exact Iff.rfl
  -- the map `Φ : Hom_L(Ω[L⁄K], L) → L^ι`, `f ↦ (f (d x̄ᵢ))ᵢ`
  let Φ : Module.Dual L Ω[L⁄K] →ₗ[L] (ι → L) :=
    LinearMap.pi fun i => LinearMap.applyₗ (D K L (algebraMap A L (a i)))
  have hΦ : ∀ f i, Φ f i = f (D K L (algebraMap A L (a i))) := fun _ _ => rfl
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have h0 : ∀ i, f (D K L (algebraMap A L (a i))) = 0 := fun i => congrFun hf i
    let f' : Ω[A⁄K] →ₗ[A] L := (f.restrictScalars A).comp mp
    have hf' : f' = 0 := by
      apply hpres.postcomp_injective
      ext i
      change f (mp (D K A (a i))) = 0
      rw [KaehlerDifferential.map_D]
      exact h0 i
    refine LinearMap.ext fun ω => ?_
    obtain ⟨t, rfl⟩ := iso.surjective ω
    induction t using TensorProduct.inductionOn with
    | tmul l ω' =>
      have := LinearMap.congr_fun hf' ω'
      change f (mp ω') = 0 at this
      simp [iso, mapBaseChange_tmul, this, mp]
    | add x y hx hy => rw [map_add, map_add, hx, hy]; simp
  have hrange : LinearMap.range Φ = LinearMap.ker JL.mulVecLin := by
    ext w
    rw [hker, LinearMap.mem_range]
    constructor
    · rintro ⟨f, rfl⟩ r
      let f' : Ω[A⁄K] →ₗ[A] L := (f.restrictScalars A).comp mp
      have := congrArg f' (hπ r)
      rw [map_sum, map_zero] at this
      simpa [f', hΦ, map_smul, mp, KaehlerDifferential.map_D] using this
    · intro hw
      let s : pres.differentialsRelations.Solution L :=
        { var := w
          linearCombination_var_relation := fun r => by
            rw [← hw r, ← hrel L w r]
            rfl }
      have hdesc : ∀ i, hpres.desc s (D K A (a i)) = w i := hpres.desc_var s
      let F : L ⊗[A] Ω[A⁄K] →ₗ[L] L := LinearMap.liftBaseChange L (hpres.desc s)
      refine ⟨F ∘ₗ iso.symm.toLinearMap, funext fun i => ?_⟩
      rw [hΦ]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, iso,
        tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, F, LinearMap.liftBaseChange_tmul,
        one_smul]
      exact hdesc i
  have : Module.Finite A Ω[A⁄K] := inferInstance
  have : Module.Finite L (L ⊗[A] Ω[A⁄K]) := Module.Finite.base_change A L Ω[A⁄K]
  have : Module.Finite L Ω[L⁄K] := Module.Finite.equiv iso
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Subspace.dual_finrank_eq]

end Generic

end TangentAux

end BDH
