import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Tangent.Jacobian
import DiameterSLn.External.BoundedRank.DimEst.Star

/-!
# An irreducible variety has a smooth point

For an irreducible variety `X ⊆ K^ι` over a perfect field `K`, with `I(X) = (g_r)`, the tangent
space at `x ∈ X` is the kernel of the Jacobian matrix `(∂ g_r / ∂ x_i)(x)`. Its rank at `x` equals
the generic rank (over `K(X)`) for all `x` off a proper closed subset (`exists_generic_rank`), and
the generic kernel has dimension `dim Ω_{K(X)/K} = dim X` (`finrank_ker_jac_eq_finrank_kaehler`,
`finrank_kaehler_fractionRing`). Hence `dim T_x X = dim X` at some `x ∈ X`.
-/

open MvPolynomial

namespace BDH

namespace TangentAux

variable {K : Type} [Field K] {ι : Type} [Fintype ι]

/-- At a point of `X`, the tangent space is cut out by the differentials of generators of
`I(X)`. -/
theorem tangentSpace_eq_ker {σ : Type} {X : Set (ι → K)} (g : σ → MvPolynomial ι K)
    (hg : Ideal.span (Set.range g) = vanishingIdeal K X) {x : ι → K} (hx : x ∈ X) :
    tangentSpace X x = LinearMap.ker ((jacMat g).map (MvPolynomial.eval x)).mulVecLin := by
  ext v
  simp only [tangentSpace, Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · intro h
    funext r
    have := h (g r) (hg ▸ Ideal.subset_span ⟨r, rfl⟩)
    rw [StarAux.differential_apply'] at this
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, jacMat,
      Matrix.of_apply, Pi.zero_apply]
    exact this
  · intro h f hf
    rw [← hg] at hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨r, rfl⟩ := hf
      have := congrFun h r
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, jacMat,
        Matrix.of_apply, Pi.zero_apply] at this
      rw [StarAux.differential_apply']
      exact this
    | zero => simp [StarAux.differential_apply']
    | add f f' _ _ hf hf' => rw [StarAux.differential_add', hf, hf', add_zero]
    | smul c f hfI hf =>
      have hfx : eval x f = 0 := by
        have hfI' : f ∈ Ideal.span (Set.range g) := hfI
        rw [hg] at hfI'
        exact StarAux.mem_vanishingIdeal'.1 hfI' x hx
      rw [smul_eq_mul, StarAux.differential_mul', hf, hfx]
      ring

/-- **An irreducible variety over a perfect field has a point with `dim T_x X = dim X`.** -/
theorem exists_finrank_tangentSpace_eq_vdim [PerfectField K] {X : Set (ι → K)}
    (hX : IsIrreducibleVariety X) :
    ∃ x ∈ X, (Module.finrank K (tangentSpace X x) : WithBot ℕ∞) = vdim X := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (vanishingIdeal K X) : (vanishingIdeal K X).FG)
  let g : s → MvPolynomial ι K := Subtype.val
  have hg : Ideal.span (Set.range g) = vanishingIdeal K X := by
    rw [Subtype.range_coe]
    exact hs
  set A := MvPolynomial ι K ⧸ Ideal.span (Set.range g)
  have : (Ideal.span (Set.range g)).IsPrime := hg ▸ hX.2
  have : Algebra.FiniteType K A := inferInstance
  set JA := (jacMat g).map (Ideal.Quotient.mk (Ideal.span (Set.range g)))
  obtain ⟨t, ht0, ht⟩ := exists_generic_rank JA
  obtain ⟨t', rfl⟩ := Ideal.Quotient.mk_surjective t
  have ht' : t' ∉ vanishingIdeal K X := by
    rw [← hg]
    intro h
    exact ht0 (Ideal.Quotient.eq_zero_iff_mem.2 h)
  obtain ⟨x, hx, hxt⟩ : ∃ x ∈ X, eval x t' ≠ 0 := by
    by_contra hc
    push Not at hc
    exact ht' (StarAux.mem_vanishingIdeal'.2 hc)
  have hker : ∀ a ∈ Ideal.span (Set.range g), eval x a = 0 := fun a ha => by
    rw [hg] at ha
    exact StarAux.mem_vanishingIdeal'.1 ha x hx
  let φ : A →+* K := Ideal.Quotient.lift _ (eval x) hker
  have hφ : JA.map φ = (jacMat g).map (eval x) := by
    ext r i
    exact Ideal.Quotient.lift_mk (Ideal.span (Set.range g)) (eval x) hker
  have hrank := ht K φ (by simpa [φ] using hxt)
  rw [hφ] at hrank
  have hrank' : ((jacMat g).map (eval x)).rank =
      (JA.map (algebraMap A (FractionRing A))).rank := hrank
  refine ⟨x, hx, ?_⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker ((jacMat g).map (eval x)).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker
    (JA.map (algebraMap A (FractionRing A))).mulVecLin
  have h3 : Module.finrank (FractionRing A)
      (LinearMap.ker (JA.map (algebraMap A (FractionRing A))).mulVecLin) =
      Module.finrank (FractionRing A) Ω[FractionRing A⁄K] :=
    finrank_ker_jac_eq_finrank_kaehler g
  have h4 : (Module.finrank (FractionRing A) Ω[FractionRing A⁄K] : WithBot ℕ∞) =
      ringKrullDim A := finrank_kaehler_fractionRing K A
  rw [Module.finrank_fintype_fun_eq_card] at h1 h2
  change Matrix.rank _ + _ = _ at h1 h2
  rw [hrank'] at h1
  have h5 : Module.finrank K (LinearMap.ker ((jacMat g).map (eval x)).mulVecLin) =
      Module.finrank (FractionRing A) Ω[FractionRing A⁄K] := by omega
  rw [tangentSpace_eq_ker g hg hx, vdim, ← hg, h5]
  exact h4

end TangentAux

end BDH
