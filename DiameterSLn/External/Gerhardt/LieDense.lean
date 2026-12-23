import DiameterSLn.External.Gerhardt.ZclSub
import DiameterSLn.External.LieDim

/-!
# The Lie algebra of the closure of a subgroup, and the density criterion

For `H ≤ SL_N(F)` let `L(H) = lieSub H` be the Zariski tangent space at `1` of `H`, i.e. the common
kernel of the differentials at `1` of the polynomials vanishing on `H`. Since `H` and its closure
`H̄ = zclSub H` have the same vanishing ideal, `L(H) = T_1 H̄` (`lieSub_zclSub`).

* **Ad-stability** (`conj_mem_lieSub`). For `g ∈ H̄`, `Ad(g) L(H) ⊆ L(H)`: the translation
  `y ↦ g y g⁻¹` preserves `H̄` and fixes `1`, so it maps `T_1 H̄` into itself
  (`BDH.TangentAux.mul_mem_tangentSpace`).
* **Density criterion** (`isZariskiDense_of_traceZero_le_lieSub`). If `L(H)` contains every
  trace-zero matrix, then `H` is Zariski dense (`F` algebraically closed). *Proof.* `H̄` is a
  closed subgroup, so `dim H̄ = dim T_1 H̄ ≥ N² - 1 = dim SL_N` (`BDH.tangentDimThm`,
  `BDH.sLIrredDimThm`); as `SL_N` is irreducible, the closed subset `H̄` of full dimension is all of
  it (`BDH.vdim_lt_of_ssubset`). This is the tail of `Cited.lieDimThm`. No hypothesis on the
  characteristic is needed, and the textbook inputs are proved in
  `External/BoundedRank/AlgebraicGeometry`.
-/

open MvPolynomial Matrix BDH BDH.StarAux

namespace Cited.Gerhardt

section General

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- The **Lie algebra** of (the Zariski closure of) a subgroup `H ≤ SL_N(K)`: the Zariski tangent
space of `H` at `1`, as a subspace of the points `n × n → K` of `Mat_N(K)`. -/
noncomputable def lieSub (H : Subgroup (SpecialLinearGroup n K)) : Submodule K (n × n → K) :=
  tangentSpace (sgSet H) (matPt (1 : Matrix n n K))

/-- `H` and its Zariski closure have the same Lie algebra. -/
theorem lieSub_zclSub (H : Subgroup (SpecialLinearGroup n K)) : lieSub (zclSub H) = lieSub H := by
  simp only [lieSub, tangentSpace, vanishingIdeal_zclSub]

theorem lieSub_mono {H G : Subgroup (SpecialLinearGroup n K)} (h : H ≤ G) :
    lieSub H ≤ lieSub G := by
  refine iInf_mono' fun f => ⟨f, iInf_mono' fun hf => ⟨vanishingIdeal_anti_mono ?_ hf, le_rfl⟩⟩
  intro x hx
  obtain ⟨u, hu, rfl⟩ := (mem_sgSet_iff H x).1 hx
  exact (matPt_mem_sgSet_iff G u).2 (h hu)

end General

variable {F : Type} [Field F] {n : Type} [Fintype n] [DecidableEq n]

/-- **Ad-stability.** The Lie algebra of `H` is stable under conjugation by every element of the
Zariski closure of `H`. -/
theorem conj_mem_lieSub (H : Subgroup (SpecialLinearGroup n F)) {g : SpecialLinearGroup n F}
    (hg : g ∈ zclSub H) {X : Matrix n n F} (hX : matPt X ∈ lieSub H) :
    matPt ((g : Matrix n n F) * X * ((g⁻¹ : SpecialLinearGroup n F) : Matrix n n F)) ∈
      lieSub H := by
  rw [← lieSub_zclSub] at hX ⊢
  have hY : ∀ y ∈ sgSet (zclSub H), matPt ((g : Matrix n n F) * toMat y *
      ((g⁻¹ : SpecialLinearGroup n F) : Matrix n n F)) ∈ sgSet (zclSub H) := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := (mem_sgSet_iff _ y).1 hy
    exact (matPt_mem_sgSet_iff _ (g * u * g⁻¹)).2
      ((zclSub H).mul_mem ((zclSub H).mul_mem hg hu) ((zclSub H).inv_mem hg))
  have := BDH.TangentAux.mul_mem_tangentSpace _ _ hY hX
  rwa [toMat_matPt', toMat_matPt', Matrix.mul_one, sl_mul_inv] at this

/-- **Density criterion.** Over an algebraically closed field, a subgroup `H ≤ SL_N(F)` whose Lie
algebra contains every trace-zero matrix is Zariski dense. -/
theorem isZariskiDense_of_traceZero_le_lieSub [IsAlgClosed F]
    (H : Subgroup (SpecialLinearGroup n F))
    (hL : ∀ X : Matrix n n F, X.trace = 0 → matPt X ∈ lieSub H) : IsZariskiDense H := by
  open Cited.LieDimAux in
  set G := zclSub H
  have hcl : IsZariskiClosed (sgSet G) := isZariskiClosed_zclSub H
  -- `dim T_1 H̄ ≥ N² - 1`
  have hT : slDim n ≤ Module.finrank F (tangentSpace (sgSet G) (matPt (1 : Matrix n n F))) := by
    rw [← finrank_ker_trace (K := F)]
    have hle : (LinearMap.ker (Matrix.traceLinearMap n F F)).map (matPtLin (K := F)) ≤
        tangentSpace (sgSet G) (matPt (1 : Matrix n n F)) := by
      rw [Submodule.map_le_iff_le_comap]
      intro Z hZ
      have := hL Z (by simpa using hZ)
      rw [← lieSub_zclSub] at this
      exact this
    have hinj : Function.Injective (matPtLin (K := F) (n := n)) := matPt_injective
    calc Module.finrank F (LinearMap.ker (Matrix.traceLinearMap n F F))
        = Module.finrank F ((LinearMap.ker (Matrix.traceLinearMap n F F)).map
            (matPtLin (K := F))) :=
          (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _))
      _ ≤ _ := Submodule.finrank_mono hle
  -- hence `dim H̄ ≥ dim SL_N`, so `H̄ = SL_N`
  have hdim : vdim (SLvar n F) ≤ vdim (sgSet G) := by
    rw [← tangentDimThm F n G hcl, (sLIrredDimThm F n).2]
    exact_mod_cast hT
  have heq : sgSet G = SLvar n F := by
    by_contra hne
    exact absurd hdim (not_le.2 (vdim_lt_of_ssubset (sLIrredDimThm F n).1 hcl
      (sgSet_subset_SLvar G) hne))
  rw [isZariskiDense_iff_zclSub_eq_top, eq_top_iff]
  intro u _
  rw [← matPt_mem_sgSet_iff, heq]
  exact matPt_mem_SLvar u

end Cited.Gerhardt
