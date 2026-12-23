import DiameterSLn.External.Statements.Nori
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Tangent.Group
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.SLIrredDim

/-!
# `LieDimThm`: an algebraic subgroup of `SL_N` whose tangent directions span `sl_N` is `SL_N`

Let `H ≤ SL_N(K)`, `K` algebraically closed, be Zariski closed. For every `X` with
`truncExp (t X) ∈ H` for all `t`, the polynomial curve `t ↦ truncExp (t X)` lies in `H`, passes
through `1` at `t = 0` and has velocity `X` there (`N ≥ 2`); by the chain rule every polynomial
vanishing on `H` has differential at `1` killing `X`, so `X ∈ T_1 H`. If these `X` span the
trace-zero matrices, `dim T_1 H ≥ N² - 1`. Closed subgroups are smooth (`BDH.tangentDimThm`), so
`dim H ≥ N² - 1 = dim SL_N`, and since `SL_N` is irreducible (`BDH.sLIrredDimThm`) a closed subset
of it of full dimension is all of it (`BDH.vdim_lt_of_ssubset`). Neither connectedness of `H` nor
`p > N` nor nilpotency is needed.
-/

open MvPolynomial Matrix BDH BDH.StarAux

namespace Cited

namespace LieDimAux

variable {K : Type} [Field K] {n : Type} [Fintype n] [DecidableEq n]

/-- The curve `t ↦ truncExp (t M)` as a polynomial map `𝔸¹ → Mat_n`. -/
noncomputable def curve (M : Matrix n n K) : PolyMap K (Fin 1) (n × n) := fun q =>
  ∑ i ∈ Finset.range (Fintype.card n), C (((i.factorial : K)⁻¹) * (M ^ i) q.1 q.2) * X 0 ^ i

theorem curve_eval (M : Matrix n n K) (x : Fin 1 → K) :
    (curve M).eval x = matPt (truncExp (x 0 • M)) := by
  funext q
  simp only [PolyMap.eval, curve, matPt, truncExp, map_sum, map_mul, eval_C, map_pow, eval_X,
    smul_pow, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem differential_curve (M : Matrix n n K) (hn : 2 ≤ Fintype.card n) :
    (fun j => differential (curve M j) 0 (fun _ => 1)) = matPt M := by
  funext q
  simp only [curve, differential_sum']
  rw [Finset.sum_eq_single 1]
  · simp [differential_apply', matPt]
  · intro i _ hi
    rw [differential_apply']
    simp only [Fin.sum_univ_one, mul_one]
    simp only [eval_zero, Fin.isValue, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X,
      Pi.single_eq_same, smul_eq_mul, mul_one, nsmul_eq_mul, derivation_C, mul_zero, add_zero,
      map_mul, constantCoeff_C, map_natCast, map_pow, constantCoeff_X, mul_eq_zero, inv_eq_zero,
      pow_eq_zero_iff', ne_eq, true_and]
    rcases Nat.eq_zero_or_pos i with rfl | h
    · simp
    · exact Or.inr (Or.inr (by omega))
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

theorem truncExp_zero (hn : 1 ≤ Fintype.card n) : truncExp (0 : Matrix n n K) = 1 := by
  rw [truncExp, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    rw [zero_pow hi, smul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

/-- The velocity at `1` of a polynomial curve in `H` through `1` is tangent to `H`. -/
theorem mem_tangentSpace_of_curve [Infinite K] (H : Subgroup (SpecialLinearGroup n K))
    (M : Matrix n n K) (hn : 2 ≤ Fintype.card n)
    (hM : ∀ t : K, ∃ g ∈ H, (g : Matrix n n K) = truncExp (t • M)) :
    matPt M ∈ tangentSpace (sgSet H) (matPt (1 : Matrix n n K)) := by
  simp only [tangentSpace, Submodule.mem_iInf, LinearMap.mem_ker]
  intro f hf
  have h0 : bind₁ (curve M) f = 0 := MvPolynomial.funext fun x => by
    rw [eval_bind₁', curve_eval, map_zero]
    obtain ⟨g, hg, hg'⟩ := hM (x 0)
    have := mem_vanishingIdeal'.1 hf _ ((matPt_mem_sgSet_iff H g).2 hg)
    rwa [hg'] at this
  have := differential_bind₁' (curve M) f 0 (fun _ => 1)
  rw [h0, differential_curve M hn, curve_eval] at this
  have he : truncExp ((0 : Fin 1 → K) 0 • M) = 1 := by
    rw [Pi.zero_apply, zero_smul]
    exact truncExp_zero (by omega)
  rw [he] at this
  rw [← this]
  simp [differential_apply']

omit [DecidableEq n] in
/-- The trace-zero matrices have dimension `N² - 1`. -/
theorem finrank_ker_trace : Module.finrank K (LinearMap.ker (Matrix.traceLinearMap n K K)) =
    slDim n := by
  classical
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i0⟩⟩
  · have : Subsingleton (Matrix n n K) := inferInstance
    simp only [slDim, Fintype.card_eq_zero]
    norm_num
    exact Subsingleton.elim _ _
  · have hsurj : LinearMap.range (Matrix.traceLinearMap n K K) = ⊤ := by
      refine LinearMap.range_eq_top.2 fun a => ⟨Matrix.single i0 i0 a, ?_⟩
      simp
    have := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap n K K)
    rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_matrix, Module.finrank_self] at this
    rw [slDim, pow_two]
    omega

end LieDimAux

open LieDimAux in
/-- **`thm:lie-dim`**, proved: a Zariski closed subgroup `H ≤ SL_N(K)` (`K = \bar F_p`) such that
the matrices `X` with `truncExp (t X) ∈ H` for all `t` span `sl_N` is `SL_N(K)`. -/
theorem lieDimThm : LieDimThm := by
  intro n _ _ p _ _ H hAlg _ hspan
  set K := AlgebraicClosure (ZMod p)
  -- `H` is closed as a set of points
  obtain ⟨P, hP⟩ := hAlg
  have hcl : IsZariskiClosed (sgSet H) := by
    refine isZariskiClosed_sgSet H {x | ∀ f ∈ P, eval x f = 0}
      (isZariskiClosed_iff.2 ⟨P, fun _ => Iff.rfl⟩) fun u => ?_
    exact (Subgroup.mem_map_iff_mem SpecialLinearGroup.toGL_injective).symm.trans (hP _)
  -- `dim T_1 H ≥ N² - 1`
  have hT : slDim n ≤ Module.finrank K (tangentSpace (sgSet H) (matPt (1 : Matrix n n K))) := by
    by_cases hn : 2 ≤ Fintype.card n
    · rw [← finrank_ker_trace (K := K)]
      have hle : (LinearMap.ker (Matrix.traceLinearMap n K K)).map (matPtLin (K := K)) ≤
          tangentSpace (sgSet H) (matPt (1 : Matrix n n K)) := by
        rw [Submodule.map_le_iff_le_comap]
        intro Z hZ
        have hZ' := hspan Z (by simpa using hZ)
        refine Submodule.span_le.2 ?_ hZ'
        rintro M ⟨-, hM⟩
        exact mem_tangentSpace_of_curve H M hn hM
      have hinj : Function.Injective (matPtLin (K := K) (n := n)) := matPt_injective
      calc Module.finrank K (LinearMap.ker (Matrix.traceLinearMap n K K))
          = Module.finrank K ((LinearMap.ker (Matrix.traceLinearMap n K K)).map
              (matPtLin (K := K))) :=
            (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _))
        _ ≤ _ := Submodule.finrank_mono hle
    · have : slDim n = 0 := by
        rw [slDim]
        have : Fintype.card n ^ 2 ≤ 1 := by
          rcases Nat.lt_or_ge (Fintype.card n) 1 with h | h
          · rw [Nat.lt_one_iff.1 h]; simp
          · have : Fintype.card n = 1 := by omega
            rw [this]; norm_num
        omega
      rw [this]
      exact Nat.zero_le _
  -- hence `dim H ≥ dim SL_N`, so `H = SL_N`
  have hdim : vdim (SLvar n K) ≤ vdim (sgSet H) := by
    rw [← tangentDimThm K n H hcl, (sLIrredDimThm K n).2]
    exact_mod_cast hT
  have heq : sgSet H = SLvar n K := by
    by_contra hne
    exact absurd hdim (not_le.2 (vdim_lt_of_ssubset (sLIrredDimThm K n).1 hcl
      (sgSet_subset_SLvar H) hne))
  rw [eq_top_iff]
  intro u _
  rw [← matPt_mem_sgSet_iff, heq]
  exact matPt_mem_SLvar u

end Cited
