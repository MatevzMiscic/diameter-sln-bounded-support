import DiameterSLn.External.BoundedRankPrime.Ariadne
import DiameterSLn.External.BoundedRankPrime.Constants
import DiameterSLn.External.BoundedRankPrime.Textbook
import DiameterSLn.External.BoundedRank.Growth.EscapeRegSS
import DiameterSLn.External.BoundedRank.Growth.ExistsRegSS

/-!
# [BDH21] Proposition 6.2: a regular semisimple element in a short power

BDH. Proof: Cor 3.3 for left multiplication on `Mat_N` (over `L = F̄_q`), the point `x = 1`, and `W
= {disc χ = 0}` (`BDH.discPoly`, degree `≤ N(2N - 1)`; `eval_discPoly_ne_zero_iff`); the orbit
of `1` leaves `W` by Prop 2.8 (`BDH.exists_isRegSS`). `W` is proper, so `dim W ≤ N² - 1`
(`vdim_le_card_sub_one_of_ne_univ`), and `deg W ≤ deg P` (`DegreeHypersurfaceThm`, proved). BDH24's
version (`BDH.exists_mem_pow_isRegSS`, length `< (N² + 1)^{N(2N-1)}`) is not reused: that bound
exceeds `escRS N`.
-/

open scoped Pointwise

namespace BDH21

open BDH Matrix MvPolynomial

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Left multiplication of `SL_N(F)` on `Mat_N(L) = 𝔸^{n × n}` for a field extension `L / F`:
`a · x = a x`. -/
noncomputable def leftMulAct (F L : Type) [Field F] [Field L] [Algebra F L] :
    LinAct (SpecialLinearGroup n F) (n × n) L where
  toFun a :=
    { toFun := fun x => matPt ((slMap n F L a : Matrix n n L) * toMat x)
      map_add' := fun x y => by
        have : toMat (x + y) = toMat x + toMat y := by ext i j; rfl
        rw [this, Matrix.mul_add]
        ext p; rfl
      map_smul' := fun c x => by
        have : toMat (c • x) = c • toMat x := by ext i j; rfl
        rw [this, Matrix.mul_smul]
        ext p; rfl }
  map_one' := by
    refine LinearMap.ext fun x => ?_
    simp [matPt_toMat]
  map_mul' a b := by
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply, toMat_matPt, map_mul,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]

theorem leftMulAct_apply_one (F L : Type) [Field F] [Field L] [Algebra F L]
    (a : SpecialLinearGroup n F) :
    leftMulAct F L a (matPt 1) = matPt ((a : Matrix n n F).map (algebraMap F L)) := by
  change matPt ((slMap n F L a : Matrix n n L) * toMat (matPt 1)) = _
  rw [toMat_matPt, Matrix.mul_one]
  rfl

/-- **Proposition 6.2** (BDH), for `SL_N`. Every symmetric generating set `A` of `SL_N(F_q)`
contains a regular semisimple element in `A^k`, `k = escM (N² - 1) (N(2N - 1))`. -/
theorem exists_isRegSS_mem_pow (hn : 2 ≤ Fintype.card n) {F : Type} [Field F] [Finite F]
    {A : Set (SpecialLinearGroup n F)} (hA : IsSymmGen A) :
    ∃ x ∈ A ^ escRS (Fintype.card n), IsRegSS (x : Matrix n n F) := by
  classical
  let L := AlgebraicClosure F
  -- `W = {disc χ = 0}` (BDH's `P`), over `L = F̄_q`
  let V : Set (n × n → L) := zeroSet (discPoly n L)
  have hV : IsZariskiClosed V := isZariskiClosed_zeroSet _
  -- `a · 1 ∉ W` iff `a` is regular semisimple
  have hreg : ∀ a : SpecialLinearGroup n F,
      leftMulAct F L a (matPt 1) ∉ V ↔ IsRegSS (a : Matrix n n F) := by
    intro a
    rw [leftMulAct_apply_one]
    change MvPolynomial.eval (fun p : n × n => ((a : Matrix n n F).map (algebraMap F L)) p.1 p.2)
      (discPoly n L) ≠ 0 ↔ _
    rw [eval_discPoly_ne_zero_iff, IsRegSS, IsRegSS, Matrix.charpoly_map,
      Polynomial.separable_map]
  -- Prop 2.8: `SL_N(F_q)` has a regular semisimple element, so `W` is proper
  obtain ⟨y, hy⟩ := exists_isRegSS (n := n) (F := F)
  have hne : V ≠ Set.univ := fun h => (hreg y).2 hy (h ▸ Set.mem_univ _)
  have hd : vdim V ≤ ((Fintype.card n ^ 2 - 1 : ℕ) : WithBot ℕ∞) := by
    have := vdim_le_card_sub_one_of_ne_univ hV hne
    rwa [Fintype.card_prod, ← sq] at this
  have hD : 1 ≤ Fintype.card n * (2 * Fintype.card n - 1) :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  -- `deg W ≤ deg P ≤ N(2N - 1)`
  have hdeg : varietyDegree V ≤ Fintype.card n * (2 * Fintype.card n - 1) := by
    have := degreeHypersurfaceThm_of_prod degreeProdThm L (n × n) Set.univ (discPoly n L)
      isZariskiClosed_univ
    rw [Set.univ_inter, varietyDegree_univ, one_mul] at this
    exact this.trans (by exact_mod_cast max_le hD totalDegree_discPoly_le)
  -- Cor 3.3
  obtain ⟨g, hg, hgV⟩ := exists_mem_pow_not_mem textbookFacts (leftMulAct F L) hA.one_mem
    hA.closure_eq hV hD hd hdeg ⟨y, (hreg y).2 hy⟩
  exact ⟨g, hg, (hreg g).1 hgV⟩

end BDH21
