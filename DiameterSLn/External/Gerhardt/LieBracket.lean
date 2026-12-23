import DiameterSLn.External.BoundedRank.DimEst.Star

/-!
# The tangent space of a subgroup of `SL_N` is a Lie subalgebra (T3)

Let `H ≤ SL_N(K)` and `L = T₁H` the Zariski tangent space at `1` of (the closure of) `H`,
`L = tangentSpace (sgSet H) 1`. Then `[X, Y] = XY − YX ∈ L` for `X, Y ∈ L`. No hypothesis on `K`
(characteristic, algebraic closure) or on `H` (Zariski closed) is needed: `H` and its closure
have the same vanishing ideal.

*Proof*. Let `I` be the vanishing ideal of `H` and, for `X ∈ L`, `X̃f := Σ_{ab} (∂f/∂x_ab)·(x X)_ab`
(`x` the generic matrix). For `h ∈ H`, `X̃f(h) = df_h(hX) = d(f∘L_h)₁(X) = 0` because `f∘L_h ∈ I`;
so `X̃f ∈ I`, and `d(X̃f)₁(Y) = 0` for `Y ∈ L`. Directly, `d(X̃f)₁(Y) = df₁(YX) + d²f₁(X, Y)`. The
Hessian term is symmetric (partial derivatives commute), so subtracting the same identity with `X,
Y` swapped gives `df₁(XY − YX) = 0` for every `f ∈ I`.

## Main results

* `Cited.Gerhardt.pderiv_comm`: partial derivatives of polynomials commute.
* `Cited.Gerhardt.lieBracket_mem_tangentSpace_of_mul`: the statement for a set `S` of matrices
  closed under multiplication.
* `Cited.Gerhardt.lieBracket_mem_tangentSpace`: T3 for a subgroup `H ≤ SL_N(K)`.
-/

open MvPolynomial Matrix BDH BDH.StarAux

namespace Cited.Gerhardt

variable {K : Type*} [Field K]

/-- Partial derivatives of polynomials commute. -/
theorem pderiv_comm {ι : Type*} (i j : ι) (f : MvPolynomial ι K) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f k hf =>
    simp only [Derivation.leibniz, pderiv_X, map_add, smul_eq_mul, hf]
    simp only [Pi.single_apply]
    split_ifs <;> simp <;> ring

namespace LieBracketAux

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix `x M` of polynomials, `x` the generic matrix. -/
noncomputable def xmul (M : Matrix n n K) : Matrix n n (MvPolynomial (n × n) K) :=
  Xmat * Cmat M

theorem eval_xmul (M : Matrix n n K) (x : n × n → K) (i j : n) :
    eval x (xmul M i j) = (toMat x * M) i j := by
  have : (xmul M).map (eval x) = toMat x * M := by
    rw [xmul, Matrix.map_mul, Xmat_map, Cmat_map]
  rw [← this]
  rfl

omit [DecidableEq n] in
theorem differential_xmul (M : Matrix n n K) (x w : n × n → K) (i j : n) :
    differential (xmul M i j) x w = (toMat w * M) i j := by
  simp [xmul, Xmat, Cmat, Matrix.mul_apply, differential_sum', differential_mul',
    differential_C', differential_X', toMat, mul_comm]

/-- The left-invariant vector field `X̃f = Σ_{ab} (∂f/∂x_ab)·(x X)_ab`. -/
noncomputable def vf (v : n × n → K) (f : MvPolynomial (n × n) K) : MvPolynomial (n × n) K :=
  ∑ p : n × n, pderiv p f * xmul (toMat v) p.1 p.2

/-- `X̃f(h) = d(f∘L_h)₁(X)`. -/
theorem eval_vf (v : n × n → K) (f : MvPolynomial (n × n) K) (h : Matrix n n K) :
    eval (matPt h) (vf v f) =
      differential (bind₁ (conjPM h 1) f) (matPt (1 : Matrix n n K)) v := by
  rw [differential_bind₁', differential_conjPM, conjPM_eval, toMat_matPt', Matrix.mul_one,
    Matrix.mul_one, Matrix.mul_one, differential_apply', vf, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_mul, eval_xmul, toMat_matPt']
  rfl

/-- `d(X̃f)₁(Y) = df₁(YX) + d²f₁(X, Y)`. -/
theorem differential_vf (v w : n × n → K) (f : MvPolynomial (n × n) K) :
    differential (vf v f) (matPt (1 : Matrix n n K)) w =
      differential f (matPt (1 : Matrix n n K)) (matPt (toMat w * toMat v)) +
        ∑ p : n × n, ∑ q : n × n,
          v p * w q * eval (matPt (1 : Matrix n n K)) (pderiv q (pderiv p f)) := by
  rw [vf, differential_sum', differential_apply', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [differential_mul', differential_xmul, eval_xmul, toMat_matPt', Matrix.one_mul,
    differential_apply', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [toMat, Matrix.of_apply]
  ring

/-- The Hessian term is symmetric. -/
theorem hess_symm (v w : n × n → K) (f : MvPolynomial (n × n) K) :
    ∑ p : n × n, ∑ q : n × n,
        v p * w q * eval (matPt (1 : Matrix n n K)) (pderiv q (pderiv p f)) =
      ∑ p : n × n, ∑ q : n × n,
        w p * v q * eval (matPt (1 : Matrix n n K)) (pderiv q (pderiv p f)) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  rw [pderiv_comm]
  ring

end LieBracketAux

open LieBracketAux

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **T3 for sets closed under multiplication.** If `S ⊆ Mat_N(K)` is closed under
multiplication, the tangent space of `S` at `1` is closed under the commutator. -/
theorem lieBracket_mem_tangentSpace_of_mul {S : Set (n × n → K)}
    (hS : ∀ x ∈ S, ∀ y ∈ S, matPt (toMat x * toMat y) ∈ S) {X Y : Matrix n n K}
    (hX : matPt X ∈ tangentSpace S (matPt (1 : Matrix n n K)))
    (hY : matPt Y ∈ tangentSpace S (matPt (1 : Matrix n n K))) :
    matPt (X * Y - Y * X) ∈ tangentSpace S (matPt (1 : Matrix n n K)) := by
  simp only [tangentSpace, Submodule.mem_iInf, LinearMap.mem_ker] at hX hY ⊢
  intro f hf
  -- `X̃f ∈ I(S)` for `X ∈ T₁S`
  have hvf : ∀ v : n × n → K, (∀ g ∈ vanishingIdeal K S,
      differential g (matPt (1 : Matrix n n K)) v = 0) → vf v f ∈ vanishingIdeal K S := by
    intro v hv
    refine mem_vanishingIdeal'.2 fun x hx => ?_
    rw [← matPt_toMat' x, eval_vf]
    refine hv _ (mem_vanishingIdeal'.2 fun y hy => ?_)
    rw [eval_bind₁', conjPM_eval, Matrix.mul_one]
    exact mem_vanishingIdeal'.1 hf _ (hS x hx y hy)
  have h1 := hY _ (hvf _ hX)
  have h2 := hX _ (hvf _ hY)
  rw [differential_vf, toMat_matPt', toMat_matPt'] at h1 h2
  rw [hess_symm] at h1
  have : matPt (X * Y - Y * X) = matPt (X * Y) - matPt (Y * X) := rfl
  rw [this, map_sub]
  linear_combination h2 - h1

/-- **T3 (Lie subalgebra).** For a subgroup `H ≤ SL_N(K)`, the tangent space
`L = T₁H = tangentSpace (sgSet H) 1` satisfies `[X, Y] = XY − YX ∈ L` for `X, Y ∈ L`.
(It applies in particular to Zariski closed subgroups; closedness is not needed.) -/
theorem lieBracket_mem_tangentSpace (H : Subgroup (SpecialLinearGroup n K)) {X Y : Matrix n n K}
    (hX : matPt X ∈ tangentSpace (sgSet H) (matPt (1 : Matrix n n K)))
    (hY : matPt Y ∈ tangentSpace (sgSet H) (matPt (1 : Matrix n n K))) :
    matPt (X * Y - Y * X) ∈ tangentSpace (sgSet H) (matPt (1 : Matrix n n K)) := by
  refine lieBracket_mem_tangentSpace_of_mul (fun x hx y hy => ?_) hX hY
  obtain ⟨g, hg, rfl⟩ := (mem_sgSet_iff H x).1 hx
  obtain ⟨h, hh, rfl⟩ := (mem_sgSet_iff H y).1 hy
  exact (matPt_mem_sgSet_iff H (g * h)).2 (H.mul_mem hg hh)

end Cited.Gerhardt
