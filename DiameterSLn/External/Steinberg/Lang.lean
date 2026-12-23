import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.FieldTheory.Finite.Basic

/-!
# Lang's theorem for `GL_N`, elementary

Let `K` be an algebraically closed field and `φ : K → K` the ring endomorphism `y ↦ y ^ q`,
`q ≥ 2` (for instance `φ = Fr^e`, `q = p ^ e`, on `F̄_p`).

* `Cited.Steinberg.span_fixed_eq_top`, `Cited.Steinberg.exists_basis_fixed`: an injective
  `φ`-semilinear map `Φ` of a finite-dimensional `K`-space has a basis of fixed vectors.
  One fixed vector: for `v ≠ 0` take the first linear relation
  `Φ^{k+1} v = ∑_{i ≤ k} c_i Φ^i v`; the fixed vectors in the cyclic space are given by the roots
  `Y` of `P_k(Y) = Y`, where `P_0 = c_0 Y^q`, `P_{i+1} = P_i^q + c_{i+1} Y^q`. Spanning: a fixed
  vector of `V / W`, `W` the span of the fixed vectors, is corrected by solutions of
  `μ^q − μ = c`.
* `Cited.Steinberg.exists_eq_mul_map`: for `A ∈ GL_N(K)` there is `z ∈ GL_N(K)` with
  `z = A φ(z)` (the matrix of a fixed basis of `x ↦ A φ(x)`); equivalently
  (`exists_eq_inv_mul_map`) `A = g⁻¹ φ(g)` with `g = z⁻¹`.
* `Cited.Steinberg.exists_eq_smul_inv_sl`, `Cited.Steinberg.exists_sl_eq_mul_map`: every
  `z ∈ GL_N(K)` is `c g⁻¹` with `c ∈ Kˣ` and `g ∈ SL_N(K)` (an `N`-th root of `det z`), so in
  Lang's theorem `z = c g⁻¹`, `g ∈ SL_N(K)`.
* `Cited.Steinberg.exists_sl_eq_mul_frobenius`: the case `K = F̄_p`, `φ = Fr^e`, `e ≥ 1`, in the
  conventions of `glFixed (iterateFrobenius _ p e)`.
-/

open Polynomial Module

namespace Cited.Steinberg

section OneVariable

variable {K : Type*} [Field K]

/-- The polynomials `P_0 = c_0 Y^q`, `P_{i+1} = P_i^q + c_{i+1} Y^q`. -/
noncomputable def langPoly (q : ℕ) (c : ℕ → K) : ℕ → K[X]
  | 0 => C (c 0) * X ^ q
  | i + 1 => langPoly q c i ^ q + C (c (i + 1)) * X ^ q

theorem langPoly_eq_zero (q : ℕ) (hq : q ≠ 0) (c : ℕ → K) :
    ∀ i, (∀ j ≤ i, c j = 0) → langPoly q c i = 0
  | 0, h => by simp [langPoly, h 0 le_rfl]
  | i + 1, h => by
    simp only [langPoly]
    rw [langPoly_eq_zero q hq c i (fun j hj => h j (by omega)), h (i + 1) le_rfl]
    simp [hq]

theorem langPoly_ne_zero {q : ℕ} (hq : 2 ≤ q) (c : ℕ → K) :
    ∀ i, (∃ j ≤ i, c j ≠ 0) → langPoly q c i ≠ 0 ∧ q ≤ (langPoly q c i).natDegree
  | 0, ⟨j, hj, hc⟩ => by
    obtain rfl : j = 0 := by omega
    simp only [langPoly]
    refine ⟨mul_ne_zero (C_ne_zero.2 hc) (pow_ne_zero _ X_ne_zero), ?_⟩
    rw [natDegree_C_mul_X_pow q _ hc]
  | i + 1, ⟨j, hj, hc⟩ => by
    simp only [langPoly]
    by_cases h' : ∃ j ≤ i, c j ≠ 0
    · obtain ⟨hP, hdeg⟩ := langPoly_ne_zero hq c i h'
      have hpow : (langPoly q c i ^ q).natDegree = q * (langPoly q c i).natDegree :=
        natDegree_pow _ _
      have hlt : (C (c (i + 1)) * X ^ q).natDegree < (langPoly q c i ^ q).natDegree := by
        refine (natDegree_C_mul_X_pow_le _ _).trans_lt ?_
        rw [hpow]; nlinarith
      rw [natDegree_add_eq_left_of_natDegree_lt hlt, hpow]
      refine ⟨fun h0 => ?_, by nlinarith⟩
      have := congrArg natDegree h0
      rw [natDegree_add_eq_left_of_natDegree_lt hlt, hpow, natDegree_zero] at this
      have : q * (langPoly q c i).natDegree ≥ q * q := Nat.mul_le_mul_left _ hdeg
      nlinarith
    · push Not at h'
      rw [langPoly_eq_zero q (by omega) c i h']
      have hj' : j = i + 1 := by
        by_contra hne
        exact hc (h' j (by omega))
      subst hj'
      rw [zero_pow (by omega), zero_add]
      refine ⟨mul_ne_zero (C_ne_zero.2 hc) (pow_ne_zero _ X_ne_zero), ?_⟩
      rw [natDegree_C_mul_X_pow q _ hc]

theorem X_sq_dvd_langPoly {q : ℕ} (hq : 2 ≤ q) (c : ℕ → K) : ∀ i, X ^ 2 ∣ langPoly q c i
  | 0 => (pow_dvd_pow X hq).mul_left _
  | i + 1 => dvd_add (dvd_pow (X_sq_dvd_langPoly hq c i) (by omega))
      ((pow_dvd_pow X hq).mul_left _)

variable [IsAlgClosed K]

/-- A nonzero polynomial divisible by `Y²` takes the value `Y` at some `Y ≠ 0`. -/
theorem exists_ne_zero_eval_eq {P : K[X]} (hP : P ≠ 0) (hdvd : X ^ 2 ∣ P) :
    ∃ y : K, y ≠ 0 ∧ P.eval y = y := by
  obtain ⟨R, rfl⟩ := hdvd
  have hdeg : (X * R - 1 : K[X]).degree ≠ 0 := by
    intro h0
    have hC := eq_C_of_degree_eq_zero h0
    have hc0 : (X * R - 1 : K[X]).coeff 0 = -1 := by simp
    rw [hc0, map_neg, map_one] at hC
    have hXR : X * R = 0 := by linear_combination hC
    rcases mul_eq_zero.1 hXR with h | h
    · exact X_ne_zero h
    · exact hP (by rw [h, mul_zero])
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root _ hdeg
  have hy' : y * R.eval y = 1 := by
    simpa [sub_eq_zero] using hy
  refine ⟨y, left_ne_zero_of_mul_eq_one hy', ?_⟩
  simp only [eval_mul, eval_pow, eval_X]
  linear_combination y * hy'

/-- Artin–Schreier: `μ^q − μ = a` is solvable for `q ≥ 2`. -/
theorem exists_pow_sub_eq {q : ℕ} (hq : 2 ≤ q) (a : K) : ∃ μ : K, μ ^ q - μ = a := by
  have hdeg : (X ^ q - (X + C a) : K[X]).degree = q := by
    rw [degree_sub_eq_left_of_degree_lt] <;> rw [degree_X_pow]
    rw [degree_X_add_C]; exact_mod_cast (by omega : 1 < q)
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root (X ^ q - (X + C a) : K[X])
    (by rw [hdeg]; exact_mod_cast (by omega : q ≠ 0))
  refine ⟨μ, ?_⟩
  have := hμ.eq_zero
  simp only [eval_sub, eval_pow, eval_X, eval_add, eval_C] at this
  linear_combination this

end OneVariable

section Semilinear

variable {K : Type*} [Field K] [IsAlgClosed K] {φ : K →+* K} {q : ℕ}
  {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- One fixed vector: an injective `φ`-semilinear map of a nonzero finite-dimensional space,
`φ(y) = y ^ q`, `q ≥ 2`, has a nonzero fixed vector. -/
theorem exists_fixed_ne_zero (hq : 2 ≤ q) (hφ : ∀ y, φ y = y ^ q) [Nontrivial V]
    (Φ : V →ₛₗ[φ] V) (hΦ : Function.Injective Φ) : ∃ x : V, x ≠ 0 ∧ Φ x = x := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  set w : ℕ → V := fun i => (⇑Φ)^[i] v with hw
  have hex : ∃ k, ¬ LinearIndependent K (fun i : Fin k => w i) := by
    refine ⟨finrank K V + 1, fun h => ?_⟩
    have := h.fintype_card_le_finrank
    simp at this
  classical
  set d := Nat.find hex with hd
  have hnd : ¬ LinearIndependent K (fun i : Fin d => w i) := Nat.find_spec hex
  obtain ⟨m, hm⟩ : ∃ m, d = m + 1 := by
    rcases Nat.exists_eq_succ_of_ne_zero (n := d) (fun h0 => hnd (by
      rw [h0]; exact linearIndependent_empty_type)) with ⟨m, hm⟩
    exact ⟨m, hm⟩
  have hli : LinearIndependent K (fun i : Fin m => w i) :=
    not_not.1 (Nat.find_min hex (by omega : m < d))
  have hsnoc : (fun i : Fin (m + 1) => w i) = Fin.snoc (fun i : Fin m => w i) (w m) := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  rw [hm, hsnoc, linearIndependent_finSnoc] at hnd
  have hmem : w m ∈ Submodule.span K (Set.range fun i : Fin m => w i) := by
    by_contra h; exact hnd ⟨hli, h⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    subst h0
    simp only [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hmem
    exact hv hmem
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hmem
  set c' : ℕ → K := fun i => if h : i < k + 1 then c ⟨i, h⟩ else 0 with hc'
  have hrec : w (k + 1) = ∑ i ∈ Finset.range (k + 1), c' i • w i := by
    rw [← hc, ← Fin.sum_univ_eq_sum_range (fun i => c' i • w i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hc', i.isLt, ↓reduceDIte, Fin.eta]
  have hcne : ∃ j ≤ k, c' j ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : w (k + 1) = 0 := by
      rw [hrec]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [h i (by simpa [Nat.lt_succ_iff] using hi), zero_smul]
    refine hv ((hΦ.iterate (k + 1)) ?_)
    rw [Function.iterate_fixed (map_zero Φ)]
    exact h0
  obtain ⟨hP, -⟩ := langPoly_ne_zero hq c' k hcne
  obtain ⟨Y, hY0, hY⟩ := exists_ne_zero_eval_eq hP (X_sq_dvd_langPoly hq c' k)
  set xs : ℕ → K := fun i => (langPoly q c' i).eval Y with hxs
  have hx0 : xs 0 = φ Y * c' 0 := by
    simp only [hxs, langPoly, eval_mul, eval_C, eval_pow, eval_X, hφ]; ring
  have hxsucc : ∀ i, xs (i + 1) = φ (xs i) + φ Y * c' (i + 1) := by
    intro i; simp only [hxs, langPoly, eval_add, eval_mul, eval_C, eval_pow, eval_X, hφ]; ring
  have hxk : xs k = Y := hY
  set x : V := ∑ i ∈ Finset.range (k + 1), xs i • w i with hx
  refine ⟨x, ?_, ?_⟩
  · intro h0
    have hfin : ∑ i : Fin (k + 1), xs i • w i = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => xs i • w i)]; exact h0
    have := Fintype.linearIndependent_iff.1 hli (fun i => xs i) hfin (Fin.last k)
    simp only [Fin.val_last] at this
    exact hY0 (hxk ▸ this)
  · have hΦw : ∀ i, Φ (w i) = w (i + 1) := fun i => by
      simp [hw, Function.iterate_succ_apply']
    calc Φ x = ∑ i ∈ Finset.range (k + 1), φ (xs i) • w (i + 1) := by
          simp [hx, map_sum, hΦw]
      _ = ∑ i ∈ Finset.range k, φ (xs i) • w (i + 1) + φ Y • w (k + 1) := by
          rw [Finset.sum_range_succ, hxk]
      _ = ∑ i ∈ Finset.range k, φ (xs i) • w (i + 1) +
            φ Y • ∑ i ∈ Finset.range (k + 1), c' i • w i := by rw [← hrec]
      _ = x := by
          rw [hx, Finset.sum_range_succ' (fun i => xs i • w i),
            Finset.sum_range_succ' (fun i => c' i • w i), hx0]
          simp only [hxsucc, add_smul, Finset.sum_add_distrib, smul_add, Finset.smul_sum,
            mul_smul]
          abel

/-- **Lang's theorem, semilinear form.** The fixed vectors of an injective `φ`-semilinear map
of a finite-dimensional space, `φ(y) = y ^ q`, `q ≥ 2`, span the space. -/
theorem span_fixed_eq_top (hq : 2 ≤ q) (hφ : ∀ y, φ y = y ^ q)
    (Φ : V →ₛₗ[φ] V) (hΦ : Function.Injective Φ) :
    Submodule.span K {x | Φ x = x} = ⊤ := by
  by_contra hW
  set W := Submodule.span K {x | Φ x = x} with hWdef
  have hWle : W ≤ W.comap Φ := Submodule.span_le.2 fun x hx => by
    change Φ x ∈ W
    rw [show Φ x = x from hx]
    exact Submodule.subset_span hx
  -- every element of `W` has a preimage in `W`
  have hpre : ∀ y ∈ W, ∃ u ∈ W, Φ u = y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact ⟨x, Submodule.subset_span hx, hx⟩
    | zero => exact ⟨0, W.zero_mem, map_zero Φ⟩
    | add x y _ _ hx hy =>
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨u', hu', rfl⟩ := hy
      exact ⟨u + u', W.add_mem hu hu', map_add Φ u u'⟩
    | smul a x _ hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a (n := q) (by omega)
      exact ⟨b • u, W.smul_mem b hu, by rw [map_smulₛₗ, hφ, hb]⟩
  -- Artin–Schreier: `Φ - 1` maps `W` onto `W`
  have hAS : ∀ y ∈ W, ∃ u ∈ W, Φ u - u = y := by
    intro y hy
    obtain ⟨n, f, g, rfl⟩ := Submodule.mem_span_set'.1 hy
    choose μ hμ using fun i => exists_pow_sub_eq (K := K) hq (f i)
    refine ⟨∑ i, μ i • (g i : V), W.sum_mem fun i _ => W.smul_mem _ (Submodule.subset_span (g i).2),
      ?_⟩
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smulₛₗ, show Φ (g i : V) = g i from (g i).2, ← sub_smul, hφ, hμ]
  have hnt : Nontrivial (V ⧸ W) := Submodule.Quotient.nontrivial_iff.2 hW
  have hinj : Function.Injective (W.mapQ W Φ hWle) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    induction z using Submodule.Quotient.induction_on with
    | H v =>
      rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hz
      obtain ⟨u, hu, huv⟩ := hpre _ hz
      rw [Submodule.Quotient.mk_eq_zero, ← hΦ huv]
      exact hu
  obtain ⟨z, hz0, hz⟩ := exists_fixed_ne_zero hq hφ (W.mapQ W Φ hWle) hinj
  induction z using Submodule.Quotient.induction_on with
  | H v =>
    rw [Submodule.mapQ_apply, Submodule.Quotient.eq] at hz
    obtain ⟨u, hu, huv⟩ := hAS _ hz
    have hfix : Φ (v - u) = v - u := by
      rw [map_sub, sub_eq_sub_iff_sub_eq_sub]; exact huv.symm
    have hvu : v - u ∈ W := Submodule.subset_span hfix
    exact hz0 ((Submodule.Quotient.mk_eq_zero W).2 (by simpa using W.add_mem hvu hu))

/-- **Lang's theorem, semilinear form.** An injective `φ`-semilinear map of a finite-dimensional
space, `φ(y) = y ^ q`, `q ≥ 2`, has a basis of fixed vectors. -/
theorem exists_basis_fixed (hq : 2 ≤ q) (hφ : ∀ y, φ y = y ^ q)
    (Φ : V →ₛₗ[φ] V) (hΦ : Function.Injective Φ) :
    ∃ (s : Set V) (b : Basis s K V), ∀ i, Φ (b i) = b i := by
  obtain ⟨s, hs, hspan, hli⟩ := exists_linearIndependent K {x | Φ x = x}
  refine ⟨s, Basis.mk hli ?_, fun i => ?_⟩
  · rw [Subtype.range_coe, hspan, span_fixed_eq_top hq hφ Φ hΦ]
  · rw [Basis.mk_apply]; exact hs i.2

end Semilinear

section Matrix

variable {K : Type*} [Field K] [IsAlgClosed K] {φ : K →+* K} {q : ℕ}
  {n : Type*} [Fintype n] [DecidableEq n]

/-- The `φ`-semilinear map `x ↦ A φ(x)` of `K^n`. -/
def twistedMap (φ : K →+* K) (A : Matrix n n K) : (n → K) →ₛₗ[φ] (n → K) where
  toFun x := A.mulVec (fun i => φ (x i))
  map_add' x y := by
    rw [← Matrix.mulVec_add]; congr 1; funext i; simp
  map_smul' c x := by
    rw [← Matrix.mulVec_smul]; congr 1; funext i; simp

omit [IsAlgClosed K] [DecidableEq n] in
theorem twistedMap_apply (A : Matrix n n K) (x : n → K) :
    twistedMap φ A x = A.mulVec (fun i => φ (x i)) := rfl

/-- **Lang's theorem for `GL_N`.** If `φ(y) = y ^ q`, `q ≥ 2`, then for every `A ∈ GL_N(K)` there
is `z ∈ GL_N(K)` with `z = A φ(z)`. -/
theorem exists_eq_mul_map (hq : 2 ≤ q) (hφ : ∀ y, φ y = y ^ q) (A : GL n K) :
    ∃ z : GL n K, z.val = A.val * z.val.map φ := by
  have hinj : Function.Injective (twistedMap φ A.val) := by
    intro x y hxy
    rw [twistedMap_apply, twistedMap_apply] at hxy
    have h := congrArg (fun v => (A⁻¹).val.mulVec v) hxy
    simp only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at h
    funext i
    exact φ.injective (congrFun h i)
  obtain ⟨s, b, hb⟩ := exists_basis_fixed hq hφ (twistedMap φ A.val) hinj
  let _ : Fintype s := FiniteDimensional.fintypeBasisIndex b
  have hcard : Fintype.card s = Fintype.card n := by
    rw [← finrank_eq_card_basis b, finrank_fintype_fun_eq_card]
  set b' := b.reindex (Fintype.equivOfCardEq hcard) with hb'
  let _ := (Pi.basisFun K n).invertibleToMatrix b'
  refine ⟨unitOfInvertible ((Pi.basisFun K n).toMatrix b'), ?_⟩
  simp only [unitOfInvertible]
  ext i j
  have hfix : twistedMap φ A.val (b' j) = b' j := by
    rw [hb', Basis.reindex_apply]; exact hb _
  rw [Basis.toMatrix_apply, Pi.basisFun_repr, Matrix.mul_apply]
  conv_lhs => rw [← hfix]
  rw [twistedMap_apply, Matrix.mulVec, dotProduct]
  simp [Basis.toMatrix_apply]

/-- **Lang's theorem for `GL_N`**, in the form `A = g⁻¹ φ(g)`. -/
theorem exists_eq_inv_mul_map (hq : 2 ≤ q) (hφ : ∀ y, φ y = y ^ q) (A : GL n K) :
    ∃ g : GL n K, A.val = (g⁻¹).val * g.val.map φ := by
  obtain ⟨z, hz⟩ := exists_eq_mul_map hq hφ A
  refine ⟨z⁻¹, ?_⟩
  rw [inv_inv, hz, Matrix.mul_assoc, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero φ)
    (map_one φ), Matrix.mul_one]

/-- Every `z ∈ GL_N(K)` is `c g⁻¹` with `c ≠ 0` and `g ∈ SL_N(K)`: take `c` an `N`-th root of
`det z`. -/
theorem exists_eq_smul_inv_sl (z : GL n K) :
    ∃ (c : K) (g : Matrix.SpecialLinearGroup n K), c ≠ 0 ∧
      z.val = c • ((Matrix.SpecialLinearGroup.toGL g)⁻¹).val := by
  have hdet : z.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).1 z.isUnit |>.ne_zero
  obtain ⟨c, hc0, hc⟩ : ∃ c : K, c ≠ 0 ∧ c ^ Fintype.card n = z.val.det := by
    rcases Nat.eq_zero_or_pos (Fintype.card n) with h0 | hpos
    · have : IsEmpty n := Fintype.card_eq_zero_iff.1 h0
      exact ⟨1, one_ne_zero, by rw [h0, pow_zero, Matrix.det_isEmpty]⟩
    · obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq z.val.det hpos
      exact ⟨c, fun h => hdet (by rw [← hc, h, zero_pow hpos.ne']), hc⟩
  let h : Matrix.SpecialLinearGroup n K := ⟨c⁻¹ • z.val, by
    rw [Matrix.det_smul, inv_pow, hc, inv_mul_cancel₀ hdet]⟩
  refine ⟨c, h⁻¹, hc0, ?_⟩
  rw [← map_inv, inv_inv, Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
  change z.val = c • (c⁻¹ • z.val)
  rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]

/-- **Lang's theorem for `GL_N`, with `SL_N`.** If `φ(y) = y ^ q`, `q ≥ 2`, then for every
`A ∈ GL_N(K)` there are `c ≠ 0` and `g ∈ SL_N(K)` such that `z = c g⁻¹` satisfies `z = A φ(z)`. -/
theorem exists_sl_eq_mul_map (hq : 2 ≤ q) (hφ : ∀ y, φ y = y ^ q) (A : GL n K) :
    ∃ (c : K) (g : Matrix.SpecialLinearGroup n K), c ≠ 0 ∧
      c • ((Matrix.SpecialLinearGroup.toGL g)⁻¹).val =
        A.val * (c • ((Matrix.SpecialLinearGroup.toGL g)⁻¹).val).map φ := by
  obtain ⟨z, hz⟩ := exists_eq_mul_map hq hφ A
  obtain ⟨c, g, hc, hzg⟩ := exists_eq_smul_inv_sl z
  exact ⟨c, g, hc, by rw [← hzg]; exact hz⟩

omit [IsAlgClosed K] in
/-- The solutions of `x = A φ(x)` in `GL_N(K)` are `z · GL_N(K)^φ`, for one solution `z`. -/
theorem map_inv_mul_eq_of_eq_mul_map {A z x : GL n K} (hz : z.val = A.val * z.val.map φ)
    (hx : x.val = A.val * x.val.map φ) : (z⁻¹ * x).val.map φ = (z⁻¹ * x).val := by
  have hzi : (z⁻¹).val.map φ = (z⁻¹).val * A.val := by
    have h1 : z.val.map φ * (z⁻¹).val.map φ = 1 := by
      rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero φ) (map_one φ)]
    have h2 : (z⁻¹).val * A.val * z.val.map φ = 1 := by
      rw [Matrix.mul_assoc, ← hz, Units.inv_mul]
    calc (z⁻¹).val.map φ = ((z⁻¹).val * A.val * z.val.map φ) * (z⁻¹).val.map φ := by
          rw [h2, Matrix.one_mul]
      _ = (z⁻¹).val * A.val * (z.val.map φ * (z⁻¹).val.map φ) := by
          simp only [Matrix.mul_assoc]
      _ = (z⁻¹).val * A.val := by rw [h1, Matrix.mul_one]
  rw [Units.val_mul, Matrix.map_mul, hzi, Matrix.mul_assoc, ← hx]

end Matrix

section Frobenius

variable (p : ℕ) [Fact p.Prime] {n : Type*} [Fintype n] [DecidableEq n]

/-- **Lang's theorem for `GL_N(F̄_p)` and `Fr^e`, `e ≥ 1`, with `SL_N`**: for every
`A ∈ GL_N(F̄_p)` there are `c ≠ 0` and `g ∈ SL_N(F̄_p)` such that `z = c g⁻¹` satisfies
`z = A Fr^e(z)`. -/
theorem exists_sl_eq_mul_frobenius {e : ℕ} (he : 1 ≤ e)
    (A : GL n (AlgebraicClosure (ZMod p))) :
    ∃ (c : AlgebraicClosure (ZMod p)) (g : Matrix.SpecialLinearGroup n (AlgebraicClosure (ZMod p))),
      c ≠ 0 ∧ c • ((Matrix.SpecialLinearGroup.toGL g)⁻¹).val =
        A.val * (c • ((Matrix.SpecialLinearGroup.toGL g)⁻¹).val).map
          (iterateFrobenius _ p e) := by
  have hp := (Fact.out : p.Prime).two_le
  have hq : 2 ≤ p ^ e :=
    hp.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < p) he)
  exact exists_sl_eq_mul_map hq (fun y => iterateFrobenius_def p e y) A

/-- **Lang's theorem for `GL_N(F̄_p)` and `Fr^e`, `e ≥ 1`**: `A = g⁻¹ Fr^e(g)`. -/
theorem exists_eq_inv_mul_frobenius {e : ℕ} (he : 1 ≤ e) (A : GL n (AlgebraicClosure (ZMod p))) :
    ∃ g : GL n (AlgebraicClosure (ZMod p)),
      A.val = (g⁻¹).val * g.val.map (iterateFrobenius _ p e) := by
  have hp := (Fact.out : p.Prime).two_le
  have hq : 2 ≤ p ^ e :=
    hp.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < p) he)
  exact exists_eq_inv_mul_map hq (fun y => iterateFrobenius_def p e y) A

end Frobenius

end Cited.Steinberg
