import DiameterSLn.Paper.MonVec
import DiameterSLn.Paper.ProjectiveLinear
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Polynomial equations on `Ad(SL_N)` and their behaviour under field extensions (§6.2)

Polynomial functions on `End(sl_N)` are polynomials in the entries of the matrix in the standard
basis of `sl_N`. The polynomial `pullPoly f` is `f ∘ Ad` as a polynomial in the entries of
`g ∈ SL_N`, with `g⁻¹` replaced by the adjugate.

## Main results

* `Matrix.eval_eq_zero_of_forall_sl`: a polynomial over an algebraically closed field `E` vanishing
  on `SL_N(E)` vanishes on `SL_N(E')` for every extension field `E'`.
* `MvPolynomial.exists_decomp`: a polynomial over `E'` is an `E'`-combination, with coefficients
  linearly independent over `E`, of polynomials over `E` of no larger degree.
* `Matrix.adIdeal`, `Matrix.hilbertFn`: the space `I(PGL_N(L))_{≤B}` (in coefficient form) and the
  affine Hilbert function `HF(B)`, its codimension in `P_B ⊗ L`.
* `Matrix.adIdeal_eq_span_map`: Lemma 6.5 (`lem:fieldindep`),
  `I(PGL_N(E'))_{≤B} = I(PGL_N(E))_{≤B} ⊗_E E'` for `E` algebraically closed; and
  `Matrix.hilbertFn_map`, `Matrix.hilbertFn_eq_of_charP`: `HF(B)` does not depend on the field.
-/

open MvPolynomial Matrix

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (o : ι)

/-- The generic matrix `Ad` with `g⁻¹` replaced by the adjugate. -/
noncomputable def adPoly (K : Type*) [CommRing K] :
    Matrix (SlIndex o) (SlIndex o) (MvPolynomial (ι × ι) K) :=
  adMat o (Matrix.mvPolynomialX ι ι K) (Matrix.mvPolynomialX ι ι K).adjugate

/-- `f ∘ Ad` as a polynomial in the entries of `g`. -/
noncomputable def pullPoly {K : Type*} [CommRing K] (f : MvPolynomial (SlIndex o × SlIndex o) K) :
    MvPolynomial (ι × ι) K :=
  bind₁ (fun c => adPoly o K c.1 c.2) f

/-- The entries of a matrix, as a point of affine space. -/
def entries {K : Type*} (g : Matrix ι ι K) : ι × ι → K := fun c => g c.1 c.2

theorem map_adPoly {K K' : Type*} [CommRing K] [CommRing K'] (ψ : K →+* K')
    (g : Matrix ι ι K') :
    (adPoly o K).map (eval₂Hom ψ (entries g)) = adMat o g g.adjugate := by
  have h1 : (Matrix.mvPolynomialX ι ι K).map (eval₂Hom ψ (entries g)) = g := by
    ext a b
    simp [Matrix.mvPolynomialX, entries]
  have h2 : (Matrix.mvPolynomialX ι ι K).adjugate.map (eval₂Hom ψ (entries g)) = g.adjugate := by
    have := (eval₂Hom ψ (entries g)).map_adjugate (Matrix.mvPolynomialX ι ι K)
    rw [RingHom.mapMatrix_apply] at this
    rw [this, RingHom.mapMatrix_apply, h1]
  rw [adPoly, adMat_map, h1, h2]

/-- `f ∘ Ad`, evaluated at the entries of `g`. -/
theorem eval₂_pullPoly {K K' : Type*} [CommRing K] [CommRing K'] (ψ : K →+* K')
    (f : MvPolynomial (SlIndex o × SlIndex o) K) (g : Matrix ι ι K') :
    eval₂ ψ (entries g) (pullPoly o f) = eval₂ ψ (fun c => adMat o g g.adjugate c.1 c.2) f := by
  rw [pullPoly]
  refine (eval₂Hom_bind₁ ψ (entries g) _ f).trans ?_
  have h : (fun i : SlIndex o × SlIndex o => (eval₂Hom ψ (entries g))
      (adPoly o K i.1 i.2)) = fun c => adMat o g g.adjugate c.1 c.2 := by
    ext c
    rw [← map_adPoly o ψ g]
    rfl
  rw [h]
  rfl

theorem eval_pullPoly {K : Type*} [CommRing K] (f : MvPolynomial (SlIndex o × SlIndex o) K)
    (g : Matrix ι ι K) :
    eval (entries g) (pullPoly o f) = eval (fun c => adMat o g g.adjugate c.1 c.2) f :=
  eval₂_pullPoly o (RingHom.id K) f g

/-- The determinant minus one, a polynomial in the entries of a matrix. -/
noncomputable def detSubOne (K : Type*) [CommRing K] : MvPolynomial (ι × ι) K :=
  (Matrix.mvPolynomialX ι ι K).det - 1

theorem eval₂_detSubOne {K K' : Type*} [CommRing K] [CommRing K'] (ψ : K →+* K')
    (g : Matrix ι ι K') : eval₂ ψ (entries g) (detSubOne (ι := ι) K) = g.det - 1 := by
  have h1 : (eval₂Hom ψ (entries g)).mapMatrix (Matrix.mvPolynomialX ι ι K) = g := by
    ext a b
    simp [Matrix.mvPolynomialX, entries]
  rw [detSubOne]
  change eval₂Hom ψ (entries g) _ = _
  rw [map_sub, map_one, RingHom.map_det, h1]

/-- **Density of rational points**: a polynomial over an algebraically closed field `E` which
vanishes on `SL_N(E)` vanishes on `SL_N(E')` for every field `E'` containing `E`. -/
theorem eval_eq_zero_of_forall_sl {E E' : Type*} [Field E] [IsAlgClosed E] [Field E']
    (P : MvPolynomial (ι × ι) E)
    (hP : ∀ g : SpecialLinearGroup ι E, eval (entries g.val) P = 0) (ψ : E →+* E')
    (g' : SpecialLinearGroup ι E') : eval (entries g'.val) (MvPolynomial.map ψ P) = 0 := by
  have hmem : P ∈ vanishingIdeal E (zeroLocus E (Ideal.span {detSubOne (ι := ι) E})) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    have hd : aeval x (detSubOne (ι := ι) E) = 0 :=
      mem_zeroLocus_iff.1 hx _ (Ideal.subset_span rfl)
    set g : Matrix ι ι E := Matrix.of fun i j => x (i, j) with hg
    have hgx : entries g = x := by ext c; rfl
    have hdet : g.det = 1 := by
      have := eval₂_detSubOne (RingHom.id E) g
      rw [hgx] at this
      rw [aeval_def, show algebraMap E E = RingHom.id E from rfl] at hd
      rw [hd] at this
      exact (sub_eq_zero.1 this.symm)
    have := hP ⟨g, hdet⟩
    rw [aeval_eq_eval]
    simpa [hgx] using this
  rw [vanishingIdeal_zeroLocus_eq_radical] at hmem
  obtain ⟨m, hm⟩ := hmem
  obtain ⟨Q, hQ⟩ := Ideal.mem_span_singleton'.1 hm
  have h1 : (eval (entries g'.val) (MvPolynomial.map ψ P)) ^ m = 0 := by
    rw [← map_pow, ← map_pow, ← hQ, map_mul, map_mul]
    have : eval (entries g'.val) (MvPolynomial.map ψ (detSubOne (ι := ι) E)) = 0 := by
      rw [MvPolynomial.eval_map, eval₂_detSubOne, g'.2, sub_self]
    rw [this, mul_zero]
  exact pow_eq_zero_iff'.1 h1 |>.1

end Matrix

namespace MvPolynomial

variable {σ : Type*} {E E' : Type*} [Field E] [Field E'] (ψ : E →+* E')

/-- A polynomial over `E'` is an `E'`-combination of polynomials over `E` with coefficients
`b k ∈ E'` which are linearly independent over `E`, and which have no new monomials. -/
theorem exists_decomp (f : MvPolynomial σ E') :
    ∃ (r : ℕ) (b : Fin r → E') (g : Fin r → MvPolynomial σ E),
      (∀ c : Fin r → E, ∑ k, ψ (c k) * b k = 0 → ∀ k, c k = 0) ∧
      f = ∑ k, C (b k) * MvPolynomial.map ψ (g k) ∧
      ∀ k, ∀ m ∈ (g k).support, m ∈ f.support := by
  classical
  let _ : Algebra E E' := ψ.toAlgebra
  let V : Submodule E E' := Submodule.span E (f.coeff '' (f.support : Set (σ →₀ ℕ)))
  have hV : Module.Finite E V := by
    refine Module.Finite.span_of_finite E ?_
    exact (f.support.finite_toSet).image _
  have hmem : ∀ m, f.coeff m ∈ V := by
    intro m
    by_cases hm : m ∈ f.support
    · exact Submodule.subset_span ⟨m, hm, rfl⟩
    · rw [notMem_support_iff.1 hm]
      exact V.zero_mem
  let bV := Module.finBasis E V
  let a : (σ →₀ ℕ) → Fin (Module.finrank E V) → E := fun m k => bV.repr ⟨f.coeff m, hmem m⟩ k
  refine ⟨Module.finrank E V, fun k => (bV k : E'),
    fun k => ∑ m ∈ f.support, monomial m (a m k), ?_, ?_, ?_⟩
  · intro c hc k
    have hli : LinearIndependent E (fun k => (bV k : E')) :=
      (bV.linearIndependent).map' V.subtype (Submodule.ker_subtype V)
    rw [Fintype.linearIndependent_iff] at hli
    exact hli c (by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hc) k
  · ext m
    have hg : ∀ k, (∑ m' ∈ f.support, monomial m' (a m' k)).coeff m =
        if m ∈ f.support then a m k else 0 := by
      intro k
      simp only [coeff_sum, coeff_monomial]
      rw [Finset.sum_ite_eq']
    simp only [coeff_sum, coeff_C_mul, MvPolynomial.coeff_map, hg]
    by_cases hm : m ∈ f.support
    · simp only [hm, ite_true]
      have := congrArg (fun x : V => (x : E')) (bV.sum_repr ⟨f.coeff m, hmem m⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def,
        RingHom.algebraMap_toAlgebra] at this
      rw [Finset.sum_congr rfl fun k _ => mul_comm (bV k : E') _]
      exact this.symm
    · simp [hm, notMem_support_iff.1 hm]
  · intro k m hm
    obtain ⟨m', hm', hmm⟩ := Finset.mem_biUnion.1 (support_sum hm)
    have := support_monomial_subset hmm
    simp only [Finset.mem_singleton] at this
    rwa [this]

end MvPolynomial

/-- A vector over `E'` is an `E'`-combination, with coefficients linearly independent over `E`,
of vectors over `E`. -/
theorem exists_decomp_fun {α : Type*} {E E' : Type*} [Field E] [Field E'] [Finite α]
    (ψ : E →+* E') (v : α → E') :
    ∃ (r : ℕ) (b : Fin r → E') (w : Fin r → α → E),
      (∀ c : Fin r → E, ∑ k, ψ (c k) * b k = 0 → ∀ k, c k = 0) ∧
      v = ∑ k, b k • (fun a => ψ (w k a)) := by
  let _ : Algebra E E' := ψ.toAlgebra
  let V : Submodule E E' := Submodule.span E (Set.range v)
  have hV : Module.Finite E V := Module.Finite.span_of_finite E (Set.finite_range v)
  have hmem : ∀ a, v a ∈ V := fun a => Submodule.subset_span ⟨a, rfl⟩
  let bV := Module.finBasis E V
  refine ⟨Module.finrank E V, fun k => (bV k : E'), fun k a => bV.repr ⟨v a, hmem a⟩ k, ?_, ?_⟩
  · intro c hc k
    have hli : LinearIndependent E (fun k => (bV k : E')) :=
      (bV.linearIndependent).map' V.subtype (Submodule.ker_subtype V)
    rw [Fintype.linearIndependent_iff] at hli
    exact hli c (by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hc) k
  · ext a
    have := congrArg (fun x : V => (x : E')) (bV.sum_repr ⟨v a, hmem a⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def,
      RingHom.algebraMap_toAlgebra] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun k _ => mul_comm (bV k : E') _]
    exact this.symm

theorem MvPolynomial.totalDegree_le_of_support_subset' {σ R R' : Type*} [CommSemiring R]
    [CommSemiring R'] {p : MvPolynomial σ R} {q : MvPolynomial σ R'} (h : p.support ⊆ q.support) :
    p.totalDegree ≤ q.totalDegree :=
  Finset.sup_mono h

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (o : ι)

/-- The point of `End(sl_N)` given by `Ad(g)`, in the standard basis of `sl_N`. -/
noncomputable def adPoint {K : Type*} [Field K] (g : SpecialLinearGroup ι K) :
    SlIndex o × SlIndex o → K :=
  fun c => adMat o g.val (g⁻¹).val c.1 c.2

theorem adPoint_eq {K : Type*} [Field K] (g : SpecialLinearGroup ι K) :
    adPoint o g = fun c => adMat o g.val g.val.adjugate c.1 c.2 := by
  funext c
  unfold adPoint
  rw [SpecialLinearGroup.coe_inv]

theorem adPoint_map {K K' : Type*} [Field K] [Field K'] (ψ : K →+* K')
    (g : SpecialLinearGroup ι K) :
    adPoint o (SpecialLinearGroup.map ψ g) = fun c => ψ (adPoint o g c) := by
  funext c
  rw [adPoint_eq, adPoint_eq]
  have h1 := congrFun (congrFun (adMat_map ψ o g.val g.val.adjugate) c.1) c.2
  rw [Matrix.map_apply] at h1
  have h2 := RingHom.map_adjugate ψ g.val
  rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at h2
  change adMat o (g.val.map ψ) (g.val.map ψ).adjugate c.1 c.2 = _
  rw [← h2, h1]

theorem adPoint_eq_adSL {K : Type*} [Field K] (g : SpecialLinearGroup ι K) :
    adPoint o g = fun c => (adSL o g).val c.1 c.2 := by
  funext c
  rw [coe_adSL]
  rfl

/-- The condition (F2′) on a subgroup `H ≤ SL_N(K)`: every polynomial of degree at most `B` in the
entries of `End(sl_N)` which vanishes on `Ad(H)` vanishes on `PGL_N(K) = Ad(SL_N(K))`. -/
def IsPolyAdDense (B : ℕ) {K : Type*} [Field K] (H : Subgroup (SpecialLinearGroup ι K)) : Prop :=
  ∀ f : MvPolynomial (SlIndex o × SlIndex o) K, f.totalDegree ≤ B →
    (∀ g ∈ H, eval (adPoint o g) f = 0) → ∀ g : SpecialLinearGroup ι K, eval (adPoint o g) f = 0

/-- **Condition (F2′) does not depend on the field**: for an extension `ψ : E → E'` of an
algebraically closed field `E`. -/
theorem isPolyAdDense_map_iff {E E' : Type*} [Field E] [IsAlgClosed E] [Field E']
    (ψ : E →+* E') (B : ℕ) (H : Subgroup (SpecialLinearGroup ι E)) :
    IsPolyAdDense o B (H.map (SpecialLinearGroup.map ψ)) ↔ IsPolyAdDense o B H := by
  constructor
  · intro h f hf hH g
    have hdeg : (MvPolynomial.map ψ f).totalDegree ≤ B :=
      (totalDegree_le_of_support_subset' (MvPolynomial.support_map_subset ψ f)).trans hf
    have key : ∀ g : SpecialLinearGroup ι E, eval (adPoint o (SpecialLinearGroup.map ψ g))
        (MvPolynomial.map ψ f) = ψ (eval (adPoint o g) f) := fun g => by
      rw [adPoint_map, MvPolynomial.eval_map]
      exact (MvPolynomial.hom_eval₂ f (RingHom.id E) ψ (adPoint o g)).symm.trans (by simp)
    have := h (MvPolynomial.map ψ f) hdeg (fun g' ⟨g, hg, hg'⟩ => by
      rw [← hg', key, hH g hg, map_zero]) (SpecialLinearGroup.map ψ g)
    rw [key] at this
    exact (map_eq_zero ψ).1 this
  · intro h f hf hH g'
    obtain ⟨r, b, gk, hind, hf_eq, hsupp⟩ := exists_decomp ψ f
    have hdeg : ∀ k, (gk k).totalDegree ≤ B := fun k =>
      (totalDegree_le_of_support_subset' (hsupp k)).trans hf
    have hev : ∀ (g : SpecialLinearGroup ι E), eval (adPoint o (SpecialLinearGroup.map ψ g)) f =
        ∑ k, ψ (eval (adPoint o g) (gk k)) * b k := fun g => by
      rw [hf_eq]
      simp only [map_sum, map_mul, eval_C, MvPolynomial.eval_map, adPoint_map]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_comm]
      congr 1
      exact (MvPolynomial.hom_eval₂ (gk k) (RingHom.id E) ψ (adPoint o g)).symm.trans (by simp)
    have hzero : ∀ k, ∀ g ∈ H, eval (adPoint o g) (gk k) = 0 := fun k g hg => by
      have := hH _ ⟨g, hg, rfl⟩
      rw [hev g] at this
      exact hind _ this k
    have hall : ∀ k, ∀ g : SpecialLinearGroup ι E, eval (adPoint o g) (gk k) = 0 := fun k =>
      h (gk k) (hdeg k) (hzero k)
    have hpull : ∀ k, ∀ g' : SpecialLinearGroup ι E', eval₂ ψ (adPoint o g') (gk k) = 0 := by
      intro k g'
      have hP : ∀ g : SpecialLinearGroup ι E, eval (entries g.val) (pullPoly o (gk k)) = 0 :=
        fun g => by rw [eval_pullPoly, ← adPoint_eq]; exact hall k g
      have := eval_eq_zero_of_forall_sl (pullPoly o (gk k)) hP ψ g'
      rwa [MvPolynomial.eval_map, eval₂_pullPoly, ← adPoint_eq] at this
    rw [hf_eq]
    simp only [map_sum, map_mul, eval_C, MvPolynomial.eval_map, hpull, mul_zero,
      Finset.sum_const_zero]

section FieldIndep

/-- The space `I(PGL_N(L))_{≤B}` of polynomials of degree at most `B` on `End(sl_N)` vanishing on
`PGL_N(L) = Ad(SL_N(L))`, in coefficient form: the vector `v` stands for the polynomial
`polyOf v = ∑ v_μ μ` (see `mem_adIdeal_iff`). -/
def adIdeal (L : Type*) [Field L] (B : ℕ) : Submodule L (Mon (SlIndex o × SlIndex o) B → L) where
  carrier := {v | ∀ g : SpecialLinearGroup ι L, v ⬝ᵥ monVec _ B (adPoint o g) = 0}
  add_mem' {v w} hv hw g := by rw [add_dotProduct, hv g, hw g, add_zero]
  zero_mem' g := zero_dotProduct _
  smul_mem' a v hv g := by rw [smul_dotProduct, hv g, smul_zero]

theorem mem_adIdeal_iff {L : Type*} [Field L] {B : ℕ} (v : Mon (SlIndex o × SlIndex o) B → L) :
    v ∈ adIdeal o L B ↔ ∀ g : SpecialLinearGroup ι L, eval (adPoint o g) (polyOf _ B v) = 0 := by
  simp only [eval_polyOf]
  rfl

/-- The affine Hilbert function `HF(B)` of `PGL_N ⊆ End(sl_N)` over `L`: the codimension of
`I(PGL_N(L))_{≤B}` in the space `P_B ⊗ L` of polynomials of degree at most `B`, whose dimension is
the number of monomials of degree at most `B` (§6.2, before Lemma 6.5). -/
noncomputable def hilbertFn (L : Type*) [Field L] (B : ℕ) : ℕ :=
  Nat.card (Mon (SlIndex o × SlIndex o) B) - Module.finrank L (adIdeal o L B)

theorem monVec_adPoint_map {K K' : Type*} [Field K] [Field K'] (ψ : K →+* K') (B : ℕ)
    (g : SpecialLinearGroup ι K) :
    monVec _ B (adPoint o (SpecialLinearGroup.map ψ g)) =
      fun e => ψ (monVec _ B (adPoint o g) e) := by
  rw [adPoint_map, monVec_map]

/-- Second half of the proof of Lemma 6.5: a polynomial over an algebraically closed field `E`
vanishing on `PGL_N(E)` vanishes on `PGL_N(E')` (Nullstellensatz, `eval_eq_zero_of_forall_sl`). -/
theorem map_mem_adIdeal {E E' : Type*} [Field E] [IsAlgClosed E] [Field E'] (ψ : E →+* E')
    {B : ℕ} {v : Mon (SlIndex o × SlIndex o) B → E} (hv : v ∈ adIdeal o E B) :
    (fun e => ψ (v e)) ∈ adIdeal o E' B := by
  intro g'
  have hP : ∀ g : SpecialLinearGroup ι E,
      eval (entries g.val) (pullPoly o (polyOf _ B v)) = 0 := fun g => by
    rw [eval_pullPoly, ← adPoint_eq, eval_polyOf]
    exact hv g
  have := eval_eq_zero_of_forall_sl (pullPoly o (polyOf _ B v)) hP ψ g'
  rwa [MvPolynomial.eval_map, eval₂_pullPoly, ← adPoint_eq, eval₂_polyOf] at this

/-- **Lemma 6.5** (`lem:fieldindep`). For an algebraically closed field `E` and a field extension
`ψ : E → E'`, `I(PGL_N(E'))_{≤B} = I(PGL_N(E))_{≤B} ⊗_E E'`: the polynomials of degree at most `B`
over `E'` vanishing on `PGL_N(E')` are the `E'`-combinations of those over `E` vanishing on
`PGL_N(E)`. (The paper takes `E = F̄_p` and `E' = F̄`.) -/
theorem adIdeal_eq_span_map {E E' : Type*} [Field E] [IsAlgClosed E] [Field E'] (ψ : E →+* E')
    (B : ℕ) :
    adIdeal o E' B =
      Submodule.span E' ((fun v e => ψ (v e)) '' (adIdeal o E B : Set (Mon _ B → E))) := by
  refine le_antisymm (fun v hv => ?_) (Submodule.span_le.2 ?_)
  · -- write `P = ∑ b_k f_k` with `(b_k)` linearly independent over `E`
    obtain ⟨r, b, w, hind, rfl⟩ := exists_decomp_fun ψ v
    -- `P` vanishes on `PGL_N(E)`, and the `f_k` take values in `E` there
    have hw : ∀ k, w k ∈ adIdeal o E B := fun k g => by
      have h := hv (SpecialLinearGroup.map ψ g)
      rw [monVec_adPoint_map] at h
      refine hind (fun k => w k ⬝ᵥ monVec _ B (adPoint o g)) ?_ k
      rw [← h]
      simp only [dotProduct, map_sum, map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨w k, hw k, rfl⟩)
  · rintro _ ⟨v, hv, rfl⟩
    exact map_mem_adIdeal o ψ hv

/-- The `E'`-span of the image of an `E`-subspace of `E ^ α` has the same dimension. -/
theorem finrank_span_map_eq {α : Type*} [Finite α] {E E' : Type*} [Field E] [Field E']
    (ψ : E →+* E') (W : Submodule E (α → E)) :
    Module.finrank E' (Submodule.span E' ((fun v a => ψ (v a)) '' (W : Set (α → E)))) =
      Module.finrank E W := by
  let _ : Algebra E E' := ψ.toAlgebra
  let bW := Module.finBasis E W
  let u : Fin (Module.finrank E W) → α → E' := fun k a => ψ ((bW k : α → E) a)
  have hspan : Submodule.span E' ((fun v a => ψ (v a)) '' (W : Set (α → E))) =
      Submodule.span E' (Set.range u) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨v, hv, rfl⟩
      have h := congrArg (fun x : W => (x : α → E)) (bW.sum_repr ⟨v, hv⟩)
      have : (fun a => ψ (v a)) = ∑ k, ψ (bW.repr ⟨v, hv⟩ k) • u k := by
        ext a
        have ha := congrFun h a
        simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul] at ha ⊢
        rw [← ha, map_sum]
        simp only [map_mul, u]
      change (fun a => ψ (v a)) ∈ _
      rw [this]
      exact Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · rintro _ ⟨k, rfl⟩
      exact ⟨bW k, (bW k).2, rfl⟩
  have hli : LinearIndependent E (fun k => (bW k : α → E)) :=
    (bW.linearIndependent).map' W.subtype (Submodule.ker_subtype W)
  have hli' : LinearIndependent E' u :=
    (linearIndependent_algebraMap_comp_iff (R := E) (S := E')).2 hli
  rw [hspan, finrank_span_eq_card hli', Fintype.card_fin]

/-- **Lemma 6.5** (`lem:fieldindep`), second part: `HF(B)` over an algebraically closed field `E`
and over any extension field of `E` agree. -/
theorem hilbertFn_map {E E' : Type*} [Field E] [IsAlgClosed E] [Field E'] (ψ : E →+* E')
    (B : ℕ) : hilbertFn o E' B = hilbertFn o E B := by
  rw [hilbertFn, hilbertFn, adIdeal_eq_span_map o ψ, finrank_span_map_eq]

/-- **Lemma 6.5** (`lem:fieldindep`), in the form of the paper: `HF(B)` is the same over every
field of characteristic `p`, namely the value over `F̄_p`. -/
theorem hilbertFn_eq_of_charP (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p] (B : ℕ) :
    hilbertFn o (AlgebraicClosure F) B = hilbertFn o (AlgebraicClosure (ZMod p)) B := by
  let _ : Algebra (ZMod p) (AlgebraicClosure F) := ZMod.algebra _ p
  exact hilbertFn_map o (IsAlgClosed.lift (M := AlgebraicClosure F) (R := ZMod p)
    (S := AlgebraicClosure (ZMod p))).toRingHom B

end FieldIndep

end Matrix
