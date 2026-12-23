import DiameterSLn.Paper.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs

/-!
# Escaping into general position (§2)

The escape lemmas, for an arbitrary group `G` and an arbitrary field `K`.

## Main results

* `span_image_pow_eq_invariantSpan`: the spanning lemma (Lemma 2.1, `lem:spanning`).
* `exists_mem_pow_dual_ne_zero`: escape from a hyperplane (Lemma 2.2, `lem:escape`).
* `exists_mem_pow_eval_ne_zero`: escape from a hypersurface (Lemma 2.3, `lem:escapepoly`).
* `exists_forall_mem_pow_eval_ne_zero`: escape for tuples (Lemma 2.4, `lem:escapeslots`).
-/

open scoped Pointwise
open Module

section Spanning

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- The smallest subspace containing `v` which is invariant under the set `S` of
endomorphisms. -/
def invariantSpan (S : Set (End K M)) (v : M) : Submodule K M :=
  sInf {N | v ∈ N ∧ ∀ σ ∈ S, N ≤ N.comap σ}

/-- The span of the vectors `g v`, where `g` is a product of `k` elements of `S`. -/
def wordSpan (S : Set (End K M)) (v : M) (k : ℕ) : Submodule K M :=
  Submodule.span K ((fun g : End K M => g v) '' (S ^ k))

theorem mem_invariantSpan_self (S : Set (End K M)) (v : M) : v ∈ invariantSpan S v :=
  Submodule.mem_sInf.2 fun _ hN => hN.1

theorem invariantSpan_le_comap {S : Set (End K M)} {v : M} {σ : End K M} (hσ : σ ∈ S) :
    invariantSpan S v ≤ (invariantSpan S v).comap σ := by
  intro x hx
  exact Submodule.mem_sInf.2 fun N hN => hN.2 σ hσ (Submodule.mem_sInf.1 hx N hN)

theorem invariantSpan_le {S : Set (End K M)} {v : M} {N : Submodule K M} (hv : v ∈ N)
    (hN : ∀ σ ∈ S, N ≤ N.comap σ) : invariantSpan S v ≤ N :=
  sInf_le ⟨hv, hN⟩

theorem apply_mem_invariantSpan {S : Set (End K M)} (v : M) {k : ℕ} {g : End K M}
    (hg : g ∈ S ^ k) : g v ∈ invariantSpan S v := by
  induction k generalizing g with
  | zero =>
    obtain rfl : g = 1 := by simpa using hg
    exact mem_invariantSpan_self S v
  | succ k ih =>
    rw [pow_succ'] at hg
    obtain ⟨σ, hσ, g', hg', rfl⟩ := Set.mem_mul.1 hg
    exact invariantSpan_le_comap hσ (ih hg')

theorem wordSpan_le (S : Set (End K M)) (v : M) (k : ℕ) :
    wordSpan S v k ≤ invariantSpan S v := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨g, hg, rfl⟩
  exact apply_mem_invariantSpan v hg

theorem wordSpan_mono {S : Set (End K M)} (h1 : 1 ∈ S) (v : M) : Monotone (wordSpan S v) :=
  fun _ _ h => Submodule.span_mono (Set.image_mono (Set.pow_subset_pow_right h1 h))

theorem wordSpan_le_comap_succ {S : Set (End K M)} {v : M} {σ : End K M} (hσ : σ ∈ S) (k : ℕ) :
    wordSpan S v k ≤ (wordSpan S v (k + 1)).comap σ := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨g, hg, rfl⟩
  exact Submodule.subset_span ⟨σ * g, by rw [pow_succ']; exact Set.mul_mem_mul hσ hg, rfl⟩

/-- When the chain of the `wordSpan`s stops, it has reached the invariant subspace. -/
theorem wordSpan_eq_of_succ {S : Set (End K M)} (h1 : 1 ∈ S) {v : M} {k : ℕ}
    (h : wordSpan S v (k + 1) = wordSpan S v k) : wordSpan S v k = invariantSpan S v := by
  refine le_antisymm (wordSpan_le S v k) (invariantSpan_le ?_ fun σ hσ => ?_)
  · exact Submodule.subset_span ⟨1, Set.one_mem_pow h1, rfl⟩
  · exact (wordSpan_le_comap_succ hσ k).trans (by rw [h])

/-- **Lemma 2.1** (`lem:spanning`). Let `S` be a set of endomorphisms of a finite-dimensional
vector space `M` containing `1`, let `v ≠ 0`, and let `M_v` be the smallest `S`-invariant
subspace containing `v`, of dimension `d`. Then the vectors `g v` with `g ∈ S ^ (d - 1)`
span `M_v`. -/
theorem span_image_pow_eq_invariantSpan [FiniteDimensional K M] {S : Set (End K M)}
    (h1 : 1 ∈ S) {v : M} (hv : v ≠ 0) :
    Submodule.span K ((fun g : End K M => g v) '' (S ^ (finrank K (invariantSpan S v) - 1))) =
      invariantSpan S v := by
  have key : ∀ k, wordSpan S v k = invariantSpan S v ∨ k + 1 ≤ finrank K (wordSpan S v k) := by
    intro k
    induction k with
    | zero =>
      right
      refine Nat.one_le_iff_ne_zero.2 fun h0 => hv ?_
      rw [Submodule.finrank_eq_zero] at h0
      have : v ∈ wordSpan S v 0 := Submodule.subset_span ⟨1, by simp, rfl⟩
      simpa [h0] using this
    | succ k ih =>
      by_cases h : wordSpan S v (k + 1) = wordSpan S v k
      · left
        rw [h]
        exact wordSpan_eq_of_succ h1 h
      · have hle : wordSpan S v k ≤ wordSpan S v (k + 1) := wordSpan_mono h1 v (Nat.le_succ k)
        rcases ih with ih | ih
        · exact absurd (le_antisymm ((wordSpan_le S v _).trans ih.ge) hle) h
        · right
          have : finrank K (wordSpan S v k) < finrank K (wordSpan S v (k + 1)) :=
            Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle (Ne.symm h))
          omega
  rcases key (finrank K (invariantSpan S v) - 1) with h | h
  · exact h
  · exact Submodule.eq_of_le_of_finrank_le (wordSpan_le S v _)
      (by rw [wordSpan] at h; omega)

end Spanning

section Linear

variable {K G M : Type*} [Field K] [Group G] [AddCommGroup M] [Module K M]
  [FiniteDimensional K M]

/-- **Lemma 2.2** (`lem:escape`), escape from a hyperplane. Let `M` be a finite-dimensional
`K[G]`-module, `v ∈ M`, and `φ` a linear functional with `φ (y v) ≠ 0` for some `y ∈ G`. If the
symmetric set `A` generates `G`, then `φ (x v) ≠ 0` for some `x ∈ A ^ m` with
`m < dim ⟨G v⟩ ≤ dim M`. -/
theorem exists_mem_pow_dual_ne_zero (ρ : Representation K G M) {A : Set G} (hA : IsSymmGen A)
    (v : M) (φ : Dual K M) {y : G} (hy : φ (ρ y v) ≠ 0) :
    ∃ m < finrank K (Submodule.span K (Set.range fun g => ρ g v)),
      (∃ x ∈ A ^ m, φ (ρ x v) ≠ 0) ∧
      finrank K (Submodule.span K (Set.range fun g => ρ g v)) ≤ finrank K M := by
  have hv : v ≠ 0 := by
    rintro rfl
    simp at hy
  set S : Set (End K M) := ρ '' A with hS
  have h1 : (1 : End K M) ∈ S := ⟨1, hA.one_mem, map_one ρ⟩
  have hpow : ∀ k, S ^ k = ρ '' (A ^ k) := fun k => (Set.image_pow ρ A k).symm
  have hle : invariantSpan S v ≤ Submodule.span K (Set.range fun g => ρ g v) := by
    refine invariantSpan_le (Submodule.subset_span ⟨1, by simp⟩) ?_
    rintro _ ⟨a, -, rfl⟩
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g, rfl⟩
    exact Submodule.subset_span ⟨a * g, by simp⟩
  have hyv : ρ y v ∈ invariantSpan S v := by
    obtain ⟨k, hk⟩ := hA.exists_mem_pow y
    exact apply_mem_invariantSpan v (k := k) (by rw [hpow]; exact ⟨y, hk, rfl⟩)
  have hpos : 0 < finrank K (invariantSpan S v) :=
    Nat.pos_of_ne_zero fun h0 => hv <| by
      simpa [Submodule.finrank_eq_zero.1 h0] using mem_invariantSpan_self S v
  refine ⟨finrank K (invariantSpan S v) - 1, ?_, ?_, Submodule.finrank_le _⟩
  · have := Submodule.finrank_mono hle
    omega
  · by_contra! hcon
    refine hy ?_
    have : invariantSpan S v ≤ LinearMap.ker φ := by
      rw [← span_image_pow_eq_invariantSpan h1 hv, hpow]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact hcon x hx
    exact this hyv

end Linear

section Polynomial

open MvPolynomial

variable {K ι : Type*} [Field K] [Fintype ι]

/-- Linear substitution in formal polynomials: `(linSubst B f)(Y) = f (B Y)`. -/
noncomputable def linSubst (B : Matrix ι ι K) : MvPolynomial ι K →ₐ[K] MvPolynomial ι K :=
  aeval fun i => ∑ j, C (B i j) * X j

theorem linSubst_X (B : Matrix ι ι K) (i : ι) :
    linSubst B (X i) = ∑ j, C (B i j) * X j := by
  simp [linSubst]

theorem eval_linSubst (B : Matrix ι ι K) (f : MvPolynomial ι K) (c : ι → K) :
    eval c (linSubst B f) = eval (B.mulVec c) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [linSubst]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, linSubst_X, Matrix.mulVec, dotProduct]

theorem linSubst_one [DecidableEq ι] : linSubst (1 : Matrix ι ι K) = AlgHom.id K _ := by
  ext i : 1
  simp [linSubst_X, Matrix.one_apply, ite_mul]

theorem linSubst_comp (B C' : Matrix ι ι K) :
    (linSubst B).comp (linSubst C') = linSubst (C' * B) := by
  ext i : 1
  simp only [AlgHom.comp_apply, linSubst_X, map_sum, map_mul, Matrix.mul_apply, Finset.mul_sum,
    Finset.sum_mul, algHom_C, MvPolynomial.algebraMap_eq]
  rw [Finset.sum_comm]
  simp [mul_assoc]

theorem totalDegree_linSubst_le (B : Matrix ι ι K) (f : MvPolynomial ι K) :
    (linSubst B f).totalDegree ≤ f.totalDegree := by
  have hlin : ∀ i, (∑ j, C (B i j) * X j : MvPolynomial ι K).totalDegree ≤ 1 := fun i =>
    totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans (by simp)
  rw [linSubst, aeval_def, eval₂_eq']
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (hlin i))).trans ?_
  simpa [Finsupp.sum_fintype] using le_totalDegree hd

/-- `dim P_D ≤ (|ι| + 1) ^ D`: a monomial of degree at most `D` is given by `D` choices among
the coordinates and the constant `1`. -/
theorem finrank_restrictTotalDegree_le (D : ℕ) :
    finrank K (restrictTotalDegree ι K D) ≤ (Fintype.card ι + 1) ^ D := by
  classical
  let w : (Fin D → Option ι) → MvPolynomial ι K := fun c => ∏ i, (c i).elim 1 X
  have hw : restrictTotalDegree ι K D ≤ Submodule.span K (Set.range w) := by
    intro f hf
    rw [mem_restrictTotalDegree] at hf
    rw [f.as_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hdeg : (Finsupp.toMultiset d).toList.length ≤ D := by
      rw [Multiset.length_toList, Finsupp.card_toMultiset]
      exact (le_totalDegree hd).trans hf
    have hmon : monomial d (f.coeff d) = f.coeff d • w fun i =>
        (Finsupp.toMultiset d).toList[(i : ℕ)]? := by
      have hlist : ∀ (l : List ι) (n : ℕ), l.length ≤ n →
          ∏ i : Fin n, (l[(i : ℕ)]?).elim (1 : MvPolynomial ι K) X = (l.map X).prod := by
        intro l
        induction l with
        | nil => simp
        | cons a l ih =>
          intro n hn
          obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hn; omega⟩
          rw [Fin.prod_univ_succ]
          simp [ih n (by simpa using hn)]
      have : w (fun i => (Finsupp.toMultiset d).toList[(i : ℕ)]?) = monomial d 1 := by
        simp only [w]
        rw [hlist _ _ hdeg, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
        clear hdeg hd
        induction d using Finsupp.induction_linear with
        | zero => simp
        | add d e hd he => simp [hd, he]
        | single i n => simp [Multiset.map_nsmul, Multiset.prod_nsmul, X_pow_eq_monomial]
      rw [this, smul_monomial, smul_eq_mul, mul_one]
    rw [hmon]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have : FiniteDimensional K (Submodule.span K (Set.range w)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range w)
  calc finrank K (restrictTotalDegree ι K D) ≤ finrank K (Submodule.span K (Set.range w)) :=
        Submodule.finrank_mono hw
    _ ≤ Fintype.card (Fin D → Option ι) := finrank_range_le_card w
    _ = _ := by simp

section Escape

variable {G M : Type*} [Group G] [AddCommGroup M] [Module K M]

/-- The action of `G` on polynomials of degree at most `D` in the coordinates of `M`:
`(x • f)(Y) = f (x⁻¹ Y)`. -/
noncomputable def polyRep [DecidableEq ι] (b : Basis ι K M) (ρ : Representation K G M) (D : ℕ) :
    Representation K G (restrictTotalDegree ι K D) where
  toFun x := (linSubst (LinearMap.toMatrix b b (ρ x⁻¹))).toLinearMap.restrict fun f hf => by
    rw [mem_restrictTotalDegree] at hf ⊢
    exact (totalDegree_linSubst_le _ f).trans hf
  map_one' := by
    ext f : 2
    simp [LinearMap.restrict_apply, linSubst_one]
  map_mul' x y := by
    ext f : 2
    have := DFunLike.congr_fun (linSubst_comp (LinearMap.toMatrix b b (ρ x⁻¹))
      (LinearMap.toMatrix b b (ρ y⁻¹))) (f : MvPolynomial ι K)
    simp only [AlgHom.comp_apply] at this
    simp [LinearMap.restrict_apply, this, LinearMap.toMatrix_mul]

theorem eval_polyRep [DecidableEq ι] (b : Basis ι K M) (ρ : Representation K G M) (D : ℕ) (x : G)
    (f : restrictTotalDegree ι K D) (v : M) :
    eval (b.repr v) (polyRep b ρ D x f : MvPolynomial ι K) =
      eval (b.repr (ρ x⁻¹ v)) (f : MvPolynomial ι K) := by
  change eval (b.repr v) (linSubst (LinearMap.toMatrix b b (ρ x⁻¹)) (f : MvPolynomial ι K)) = _
  rw [eval_linSubst, LinearMap.toMatrix_mulVec_repr]

omit [Fintype ι] in
/-- **Lemma 2.3** (`lem:escapepoly`), escape from a hypersurface. Let `M` be a finite-dimensional
`K[G]`-module with a basis `b`, `v ∈ M`, and `f` a formal polynomial of degree at most `D` in the
coordinates of `M`, with `f (y v) ≠ 0` for some `y ∈ G`. If the symmetric set `A` generates `G`,
then `f (x v) ≠ 0` for some `x ∈ A ^ m` with `m < (dim M + 1) ^ D`. -/
theorem exists_mem_pow_eval_ne_zero [Finite ι] (b : Basis ι K M)
    (ρ : Representation K G M) {A : Set G}
    (hA : IsSymmGen A) (v : M) {D : ℕ} {f : MvPolynomial ι K} (hf : f.totalDegree ≤ D) {y : G}
    (hy : eval (b.repr (ρ y v)) f ≠ 0) :
    ∃ m < (finrank K M + 1) ^ D, ∃ x ∈ A ^ m, eval (b.repr (ρ x v)) f ≠ 0 := by
  classical
  cases nonempty_fintype ι
  let F : restrictTotalDegree ι K D := ⟨f, (mem_restrictTotalDegree _ _ _).2 hf⟩
  let ev : Dual K (restrictTotalDegree ι K D) :=
    (aeval (b.repr v) : MvPolynomial ι K →ₐ[K] K).toLinearMap.comp (Submodule.subtype _)
  have hev : ∀ x, ev (polyRep b ρ D x F) = eval (b.repr (ρ x⁻¹ v)) f := fun x => by
    rw [← eval_polyRep b ρ D x F v]
    simp [ev, aeval_eq_eval]
  have hfin : FiniteDimensional K (restrictTotalDegree ι K D) := inferInstance
  obtain ⟨m, hm, ⟨z, hz, hne⟩, hle⟩ := exists_mem_pow_dual_ne_zero (polyRep b ρ D) hA F ev
    (y := y⁻¹) (by rw [hev, inv_inv]; exact hy)
  refine ⟨m, hm.trans_le (hle.trans ?_), z⁻¹, ?_, by rwa [hev] at hne⟩
  · rw [finrank_eq_card_basis b]
    exact finrank_restrictTotalDegree_le D
  · rw [← hA.inv_eq, inv_pow]
    simpa using hz

end Escape

end Polynomial

section Slots

open MvPolynomial

variable {K ι κ : Type*} [Field K] [Fintype ι]

/-- The degree of a polynomial on `M ^ κ` in the coordinates of the `i`-th copy of `M`. -/
def slotDegree (i : κ) (f : MvPolynomial (κ × ι) K) : ℕ :=
  f.support.sup fun d => ∑ j, d (i, j)

variable [DecidableEq κ]

/-- Freezing all the copies of `M` except the `i`-th one. -/
noncomputable def freeze (i : κ) (c : κ × ι → K) :
    MvPolynomial (κ × ι) K →ₐ[K] MvPolynomial ι K :=
  aeval fun p => if p.1 = i then X p.2 else C (c p)

omit [Fintype ι] in
theorem eval_freeze (i : κ) (c : κ × ι → K) (Y : ι → K) (f : MvPolynomial (κ × ι) K) :
    eval Y (freeze i c f) = eval (fun p => if p.1 = i then Y p.2 else c p) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [freeze]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp, map_mul]
    congr 1
    simp only [freeze, aeval_X, eval_X]
    split_ifs <;> simp

theorem totalDegree_freeze_le [Finite κ] (i : κ) (c : κ × ι → K) (f : MvPolynomial (κ × ι) K) :
    (freeze i c f).totalDegree ≤ slotDegree i f := by
  cases nonempty_fintype κ
  rw [freeze, aeval_def, eval₂_eq']
  refine totalDegree_finsetSum_le fun d hd => ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (Finset.le_sup (f := fun d : (κ × ι) →₀ ℕ => ∑ j, d (i, j)) hd)
  calc ∑ p : κ × ι, ((if p.1 = i then X p.2 else C (c p) : MvPolynomial ι K) ^ d p).totalDegree
      ≤ ∑ p : κ × ι, if p.1 = i then d p else 0 := Finset.sum_le_sum fun p _ => by
        refine (totalDegree_pow _ _).trans ?_
        split_ifs <;> simp
    _ = ∑ j, d (i, j) := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single i] <;> simp +contextual

variable {G M : Type*} [Group G] [AddCommGroup M] [Module K M]

omit [DecidableEq κ] in
/-- **Lemma 2.4** (`lem:escapeslots`), escape for tuples. Let `M` be a finite-dimensional
`K[G]`-module with a basis `b`, let `v i ∈ M` for `i` in a finite set `κ`, and let `f` be a
polynomial in the coordinates of a tuple in `M ^ κ`, of degree at most `D` in each copy of `M`,
with `f ((y i) (v i))_i ≠ 0` for some `y i ∈ G`. If the symmetric set `A` generates `G`, then there
are `m < (dim M + 1) ^ D` and `x i ∈ A ^ m` with `f ((x i) (v i))_i ≠ 0`. -/
theorem exists_forall_mem_pow_eval_ne_zero [Finite κ] (b : Basis ι K M)
    (ρ : Representation K G M) {A : Set G} (hA : IsSymmGen A) (v : κ → M) {D : ℕ}
    {f : MvPolynomial (κ × ι) K} (hf : ∀ i, slotDegree i f ≤ D) {y : κ → G}
    (hy : eval (fun p => b.repr (ρ (y p.1) (v p.1)) p.2) f ≠ 0) :
    ∃ m < (finrank K M + 1) ^ D, ∃ x : κ → G, (∀ i, x i ∈ A ^ m) ∧
      eval (fun p => b.repr (ρ (x p.1) (v p.1)) p.2) f ≠ 0 := by
  classical
  cases nonempty_fintype κ
  have hpos : 0 < (finrank K M + 1) ^ D := by positivity
  refine ⟨(finrank K M + 1) ^ D - 1, by omega, ?_⟩
  have key : ∀ s : Finset κ, ∃ x : κ → G, (∀ i ∈ s, x i ∈ A ^ ((finrank K M + 1) ^ D - 1)) ∧
      eval (fun p => b.repr (ρ (x p.1) (v p.1)) p.2) f ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨y, by simp, hy⟩
    | insert j s _ ih =>
      obtain ⟨x, hx, hne⟩ := ih
      set c : κ × ι → K := fun p => b.repr (ρ (x p.1) (v p.1)) p.2 with hc
      have hupd : ∀ z : G, eval (b.repr (ρ z (v j))) (freeze j c f) =
          eval (fun p => b.repr (ρ (Function.update x j z p.1) (v p.1)) p.2) f := by
        intro z
        rw [eval_freeze]
        congr 2
        funext p
        by_cases h : p.1 = j
        · simp [h]
        · simp [h, hc]
      obtain ⟨m, hm, z, hz, hzne⟩ := exists_mem_pow_eval_ne_zero b ρ hA (v j)
        ((totalDegree_freeze_le j c f).trans (hf j)) (y := x j)
        (by rw [hupd, Function.update_eq_self]; exact hne)
      refine ⟨Function.update x j z, fun i hi => ?_, by rwa [hupd] at hzne⟩
      by_cases h : i = j
      · subst h
        simpa using Set.pow_subset_pow_right hA.one_mem (Nat.le_sub_one_of_lt hm) hz
      · simpa [h] using hx i ((Finset.mem_insert.1 hi).resolve_left h)
  obtain ⟨x, hx, hne⟩ := key Finset.univ
  exact ⟨x, fun i => hx i (Finset.mem_univ i), hne⟩

end Slots

section Certificate

open MvPolynomial

variable {K G M ι κ : Type*} [Field K] [Group G] [AddCommGroup M] [Module K M]

/-- A *certificate* of degree at most `D` for a property `P` of elements of `G` at a *witness* `y`
(Remark 2.5, `rem:certificate`): a polynomial `f` of degree at most `D` in the coordinates of `M`
with `f (y v) ≠ 0` and such that every `x ∈ G` with `f (x v) ≠ 0` has the property `P`. -/
structure IsCertificate (b : Basis ι K M) (ρ : Representation K G M) (v : M) (P : G → Prop)
    (D : ℕ) (y : G) (f : MvPolynomial ι K) : Prop where
  totalDegree_le : f.totalDegree ≤ D
  eval_ne_zero : eval (b.repr (ρ y v)) f ≠ 0
  of_eval_ne_zero : ∀ x, eval (b.repr (ρ x v)) f ≠ 0 → P x

/-- A certificate yields a short word with the property (Remark 2.5). -/
theorem IsCertificate.exists_mem_pow [Finite ι] {b : Basis ι K M} {ρ : Representation K G M}
    {v : M} {P : G → Prop} {D : ℕ} {y : G} {f : MvPolynomial ι K}
    (hf : IsCertificate b ρ v P D y f) {A : Set G} (hA : IsSymmGen A) :
    ∃ m < (finrank K M + 1) ^ D, ∃ x ∈ A ^ m, P x := by
  have := b.finiteDimensional_of_finite
  obtain ⟨m, hm, x, hx, h⟩ :=
    exists_mem_pow_eval_ne_zero b ρ hA v hf.totalDegree_le hf.eval_ne_zero
  exact ⟨m, hm, x, hx, hf.of_eval_ne_zero x h⟩

/-- A certificate for a property of tuples of elements of `G` (Remark 2.5), of degree at most `D`
in each copy of `M`. -/
structure IsTupleCertificate [Fintype ι] (b : Basis ι K M) (ρ : Representation K G M) (v : κ → M)
    (P : (κ → G) → Prop) (D : ℕ) (y : κ → G) (f : MvPolynomial (κ × ι) K) : Prop where
  slotDegree_le : ∀ i, slotDegree i f ≤ D
  eval_ne_zero : eval (fun p => b.repr (ρ (y p.1) (v p.1)) p.2) f ≠ 0
  of_eval_ne_zero : ∀ x : κ → G, eval (fun p => b.repr (ρ (x p.1) (v p.1)) p.2) f ≠ 0 → P x

/-- A certificate for a tuple of vectors (Remark 2.5) gives a short tuple of group elements:
there are `m < (dim M + 1) ^ D` and `x` with every `x i ∈ A ^ m` and `P x`. -/
theorem IsTupleCertificate.exists_mem_pow [Fintype ι] [Finite κ] {b : Basis ι K M}
    {ρ : Representation K G M} {v : κ → M} {P : (κ → G) → Prop} {D : ℕ} {y : κ → G}
    {f : MvPolynomial (κ × ι) K} (hf : IsTupleCertificate b ρ v P D y f) {A : Set G}
    (hA : IsSymmGen A) :
    ∃ m < (finrank K M + 1) ^ D, ∃ x : κ → G, (∀ i, x i ∈ A ^ m) ∧ P x := by
  have := b.finiteDimensional_of_finite
  obtain ⟨m, hm, x, hx, h⟩ :=
    exists_forall_mem_pow_eval_ne_zero b ρ hA v hf.slotDegree_le hf.eval_ne_zero
  exact ⟨m, hm, x, hx, hf.of_eval_ne_zero x h⟩

end Certificate
