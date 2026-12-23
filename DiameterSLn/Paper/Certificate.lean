import DiameterSLn.Paper.Escape
import DiameterSLn.Paper.Full
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Order.CompletePartialOrder
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Tools for the certificates (§5.3)

## Main results

* `slotDegree_mul`, `slotDegree_sum`, `slotDegree_prod`, `slotDegree_word`, `slotDegree_det`: bounds
  for the degree of a polynomial in one copy of the module.
* `lt_card_closure_iff_words`: Lemma 5.8 in terms of words.
* `Matrix.exists_words_isUnit`, `Matrix.adSpan_eq_top_of_isUnit`: `Ad(H)` spans the full matrix
  algebra if and only if some words of bounded length in the generators form a basis.
-/

open Module MvPolynomial Matrix Matrix.SpecialLinearGroup
open scoped Pointwise

section Degree

variable {K ι κ : Type*} [Field K] [Fintype ι]

theorem slotDegree_le_iff {i : κ} {f : MvPolynomial (κ × ι) K} {d : ℕ} :
    slotDegree i f ≤ d ↔ ∀ m ∈ f.support, ∑ j, m (i, j) ≤ d := Finset.sup_le_iff

theorem slotDegree_C (i : κ) (c : K) : slotDegree i (C c : MvPolynomial (κ × ι) K) ≤ 0 := by
  classical
  refine slotDegree_le_iff.2 fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, coeff_C] at hm
  obtain rfl : 0 = m := by
    by_contra h
    simp [h] at hm
  simp

theorem slotDegree_X [DecidableEq κ] (i : κ) (p : κ × ι) :
    slotDegree i (X p : MvPolynomial (κ × ι) K) ≤ if p.1 = i then 1 else 0 := by
  classical
  refine slotDegree_le_iff.2 fun m hm => ?_
  rw [support_X, Finset.mem_singleton] at hm
  subst hm
  obtain ⟨a, b⟩ := p
  simp only [Finsupp.single_apply, Prod.mk.injEq]
  by_cases h : a = i <;> simp [h]

theorem slotDegree_add {i : κ} {f g : MvPolynomial (κ × ι) K} {d : ℕ} (hf : slotDegree i f ≤ d)
    (hg : slotDegree i g ≤ d) : slotDegree i (f + g) ≤ d := by
  classical
  refine slotDegree_le_iff.2 fun m hm => ?_
  rcases Finset.mem_union.1 (support_add hm) with h | h
  · exact slotDegree_le_iff.1 hf m h
  · exact slotDegree_le_iff.1 hg m h

theorem slotDegree_sub {i : κ} {f g : MvPolynomial (κ × ι) K} {d : ℕ} (hf : slotDegree i f ≤ d)
    (hg : slotDegree i g ≤ d) : slotDegree i (f - g) ≤ d := by
  classical
  refine slotDegree_le_iff.2 fun m hm => ?_
  rcases Finset.mem_union.1 (support_sub _ f g hm) with h | h
  · exact slotDegree_le_iff.1 hf m h
  · exact slotDegree_le_iff.1 hg m h

theorem slotDegree_mul {i : κ} {f g : MvPolynomial (κ × ι) K} {d e : ℕ} (hf : slotDegree i f ≤ d)
    (hg : slotDegree i g ≤ e) : slotDegree i (f * g) ≤ d + e := by
  classical
  refine slotDegree_le_iff.2 fun m hm => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul f g hm)
  simp only [Finsupp.add_apply, Finset.sum_add_distrib]
  exact add_le_add (slotDegree_le_iff.1 hf a ha) (slotDegree_le_iff.1 hg b hb)

theorem slotDegree_sum {α : Type*} {i : κ} {t : Finset α} {f : α → MvPolynomial (κ × ι) K} {d : ℕ}
    (hf : ∀ a ∈ t, slotDegree i (f a) ≤ d) : slotDegree i (∑ a ∈ t, f a) ≤ d := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ← C_0]
    exact (slotDegree_C i 0).trans d.zero_le
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact slotDegree_add (hf a (Finset.mem_insert_self _ _))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

theorem slotDegree_prod {α : Type*} {i : κ} {t : Finset α} {f : α → MvPolynomial (κ × ι) K}
    {d : α → ℕ} (hf : ∀ a ∈ t, slotDegree i (f a) ≤ d a) :
    slotDegree i (∏ a ∈ t, f a) ≤ ∑ a ∈ t, d a := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, ← C_1]
    exact slotDegree_C i 1
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact slotDegree_mul (hf a (Finset.mem_insert_self _ _))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

variable {m : Type*} [Fintype m] [DecidableEq m]

omit [DecidableEq m] in
theorem slotDegree_matrix_mul {i : κ} {A B : Matrix m m (MvPolynomial (κ × ι) K)} {d e : ℕ}
    (hA : ∀ a b, slotDegree i (A a b) ≤ d) (hB : ∀ a b, slotDegree i (B a b) ≤ e) (a b : m) :
    slotDegree i ((A * B) a b) ≤ d + e := by
  rw [Matrix.mul_apply]
  exact slotDegree_sum fun c _ => slotDegree_mul (hA a c) (hB c b)

omit [Fintype m] in
theorem slotDegree_matrix_one (i : κ) (a b : m) :
    slotDegree i ((1 : Matrix m m (MvPolynomial (κ × ι) K)) a b) ≤ 0 := by
  rw [Matrix.one_apply]
  split_ifs
  · rw [← C_1]; exact slotDegree_C i 1
  · rw [← C_0]; exact slotDegree_C i 0

/-- Words of length at most `k` in matrices with entries of degree at most `d`. -/
theorem slotDegree_word {J : Type*} {i : κ} {A : J → Matrix m m (MvPolynomial (κ × ι) K)} {d : ℕ}
    (hA : ∀ j a b, slotDegree i (A j a b) ≤ d) (w : List J) (a b : m) :
    slotDegree i ((w.map A).prod a b) ≤ w.length * d := by
  induction w generalizing a b with
  | nil => simpa using slotDegree_matrix_one i a b
  | cons j w ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons]
    exact (slotDegree_matrix_mul (hA j) ih a b).trans (le_of_eq (by ring))

theorem slotDegree_det {i : κ} {A : Matrix m m (MvPolynomial (κ × ι) K)} {d : ℕ}
    (hA : ∀ a b, slotDegree i (A a b) ≤ d) : slotDegree i A.det ≤ Fintype.card m * d := by
  rw [Matrix.det_apply']
  refine slotDegree_sum fun σ _ => ?_
  have h1 : slotDegree i (((σ.sign : ℤ) : MvPolynomial (κ × ι) K)) ≤ 0 := by
    have : (((σ.sign : ℤ) : MvPolynomial (κ × ι) K)) = C ((σ.sign : ℤ) : K) := by simp
    rw [this]
    exact slotDegree_C i _
  refine (slotDegree_mul h1 (slotDegree_prod fun a _ => hA (σ a) a)).trans ?_
  simp

end Degree

section Words

variable {J : Type*}

theorem mem_insert_one_range_pow {G : Type*} [Monoid G] (g : J → G) (k : ℕ) (x : G)
    (hx : x ∈ (insert 1 (Set.range g)) ^ k) : ∃ w : List J, w.length ≤ k ∧ (w.map g).prod = x := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero, Set.mem_one] at hx
    exact ⟨[], le_rfl, hx.symm⟩
  | succ k ih =>
    rw [pow_succ'] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨w, hw, rfl⟩ := ih b hb
    rcases ha with rfl | ⟨j, rfl⟩
    · exact ⟨w, hw.trans k.le_succ, (one_mul _).symm⟩
    · exact ⟨j :: w, by simpa using hw, by simp⟩

/-- A group generated by finitely many elements has more than `k` elements if and only if some
`k + 1` words of length at most `k` have distinct values. -/
theorem lt_card_closure_iff_words {G : Type*} [Group G] [Finite J] (g : J → G) (k : ℕ) :
    (k : ℕ∞) < ENat.card (Subgroup.closure (Set.range g)) ↔
      ∃ w : Fin (k + 1) → List J, (∀ a, (w a).length ≤ k) ∧
        Function.Injective fun a => ((w a).map g).prod := by
  constructor
  · intro h
    have hcard := (lt_card_closure_iff (Set.finite_range g) k).1 h
    set T := (insert 1 (Set.range g)) ^ k
    have hT : Finite T := by
      rcases T.finite_or_infinite with hT | hT
      · exact hT
      · rw [hT.ncard] at hcard
        omega
    let e := Finite.equivFin T
    have hle : k + 1 ≤ Nat.card T := by rwa [Nat.card_coe_set_eq]
    choose w hw hw' using fun a : Fin (k + 1) =>
      mem_insert_one_range_pow g k _ (e.symm (Fin.castLE hle a)).2
    refine ⟨w, hw, fun a b hab => ?_⟩
    simp only [hw'] at hab
    exact Fin.castLE_injective hle (e.symm.injective (Subtype.ext hab))
  · rintro ⟨w, -, hinj⟩
    have hmem : ∀ a, ((w a).map g).prod ∈ Subgroup.closure (Set.range g) := fun a =>
      Subgroup.list_prod_mem _ fun x hx => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
        exact Subgroup.subset_closure ⟨j, rfl⟩
    have h1 : ENat.card (Fin (k + 1)) ≤ ENat.card (Subgroup.closure (Set.range g)) :=
      ENat.card_le_card_of_injective (f := fun a => ⟨_, hmem a⟩) fun a b hab =>
        hinj (congrArg Subtype.val hab)
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h1
    exact lt_of_lt_of_le (by exact_mod_cast k.lt_succ_self) h1

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

/-- `g ↦ Ad(g)` in coordinates, as a homomorphism. -/
noncomputable def Matrix.adHom (o : n) :
    SpecialLinearGroup n F →* Matrix (SlIndex o) (SlIndex o) F where
  toFun g := adMat o g.val (g⁻¹).val
  map_one' := by
    have := toMatrix_adRep (F := F) o 1
    rw [map_one, LinearMap.toMatrix_one] at this
    rw [this]
    simp
  map_mul' a b := by
    have h : ∀ g : SpecialLinearGroup n F, adMat o g.val (g⁻¹).val =
        LinearMap.toMatrix (slBasis o) (slBasis o) (adRep n F (toGL g)) := fun g => by
      rw [toMatrix_adRep, ← map_inv]
      rfl
    rw [h, h, h, map_mul, map_mul, LinearMap.toMatrix_mul]

theorem Matrix.adHom_apply (o : n) (g : SpecialLinearGroup n F) :
    adHom o g = adMat o g.val (g⁻¹).val := rfl

theorem Matrix.adSpan_eq_span_adHom (o : n) (H : Subgroup (SpecialLinearGroup n F)) :
    adSpan o H = Submodule.span F (adHom o '' H) := rfl

/-- If `Ad(H)` spans the full matrix algebra, then words of length less than its dimension in the
generators form a basis. -/
theorem Matrix.exists_words_isUnit [Nontrivial n] (o : n) (g : J → SpecialLinearGroup n F)
    (h : adSpan o (Subgroup.closure (Set.range g)) = ⊤) :
    ∃ w : SlIndex o × SlIndex o → List J,
      (∀ r, (w r).length ≤ Fintype.card (SlIndex o × SlIndex o) - 1) ∧
      IsUnit (Matrix.of fun r a : SlIndex o × SlIndex o =>
        ((w r).map fun j => adHom o (g j)).prod a.1 a.2) := by
  set I := SlIndex o
  have hI : Nonempty I := by
    obtain ⟨i, hi⟩ := exists_ne o
    exact ⟨⟨(i, o), fun h => hi (congrArg Prod.fst h)⟩⟩
  let L : J → End F (Matrix I I F) := fun j => LinearMap.mulLeft F (adHom o (g j))
  set T : Set (End F (Matrix I I F)) := insert 1 (Set.range L)
  set A := invariantSpan T (1 : Matrix I I F)
  have hmul : ∀ x ∈ Subgroup.closure (Set.range g), ∀ Z ∈ A, adHom o x * Z ∈ A := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      have hj : L j ∈ T := Set.mem_insert_of_mem _ (Set.mem_range_self j)
      intro Z hZ
      exact invariantSpan_le_comap hj hZ
    | one =>
      intro Z hZ
      rwa [map_one, one_mul]
    | mul x y _ _ hx hy =>
      intro Z hZ
      rw [map_mul, mul_assoc]
      exact hx _ (hy _ hZ)
    | inv x _ hx =>
      have hinv : adHom o x⁻¹ * adHom o x = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      have hinj : Function.Injective (LinearMap.mulLeft F (adHom o x)) := fun Y Z hYZ => by
        have h1 := congrArg (adHom o x⁻¹ * ·) hYZ
        simpa [← mul_assoc, hinv] using h1
      have hle : A.map (LinearMap.mulLeft F (adHom o x)) ≤ A := by
        rintro _ ⟨Z, hZ, rfl⟩
        exact hx Z hZ
      have heq := Submodule.eq_of_le_of_finrank_eq hle
        (Submodule.equivMapOfInjective _ hinj A).finrank_eq.symm
      intro Z hZ
      rw [← heq] at hZ
      obtain ⟨Y, hY, rfl⟩ := hZ
      rw [LinearMap.mulLeft_apply, ← mul_assoc, hinv, one_mul]
      exact hY
  have hA : A = ⊤ := by
    rw [← top_le_iff, ← h, adSpan_eq_span_adHom, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have := hmul x hx 1 (mem_invariantSpan_self T 1)
    rwa [mul_one] at this
  have hfin : finrank F (Matrix I I F) = Fintype.card (I × I) := by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_prod]
  have hspan := span_image_pow_eq_invariantSpan (Set.mem_insert 1 (Set.range L))
    (one_ne_zero (α := Matrix I I F))
  change Submodule.span F (_ '' T ^ (finrank F A - 1)) = A at hspan
  rw [hA, finrank_top, hfin] at hspan
  let b := Basis.ofSpan hspan.ge
  let e := (Matrix.stdBasis F I I).indexEquiv b
  have hword : ∀ r, ∃ w : List J, w.length ≤ Fintype.card (I × I) - 1 ∧
      (w.map fun j => adHom o (g j)).prod = b (e r) := by
    intro r
    obtain ⟨t, ht, htr⟩ := Basis.ofSpan_subset hspan.ge ⟨e r, rfl⟩
    obtain ⟨w, hw, rfl⟩ := mem_insert_one_range_pow L _ t ht
    refine ⟨w, hw, Eq.trans ?_ htr⟩
    clear hw ht htr
    induction w with
    | nil => rfl
    | cons j w ih =>
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons]
      rfl
  choose w hw hw' using hword
  refine ⟨w, hw, Matrix.linearIndependent_rows_iff_isUnit.1 ?_⟩
  have hli := (b.linearIndependent.comp e e.injective).map'
    (LinearEquiv.curry F F I I).symm.toLinearMap (LinearEquiv.ker _)
  convert hli using 1
  funext r
  ext a
  change ((w r).map fun j => adHom o (g j)).prod a.1 a.2 = b (e r) a.1 a.2
  rw [hw']

theorem Matrix.adSpan_eq_top_of_isUnit (o : n) (g : J → SpecialLinearGroup n F)
    (w : SlIndex o × SlIndex o → List J)
    (h : IsUnit (Matrix.of fun r a : SlIndex o × SlIndex o =>
      ((w r).map fun j => adHom o (g j)).prod a.1 a.2)) :
    adSpan o (Subgroup.closure (Set.range g)) = ⊤ := by
  have hli := (Matrix.linearIndependent_rows_iff_isUnit.2 h).map'
    (LinearEquiv.curry F F (SlIndex o) (SlIndex o)).toLinearMap (LinearEquiv.ker _)
  have hfin : Fintype.card (SlIndex o × SlIndex o) =
      finrank F (Matrix (SlIndex o) (SlIndex o) F) := by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_prod]
  have htop : Submodule.span F (Set.range fun r : SlIndex o × SlIndex o =>
      ((w r).map fun j => adHom o (g j)).prod) = ⊤ :=
    LinearIndependent.span_eq_top_of_card_eq_finrank'
      (V := Matrix (SlIndex o) (SlIndex o) F) hli hfin
  rw [← top_le_iff]
  refine htop.ge.trans (Submodule.span_le.2 ?_)
  rintro _ ⟨r, rfl⟩
  refine Submodule.subset_span ⟨((w r).map g).prod, ?_, ?_⟩
  · refine Subgroup.list_prod_mem _ fun x hx => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    exact Subgroup.subset_closure ⟨j, rfl⟩
  · change adHom o _ = _
    rw [map_list_prod, List.map_map]
    rfl

end Words
