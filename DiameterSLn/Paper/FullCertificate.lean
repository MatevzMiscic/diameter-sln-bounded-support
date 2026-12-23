import DiameterSLn.Paper.Certificate
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Int.Star
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Choose
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# The certificate for fullness (§5.3)

## Main definitions

* `GramProp`, `IsWitness`, `IsUniformlyCertified`, `FieldIndependent`: properties of the Gram matrix
  of a triple of conjugates, witnesses and uniform certification (`def:certificate-triple`).
* `gramPoly`, `hatPoly`, `hatPolyInv`: the matrices `Γ(Y)`, `ĥ_j(Y)` and `ĥ_j(Y)⁻¹` with polynomial
  entries in the coordinates of `Y ∈ M ^ 3`.
* `certDegree`, `certDegreeZero`: the degrees `D(s)` and `D_0(s)`.

## Main results

* `isUniformlyCertified_isFull`: Proposition 5.9 (`prop:certificate`).
* `isUniformlyCertified_isUnit_and_adAbsIrreducible`: Remark 5.10 (`rem:D0`).
-/

open Module MvPolynomial Matrix Matrix.SpecialLinearGroup

universe u

section Definitions

/-- A property of `N × N` matrices over fields, where `N = 3 s` (§5.3). -/
abbrev GramProp (s : ℕ) :=
  ∀ (F : Type u) [Field F], Matrix (Fin 3 × Fin s) (Fin 3 × Fin s) F → Prop

variable {s : ℕ} {F : Type u} [Field F] {n : Type*} [Fintype n] [DecidableEq n]
  {h : SpecialLinearGroup n F}

/-- `y ∈ SL_n(F) ^ 3` is a *witness* for `P` if the Gram matrix of the triple `y_i h y_i⁻¹`
satisfies `P` (§5.3). -/
def IsWitness (P : GramProp.{u} s) (φ : RankFactorization ((toGLin h : End F (n → F)) - 1) s)
    (y : Fin 3 → SpecialLinearGroup n F) : Prop :=
  P F (gram φ fun i => toGLin (y i))

/-- `f` is a *certificate* for `P` at the witness `y`, of degree at most `D` in each copy of `M`
(§5.3). -/
abbrev IsWitnessCertificate (P : GramProp.{u} s)
    (φ : RankFactorization ((toGLin h : End F (n → F)) - 1) s) (D : ℕ)
    (y : Fin 3 → SpecialLinearGroup n F)
    (f : MvPolynomial (Fin 3 × ((n × Fin s) ⊕ (Fin s × n))) F) : Prop :=
  IsTupleCertificate (conjBasis F s n) ((conjRep F (n → F) s).comp toGLin)
    (fun _ => (φ.inc, φ.proj)) (IsWitness P φ) D y f

/-- `P` is *uniformly certified in degree `D`*: over every field `F` of characteristic `p`, for
every `n ≥ N` and every `h ∈ SL_n(F)` of support `s`, with any factorization, there is a
certificate of degree at most `D` in each copy of `M` at every witness (§5.3). -/
def IsUniformlyCertified (p : ℕ) (P : GramProp.{u} s) (D : ℕ) : Prop :=
  ∀ (F : Type u) [Field F] [CharP F p] (n : Type) [Fintype n] [DecidableEq n],
    3 * s ≤ Fintype.card n → ∀ (h : SpecialLinearGroup n F)
      (φ : RankFactorization ((toGLin h : End F (n → F)) - 1) s)
      (y : Fin 3 → SpecialLinearGroup n F), IsWitness P φ y → ∃ f, IsWitnessCertificate P φ D y f

/-- `P` *does not depend on the field* (§5.3). -/
def FieldIndependent (p : ℕ) (P : GramProp.{u} s) : Prop :=
  ∀ (F K : Type u) [Field F] [CharP F p] [Field K] [Algebra F K]
    (Γ : Matrix (Fin 3 × Fin s) (Fin 3 × Fin s) F), P F Γ ↔ P K (Γ.map (algebraMap F K))

theorem IsWitnessCertificate.mul {P Q : GramProp.{u} s}
    {φ : RankFactorization ((toGLin h : End F (n → F)) - 1) s} {D D' : ℕ}
    {y : Fin 3 → SpecialLinearGroup n F}
    {f g : MvPolynomial (Fin 3 × ((n × Fin s) ⊕ (Fin s × n))) F}
    (hf : IsWitnessCertificate P φ D y f) (hg : IsWitnessCertificate Q φ D' y g) :
    IsWitnessCertificate (fun F _ Γ => P F Γ ∧ Q F Γ) φ (D + D') y (f * g) where
  slotDegree_le i := slotDegree_mul (hf.slotDegree_le i) (hg.slotDegree_le i)
  eval_ne_zero := by
    rw [map_mul]
    exact mul_ne_zero hf.eval_ne_zero hg.eval_ne_zero
  of_eval_ne_zero x hx := by
    rw [map_mul] at hx
    exact ⟨hf.of_eval_ne_zero x (left_ne_zero_of_mul hx),
      hg.of_eval_ne_zero x (right_ne_zero_of_mul hx)⟩

end Definitions

section Polynomials

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {s : ℕ} {F : Type*} [Field F]
  {n : Type*} [Fintype n] [DecidableEq n]

variable (κ n) in
/-- The matrix `Γ(Y)`, whose diagonal blocks are `c = πι` and whose other blocks are `b_i a_j`
(§5.3). -/
noncomputable def gramPoly (c : Matrix (Fin s) (Fin s) F) : Matrix (κ × Fin s) (κ × Fin s)
    (MvPolynomial (κ × ((n × Fin s) ⊕ (Fin s × n))) F) :=
  Matrix.of fun p q => if p.1 = q.1 then C (c p.2 q.2) else
    ∑ k, X (p.1, Sum.inr (p.2, k)) * X (q.1, Sum.inl (k, q.2))

variable (n) in
/-- The matrix `ĥ_j(Y) = 1 + E_j Γ(Y)`. -/
noncomputable def hatPoly (c : Matrix (Fin s) (Fin s) F) (j : κ) : Matrix (κ × Fin s) (κ × Fin s)
    (MvPolynomial (κ × ((n × Fin s) ⊕ (Fin s × n))) F) :=
  1 + blockSingle j 1 * gramPoly κ n c

variable (n) in
/-- The matrix `ĥ_j(Y)⁻¹ = 1 - E_j' Γ(Y)`. -/
noncomputable def hatPolyInv (c : Matrix (Fin s) (Fin s) F) (j : κ) :
    Matrix (κ × Fin s) (κ × Fin s) (MvPolynomial (κ × ((n × Fin s) ⊕ (Fin s × n))) F) :=
  1 - blockSingle j ((1 + c)⁻¹.map C) * gramPoly κ n c

omit [Fintype κ] [DecidableEq n] in
theorem slotDegree_gramPoly (c : Matrix (Fin s) (Fin s) F) (i : κ) (p q : κ × Fin s) :
    slotDegree i (gramPoly κ n c p q) ≤
      (if p.1 = i then 1 else 0) + if q.1 = i then 1 else 0 := by
  rw [gramPoly, Matrix.of_apply]
  split_ifs with h
  all_goals first
    | exact (slotDegree_C i _).trans (Nat.zero_le _)
    | exact slotDegree_sum fun k _ =>
        (slotDegree_mul (slotDegree_X i _) (slotDegree_X i _)).trans (by simp [*])

omit [Fintype κ] [DecidableEq n] in
theorem slotDegree_gramPoly_le_one (c : Matrix (Fin s) (Fin s) F) (i : κ) (p q : κ × Fin s) :
    slotDegree i (gramPoly κ n c p q) ≤ 1 := by
  by_cases h : p.1 = q.1
  · rw [gramPoly, Matrix.of_apply, ite_eq_left h]
    exact (slotDegree_C i _).trans zero_le_one
  · refine (slotDegree_gramPoly c i p q).trans ?_
    split_ifs with h1 h2
    · exact absurd (h1.trans h2.symm) h
    all_goals omega

omit [DecidableEq n] in
theorem slotDegree_blockSingle_mul (c m : Matrix (Fin s) (Fin s) F) (i j : κ) (p q : κ × Fin s) :
    slotDegree i ((blockSingle j
      (m.map (C : F → MvPolynomial (κ × ((n × Fin s) ⊕ (Fin s × n))) F)) * gramPoly κ n c :
        Matrix (κ × Fin s) (κ × Fin s) _) p q) ≤ 1 := by
  refine (slotDegree_matrix_mul (d := 0) (e := 1) (fun a b => ?_)
    (slotDegree_gramPoly_le_one c i) p q).trans (Nat.zero_add 1).le
  rw [blockSingle_apply]
  split_ifs
  · exact slotDegree_C i _
  · rw [← C_0]
    exact slotDegree_C i 0

omit [DecidableEq n] in
theorem slotDegree_hatPoly (c : Matrix (Fin s) (Fin s) F) (i j : κ) (p q : κ × Fin s) :
    slotDegree i (hatPoly n c j p q) ≤ 1 := by
  have h1 : (1 : Matrix (Fin s) (Fin s) (MvPolynomial (κ × ((n × Fin s) ⊕ (Fin s × n))) F)) =
      (1 : Matrix (Fin s) (Fin s) F).map C := by
    rw [Matrix.map_one _ (map_zero C) (map_one C)]
  rw [hatPoly, Matrix.add_apply, h1]
  exact slotDegree_add ((slotDegree_matrix_one i p q).trans zero_le_one)
    (slotDegree_blockSingle_mul c 1 i j p q)

omit [DecidableEq n] in
theorem slotDegree_hatPolyInv (c : Matrix (Fin s) (Fin s) F) (i j : κ) (p q : κ × Fin s) :
    slotDegree i (hatPolyInv n c j p q) ≤ 1 := by
  rw [hatPolyInv, Matrix.sub_apply]
  exact slotDegree_sub ((slotDegree_matrix_one i p q).trans zero_le_one)
    (slotDegree_blockSingle_mul c _ i j p q)

omit [DecidableEq n] in
/-- `det Γ(Y)` has degree at most `2 s` in each copy of `M`. -/
theorem slotDegree_det_gramPoly (c : Matrix (Fin s) (Fin s) F) (i : κ) :
    slotDegree i (gramPoly κ n c).det ≤ 2 * s := by
  have hsum : ∑ p : κ × Fin s, (if p.1 = i then 1 else 0) = s := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [Matrix.det_apply']
  refine slotDegree_sum fun σ _ => ?_
  have h1 : slotDegree i (((σ.sign : ℤ) :
      MvPolynomial (κ × ((n × Fin s) ⊕ (Fin s × n))) F)) ≤ 0 := by
    have : (((σ.sign : ℤ) : MvPolynomial (κ × ((n × Fin s) ⊕ (Fin s × n))) F)) =
        C ((σ.sign : ℤ) : F) := by simp
    rw [this]
    exact slotDegree_C i _
  refine (slotDegree_mul h1 (slotDegree_prod fun a _ => slotDegree_gramPoly c i (σ a) a)).trans ?_
  rw [Finset.sum_add_distrib, hsum, Equiv.sum_comp σ fun p => if p.1 = i then 1 else 0, hsum]
  omega

variable {h : SpecialLinearGroup n F} (φ : RankFactorization ((toGLin h : End F (n → F)) - 1) s)
  (x : κ → SpecialLinearGroup n F)

/-- Evaluation of polynomials on `M ^ κ` at `x · v`. -/
noncomputable def evalConj : MvPolynomial (κ × ((n × Fin s) ⊕ (Fin s × n))) F →+* F :=
  eval fun p => (conjBasis F s n).repr
    (((conjRep F (n → F) s).comp toGLin) (x p.1) (φ.inc, φ.proj)) p.2

omit [Fintype κ] in
/-- `Γ(x · v)` is the Gram matrix of `x`. -/
theorem gramPoly_map : (gramPoly κ n (LinearMap.toMatrix' (φ.proj ∘ₗ φ.inc))).map (evalConj φ x) =
    gram φ fun i => toGLin (x i) := by
  ext p q
  obtain ⟨i, a⟩ := p
  obtain ⟨j, b⟩ := q
  rw [Matrix.map_apply, gramPoly, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, evalConj, eval_C, ← gram_submatrix_diag φ (fun i => toGLin (x i)) i]
    rfl
  · rw [ite_eq_right hij]
    change _ = LinearMap.toMatrix' (conjProj φ (fun i => toGLin (x i)) i ∘ₗ
      conjInc φ (fun i => toGLin (x i)) j) a b
    rw [LinearMap.toMatrix'_comp, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, evalConj, eval_X, eval_X, conjBasis_repr_inr, conjBasis_repr_inl]
    rfl

theorem hatPoly_map (j : κ) : (hatPoly n (LinearMap.toMatrix' (φ.proj ∘ₗ φ.inc)) j).map
    (evalConj φ x) = (gramSL φ (fun i => toGLin (x i)) j).val := by
  rw [hatPoly, one_add_blockSingle_mul_map, gramPoly_map, coe_gramSL]

theorem hatPolyInv_map (j : κ) : (hatPolyInv n (LinearMap.toMatrix' (φ.proj ∘ₗ φ.inc)) j).map
    (evalConj φ x) = ((gramSL φ (fun i => toGLin (x i)) j)⁻¹).val := by
  rw [hatPolyInv, Matrix.map_sub _ (map_sub _), Matrix.map_mul, blockSingle_map, gramPoly_map,
    Matrix.map_one _ (map_zero _) (map_one _), coe_gramSL_inv]
  congr 3
  ext a b
  simp [evalConj]

/-- A word in matrices of polynomials, evaluated. -/
theorem word_map {J m : Type*} [Fintype m] [DecidableEq m] {R R' : Type*} [CommRing R]
    [CommRing R'] (f : R →+* R') (A : J → Matrix m m R) (w : List J) :
    (w.map A).prod.map f = (w.map fun j => (A j).map f).prod := by
  have := map_list_prod (RingHom.mapMatrix (m := m) f) (w.map A)
  rw [List.map_map] at this
  exact this

end Polynomials

section Certificates

variable {s : ℕ} {F : Type u} [Field F] {n : Type*} [Fintype n] [DecidableEq n]
  {h : SpecialLinearGroup n F} (φ : RankFactorization ((toGLin h : End F (n → F)) - 1) s)
  {y : Fin 3 → SpecialLinearGroup n F}

/-- The certificate `f_1 = det Γ(Y)` for (F1). -/
theorem exists_certificate_isUnit (hy : IsWitness (fun _ _ Γ => IsUnit Γ) φ y) :
    ∃ f, IsWitnessCertificate (fun _ _ Γ => IsUnit Γ) φ (2 * s) y f := by
  have hev : ∀ x : Fin 3 → SpecialLinearGroup n F,
      evalConj φ x (gramPoly (Fin 3) n (LinearMap.toMatrix' (φ.proj ∘ₗ φ.inc))).det ≠ 0 ↔
        IsUnit (gram φ fun i => toGLin (x i)) := fun x => by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, gramPoly_map, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero]
  exact ⟨_, slotDegree_det_gramPoly _, (hev y).2 hy, fun x hx => (hev x).1 hx⟩

/-- The certificate `f_2` for (F2): the determinant of the matrix of the entries of words in the
`Ad(ĥ_j(Y))`. -/
theorem exists_certificate_adAbsIrreducible
    (hy : IsWitness (fun _ _ Γ => AdAbsIrreducible (blockGroup Γ)) φ y) :
    ∃ f, IsWitnessCertificate (fun _ _ Γ => AdAbsIrreducible (blockGroup Γ)) φ
      (2 * ((3 * s) ^ 2 - 1) ^ 4) y f := by
  have hnt : Nontrivial (Fin 3 × Fin s) := hy.nontrivial
  obtain ⟨o⟩ := (inferInstance : Nonempty (Fin 3 × Fin s))
  set c := LinearMap.toMatrix' (φ.proj ∘ₗ φ.inc)
  have hiff : ∀ x : Fin 3 → SpecialLinearGroup n F,
      IsWitness (fun _ _ Γ => AdAbsIrreducible (blockGroup Γ)) φ x ↔
        adSpan o (Subgroup.closure (Set.range (gramSL φ fun i => toGLin (x i)))) = ⊤ := fun x => by
    rw [IsWitness, adAbsIrreducible_iff_span o, blockGroup_gram]
  obtain ⟨w, hw, hunit⟩ := exists_words_isUnit o _ ((hiff y).1 hy)
  let α : Fin 3 → Matrix (SlIndex o) (SlIndex o)
      (MvPolynomial (Fin 3 × ((n × Fin s) ⊕ (Fin s × n))) F) := fun j =>
    adMat o (hatPoly n c j) (hatPolyInv n c j)
  have hα : ∀ x j, (α j).map (evalConj φ x) = adHom o (gramSL φ (fun i => toGLin (x i)) j) :=
    fun x j => by rw [adMat_map, hatPoly_map, hatPolyInv_map, adHom_apply]
  have hαdeg : ∀ i j a b, slotDegree i (α j a b) ≤ 2 := by
    intro i j a b
    have h0 : ∀ a' b', slotDegree i
        (slElem (MvPolynomial (Fin 3 × ((n × Fin s) ⊕ (Fin s × n))) F) o b a' b') ≤ 0 := by
      intro a' b'
      rw [← slElem_map (C : F →+* _), Matrix.map_apply]
      exact slotDegree_C i _
    exact slotDegree_matrix_mul (d := 1) (e := 1) (slotDegree_matrix_mul (d := 1) (e := 0)
      (slotDegree_hatPoly c i j) h0) (slotDegree_hatPolyInv c i j) _ _
  let Q : Matrix (SlIndex o × SlIndex o) (SlIndex o × SlIndex o)
      (MvPolynomial (Fin 3 × ((n × Fin s) ⊕ (Fin s × n))) F) :=
    Matrix.of fun r a => ((w r).map α).prod a.1 a.2
  have hQ : ∀ x, evalConj φ x Q.det ≠ 0 ↔ IsUnit (Matrix.of fun r a : SlIndex o × SlIndex o =>
      ((w r).map fun j => adHom o (gramSL φ (fun i => toGLin (x i)) j)).prod a.1 a.2) := by
    intro x
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← isUnit_iff_ne_zero,
      ← Matrix.isUnit_iff_isUnit_det]
    have : Q.map (evalConj φ x) = Matrix.of fun r a : SlIndex o × SlIndex o =>
        ((w r).map fun j => adHom o (gramSL φ (fun i => toGLin (x i)) j)).prod a.1 a.2 := by
      ext r a
      change ((w r).map α).prod.map (evalConj φ x) a.1 a.2 = _
      rw [word_map]
      simp only [hα]
      rfl
    rw [this]
  refine ⟨Q.det, fun i => ?_, (hQ y).2 hunit, fun x hx =>
    (hiff x).2 (adSpan_eq_top_of_isUnit o _ w ((hQ x).1 hx))⟩
  have hcardI : Fintype.card (SlIndex o) = (3 * s) ^ 2 - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    simp [sq]
  have hcard : Fintype.card (SlIndex o × SlIndex o) = ((3 * s) ^ 2 - 1) ^ 2 := by
    rw [Fintype.card_prod, hcardI]
    ring
  refine (slotDegree_det (d := (((3 * s) ^ 2 - 1) ^ 2 - 1) * 2) fun r a => ?_).trans ?_
  · exact (slotDegree_word (hαdeg i) _ _ _).trans (Nat.mul_le_mul_right _ (hcard ▸ hw r))
  · rw [hcard]
    calc ((3 * s) ^ 2 - 1) ^ 2 * ((((3 * s) ^ 2 - 1) ^ 2 - 1) * 2)
        ≤ ((3 * s) ^ 2 - 1) ^ 2 * (((3 * s) ^ 2 - 1) ^ 2 * 2) := by gcongr; omega
      _ = 2 * ((3 * s) ^ 2 - 1) ^ 4 := by ring

/-- The certificate `f_3` for (F3) and any bound `J`: a product of entries which distinguish `J + 1`
words in the `ĥ_j(Y)`. -/
theorem exists_certificate_lt_card (J : ℕ)
    (hy : IsWitness (fun _ _ Γ => (J : ℕ∞) < ENat.card (blockGroup Γ)) φ y) :
    ∃ f, IsWitnessCertificate (fun _ _ Γ => (J : ℕ∞) < ENat.card (blockGroup Γ)) φ (J ^ 3) y f := by
  set c := LinearMap.toMatrix' (φ.proj ∘ₗ φ.inc)
  have hiff : ∀ x : Fin 3 → SpecialLinearGroup n F,
      IsWitness (fun _ _ Γ => (J : ℕ∞) < ENat.card (blockGroup Γ)) φ x ↔
        (J : ℕ∞) < ENat.card (Subgroup.closure
          (Set.range (gramSL φ fun i => toGLin (x i)))) := fun x => by
    rw [IsWitness, blockGroup_gram]
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · refine ⟨1, fun i => ?_, by simp, fun x _ => ?_⟩
    · rw [← C_1]
      exact (slotDegree_C i 1).trans (Nat.zero_le _)
    · rw [IsWitness, Nat.cast_zero]
      exact ENat.card_pos
  obtain ⟨w, hw, hinj⟩ := (lt_card_closure_iff_words _ J).1 ((hiff y).1 hy)
  have hne : Nonempty (Fin 3 × Fin s) := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have : Subsingleton (SpecialLinearGroup (Fin 3 × Fin s) F) :=
      ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    have h01 : (0 : Fin (J + 1)) = Fin.last J := hinj (Subsingleton.elim _ _)
    exact hJ.ne (congrArg Fin.val h01)
  let W : Fin (J + 1) → Matrix (Fin 3 × Fin s) (Fin 3 × Fin s)
      (MvPolynomial (Fin 3 × ((n × Fin s) ⊕ (Fin s × n))) F) := fun k =>
    ((w k).map (hatPoly n c)).prod
  have hW : ∀ x k, (W k).map (evalConj φ x) =
      (((w k).map (gramSL φ fun i => toGLin (x i))).prod).val := by
    intro x k
    rw [word_map, funext fun j => hatPoly_map φ x j]
    induction w k with
    | nil => rfl
    | cons j l ih =>
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons]
      rfl
  have hentry : ∀ k l : Fin (J + 1), ∃ a : (Fin 3 × Fin s) × (Fin 3 × Fin s), k ≠ l →
      evalConj φ y (W k a.1 a.2 - W l a.1 a.2) ≠ 0 := by
    intro k l
    by_cases hkl : k = l
    · exact ⟨(hne.some, hne.some), fun h => absurd hkl h⟩
    · by_contra hcon
      push Not at hcon
      refine hkl (hinj (Subtype.ext (Matrix.ext fun a b => ?_)))
      have h1 := (hcon (a, b)).2
      rw [map_sub, sub_eq_zero] at h1
      rw [← hW, ← hW]
      exact h1
  choose a ha using hentry
  refine ⟨∏ l, ∏ k ∈ Finset.Iio l, (W k (a k l).1 (a k l).2 - W l (a k l).1 (a k l).2),
    fun i => ?_, ?_, fun x hx => (hiff x).2 ((lt_card_closure_iff_words _ J).2 ⟨w, hw, ?_⟩)⟩
  · have hWdeg : ∀ k p q, slotDegree i (W k p q) ≤ J := fun k p q =>
      (slotDegree_word (slotDegree_hatPoly c i) _ _ _).trans (by simpa using hw k)
    refine (slotDegree_prod fun l _ => slotDegree_prod fun k _ =>
      slotDegree_sub (hWdeg k _ _) (hWdeg l _ _)).trans ?_
    simp only [Finset.sum_const, Fin.card_Iio, smul_eq_mul]
    rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun i => i) (J + 1)]
    have h1 := Finset.sum_range_id_mul_two (J + 1)
    rw [Nat.add_sub_cancel] at h1
    nlinarith [Nat.mul_le_mul_left (J * J) hJ]
  · change evalConj φ y _ ≠ 0
    simp only [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => Finset.prod_ne_zero_iff.2 fun k hk =>
      ha k l (Finset.mem_Iio.1 hk).ne
  · change evalConj φ x _ ≠ 0 at hx
    simp only [map_prod] at hx
    have key : ∀ k l, k < l → ((w k).map (gramSL φ fun i => toGLin (x i))).prod ≠
        ((w l).map (gramSL φ fun i => toGLin (x i))).prod := by
      intro k l hkl heq
      refine Finset.prod_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 hx l (Finset.mem_univ l)) k
        (Finset.mem_Iio.2 hkl) ?_
      rw [map_sub, sub_eq_zero]
      change (W k).map (evalConj φ x) _ _ = (W l).map (evalConj φ x) _ _
      rw [hW, hW, heq]
    intro k l hkl
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key k l h hkl
    · exact key l k h hkl.symm

end Certificates

section Main

/-- The degree `D_0(s) = 2 s + 2 (9 s² - 1)⁴` of Remark 5.10. -/
def certDegreeZero (s : ℕ) : ℕ := 2 * s + 2 * ((3 * s) ^ 2 - 1) ^ 4

/-- `D_0(s) = O(s ^ 8)`. -/
theorem certDegreeZero_le (s : ℕ) : certDegreeZero s ≤ 13124 * s ^ 8 := by
  have h1 : s ≤ s ^ 8 := Nat.le_self_pow (by norm_num) s
  have h2 : ((3 * s) ^ 2 - 1) ^ 4 ≤ ((3 * s) ^ 2) ^ 4 := Nat.pow_le_pow_left (Nat.sub_le _ _) 4
  have h3 : ((3 * s) ^ 2) ^ 4 = 6561 * s ^ 8 := by ring
  rw [certDegreeZero]
  omega

/-- The degree `D(s) = 2 s + 2 (9 s² - 1)⁴ + J_N³`, `J_N = N J(N)`, `N = 3 s`, of the certificate
for fullness (equation `eq:Ds`). -/
noncomputable def certDegree (s : ℕ) : ℕ := certDegreeZero s + (3 * s * jordanConst (3 * s)) ^ 3

/-- **Remark 5.10** (`rem:D0`): the conjunction of (F1) and (F2) is uniformly certified in degree
`D_0(s)`. -/
theorem isUniformlyCertified_isUnit_and_adAbsIrreducible (p s : ℕ) :
    IsUniformlyCertified.{u} (s := s) p
      (fun _ _ Γ => IsUnit Γ ∧ AdAbsIrreducible (blockGroup Γ)) (certDegreeZero s) := by
  intro F _ _ n _ _ _ h φ y hy
  obtain ⟨f₁, h₁⟩ := exists_certificate_isUnit φ (y := y) hy.1
  obtain ⟨f₂, h₂⟩ := exists_certificate_adAbsIrreducible φ (y := y) hy.2
  exact ⟨_, h₁.mul h₂⟩

/-- **Proposition 5.9** (`prop:certificate`): fullness is uniformly certified in degree `D(s)`. -/
theorem isUniformlyCertified_isFull (p s : ℕ) :
    IsUniformlyCertified.{u} (s := s) p (fun _ _ Γ => IsFull Γ) (certDegree s) := by
  intro F _ _ n _ _ _ h φ y hy
  obtain ⟨f₁, h₁⟩ := exists_certificate_isUnit φ (y := y) hy.isUnit
  obtain ⟨f₂, h₂⟩ := exists_certificate_adAbsIrreducible φ (y := y) hy.adAbsIrreducible
  obtain ⟨f₃, h₃⟩ := exists_certificate_lt_card φ (y := y) _ hy.lt_card
  have h₄ := (h₁.mul h₂).mul h₃
  exact ⟨_, h₄.slotDegree_le, h₄.eval_ne_zero, fun x hx =>
    let ⟨⟨a, b⟩, c⟩ := h₄.of_eval_ne_zero x hx
    ⟨a, b, c⟩⟩

/-- Fullness of a Gram matrix does not depend on the field (§5.3). -/
theorem fieldIndependent_isFull (p s : ℕ) :
    FieldIndependent.{u} (s := s) p fun _ _ Γ => IsFull Γ :=
  fun _ _ _ _ _ _ Γ => (isFull_map_iff Γ).symm

theorem fieldIndependent_isUnit_and_adAbsIrreducible (p s : ℕ) :
    FieldIndependent.{u} (s := s) p fun _ _ Γ => IsUnit Γ ∧ AdAbsIrreducible (blockGroup Γ) := by
  intro F K _ _ _ _ Γ
  refine and_congr (Matrix.isUnit_map_algebraMap_iff Γ).symm ?_
  rw [blockGroup_map, adAbsIrreducible_map_iff]

end Main
