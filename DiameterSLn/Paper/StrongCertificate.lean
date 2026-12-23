import DiameterSLn.Paper.Descent
import DiameterSLn.Paper.FullCertificate
import DiameterSLn.Paper.PolyWords
import DiameterSLn.Paper.StronglyFull
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# The certificate for strong fullness (§6.2, Proposition 6.7)

## Main results

* `isUniformlyCertified_isStronglyFull`: Proposition 6.7 (`prop:certificateq`).
-/

open Module MvPolynomial Matrix Matrix.SpecialLinearGroup

universe u

section Letters

variable {s : ℕ} {F : Type u} [Field F] {n : Type*} [Fintype n] [DecidableEq n]
  {h : SpecialLinearGroup n F} (φ : RankFactorization ((toGLin h : End F (n → F)) - 1) s)

/-- The letters: a generator `ĥ_j` or its inverse. -/
abbrev Letter := Fin 3 × Bool

/-- The letters evaluated at the triple `x`. -/
noncomputable def gl (x : Fin 3 → SpecialLinearGroup n F) (l : Letter) :
    SpecialLinearGroup (Fin 3 × Fin s) F :=
  if l.2 then (gramSL φ (fun i => toGLin (x i)) l.1)⁻¹ else gramSL φ (fun i => toGLin (x i)) l.1

theorem exists_gl_eq_inv (x : Fin 3 → SpecialLinearGroup n F) (l : Letter) :
    ∃ l', gl φ x l' = (gl φ x l)⁻¹ := by
  obtain ⟨j, b⟩ := l
  cases b
  · exact ⟨(j, true), by simp [gl]⟩
  · exact ⟨(j, false), by simp [gl]⟩

theorem closure_range_gl (x : Fin 3 → SpecialLinearGroup n F) :
    Subgroup.closure (Set.range (gl φ x)) = blockGroup (gram φ fun i => toGLin (x i)) := by
  rw [blockGroup_gram]
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) (Subgroup.closure_mono ?_)
  · rintro _ ⟨⟨j, b⟩, rfl⟩
    cases b
    · exact Subgroup.subset_closure ⟨j, by simp [gl]⟩
    · exact inv_mem (Subgroup.subset_closure ⟨j, by simp⟩)
  · rintro _ ⟨j, rfl⟩
    exact ⟨(j, false), by simp [gl]⟩

end Letters

section Polys

variable {s : ℕ} {F : Type u} [Field F] {n : Type*} [Fintype n] [DecidableEq n]
  {h : SpecialLinearGroup n F} (φ : RankFactorization ((toGLin h : End F (n → F)) - 1) s)
  (o : Fin 3 × Fin s)

/-- The polynomial matrix `Ad` of a letter. -/
noncomputable def alpha (l : Letter) : Matrix (SlIndex o) (SlIndex o)
    (MvPolynomial (Fin 3 × ((n × Fin s) ⊕ (Fin s × n))) F) :=
  if l.2 then adMat o (hatPolyInv n (LinearMap.toMatrix' (φ.proj ∘ₗ φ.inc)) l.1)
      (hatPoly n (LinearMap.toMatrix' (φ.proj ∘ₗ φ.inc)) l.1)
  else adMat o (hatPoly n (LinearMap.toMatrix' (φ.proj ∘ₗ φ.inc)) l.1)
      (hatPolyInv n (LinearMap.toMatrix' (φ.proj ∘ₗ φ.inc)) l.1)

theorem alpha_map (x : Fin 3 → SpecialLinearGroup n F) (l : Letter) :
    (alpha φ o l).map (evalConj φ x) = adHom o (gl φ x l) := by
  obtain ⟨j, b⟩ := l
  cases b
  · simp only [alpha, gl, Bool.false_eq_true, ite_false]
    rw [adMat_map, hatPoly_map, hatPolyInv_map, adHom_apply]
  · simp only [alpha, gl, ite_true]
    rw [adMat_map, hatPoly_map, hatPolyInv_map, adHom_apply, inv_inv]

theorem slotDegree_alpha (i : Fin 3) (l : Letter) (a b : SlIndex o) :
    slotDegree i (alpha φ o l a b) ≤ 2 := by
  have h0 : ∀ a' b', slotDegree i
      (slElem (MvPolynomial (Fin 3 × ((n × Fin s) ⊕ (Fin s × n))) F) o b a' b') ≤ 0 := by
    intro a' b'
    rw [← slElem_map (C : F →+* _), Matrix.map_apply]
    exact slotDegree_C i _
  have key : ∀ (A A' : Matrix (Fin 3 × Fin s) (Fin 3 × Fin s)
      (MvPolynomial (Fin 3 × ((n × Fin s) ⊕ (Fin s × n))) F)),
      (∀ p q, slotDegree i (A p q) ≤ 1) → (∀ p q, slotDegree i (A' p q) ≤ 1) →
      slotDegree i (adMat o A A' a b) ≤ 2 := fun A A' hA hA' =>
    slotDegree_matrix_mul (d := 1) (e := 1) (slotDegree_matrix_mul (d := 1) (e := 0)
      hA h0) hA' _ _
  set c := LinearMap.toMatrix' (φ.proj ∘ₗ φ.inc)
  unfold alpha
  split_ifs
  · exact key _ _ (slotDegree_hatPolyInv c i l.1) (slotDegree_hatPoly c i l.1)
  · exact key _ _ (slotDegree_hatPoly c i l.1) (slotDegree_hatPolyInv c i l.1)

end Polys


section MonPoly

variable {s : ℕ} {F : Type u} [Field F] {n : Type*} [Fintype n] [DecidableEq n]
  {h : SpecialLinearGroup n F} (φ : RankFactorization ((toGLin h : End F (n → F)) - 1) s)
  (o : Fin 3 × Fin s) (B m : ℕ)

/-- The entry `(t, e)`: the monomial `e` in the entries of `Ad(word t)`, as a polynomial in `Y`. -/
noncomputable def monPoly (t : Words Letter m) (e : Mon (SlIndex o × SlIndex o) B) :
    MvPolynomial (Fin 3 × ((n × Fin s) ⊕ (Fin s × n))) F :=
  ∏ c, (((t.1.map (alpha φ o)).prod) c.1 c.2) ^ e.1 c

theorem slotDegree_monPoly (i : Fin 3) (t : Words Letter m) (e : Mon (SlIndex o × SlIndex o) B) :
    slotDegree i (monPoly φ o B m t e) ≤ B * (2 * m) := by
  have h1 : ∀ c : SlIndex o × SlIndex o, slotDegree i (((t.1.map (alpha φ o)).prod) c.1 c.2) ≤
      2 * m := fun c =>
    (slotDegree_word (slotDegree_alpha φ o i) t.1 c.1 c.2).trans
      (by rw [mul_comm]; exact Nat.mul_le_mul_left _ t.2)
  refine (slotDegree_prod fun c _ => slotDegree_pow (h1 c) (e.1 c)).trans ?_
  have : ∑ c : SlIndex o × SlIndex o, e.1 c * (2 * m) = (∑ c, e.1 c) * (2 * m) := by
    rw [Finset.sum_mul]
  rw [this]
  have hsum : ∑ c, e.1 c ≤ B := by
    have := e.2
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  exact Nat.mul_le_mul_right _ hsum

theorem word_eval (x : Fin 3 → SpecialLinearGroup n F) (t : Words Letter m) :
    ((t.1.map (alpha φ o)).prod).map (evalConj φ x) =
      (t.1.map fun l => adHom o (gl φ x l)).prod := by
  rw [word_map]
  simp only [alpha_map]

theorem evalConj_monPoly (x : Fin 3 → SpecialLinearGroup n F) (t : Words Letter m)
    (e : Mon (SlIndex o × SlIndex o) B) :
    evalConj φ x (monPoly φ o B m t e) =
      ∏ c, ((t.1.map fun l => adHom o (gl φ x l)).prod c.1 c.2) ^ e.1 c := by
  rw [monPoly, map_prod]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [map_pow, ← word_eval φ o m x t]
  rfl

end MonPoly

section Main

variable {s : ℕ} {F : Type u} [Field F] {n : Type*} [Fintype n] [DecidableEq n]
  {h : SpecialLinearGroup n F} (φ : RankFactorization ((toGLin h : End F (n → F)) - 1) s)
  (o : Fin 3 × Fin s) (B : ℕ)

/-- The property (F2′) of the Gram matrix. -/
abbrev IsF2Prime : GramProp.{u} s := fun F _ Γ =>
  IsPolyAdDense o B
    ((blockGroup Γ).map (SpecialLinearGroup.map (algebraMap F (AlgebraicClosure F))))

/-- The row of the word `t` at the triple `x`, in `Mon → F̄`. -/
noncomputable def rowL (x : Fin 3 → SpecialLinearGroup n F) (t : Words Letter (dimPB o B - 1)) :
    Mon (SlIndex o × SlIndex o) B → AlgebraicClosure F := fun e =>
  algebraMap F (AlgebraicClosure F) (evalConj φ x (monPoly φ o B (dimPB o B - 1) t e))

/-- The row space of all the points `Ad(g)`. -/
noncomputable def adRows (L : Type*) [Field L] (ι : Type*) [Fintype ι] [DecidableEq ι] (o : ι)
    (B : ℕ) : Submodule L (Mon (SlIndex o × SlIndex o) B → L) :=
  Submodule.span L (Set.range fun g : SpecialLinearGroup ι L => monVec _ B (adPoint o g))

theorem rowL_eq (x : Fin 3 → SpecialLinearGroup n F) (t : Words Letter (dimPB o B - 1)) :
    monVec _ B (adPoint o
      ((t.1.map fun l =>
        SpecialLinearGroup.map (algebraMap F (AlgebraicClosure F)) (gl φ x l)).prod))
      = rowL φ o B x t := by
  set ψ := algebraMap F (AlgebraicClosure F)
  have h1 : (t.1.map fun l => SpecialLinearGroup.map ψ (gl φ x l)).prod =
      SpecialLinearGroup.map ψ ((t.1.map (gl φ x)).prod) := by
    rw [map_list_prod, List.map_map]
    rfl
  ext e
  rw [h1, rowL, evalConj_monPoly, map_prod, monVec]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [adPoint_map, map_pow]
  congr 1
  have h2 : adHom o ((t.1.map (gl φ x)).prod) = (t.1.map fun l => adHom o (gl φ x l)).prod := by
    rw [map_list_prod, List.map_map]
    rfl
  have h3 : adPoint o ((t.1.map (gl φ x)).prod) c = adHom o ((t.1.map (gl φ x)).prod) c.1 c.2 :=
    rfl
  beta_reduce
  rw [h3, h2]

theorem rowL_mem (x : Fin 3 → SpecialLinearGroup n F) (t : Words Letter (dimPB o B - 1)) :
    rowL φ o B x t ∈ adRows (AlgebraicClosure F) (Fin 3 × Fin s) o B := by
  rw [← rowL_eq]
  exact Submodule.subset_span ⟨_, rfl⟩


/-- (F2′) at a triple `x` in terms of the rows `rowL x t`. -/
theorem isWitness_isF2Prime_iff (x : Fin 3 → SpecialLinearGroup n F) :
    IsWitness (IsF2Prime o B) φ x ↔
      ∀ v : Mon (SlIndex o × SlIndex o) B → AlgebraicClosure F,
        (∀ t : Words Letter (dimPB o B - 1), v ⬝ᵥ rowL φ o B x t = 0) →
        ∀ g : SpecialLinearGroup (Fin 3 × Fin s) (AlgebraicClosure F),
          v ⬝ᵥ monVec _ B (adPoint o g) = 0 := by
  set ψ := algebraMap F (AlgebraicClosure F)
  have hmap : (blockGroup (gram φ fun i => toGLin (x i))).map (SpecialLinearGroup.map ψ) =
      Subgroup.closure (Set.range fun l => SpecialLinearGroup.map ψ (gl φ x l)) := by
    rw [← closure_range_gl, MonoidHom.map_closure, ← Set.range_comp]
    rfl
  have hg : ∀ l, ∃ l', SpecialLinearGroup.map ψ (gl φ x l') =
      (SpecialLinearGroup.map ψ (gl φ x l))⁻¹ := fun l => by
    obtain ⟨l', hl'⟩ := exists_gl_eq_inv φ x l
    exact ⟨l', by rw [hl', map_inv]⟩
  change IsPolyAdDense o B ((blockGroup (gram φ fun i => toGLin (x i))).map
    (SpecialLinearGroup.map ψ)) ↔ _
  rw [hmap, isPolyAdDense_closure_iff o _ hg B]
  refine forall_congr' fun v => ?_
  exact imp_congr (forall_congr' fun t => by rw [rowL_eq φ o B x t]) Iff.rfl

end Main

section F2Certificate

variable {s : ℕ} {F : Type u} [Field F] {n : Type*} [Fintype n] [DecidableEq n]
  {h : SpecialLinearGroup n F} (φ : RankFactorization ((toGLin h : End F (n → F)) - 1) s)
  (o : Fin 3 × Fin s) (B : ℕ)

/-- The matrix of the rows `rowL x t`. -/
noncomputable def rowMat (x : Fin 3 → SpecialLinearGroup n F) :
    Matrix (Words Letter (dimPB o B - 1)) (Mon (SlIndex o × SlIndex o) B) (AlgebraicClosure F) :=
  Matrix.of (rowL φ o B x)

theorem dotProduct_eq_zero_of_mem_span {α : Type*} [Fintype α] {L : Type*} [Field L]
    {S : Set (α → L)} (v : α → L) (hv : ∀ s ∈ S, v ⬝ᵥ s = 0) :
    ∀ s ∈ Submodule.span L S, v ⬝ᵥ s = 0 := by
  intro s hs
  induction hs using Submodule.span_induction with
  | mem x hx => exact hv x hx
  | zero => simp
  | add x y _ _ hx hy => simp [dotProduct_add, hx, hy]
  | smul a x _ hx => simp [dotProduct_smul, hx]

theorem rowMat_rank_le (x : Fin 3 → SpecialLinearGroup n F) :
    (rowMat φ o B x).rank ≤ finrank (AlgebraicClosure F)
      (adRows (AlgebraicClosure F) (Fin 3 × Fin s) o B) := by
  rw [Matrix.rank_eq_finrank_span_row]
  refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
  rintro _ ⟨t, rfl⟩
  exact rowL_mem φ o B x t

theorem isWitness_isF2Prime_iff_rank (x : Fin 3 → SpecialLinearGroup n F) :
    IsWitness (IsF2Prime o B) φ x ↔
      finrank (AlgebraicClosure F) (adRows (AlgebraicClosure F) (Fin 3 × Fin s) o B) ≤
        (rowMat φ o B x).rank := by
  rw [isWitness_isF2Prime_iff]
  have hrows : ∀ t, (rowMat φ o B x).row t = rowL φ o B x t := fun t => rfl
  constructor
  · intro H
    have hle : adRows (AlgebraicClosure F) (Fin 3 × Fin s) o B ≤
        Submodule.span (AlgebraicClosure F) (Set.range (rowMat φ o B x).row) := by
      refine le_of_forall_dotProduct_eq_zero fun v hv => ?_
      have hg := H v fun t => hv _ (Submodule.subset_span ⟨t, rfl⟩)
      exact dotProduct_eq_zero_of_mem_span v (by rintro _ ⟨g, rfl⟩; exact hg g)
    rw [Matrix.rank_eq_finrank_span_row]
    exact Submodule.finrank_mono hle
  · intro hr v hv g
    have hle : Submodule.span (AlgebraicClosure F) (Set.range (rowMat φ o B x).row) ≤
        adRows (AlgebraicClosure F) (Fin 3 × Fin s) o B :=
      Submodule.span_le.2 (by rintro _ ⟨t, rfl⟩; exact rowL_mem φ o B x t)
    have heq := Submodule.eq_of_le_of_finrank_le hle (by
      rwa [← Matrix.rank_eq_finrank_span_row])
    have : monVec _ B (adPoint o g) ∈
        Submodule.span (AlgebraicClosure F) (Set.range (rowMat φ o B x).row) := by
      rw [heq]; exact Submodule.subset_span ⟨g, rfl⟩
    exact dotProduct_eq_zero_of_mem_span v (by rintro _ ⟨t, rfl⟩; rw [hrows]; exact hv t) _ this

/-- The certificate `f_2'` for (F2′). -/
theorem exists_certificate_polyAdDense {y : Fin 3 → SpecialLinearGroup n F}
    (hy : IsWitness (IsF2Prime o B) φ y) :
    ∃ f, IsWitnessCertificate (IsF2Prime o B) φ (2 * B * dimPB o B ^ 2) y f := by
  have hyr := (isWitness_isF2Prime_iff_rank φ o B y).1 hy
  have hrk : (rowMat φ o B y).rank =
      finrank (AlgebraicClosure F) (adRows (AlgebraicClosure F) (Fin 3 × Fin s) o B) :=
    le_antisymm (rowMat_rank_le φ o B y) hyr
  obtain ⟨κ, _, _, r, c, hcard, hunit⟩ := exists_isUnit_submatrix (rowMat φ o B y)
  let Q : Matrix κ κ (MvPolynomial (Fin 3 × ((n × Fin s) ⊕ (Fin s × n))) F) :=
    Matrix.of fun a b => monPoly φ o B (dimPB o B - 1) (r a) (c b)
  have hsub : ∀ x, (rowMat φ o B x).submatrix r c =
      (algebraMap F (AlgebraicClosure F)).mapMatrix ((evalConj φ x).mapMatrix Q) := fun x => by
    ext a b
    rfl
  have hQ : ∀ x, evalConj φ x Q.det ≠ 0 ↔ IsUnit ((rowMat φ o B x).submatrix r c) := by
    intro x
    have e : ((algebraMap F (AlgebraicClosure F)).mapMatrix ((evalConj φ x).mapMatrix Q)).det =
        algebraMap F (AlgebraicClosure F) (evalConj φ x Q.det) := by
      rw [← RingHom.map_det, ← RingHom.map_det]
    rw [hsub, Matrix.isUnit_iff_isUnit_det, e, isUnit_iff_ne_zero]
    exact (map_ne_zero _).symm
  have hdim : finrank (AlgebraicClosure F) (adRows (AlgebraicClosure F) (Fin 3 × Fin s) o B) ≤
      dimPB o B := by
    refine (Submodule.finrank_le _).trans ?_
    rw [Module.finrank_fintype_fun_eq_card, dimPB, Nat.card_eq_fintype_card]
  refine ⟨Q.det, fun i => ?_, (hQ y).2 hunit, fun x hx => ?_⟩
  · refine (slotDegree_det (d := B * (2 * (dimPB o B - 1))) fun a b => ?_).trans ?_
    · exact slotDegree_monPoly φ o B _ i _ _
    · rw [hcard, hrk]
      calc _ ≤ dimPB o B * (B * (2 * dimPB o B)) := by
            refine Nat.mul_le_mul hdim (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_))
            omega
        _ = 2 * B * dimPB o B ^ 2 := by ring
  · have hu := (hQ x).1 hx
    have := card_le_rank_of_isUnit_submatrix _ r c hu
    exact (isWitness_isF2Prime_iff_rank φ o B x).2 (by rw [← hrk, ← hcard]; exact this)

end F2Certificate

section Prop66

/-- **Proposition 6.7** (`prop:certificateq`): strong fullness is uniformly certified in degree
`D(s) = 2 s + 2 B (dim P_B)² + (N K)³`, where `N = 3 s`. -/
theorem isUniformlyCertified_isStronglyFull (p s B K : ℕ) (o : Fin 3 × Fin s) :
    IsUniformlyCertified.{u} (s := s) p (fun _ _ Γ => IsStronglyFull B K o Γ)
      (2 * s + 2 * B * dimPB o B ^ 2 + (3 * s * K) ^ 3) := by
  intro F _ _ n _ _ _ h φ y hy
  obtain ⟨f₁, h₁⟩ := exists_certificate_isUnit φ (y := y) hy.isUnit
  obtain ⟨f₂, h₂⟩ := exists_certificate_polyAdDense φ o B (y := y) hy.polyAdDense
  obtain ⟨f₃, h₃⟩ := exists_certificate_lt_card φ (y := y) (3 * s * K) hy.lt_card
  have h₄ := (h₁.mul h₂).mul h₃
  exact ⟨_, h₄.slotDegree_le, h₄.eval_ne_zero, fun x hx =>
    let ⟨⟨a, b⟩, c⟩ := h₄.of_eval_ne_zero x hx
    ⟨a, b, c⟩⟩

/-- Strong fullness does not depend on the field (§6.3, before Proposition 6.9): by (`eq:F2rank`)
and Lemma 6.5 (`lem:fieldindep`), see `isStronglyFull_map_iff`. -/
theorem fieldIndependent_isStronglyFull (p s B K : ℕ) (o : Fin 3 × Fin s) :
    FieldIndependent.{u} (s := s) p fun _ _ Γ => IsStronglyFull B K o Γ :=
  fun _ _ _ _ _ _ Γ => (isStronglyFull_map_iff B K o Γ).symm

end Prop66
