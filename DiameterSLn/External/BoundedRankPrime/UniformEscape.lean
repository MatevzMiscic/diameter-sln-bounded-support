import DiameterSLn.External.BoundedRankPrime.StrongEscape

/-!
# [BDH21] helper H3: uniform escape from a hypersurface

A fixed short set `R` that works for every polynomial of degree `≤ D` and every left factor `Q`; see
[BDH21], Proposition 3.6.
-/

open scoped Pointwise

namespace BDH21

open BDH MvPolynomial Matrix Module

variable {n : Type} [Fintype n] [DecidableEq n] {L : Type} [Field L]

namespace UniformEscapeAux

/-- Left multiplication by `σ(g)` on `Mat_N(L) = 𝔸^{n × n}`. -/
noncomputable def leftRep {G : Type} [Group G] (σ : G →* SpecialLinearGroup n L) :
    Representation L G (n × n → L) where
  toFun g :=
    { toFun := fun x => matPt ((σ g : Matrix n n L) * toMat x)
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

/-- The matrix of `Y ↦ Q Y` on `𝔸^{n × n}`. -/
def lmat (Q : Matrix n n L) : Matrix (n × n) (n × n) L :=
  Matrix.of fun p q => if q.2 = p.2 then Q p.1 q.1 else 0

theorem lmat_mulVec (Q : Matrix n n L) (x : n × n → L) :
    (lmat Q).mulVec x = matPt (Q * toMat x) := by
  ext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, lmat, Matrix.of_apply, matPt, toMat, Matrix.mul_apply,
    Fintype.sum_prod_type, ite_mul, zero_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_ite_eq' Finset.univ j]
  simp

end UniformEscapeAux

open UniformEscapeAux in
/-- **H3**. For `σ : G → SL_N(L)` and a symmetric generating set `A` of `G` there is `R ⊆ A^k`, `k
= (N²
+ 1)^D`, `|R| ≤ k + 1`, such that for every polynomial `P` of degree `≤ D` and every matrix `Q`: if
`P(Q σ(g)) ≠ 0` for some `g ∈ G`, then `P(Q σ(a)) ≠ 0` for some `a ∈ R`. -/
theorem exists_uniform_escape (hT : TextbookFacts) [IsAlgClosed L] {G : Type} [Group G]
    (σ : G →* SpecialLinearGroup n L) {A : Set G} (hA : IsSymmGen A) (D : ℕ) :
    ∃ R : Finset G, R.card ≤ (Fintype.card n ^ 2 + 1) ^ D + 1 ∧
      (∀ a ∈ R, a ∈ A ^ (Fintype.card n ^ 2 + 1) ^ D) ∧
      ∀ (P : MvPolynomial (n × n) L), P.totalDegree ≤ D → ∀ Q : Matrix n n L,
        (∃ g : G, eval (matPt (Q * (σ g : Matrix n n L))) P ≠ 0) →
        ∃ a ∈ R, eval (matPt (Q * (σ a : Matrix n n L))) P ≠ 0 := by
  classical
  clear hT
  set k := (Fintype.card n ^ 2 + 1) ^ D with hk
  let W := restrictTotalDegree (n × n) L D
  let π := polyRep (Pi.basisFun L (n × n)) (leftRep σ) D
  let πd := Representation.dual π
  let ε : Dual L W :=
    (aeval (matPt (1 : Matrix n n L)) : MvPolynomial (n × n) L →ₐ[L] L).toLinearMap.comp
      W.subtype
  have hrepr : ∀ x : n × n → L, (Pi.basisFun L (n × n)).repr x = x := fun x => by
    ext p; simp
  -- the orbit of `ε` consists of the evaluations at the points `σ(g)`
  have hev : ∀ (g : G) (f : W), πd g ε f = eval (matPt (σ g : Matrix n n L)) (f : _) := by
    intro g f
    rw [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply]
    change eval (matPt (1 : Matrix n n L)) (π g⁻¹ f : MvPolynomial (n × n) L) = _
    have := eval_polyRep (Pi.basisFun L (n × n)) (leftRep σ) D g⁻¹ f (matPt 1)
    rw [hrepr, hrepr, inv_inv] at this
    have hg : leftRep σ g (matPt 1) = matPt (σ g : Matrix n n L) := by
      change matPt ((σ g : Matrix n n L) * toMat (matPt 1)) = _
      rw [toMat_matPt, Matrix.mul_one]
    rw [this, hg]
  have hε : ε ≠ 0 := by
    intro h
    have h1 := LinearMap.congr_fun h ⟨1, (mem_restrictTotalDegree _ _ _).2 (by simp)⟩
    simp [ε] at h1
  set S : Set (End L (Dual L W)) := πd '' A with hS
  have h1 : (1 : End L (Dual L W)) ∈ S := ⟨1, hA.one_mem, map_one πd⟩
  have hpow : ∀ j, S ^ j = πd '' (A ^ j) := fun j => (Set.image_pow πd A j).symm
  have horb : ∀ g : G, πd g ε ∈ invariantSpan S ε := fun g => by
    obtain ⟨j, hj⟩ := hA.exists_mem_pow g
    exact apply_mem_invariantSpan ε (k := j) (by rw [hpow]; exact ⟨g, hj, rfl⟩)
  set m := finrank L (invariantSpan S ε) - 1 with hm
  have hspan := span_image_pow_eq_invariantSpan h1 hε
  rw [← hm, hpow] at hspan
  -- the dimension bound
  have hdimW : finrank L (Dual L W) ≤ k := by
    rw [Subspace.dual_finrank_eq]
    have := finrank_restrictTotalDegree_le (K := L) (ι := n × n) D
    rw [Fintype.card_prod, ← sq] at this
    exact this
  have hmk : m ≤ k := by
    have := Submodule.finrank_le (invariantSpan S ε)
    omega
  -- a basis of `U` among the `a · ε`, `a ∈ A^m`
  set s : Set (Dual L W) := (fun e : End L (Dual L W) => e ε) '' (πd '' A ^ m) with hs
  obtain ⟨b, hbs, hbspan, hbli⟩ := exists_linearIndependent L s
  have hbfin : b.Finite := hbli.setFinite
  set t := hbfin.toFinset with ht
  have htli : LinearIndependent L (fun x => x : t → Dual L W) := by
    exact hbli.comp (fun x : t => (⟨x.1, hbfin.mem_toFinset.1 x.2⟩ : b))
      (fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h))
  have hmem : ∀ y ∈ t, ∃ g ∈ A ^ m, πd g ε = y := by
    intro y hy
    rw [ht, Set.Finite.mem_toFinset] at hy
    obtain ⟨_, ⟨g, hg, rfl⟩, rfl⟩ := hbs hy
    exact ⟨g, hg, rfl⟩
  let pre : Dual L W → G := fun y => if h : ∃ g ∈ A ^ m, πd g ε = y then h.choose else 1
  have hpre : ∀ y ∈ t, pre y ∈ A ^ m ∧ πd (pre y) ε = y := by
    intro y hy
    have h := hmem y hy
    have e : pre y = h.choose := by simp only [pre, h, dite_true]
    rw [e]
    exact h.choose_spec
  refine ⟨t.image pre, ?_, ?_, ?_⟩
  · exact (Finset.card_image_le.trans (htli.finset_card_le_finrank.trans hdimW)).trans
      (Nat.le_succ k)
  · intro a ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ha
    exact Set.pow_subset_pow_right hA.one_mem hmk (hpre y hy).1
  · intro P hP Q ⟨g, hg⟩
    by_contra hall
    push Not at hall
    let F : W := ⟨linSubst (lmat Q) P,
      (mem_restrictTotalDegree _ _ _).2 ((totalDegree_linSubst_le _ P).trans hP)⟩
    have hF : ∀ x : G, πd x ε F = eval (matPt (Q * (σ x : Matrix n n L))) P := fun x => by
      rw [hev]
      change eval _ (linSubst (lmat Q) P) = _
      rw [eval_linSubst, lmat_mulVec, toMat_matPt]
    -- every vector of `U` kills `F`
    let evF : Dual L W →ₗ[L] L := Module.Dual.eval L W F
    have hb : b ⊆ LinearMap.ker evF := by
      intro y hy
      have hyt : y ∈ t := by rw [ht, Set.Finite.mem_toFinset]; exact hy
      obtain ⟨-, hy'⟩ := hpre y hyt
      rw [SetLike.mem_coe, LinearMap.mem_ker, ← hy']
      change πd (pre y) ε F = 0
      rw [hF]
      exact hall _ (Finset.mem_image_of_mem pre hyt)
    have hU : invariantSpan S ε ≤ LinearMap.ker evF := by
      rw [← hspan, ← hbspan]
      exact Submodule.span_le.2 hb
    have := hU (horb g)
    rw [LinearMap.mem_ker] at this
    change πd g ε F = 0 at this
    rw [hF] at this
    exact hg this

end BDH21
