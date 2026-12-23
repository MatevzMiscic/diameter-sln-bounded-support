import DiameterSLn.External.Gerhardt.Frame
import DiameterSLn.External.Gerhardt.LemmaK

/-!
# Theorem 8.5: three conjugates generating a Zariski dense subgroup

## Main results

* `exists_frame_isZariskiDense`: Theorem 8.5 on the coordinates `Fin 3 × Fin s`.
* `exists_conj_isZariskiDense`: Theorem 8.5 for `h ∈ SL_n(F)`, `|n| = 3s`, `rank(h − 1) = s`:
  three conjugates of `h` generate a Zariski dense subgroup.

*Proof* (§8.5). `h − 1 = ι π`, `A = π ι`, `M = 1 + A`. Choose `(R₊, R₋)` off the zero set of the
product of the polynomial of Lemma K for both blocks (`lemmaK_both`), `det R₋`, `det R₀`
(`R₀ = A − R₊ − R₋`) and `(R₊ + R₋)₀₀`; this product is nonzero, so it has a non-root (`F` is
infinite). The frame (`exists_frame_charP`) gives `c₁, c₂, c₃` conjugate to `h` with the torus
`d(t)` in the closure of `H = ⟨c₁, c₂, c₃⟩`. Lemma 8.2 (`hD_mem_lieSub`, `wtProj_mem_lieSub`) and
Lemma K (`leviAlg_le_lieSub`) give `𝔩(U, Z) ⊆ lieSub H`, and `Ad(c₃)` the second Levi algebra.
Position (`Z ∩ c₃Z = 0`, `u₀ ∈ U ∩ c₃U \ (Z + c₃Z)`) and stability (`U + (c₃ − 1)U = V`) are block
computations; `isZariskiDense_of_twoLevi` concludes. The general `n` is reduced to `Fin 3 × Fin s`
by an equivalence `n ≃ Fin 3 × Fin s` (`AssemblyAux.reindexSL`).
-/

open Matrix BDH BDH.StarAux Module MvPolynomial

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace Cited.Gerhardt

namespace AssemblyAux

section Blocks

variable {F : Type} [Field F] {r : Type} [Fintype r] [DecidableEq r]

/-- The vector with blocks `a, b, c`. -/
def blkVec (a b c : r → F) : Fin 3 × r → F := fun p => ![a, b, c] p.1 p.2

theorem blkVec_mem_frameU (a b : r → F) : blkVec a b 0 ∈ (frameU : Submodule F (Fin 3 × r → F)) :=
  fun _ => rfl

/-- `c₃ v = v + 𝟙(R v)`. -/
theorem lkC_mulVec_apply (R : Fin 3 → Matrix r r F) (v : Fin 3 × r → F) (p : Fin 3 × r) :
    (lkC R *ᵥ v) p = v p + ∑ j, (R j *ᵥ fun l => v (j, l)) p.2 := by
  simp only [lkC, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
  congr 1
  simp only [mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type]

theorem lkC_mulVec_blkVec (R : Fin 3 → Matrix r r F) (a b c : r → F) (p : Fin 3 × r) :
    (lkC R *ᵥ blkVec a b c) p = blkVec a b c p + (R 0 *ᵥ a + R 1 *ᵥ b + R 2 *ᵥ c) p.2 := by
  rw [lkC_mulVec_apply, Fin.sum_univ_three]
  rfl

theorem eq_blkVec_of_mem_frameZ {w : Fin 3 × r → F} (hw : w ∈ (frameZ : Submodule F _)) :
    w = blkVec 0 0 (fun l => w (2, l)) := by
  funext ⟨i, l⟩
  fin_cases i
  · exact hw (0, l) (by simp)
  · exact hw (1, l) (by simp)
  · rfl

/-- `U ⊕ Z = V`. -/
theorem isCompl_frameU_frameZ :
    IsCompl (frameU : Submodule F (Fin 3 × r → F)) frameZ := by
  constructor
  · rw [Submodule.disjoint_def]
    intro v hU hZ
    funext ⟨i, l⟩
    by_cases hi : i = 2
    · subst hi; exact hU l
    · exact hZ (i, l) hi
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro v
    rw [Submodule.mem_sup]
    refine ⟨fun p => if p.1 = 2 then 0 else v p, fun l => by simp,
      fun p => if p.1 = 2 then v p else 0, fun p hp => by simp [hp], ?_⟩
    funext p
    by_cases hp : p.1 = 2 <;> simp [hp]

/-- `dim U ≥ 2`. -/
theorem two_le_finrank_frameU (i : r) :
    2 ≤ Module.finrank F (frameU : Submodule F (Fin 3 × r → F)) := by
  set x : (frameU : Submodule F (Fin 3 × r → F)) := ⟨Pi.single (0, i) 1, fun l => by simp⟩
  set y : (frameU : Submodule F (Fin 3 × r → F)) := ⟨Pi.single (1, i) 1, fun l => by simp⟩
  have hli : LinearIndependent F ![x, y] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h0 := congrFun (congrArg Subtype.val hab) (0, i)
    have h1 := congrFun (congrArg Subtype.val hab) (1, i)
    exact ⟨by simpa [x, y] using h0, by simpa [x, y] using h1⟩
  simpa using hli.fintype_card_le_finrank

/-- `Z ∩ c₃Z = 0` if `R₀` (the block `R 2`) is invertible. -/
theorem frameZ_inf_map_eq_bot (R : Fin 3 → Matrix r r F) (hR2 : IsUnit (R 2)) :
    (frameZ : Submodule F (Fin 3 × r → F)) ⊓ frameZ.map (mulVecLin (lkC R)) = ⊥ := by
  rw [eq_bot_iff]
  rintro v ⟨hvZ, w, hwZ, rfl⟩
  rw [Submodule.mem_bot]
  change lkC R *ᵥ w = 0
  have hw := eq_blkVec_of_mem_frameZ hwZ
  have hR : R 2 *ᵥ (fun l => w (2, l)) = 0 := by
    funext k
    have := hvZ (0, k) (by simp)
    change (lkC R *ᵥ w) (0, k) = 0 at this
    rw [hw, lkC_mulVec_blkVec] at this
    simpa [blkVec] using this
  have hw2 : (fun l => w (2, l)) = 0 :=
    (Matrix.mulVec_injective_iff_isUnit.2 hR2) (by rw [hR, mulVec_zero])
  rw [hw, hw2]
  funext ⟨i, l⟩
  rw [lkC_mulVec_blkVec]
  fin_cases i <;> simp [blkVec]

/-- **Position** (§8.5 step 4): `U ∩ c₃U ⊄ Z + c₃Z` if `R₋` is invertible and `(R₊ + R₋)u ≠ 0`. -/
theorem not_frameU_inf_le (R : Fin 3 → Matrix r r F) {Rm' : Matrix r r F} (hRm : R 1 * Rm' = 1)
    {u : r → F} (hu : (R 0 + R 1) *ᵥ u ≠ 0) :
    ¬ ((frameU : Submodule F (Fin 3 × r → F)) ⊓ frameU.map (mulVecLin (lkC R)) ≤
      frameZ ⊔ frameZ.map (mulVecLin (lkC R))) := by
  set b : r → F := -(Rm' *ᵥ (R 0 *ᵥ u))
  set u₀ := blkVec u b 0
  have hfix : lkC R *ᵥ u₀ = u₀ := by
    funext p
    rw [lkC_mulVec_blkVec]
    have : R 0 *ᵥ u + R 1 *ᵥ b + R 2 *ᵥ 0 = 0 := by
      simp only [b, mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc, hRm, Matrix.one_mul,
        mulVec_zero]
      abel
    rw [this]; simp [u₀]
  intro hle
  have hmem := hle ⟨blkVec_mem_frameU u b, u₀, blkVec_mem_frameU u b, hfix⟩
  obtain ⟨y, hy, z, ⟨w, hwZ, rfl⟩, hyz⟩ := Submodule.mem_sup.1 hmem
  have hw := eq_blkVec_of_mem_frameZ hwZ
  have hcomp : ∀ k, u k = b k := by
    intro k
    have h0 := congrFun hyz (0, k)
    have h1 := congrFun hyz (1, k)
    change y (0, k) + (lkC R *ᵥ w) (0, k) = u₀ (0, k) at h0
    change y (1, k) + (lkC R *ᵥ w) (1, k) = u₀ (1, k) at h1
    rw [hy (0, k) (by simp), hw, lkC_mulVec_blkVec] at h0
    rw [hy (1, k) (by simp), hw, lkC_mulVec_blkVec] at h1
    simp only [u₀, blkVec] at h0 h1
    have e0 : (R 2 *ᵥ fun l => w (2, l)) k = u k := by simpa using h0
    have e1 : (R 2 *ᵥ fun l => w (2, l)) k = b k := by simpa using h1
    rw [← e0, e1]
  have hub : u = b := funext hcomp
  apply hu
  have : R 1 *ᵥ u = -(R 0 *ᵥ u) := by
    conv_lhs => rw [hub]
    simp only [b, mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc, hRm, Matrix.one_mul]
  rw [add_mulVec, this, add_neg_cancel]

/-- **Stability** (§8.5 step 5): a subspace containing `U` and stable under `c₃` is everything, if
`R₋` is invertible. -/
theorem eq_top_of_frameU_le (R : Fin 3 → Matrix r r F) {Rm' : Matrix r r F} (hRm : R 1 * Rm' = 1)
    {Y : Submodule F (Fin 3 × r → F)} (hY : ∀ y ∈ Y, lkC R *ᵥ y ∈ Y) (hUY : frameU ≤ Y) :
    Y = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro v
  set w : r → F := fun l => v (2, l)
  set u₁ := blkVec 0 (Rm' *ᵥ w) 0
  have hu₁ : u₁ ∈ Y := hUY (blkVec_mem_frameU _ _)
  have hdiff : lkC R *ᵥ u₁ - u₁ = fun p => w p.2 := by
    funext p
    rw [Pi.sub_apply, lkC_mulVec_blkVec]
    simp [u₁, mulVec_mulVec, hRm]
  have h1 : (fun p : Fin 3 × r => w p.2) ∈ Y := hdiff ▸ Y.sub_mem (hY u₁ hu₁) hu₁
  have h2 : v - (fun p : Fin 3 × r => w p.2) ∈ Y := hUY fun l => by simp [w]
  simpa using Y.add_mem h2 h1

/-- `Ad(g⁻¹)` maps `𝔩(gU, gC)` into `𝔩(U, C)`. -/
theorem conj_mem_leviAlg {n : Type} [Fintype n] [DecidableEq n] {U C : Submodule F (n → F)}
    {g g' : Matrix n n F} (hgg : g' * g = 1) (hgg' : g * g' = 1) {X : Matrix n n F}
    (hX : X ∈ leviAlg (U.map (mulVecLin g)) (C.map (mulVecLin g))) :
    g' * X * g ∈ leviAlg U C := by
  obtain ⟨htr, hC, hU⟩ := hX
  refine ⟨?_, fun c hc => ?_, fun u hu => ?_⟩
  · rw [Matrix.trace_mul_cycle, hgg', Matrix.one_mul]
    exact htr
  · rw [← mulVec_mulVec, ← mulVec_mulVec, hC (g *ᵥ c) ⟨c, hc, rfl⟩, mulVec_zero]
  · obtain ⟨w, hw, hw'⟩ := hU _ ⟨u, hu, rfl⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    change g' *ᵥ (X *ᵥ (mulVecLin g u)) ∈ U
    rw [← hw', mulVecLin_apply, mulVec_mulVec, hgg, one_mulVec]
    exact hw

end Blocks

section Generic

variable {F : Type} [Field F] {r : Type} [Fintype r] [DecidableEq r]

theorem eval_det_lkGen (Rp Rm : Matrix r r F) :
    eval (lkPt Rp Rm) (lkGen (F := F) (r := r) true).det = Rm.det := by
  rw [RingHom.map_det]
  congr 1
  ext a b; simp [lkGen, lkPt]

theorem eval_det_R₀ (A Rp Rm : Matrix r r F) :
    eval (lkPt Rp Rm) (A.map C - lkGen (F := F) false - lkGen true).det = (A - Rp - Rm).det := by
  rw [RingHom.map_det]
  congr 1
  ext a b; simp [lkGen, lkPt]

theorem eval_lkPt_of (x : Bool × r × r → F) :
    lkPt (Matrix.of fun a b => x (false, a, b)) (Matrix.of fun a b => x (true, a, b)) = x := by
  funext ⟨β, a, b⟩; cases β <;> rfl

/-- **Genericity** (§8.5 (i)–(iii)): `R₊, R₋` with Lemma K for both blocks, `R₋` and
`R₀ = A − R₊ − R₋` invertible, and `(R₊ + R₋)_{ii} ≠ 0`. -/
theorem exists_generic [Infinite F] (A : Matrix r r F) {M Minv : Matrix r r F} (hM : M * Minv = 1)
    (i : r) :
    ∃ Rp Rm : Matrix r r F,
      IsKrylovFull (lkOpX Minv Rp Rm) (lkOpY Minv Rp Rm) (lkA0 Minv Rp Rm) ∧
      IsKrylovFull (lkOpX Minv Rm Rp) (lkOpY Minv Rm Rp) (lkA0 Minv Rm Rp) ∧
      IsUnit Rm.det ∧ IsUnit (A - Rp - Rm).det ∧ (Rp + Rm) i i ≠ 0 := by
  obtain ⟨P, hP, hfull⟩ := lemmaK_both hM
  set Q₁ : MvPolynomial (Bool × r × r) F := (lkGen true).det
  set Q₂ : MvPolynomial (Bool × r × r) F := (A.map C - lkGen false - lkGen true).det
  set Q₃ : MvPolynomial (Bool × r × r) F := X (false, i, i) + X (true, i, i)
  have hQ₁ : Q₁ ≠ 0 := LemmaKAux.poly_ne_zero_of_eval (lkPt 0 1) (by
    rw [eval_det_lkGen, det_one]; exact one_ne_zero)
  have hQ₂ : Q₂ ≠ 0 := LemmaKAux.poly_ne_zero_of_eval (lkPt (A - 1 - 1) 1) (by
    rw [eval_det_R₀, show A - (A - 1 - 1) - 1 = (1 : Matrix r r F) by abel, det_one]
    exact one_ne_zero)
  have hQ₃ : Q₃ ≠ 0 := LemmaKAux.poly_ne_zero_of_eval (lkPt 1 0) (by simp [Q₃, lkPt])
  have hprod : P * Q₁ * Q₂ * Q₃ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hP hQ₁) hQ₂) hQ₃
  obtain ⟨x, hx⟩ : ∃ x, eval x (P * Q₁ * Q₂ * Q₃) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hprod (MvPolynomial.funext fun x => by rw [hc x, map_zero])
  set Rp : Matrix r r F := Matrix.of fun a b => x (false, a, b)
  set Rm : Matrix r r F := Matrix.of fun a b => x (true, a, b)
  have hx' : lkPt Rp Rm = x := eval_lkPt_of x
  rw [← hx', map_mul, map_mul, map_mul] at hx
  simp only [mul_ne_zero_iff] at hx
  obtain ⟨⟨⟨hxP, hx₁⟩, hx₂⟩, hx₃⟩ := hx
  obtain ⟨hK, hK'⟩ := hfull Rp Rm hxP
  refine ⟨Rp, Rm, hK, hK', ?_, ?_, ?_⟩
  · rw [eval_det_lkGen] at hx₁; exact isUnit_iff_ne_zero.2 hx₁
  · rw [eval_det_R₀] at hx₂; exact isUnit_iff_ne_zero.2 hx₂
  · simpa [Q₃, lkPt, Rp, Rm] using hx₃

end Generic

section Reindex

variable {F : Type} [Field F]

/-- `SL_n(F) → SL_m(F)` along an equivalence `m ≃ n`. -/
def reindexSL {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (e : m ≃ n) :
    Matrix.SpecialLinearGroup n F →* Matrix.SpecialLinearGroup m F where
  toFun g := ⟨g.val.submatrix e e, by rw [det_submatrix_equiv_self, g.2]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by
    change (a.val * b.val).submatrix e e = a.val.submatrix e e * b.val.submatrix e e
    rw [submatrix_mul_equiv])

theorem reindexSL_apply {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) (g : Matrix.SpecialLinearGroup n F) (i j : m) :
    (reindexSL e g).val i j = g.val (e i) (e j) := rfl

theorem reindexSL_reindexSL {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) (g : Matrix.SpecialLinearGroup m F) : reindexSL e (reindexSL e.symm g) = g :=
  Subtype.ext (by funext i j; simp [reindexSL_apply])

/-- Zariski density is transported along `reindexSL`. -/
theorem isZariskiDense_of_reindexSL {m n : Type} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (e : m ≃ n) {K : Subgroup (Matrix.SpecialLinearGroup n F)}
    {H : Subgroup (Matrix.SpecialLinearGroup m F)} (hK : IsZariskiDense K)
    (hKH : K ≤ H.comap (reindexSL e)) : IsZariskiDense H := by
  intro f hf g
  set f' : MvPolynomial (n × n) F := rename (fun q : m × m => (e q.1, e q.2)) f
  have hev : ∀ M : Matrix.SpecialLinearGroup n F,
      eval (fun p => M.val p.1 p.2) f' = eval (fun p => (reindexSL e M).val p.1 p.2) f :=
    fun M => by rw [eval_rename]; rfl
  have hall := hK f' fun k hk => by rw [hev]; exact hf _ (hKH hk)
  have := hall (reindexSL e.symm g)
  rwa [hev, reindexSL_reindexSL] at this

/-- A rank factorization of `h − 1` transported along `reindexSL`. -/
def rankFactorizationReindex {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) {s : ℕ} {h : Matrix.SpecialLinearGroup n F}
    (φ : RankFactorization ((toGLin h : End F (n → F)) - 1) s) :
    RankFactorization ((toGLin (reindexSL e h) : End F (m → F)) - 1) s where
  inc := (LinearEquiv.funCongrLeft F F e).toLinearMap ∘ₗ φ.inc
  proj := φ.proj ∘ₗ (LinearEquiv.funCongrLeft F F e).symm.toLinearMap
  inc_injective := (LinearEquiv.funCongrLeft F F e).injective.comp φ.inc_injective
  proj_surjective := φ.proj_surjective.comp (LinearEquiv.funCongrLeft F F e).symm.surjective
  inc_comp_proj := by
    refine LinearMap.ext fun v => ?_
    have := LinearMap.congr_fun φ.inc_comp_proj ((LinearEquiv.funCongrLeft F F e).symm v)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this ⊢
    rw [this]
    funext i
    simp only [LinearMap.sub_apply, coe_toGLin, Module.End.one_apply, Pi.sub_apply,
      LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Matrix.toLin'_apply]
    congr 1
    · change (h.val *ᵥ _) (e i) = ((h.val.submatrix e e) *ᵥ v) i
      rw [submatrix_mulVec_equiv]
      rfl
    · simp [LinearEquiv.funCongrLeft, LinearEquiv.ofLinearMap, LinearMap.funLeft]

end Reindex

end AssemblyAux

open AssemblyAux FrameAux

/-- **Theorem 8.5 on the frame coordinates**: `F` algebraically closed,
uncountable, of characteristic `p`; `h ∈ SL(Fin 3 × Fin s)` with `rank(h − 1) = s ≥ 1`. Then three
conjugates of `h` generate a Zariski dense subgroup. -/
theorem exists_frame_isZariskiDense (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [IsAlgClosed F]
    [Uncountable F] [CharP F p] {s : ℕ} (hs : 1 ≤ s)
    {h : Matrix.SpecialLinearGroup (Fin 3 × Fin s) F}
    (φ : RankFactorization ((toGLin h : End F (Fin 3 × Fin s → F)) - 1) s) :
    ∃ c₁ c₂ c₃ : Matrix.SpecialLinearGroup (Fin 3 × Fin s) F,
      IsConj h c₁ ∧ IsConj h c₂ ∧ IsConj h c₃ ∧
      IsZariskiDense (Subgroup.closure {c₁, c₂, c₃}) := by
  set A := LinearMap.toMatrix' (φ.proj ∘ₗ φ.inc)
  set M : Matrix (Fin s) (Fin s) F := 1 + A
  set Minv : Matrix (Fin s) (Fin s) F := M⁻¹
  have hM : M * Minv = 1 := Matrix.mul_nonsing_inv M (by rw [det_one_add φ]; exact isUnit_one)
  set i₀ : Fin s := ⟨0, hs⟩
  obtain ⟨Rp, Rm, hK, hK', hRm, hR₀, hi₀⟩ := exists_generic A hM i₀
  have hRmU : IsUnit Rm := (Matrix.isUnit_iff_isUnit_det Rm).2 hRm
  obtain ⟨τ, -, -, c, hconj, hc, htor⟩ := exists_frame_charP p φ Rp Rm hRmU
  set R := frameR A Rp Rm
  set H := Subgroup.closure {c 0, c 1, c 2}
  have hcH : ∀ k, c k ∈ H := fun k => Subgroup.subset_closure (by fin_cases k <;> simp)
  -- the torus, `h_D` and the grading (Lemma 8.2)
  have hAinf : ({0}ᶜ : Set F).Infinite := (Set.finite_singleton 0).infinite_compl
  have hA0 : ∀ t ∈ ({0}ᶜ : Set F), t ≠ 0 := fun t ht => Set.mem_compl_singleton_iff.1 ht
  have hd : ∀ t ∈ ({0}ᶜ : Set F),
      matPt (torusD 1 1 t : Matrix (Fin 3 × Fin s) (Fin 3 × Fin s) F) ∈ zcl (sgSet H) :=
    fun t ht => htor H (hcH 0) (hcH 1) t (hA0 t ht)
  have hD := hD_mem_lieSub H (Matrix.mul_one 1) hAinf hA0 hd
  have hπ := fun X (hX : matPt X ∈ lieSub H) k =>
    wtProj_mem_lieSub H (Matrix.mul_one 1) hAinf hA0 hd hX k
  -- `c₃` and its inverse
  have hc2 : (c 2 : Matrix (Fin 3 × Fin s) (Fin 3 × Fin s) F) = lkC R := hc 2
  have hsumR : ∑ i, R i = M - 1 := by
    simp only [Fin.sum_univ_three, R, frameR, M]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    abel
  have hinv : ((c 2)⁻¹ : Matrix.SpecialLinearGroup (Fin 3 × Fin s) F).val =
      lkC fun i => lkDpr Minv (R i) := by
    have h1 := LemmaKAux.lkC_mul_lkC_dpr hM R hsumR
    calc ((c 2)⁻¹ : Matrix.SpecialLinearGroup (Fin 3 × Fin s) F).val
        = ((c 2)⁻¹ : Matrix.SpecialLinearGroup (Fin 3 × Fin s) F).val *
            (lkC R * lkC fun i => lkDpr Minv (R i)) := by rw [h1, Matrix.mul_one]
      _ = ((c 2)⁻¹ * c 2 : Matrix.SpecialLinearGroup (Fin 3 × Fin s) F).val *
            lkC fun i => lkDpr Minv (R i) := by
          rw [← hc2, ← Matrix.mul_assoc, Matrix.SpecialLinearGroup.coe_mul]
      _ = _ := by rw [inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  have hcg : ∀ g : Matrix.SpecialLinearGroup (Fin 3 × Fin s) F,
      (g : Matrix (Fin 3 × Fin s) (Fin 3 × Fin s) F) *
          ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3 × Fin s) F) :
            Matrix (Fin 3 × Fin s) (Fin 3 × Fin s) F) = 1 ∧
      ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3 × Fin s) F) :
          Matrix (Fin 3 × Fin s) (Fin 3 × Fin s) F) *
        (g : Matrix (Fin 3 × Fin s) (Fin 3 × Fin s) F) = 1 := fun g =>
    ⟨by rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.SpecialLinearGroup.coe_one],
      by rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one]⟩
  -- the first Levi algebra (§8.3, Lemma K, §8.5 steps 1–2)
  have hL := leviAlg_le_lieSub H Minv R (le_zclSub H (hcH 2)) hc2 hinv hπ hD hK hK'
  -- the second Levi algebra (§8.5 step 3)
  have hL' : ∀ X ∈ leviAlg ((frameU : Submodule F (Fin 3 × Fin s → F)).map
      (mulVecLin (c 2 : Matrix (Fin 3 × Fin s) (Fin 3 × Fin s) F)))
      (frameZ.map (mulVecLin (c 2 : Matrix (Fin 3 × Fin s) (Fin 3 × Fin s) F))),
      matPt X ∈ lieSub H := by
    intro X hX
    have hY := hL _ (conj_mem_leviAlg (hcg (c 2)).2 (hcg (c 2)).1 hX)
    have := conj_mem_lieSub H (le_zclSub H (hcH 2)) hY
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, (hcg (c 2)).1, Matrix.one_mul, Matrix.mul_assoc,
      (hcg (c 2)).1, Matrix.mul_one] at this
  have hRmR : R 1 * Rm⁻¹ = 1 := Matrix.mul_nonsing_inv Rm hRm
  refine ⟨c 0, c 1, c 2, hconj 0, hconj 1, hconj 2, ?_⟩
  refine isZariskiDense_of_twoLevi H isCompl_frameU_frameZ (two_le_finrank_frameU i₀) (hcH 2)
    hL hL' ?_ ?_ ?_
  · rw [hc2]
    exact frameZ_inf_map_eq_bot R ((Matrix.isUnit_iff_isUnit_det _).2 hR₀)
  · rw [hc2]
    refine not_frameU_inf_le R hRmR (u := Pi.single i₀ 1) fun h0 => hi₀ ?_
    have := congrFun h0 i₀
    simpa [R, frameR] using this
  · intro Y hY hUY
    refine eq_top_of_frameU_le R hRmR (fun y hy => ?_) hUY
    rw [← hc2]
    exact hY (c 2) (hcH 2) y hy

/-- **Theorem 8.5**: let `F` be algebraically closed and uncountable, of characteristic `p`, `|n|
= 3s`, `s ≥ 1`, and `h ∈ SL_n(F)` with `h − 1 = ι π` of rank `s`. Then three conjugates of `h`
generate a Zariski dense subgroup of `SL_n(F)`. -/
theorem exists_conj_isZariskiDense (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [IsAlgClosed F]
    [Uncountable F] [CharP F p] {s : ℕ} (hs : 1 ≤ s) {n : Type} [Fintype n] [DecidableEq n]
    (hn : Fintype.card n = 3 * s) {h : Matrix.SpecialLinearGroup n F}
    (φ : RankFactorization ((toGLin h : End F (n → F)) - 1) s) :
    ∃ c₁ c₂ c₃ : Matrix.SpecialLinearGroup n F, IsConj h c₁ ∧ IsConj h c₂ ∧ IsConj h c₃ ∧
      IsZariskiDense (Subgroup.closure {c₁, c₂, c₃}) := by
  let e : n ≃ Fin 3 × Fin s := Fintype.equivOfCardEq (by simp [hn])
  obtain ⟨c₁, c₂, c₃, h₁, h₂, h₃, hd⟩ :=
    exists_frame_isZariskiDense p F hs (rankFactorizationReindex e.symm φ)
  have hh : reindexSL e (reindexSL e.symm h) = h := reindexSL_reindexSL e h
  refine ⟨reindexSL e c₁, reindexSL e c₂, reindexSL e c₃, ?_, ?_, ?_, ?_⟩
  · rw [← hh]; exact (reindexSL e).map_isConj h₁
  · rw [← hh]; exact (reindexSL e).map_isConj h₂
  · rw [← hh]; exact (reindexSL e).map_isConj h₃
  · refine isZariskiDense_of_reindexSL e hd ((Subgroup.closure_le _).2 ?_)
    rintro g (rfl | rfl | rfl) <;> exact Subgroup.subset_closure (by simp)

end Cited.Gerhardt
