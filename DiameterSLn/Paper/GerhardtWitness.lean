import DiameterSLn.Paper.AlgebraicGroup
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import DiameterSLn.External.Gerhardt.Assembly
import DiameterSLn.Paper.Descent
import DiameterSLn.Paper.FullCertificate
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Order.CompletePartialOrder
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

/-!
# A witness over a large field (§5.4)

## Main results

* `Matrix.IsZariskiDense.adAbsIrreducible`: `Ad(H)` is absolutely irreducible for a Zariski dense
  subgroup `H` of `SL_N`, if the characteristic does not divide `N`.
* `exists_isWitness_isFull`: Lemma 5.12 (`lem:gerhardtwitness`).
-/

open Module MvPolynomial Matrix Matrix.SpecialLinearGroup

universe u

namespace Matrix

section Dense

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]
  {K : Subgroup (SpecialLinearGroup n F)}

theorem IsZariskiDense.mono (hK : IsZariskiDense K) {K' : Subgroup (SpecialLinearGroup n F)}
    (h : K ≤ K') : IsZariskiDense K' :=
  fun f hf => hK f fun g hg => hf g (h hg)

/-- An inhomogeneous linear equation which holds on a dense subgroup holds on `SL_n`. -/
theorem IsZariskiDense.linear_eq (hK : IsZariskiDense K) (l : Matrix n n F →ₗ[F] F) (c : F)
    (h : ∀ g ∈ K, l g.val = c) (g : SpecialLinearGroup n F) : l g.val = c := by
  have hev : ∀ M : Matrix n n F, eval (fun p : n × n => M p.1 p.2)
      (∑ p : n × n, C (l (Matrix.single p.1 p.2 1)) * X p - C c) = l M - c := fun M => by
    conv_rhs => rw [Matrix.matrix_eq_sum_single M]
    simp only [map_sub, map_sum, map_mul, eval_C, eval_X, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, ← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  have := hK _ (fun g hg => by rw [hev, h g hg, sub_self]) g
  rwa [hev, sub_eq_zero] at this

/-- A subspace invariant under a dense subgroup is invariant under `SL_n`. -/
theorem IsZariskiDense.mulVec_mem (hK : IsZariskiDense K) (U : Submodule F (n → F))
    (hU : ∀ g ∈ K, ∀ v ∈ U, g.val *ᵥ v ∈ U) (g : SpecialLinearGroup n F) {v : n → F}
    (hv : v ∈ U) : g.val *ᵥ v ∈ U := by
  by_contra hcon
  obtain ⟨ψ, hψ, hψU⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hcon inferInstance
  have h0 : ∀ w ∈ U, ψ w = 0 := fun w hw => by
    have : ψ w ∈ U.map ψ := ⟨w, hw, rfl⟩
    rwa [hψU, Submodule.mem_bot] at this
  let l : Matrix n n F →ₗ[F] F :=
    { toFun M := ψ (M *ᵥ v)
      map_add' A B := by rw [Matrix.add_mulVec, map_add]
      map_smul' c A := by rw [Matrix.smul_mulVec, map_smul, RingHom.id_apply] }
  exact hψ (hK.linear_eq l 0 (fun g hg => h0 _ (hU g hg v hv)) g)

/-- A vector fixed by a dense subgroup is fixed by `SL_n`. -/
theorem IsZariskiDense.mulVec_eq (hK : IsZariskiDense K) {v : n → F}
    (hv : ∀ g ∈ K, g.val *ᵥ v = v) (g : SpecialLinearGroup n F) : g.val *ᵥ v = v := by
  funext i
  let l : Matrix n n F →ₗ[F] F :=
    { toFun M := (M *ᵥ v) i
      map_add' A B := by rw [Matrix.add_mulVec, Pi.add_apply]
      map_smul' c A := by rw [Matrix.smul_mulVec, Pi.smul_apply, RingHom.id_apply] }
  exact hK.linear_eq l (v i) (fun g hg => congrFun (hv g hg) i) g

theorem transvection_mulVec {i j : n} (hij : i ≠ j) (c : F) (v : n → F) :
    (SpecialLinearGroup.transvection hij c).val *ᵥ v = v + Pi.single i (c * v j) := by
  change (1 + Matrix.single i j c) *ᵥ v = _
  rw [Matrix.add_mulVec, Matrix.one_mulVec]
  congr 1
  funext k
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j (fun b _ hb => by simp [hb.symm])
    (by simp), Pi.single_apply, Matrix.single_apply]
  by_cases hk : k = i
  · simp [hk]
  · simp [hk, Ne.symm hk]

/-- `SL_n(F)` acts irreducibly on `F ^ n`. -/
theorem eq_bot_or_eq_top_of_mulVec_mem (U : Submodule F (n → F))
    (hU : ∀ (g : SpecialLinearGroup n F), ∀ v ∈ U, g.val *ᵥ v ∈ U) : U = ⊥ ∨ U = ⊤ := by
  by_cases h0 : U = ⊥
  · exact Or.inl h0
  right
  obtain ⟨v, hv, hv0⟩ := U.ne_bot_iff.1 h0
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv0
  have hstep : ∀ w ∈ U, ∀ a b : n, a ≠ b → w b ≠ 0 → Pi.single a (1 : F) ∈ U := by
    intro w hw a b hab hwb
    have h1 := U.sub_mem (hU (SpecialLinearGroup.transvection hab (w b)⁻¹) w hw) hw
    rwa [transvection_mulVec, add_sub_cancel_left, inv_mul_cancel₀ hwb] at h1
  have hsingle : ∀ a, Pi.single a (1 : F) ∈ U := by
    intro a
    by_cases haj : a = j
    · subst haj
      by_cases hn : ∃ b, b ≠ a
      · obtain ⟨b, hb⟩ := hn
        exact hstep _ (hstep v hv b a hb hj) a b hb.symm (by simp)
      · push Not at hn
        have : Pi.single a (1 : F) = (v a)⁻¹ • v := by
          funext k
          rw [hn k, Pi.single_eq_same, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hj]
        rw [this]
        exact U.smul_mem _ hv
    · exact hstep v hv a j haj hj
  refine Submodule.eq_top_iff'.2 fun w => ?_
  have : w = ∑ a, w a • Pi.single a (1 : F) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [this]
  exact U.sum_mem fun a _ => U.smul_mem _ (hsingle a)

theorem eq_zero_of_mulVec_eq [Nontrivial n] {v : n → F}
    (hv : ∀ g : SpecialLinearGroup n F, g.val *ᵥ v = v) : v = 0 := by
  funext j
  obtain ⟨i, hij⟩ := exists_ne j
  have h1 := congrFun (hv (SpecialLinearGroup.transvection hij 1)) i
  rw [transvection_mulVec, Pi.add_apply, Pi.single_eq_same, one_mul] at h1
  simpa using h1

/-- A Zariski dense subgroup of `SL_n` over an infinite field is infinite. -/
theorem IsZariskiDense.infinite [Infinite F] [Nontrivial n] (hK : IsZariskiDense K) :
    Infinite K := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  cases nonempty_fintype K
  obtain ⟨i, j, hij⟩ := exists_pair_ne n
  have h1 := hK (∏ k : K, (X (i, j) - C (k.1.val i j))) fun g hg => by
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨g, hg⟩) (by simp)
  refine Set.infinite_univ (α := F) ((Set.finite_range fun k : K => k.1.val i j).subset ?_)
  intro c _
  have h2 := h1 (SpecialLinearGroup.transvection hij c)
  rw [map_prod] at h2
  obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 h2
  rw [map_sub, eval_X, eval_C, sub_eq_zero] at hk
  refine ⟨k, hk.symm.trans ?_⟩
  change (1 + Matrix.single i j c) i j = c
  simp [hij]

/-- If the characteristic does not divide `n`, then `Ad(K)` is absolutely irreducible for every
Zariski dense subgroup `K` of `SL_n` over an algebraically closed field. -/
theorem IsZariskiDense.adAbsIrreducible [IsAlgClosed F] [Nontrivial n]
    (hn : (Fintype.card n : F) ≠ 0) (hK : IsZariskiDense K) : AdAbsIrreducible K := by
  obtain ⟨o⟩ := (inferInstance : Nonempty n)
  rw [adAbsIrreducible_iff_span o]
  have hinf : Infinite F := IsAlgClosed.instInfinite
  have htop : adSpan o (⊤ : Subgroup (SpecialLinearGroup n F)) = ⊤ := by
    refine AdIrreducible.adSpan_eq_top o ?_
    have hF : ∃ c : F, c ≠ 0 ∧ c ≠ 1 := by
      classical
      obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset F)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      exact ⟨c, hc⟩
    obtain ⟨h1, h2⟩ := (Representation.isIrreducible_iff _).1 (adRep_isIrreducible hn hF)
    exact (Representation.isIrreducible_iff _).2
      ⟨h1, fun L hL => h2 L fun g => hL ⟨g, Subgroup.mem_top g⟩⟩
  by_contra hne
  obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  let Y : Matrix n n (MvPolynomial (n × n) F) := Matrix.of fun a b => X (a, b)
  let f : MvPolynomial (n × n) F := ∑ a, ∑ b,
    C (φ (Matrix.single a b 1)) * adMat o Y Y.adjugate a b
  have hev : ∀ g : SpecialLinearGroup n F, eval (fun p => g.val p.1 p.2) f =
      φ (adMat o g.val (g⁻¹).val) := fun g => by
    have hY : Y.map (eval fun p : n × n => g.val p.1 p.2) = g.val := by
      ext a b
      exact eval_X _
    have hY' : Y.adjugate.map (eval fun p : n × n => g.val p.1 p.2) = (g⁻¹).val := by
      rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply, hY]
      rfl
    have hent : ∀ a b, eval (fun p : n × n => g.val p.1 p.2) (adMat o Y Y.adjugate a b) =
        adMat o g.val (g⁻¹).val a b := fun a b => by
      have h1 := congrFun (congrFun (adMat_map (eval fun p : n × n => g.val p.1 p.2) o Y
        Y.adjugate) a) b
      rw [hY, hY'] at h1
      exact h1
    conv_rhs => rw [Matrix.matrix_eq_sum_single (adMat o g.val (g⁻¹).val)]
    simp only [f, map_sum, map_mul, eval_C, hent]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [mul_comm, ← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  have hall := hK f fun g hg => by
    rw [hev]
    exact hφ (Submodule.subset_span ⟨g, hg, rfl⟩)
  have hle : adSpan o (⊤ : Subgroup (SpecialLinearGroup n F)) ≤ LinearMap.ker φ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g, -, rfl⟩
    exact (hev g).symm.trans (hall g)
  rw [htop, top_le_iff] at hle
  exact hφ0 (LinearMap.ker_eq_top.1 hle)

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Conjugation by a pair of mutually inverse matrices, from `SL_n` to `SL_m`. -/
def conjSL (T : Matrix n m F) (T' : Matrix m n F) (h : T * T' = 1) (h' : T' * T = 1) :
    SpecialLinearGroup n F →* SpecialLinearGroup m F where
  toFun g := ⟨T' * g.val * T, by rw [Matrix.det_conj_of_mul_eq_one h' h, g.2]⟩
  map_one' := Subtype.ext (by
    change T' * (1 : Matrix n n F) * T = 1
    rw [Matrix.mul_one, h'])
  map_mul' a b := Subtype.ext (by
    change T' * (a.val * b.val) * T = T' * a.val * T * (T' * b.val * T)
    calc T' * (a.val * b.val) * T = T' * a.val * (T * T') * b.val * T := by
          rw [h, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc])

/-- Zariski density is invariant under conjugation. -/
theorem IsZariskiDense.of_conjSL {H : Subgroup (SpecialLinearGroup m F)} (hK : IsZariskiDense K)
    (T : Matrix n m F) (T' : Matrix m n F) (h : T * T' = 1) (h' : T' * T = 1)
    (hKH : K ≤ H.comap (conjSL T T' h h')) : IsZariskiDense H := by
  intro f hf g
  let q : m × m → MvPolynomial (n × n) F := fun p =>
    ∑ b, (∑ a, C (T' p.1 a) * X (a, b)) * C (T b p.2)
  have hq : ∀ (M : SpecialLinearGroup n F) p, eval (fun p => M.val p.1 p.2) (q p) =
      (conjSL T T' h h' M).val p.1 p.2 := fun M p => by
    change _ = (T' * M.val * T) p.1 p.2
    simp only [q, map_sum, map_mul, eval_C, eval_X, Matrix.mul_apply]
  have hev : ∀ (f : MvPolynomial (m × m) F) (M : SpecialLinearGroup n F),
      eval (fun p => M.val p.1 p.2) (aeval q f) =
        eval (fun p => (conjSL T T' h h' M).val p.1 p.2) f := fun f M => by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
    | mul_X a p ha => rw [map_mul, map_mul, ha, aeval_X, hq, map_mul, eval_X]
  have hall := hK (aeval q f) fun k hk => by
    rw [hev]
    exact hf _ (hKH hk)
  have hg : conjSL T T' h h' (conjSL T' T h' h g) = g := Subtype.ext (by
    change T' * (T * g.val * T') * T = g.val
    calc T' * (T * g.val * T') * T = T' * T * g.val * (T' * T) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h', Matrix.one_mul, Matrix.mul_one])
  have := hall (conjSL T' T h' h g)
  rwa [hev, hg] at this

end Dense

end Matrix

section Eigenspaces

variable {F : Type u} [Field F] {n : Type*} [Fintype n] [DecidableEq n] {s : ℕ}
  {h : SpecialLinearGroup n F} (φ : RankFactorization ((toGLin h : End F (n → F)) - 1) s)

include φ in
theorem RankFactorization.ker_eq_ker_proj :
    LinearMap.ker ((toGLin h : End F (n → F)) - 1) = LinearMap.ker φ.proj := by
  rw [(congrArg LinearMap.ker φ.inc_comp_proj).symm]
  exact LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 φ.inc_injective)

include φ in
/-- In dimension `3 s`, the fixed space of `h` has dimension `2 s`, and every other eigenspace meets
it trivially, so has dimension at most `s`. -/
theorem RankFactorization.finrank_eigenspace_le (hn : Fintype.card n = 3 * s) (μ : F) :
    finrank F (Module.End.eigenspace (Matrix.toLin' h.val) μ) ≤ 2 * s := by
  have hker := φ.finrank_ker_add
  have hfix : Module.End.eigenspace (Matrix.toLin' h.val) 1 = LinearMap.ker φ.proj := by
    rw [← φ.ker_eq_ker_proj, Module.End.eigenspace_def, coe_toGLin]
    simp
  by_cases hμ : μ = 1
  · subst hμ
    rw [hfix]
    omega
  · have hdisj : Module.End.eigenspace (Matrix.toLin' h.val) μ ⊓ LinearMap.ker φ.proj = ⊥ := by
      rw [eq_bot_iff]
      intro v ⟨hv1, hv2⟩
      rw [← hfix] at hv2
      have hv1 := Module.End.mem_eigenspace_iff.1 hv1
      have hv2 := Module.End.mem_eigenspace_iff.1 hv2
      rw [one_smul, hv1] at hv2
      have : (μ - 1) • v = 0 := by rw [sub_smul, one_smul, hv2, sub_self]
      rcases smul_eq_zero.1 this with h0 | h0
      · exact absurd (sub_eq_zero.1 h0) hμ
      · exact h0
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq
      (Module.End.eigenspace (Matrix.toLin' h.val) μ) (LinearMap.ker φ.proj)
    rw [hdisj, finrank_bot] at h1
    have h2 := Submodule.finrank_le (Module.End.eigenspace (Matrix.toLin' h.val) μ ⊔
      LinearMap.ker φ.proj)
    rw [Module.finrank_fintype_fun_eq_card] at h2
    omega

include φ in
/-- If `h` has support `s ≥ 1` in dimension `3 s`, then `h` is not central. -/
theorem RankFactorization.not_mem_center (hn : Fintype.card n = 3 * s) (hs : 1 ≤ s) :
    h ∉ Subgroup.center (SpecialLinearGroup n F) := by
  intro hc
  obtain ⟨r, -, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hc
  have hall : Module.End.eigenspace (Matrix.toLin' h.val) r = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rw [Module.End.mem_eigenspace_iff, ← hr]
    simp [Matrix.toLin'_apply]
  have := φ.finrank_eigenspace_le hn r
  rw [hall, finrank_top, Module.finrank_fintype_fun_eq_card] at this
  omega

end Eigenspaces


section Triple

variable {F : Type u} [Field F] {n : Type*} [Fintype n] [DecidableEq n]

/-- The subgroup generated by a family of matrices fixing a vector fixes it. -/
theorem mulVec_eq_of_mem_closure {ι : Type*} (c : ι → SpecialLinearGroup n F) (v : n → F)
    (hv : ∀ i, (c i).val *ᵥ v = v) {g : SpecialLinearGroup n F}
    (hg : g ∈ Subgroup.closure (Set.range c)) : g.val *ᵥ v = v := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hv i
  | one => exact Matrix.one_mulVec v
  | mul x y _ _ hx hy => rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hy, hx]
  | inv x _ hx =>
    calc (x⁻¹).val *ᵥ v = (x⁻¹).val *ᵥ (x.val *ᵥ v) := by rw [hx]
      _ = v := by
        rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]

/-- The subgroup generated by a family of matrices, each of which moves vectors of `U` only by
elements of `U`, preserves `U`. -/
theorem mulVec_mem_of_mem_closure {ι : Type*} (c : ι → SpecialLinearGroup n F)
    (U : Submodule F (n → F))
    (hc : ∀ i, ∀ v ∈ U, (c i).val *ᵥ v - v ∈ U ∧ ((c i)⁻¹).val *ᵥ v - v ∈ U)
    {g : SpecialLinearGroup n F} (hg : g ∈ Subgroup.closure (Set.range c)) :
    (∀ v ∈ U, g.val *ᵥ v ∈ U) ∧ ∀ v ∈ U, (g⁻¹).val *ᵥ v ∈ U := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨fun v hv => by simpa using U.add_mem (hc i v hv).1 hv,
      fun v hv => by simpa using U.add_mem (hc i v hv).2 hv⟩
  | one => exact ⟨fun v hv => by simpa using hv, fun v hv => by simpa using hv⟩
  | mul x y _ _ hx hy =>
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
      exact hx.1 _ (hy.1 v hv)
    · rw [_root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
      exact hy.2 _ (hx.2 v hv)
  | inv x _ hx => exact ⟨fun v hv => by simpa using hx.2 v hv, fun v hv => by simpa using hx.1 v hv⟩

end Triple

section Full

variable {F : Type u} [Field F] {n : Type*} [Fintype n] [DecidableEq n] {s : ℕ}
  {h : SpecialLinearGroup n F} (φ : RankFactorization ((toGLin h : End F (n → F)) - 1) s)
  (z : Fin 3 → SpecialLinearGroup n F)

/-- The conjugates `z_i h z_i⁻¹` as elements of `SL_n`. -/
def conjTriple (z : Fin 3 → SpecialLinearGroup n F) (h : SpecialLinearGroup n F) :
    Fin 3 → SpecialLinearGroup n F := fun i => z i * h * (z i)⁻¹

theorem toGLin_conjTriple (i : Fin 3) :
    toGLin (z i) * toGLin h * (toGLin (z i))⁻¹ = toGLin (conjTriple z h i) := by
  simp [conjTriple, map_mul, map_inv]

include φ in
/-- If the conjugates `z_i h z_i⁻¹` generate a Zariski dense subgroup of `SL_n`, then the triple is
in block position with block `F ^ n`, so that its Gram matrix is invertible (`F1`). -/
theorem isUnit_gram_of_dense (hn : Fintype.card n = 3 * s) (hs : 1 ≤ s) (hh : h ≠ 1)
    (hK : IsZariskiDense (Subgroup.closure (Set.range (conjTriple z h)))) :
    IsUnit (gram φ fun i => toGLin (z i)) := by
  have hnt : Nontrivial n := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  set c := conjTriple z h with hc
  have hblock : gramBlock (toGLin h) (fun i => toGLin (z i)) =
      ⨆ i, LinearMap.range (Matrix.toLin' (c i).val - 1) := by
    simp only [gramBlock, toGLin_conjTriple]
    rfl
  have hcob : gramCoblock (toGLin h) (fun i => toGLin (z i)) =
      ⨅ i, LinearMap.ker (Matrix.toLin' (c i).val - 1) := by
    simp only [gramCoblock, toGLin_conjTriple]
    rfl
  have hU : gramBlock (toGLin h) (fun i => toGLin (z i)) = ⊤ := by
    set U := gramBlock (toGLin h) (fun i => toGLin (z i))
    have hgen : ∀ i, ∀ v ∈ U, (c i).val *ᵥ v - v ∈ U ∧ ((c i)⁻¹).val *ᵥ v - v ∈ U := by
      intro i v hv
      have hle : LinearMap.range (Matrix.toLin' (c i).val - 1) ≤ U := by
        rw [hblock]
        exact le_iSup (fun i => LinearMap.range (Matrix.toLin' (c i).val - 1)) i
      refine ⟨hle ⟨v, by simp [Matrix.toLin'_apply]⟩, ?_⟩
      have h1 : ((c i)⁻¹).val *ᵥ v - v =
          -((Matrix.toLin' (c i).val - 1) (((c i)⁻¹).val *ᵥ v)) := by
        simp only [LinearMap.sub_apply, Matrix.toLin'_apply, Module.End.one_apply,
          Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
        abel
      rw [h1]
      exact U.neg_mem (hle ⟨_, rfl⟩)
    rcases eq_bot_or_eq_top_of_mulVec_mem U (fun g v hv =>
      hK.mulVec_mem U (fun g hg v hv => (mulVec_mem_of_mem_closure c U hgen hg).1 v hv) g hv)
      with hbot | htop
    · exfalso
      have h0 : (c 0).val = 1 := by
        refine Matrix.toLin'.injective ?_
        rw [Matrix.toLin'_one, ← sub_eq_zero, ← LinearMap.range_eq_bot]
        rw [eq_bot_iff, ← hbot, hblock]
        exact le_iSup (fun i => LinearMap.range (Matrix.toLin' (c i).val - 1)) 0
      refine hh ?_
      have h1 : c 0 = 1 := Subtype.ext h0
      simpa [hc, conjTriple] using h1
    · exact htop
  have hW : gramCoblock (toGLin h) (fun i => toGLin (z i)) = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    rw [hcob, Submodule.mem_iInf] at hw
    have hfix : ∀ i, (c i).val *ᵥ w = w := fun i => by
      have := hw i
      rwa [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.toLin'_apply, Module.End.one_apply,
        sub_eq_zero] at this
    have := eq_zero_of_mulVec_eq (hK.mulVec_eq (fun g hg => mulVec_eq_of_mem_closure c w hfix hg))
    rw [this]
    exact Submodule.zero_mem _
  rw [gram_isUnit_iff φ]
  refine ⟨?_, ?_⟩
  · rw [IsBlockPosition, hU, hW]
    exact isCompl_top_bot
  · rw [hU, finrank_top, Module.finrank_fintype_fun_eq_card, hn, Fintype.card_fin]

include φ in
/-- If the conjugates generate a Zariski dense subgroup of `SL_n` and the Gram matrix is
invertible, then `H = ⟨ĥ_1, ĥ_2, ĥ_3⟩` is Zariski dense in `SL_{3 s}`. -/
theorem isZariskiDense_blockGroup (hn : Fintype.card n = 3 * s)
    (hΓ : IsUnit (gram φ fun i => toGLin (z i)))
    (hK : IsZariskiDense (Subgroup.closure (Set.range (conjTriple z h)))) :
    IsZariskiDense (blockGroup (gram φ fun i => toGLin (z i))) := by
  set x : Fin 3 → LinearMap.GeneralLinearGroup F (n → F) := fun i => toGLin (z i) with hx
  obtain ⟨hinj, hrange, -⟩ := gram_group φ x hΓ
  set ι := sumInc (conjInc φ x) with hι
  have hsurj : Function.Surjective ι := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, hn,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  let e := LinearEquiv.ofBijective ι ⟨hinj, hsurj⟩
  let T : Matrix n (Fin 3 × Fin s) F := LinearMap.toMatrix' ι
  let T' : Matrix (Fin 3 × Fin s) n F := LinearMap.toMatrix' e.symm.toLinearMap
  have hTT' : T * T' = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    exact LinearMap.ext fun w => e.apply_symm_apply w
  have hT'T : T' * T = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    exact LinearMap.ext fun w => e.symm_apply_apply w
  refine IsZariskiDense.of_conjSL hK T T' hTT' hT'T ?_
  rw [Subgroup.closure_le]
  rintro _ ⟨j, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_comap, blockGroup_gram]
  refine Subgroup.subset_closure ⟨j, Subtype.ext ?_⟩
  rw [coe_gramSL]
  have hcomp : e.symm.toLinearMap ∘ₗ Matrix.toLin' (conjTriple z h j).val ∘ₗ ι =
      Matrix.toLin' (1 + blockSingle j 1 * gram φ x) := LinearMap.ext fun u => by
    have h1 := conj_apply_sumInc φ x j u
    rw [show x j * toGLin h * (x j)⁻¹ = toGLin (conjTriple z h j) from toGLin_conjTriple z j,
      coe_toGLin] at h1
    change e.symm (Matrix.toLin' (conjTriple z h j).val (ι u)) = _
    rw [h1]
    exact e.symm_apply_apply _
  have h2 := congrArg LinearMap.toMatrix' hcomp
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin',
    LinearMap.toMatrix'_toLin'] at h2
  change _ = T' * (conjTriple z h j).val * T
  rw [Matrix.mul_assoc]
  exact h2.symm

end Full

section Main

variable {s : ℕ}

/-- The core of Lemma 5.12 (and of Lemma 6.8): over an uncountable algebraically closed field of
characteristic `p` some triple of conjugates of `h` has an invertible Gram matrix and a Zariski
dense block group. -/
theorem exists_isUnit_isZariskiDense (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [IsAlgClosed F] [Uncountable F] [CharP F p] (hs : 1 ≤ s) {n : Type}
    [Fintype n] [DecidableEq n] (hn : Fintype.card n = 3 * s) {h : SpecialLinearGroup n F}
    (φ : RankFactorization ((toGLin h : End F (n → F)) - 1) s) :
    ∃ z : Fin 3 → SpecialLinearGroup n F, IsUnit (gram φ fun i => toGLin (z i)) ∧
      IsZariskiDense (blockGroup (gram φ fun i => toGLin (z i))) := by
  have hnc := φ.not_mem_center hn hs
  have hh : h ≠ 1 := fun h1 => hnc (h1 ▸ Subgroup.one_mem _)
  obtain ⟨c₁, c₂, c₃, h₁, h₂, h₃, hdense⟩ :=
    Cited.Gerhardt.exists_conj_isZariskiDense p F hs hn φ
  obtain ⟨u₁, hu₁⟩ := isConj_iff.1 h₁
  obtain ⟨u₂, hu₂⟩ := isConj_iff.1 h₂
  obtain ⟨u₃, hu₃⟩ := isConj_iff.1 h₃
  let z : Fin 3 → SpecialLinearGroup n F := ![u₁, u₂, u₃]
  have hrange : Set.range (conjTriple z h) = {c₁, c₂, c₃} := by
    ext g
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl hu₁
      · exact Or.inr (Or.inl hu₂)
      · exact Or.inr (Or.inr hu₃)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, hu₁⟩
      · exact ⟨1, hu₂⟩
      · exact ⟨2, hu₃⟩
  have hK : IsZariskiDense (Subgroup.closure (Set.range (conjTriple z h))) := by
    rw [hrange]
    exact hdense
  have hΓ := isUnit_gram_of_dense φ z hn hs hh hK
  have hdH := isZariskiDense_blockGroup φ z hn hΓ hK
  exact ⟨z, hΓ, hdH⟩

/-- **Lemma 5.12** (`lem:gerhardtwitness`). Let `F` be an uncountable algebraically closed field of
characteristic `p > N`, `N = 3 s`, and let `h ∈ SL_N(F)` have support `s ≥ 1`, with a factorization
`h - 1 = ι π`. Then some triple of `SL_N(F)`-conjugates of `h` is full. -/
theorem exists_isWitness_isFull {p : ℕ} (F : Type) [Field F]
    [IsAlgClosed F] [Uncountable F] [CharP F p] (hp : 3 * s < p) (hs : 1 ≤ s) {n : Type}
    [Fintype n] [DecidableEq n] (hn : Fintype.card n = 3 * s) {h : SpecialLinearGroup n F}
    (φ : RankFactorization ((toGLin h : End F (n → F)) - 1) s) :
    ∃ z, IsWitness (fun _ _ Γ => IsFull Γ) φ z := by
  have hp0 : p ≠ 0 := by omega
  have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero F p).resolve_right hp0⟩
  obtain ⟨z, hΓ, hdH⟩ := exists_isUnit_isZariskiDense p F hs hn φ
  have hnt : Nontrivial (Fin 3 × Fin s) := by
    refine Fintype.one_lt_card_iff_nontrivial.1 ?_
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  refine ⟨z, hΓ, ?_, ?_⟩
  · refine hdH.adAbsIrreducible ?_
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    intro h0
    have := (CharP.cast_eq_zero_iff F p _).1 (by exact_mod_cast h0)
    exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
  · have : Infinite (blockGroup (gram φ fun i => toGLin (z i))) := hdH.infinite
    rw [ENat.card_eq_top_of_infinite]
    exact ENat.natCast_lt_top _

end Main
