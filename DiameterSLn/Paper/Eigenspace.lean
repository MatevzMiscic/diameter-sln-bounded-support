import DiameterSLn.Paper.Main
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Int.Star
import Mathlib.LinearAlgebra.Center
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# The eigenspace notion of support (Remark 6.12, `rem:eigenspace`)

Linear algebra: in `SL_n(F)` a nonscalar `g` fails to commute with some conjugate of itself, unless
`n = 2` and `F = F_2`.
-/

open Matrix Matrix.SpecialLinearGroup

section Transvection

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

/-- The matrix `1 + a u fᵀ`, a transvection when `f ⬝ᵥ u = 0`. -/
def tvm (a : F) (u f : n → F) : Matrix n n F := 1 + a • Matrix.vecMulVec u f

theorem tvm_mulVec (a : F) (u f w : n → F) : tvm a u f *ᵥ w = w + (a * (f ⬝ᵥ w)) • u := by
  simp [tvm, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, smul_smul]

theorem tvm_mul_tvm {u f : n → F} (hfu : f ⬝ᵥ u = 0) (a b : F) :
    tvm a u f * tvm b u f = tvm (a + b) u f := by
  have h0 : vecMulVec u f * vecMulVec u f = 0 := by
    rw [Matrix.vecMulVec_mul_vecMulVec, hfu, zero_smul, Matrix.vecMulVec_zero]
  simp only [tvm, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, h0,
    smul_zero, Matrix.one_mul, Matrix.mul_one, add_smul]
  abel_nf

theorem det_tvm {u f : n → F} (hfu : f ⬝ᵥ u = 0) (a : F) : (tvm a u f).det = 1 := by
  have := Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Unit) (a • u) f
  have e : tvm a u f = 1 + Matrix.replicateCol Unit (a • u) * Matrix.replicateRow Unit f := by
    have : a • Matrix.vecMulVec u f = Matrix.vecMulVec (a • u) f := by
      ext i j
      simp [Matrix.vecMulVec_apply, mul_assoc]
    rw [tvm, this, Matrix.vecMulVec_eq Unit]
  rw [e, this, dotProduct_smul, hfu, smul_zero, add_zero]

/-- The transvection `1 + a u fᵀ` as an element of `SL_n(F)`. -/
def tvmSL {u f : n → F} (hfu : f ⬝ᵥ u = 0) (a : F) : SpecialLinearGroup n F :=
  ⟨tvm a u f, det_tvm hfu a⟩

theorem tvmSL_inv_val {u f : n → F} (hfu : f ⬝ᵥ u = 0) (a : F) :
    ((tvmSL hfu a)⁻¹ : SpecialLinearGroup n F).val = tvm (-a) u f := by
  have : tvmSL hfu a * tvmSL hfu (-a) = 1 := by
    refine Subtype.ext ?_
    change tvm a u f * tvm (-a) u f = 1
    rw [tvm_mul_tvm hfu, add_neg_cancel]
    simp [tvm]
  rw [inv_eq_of_mul_eq_one_right this]
  rfl

theorem coe_conj_tvmSL (g : SpecialLinearGroup n F) {u f : n → F} (hfu : f ⬝ᵥ u = 0) (a : F) :
    ((tvmSL hfu a * g * (tvmSL hfu a)⁻¹ : SpecialLinearGroup n F) : Matrix n n F) =
      tvm a u f * g.val * tvm (-a) u f := by
  change tvm a u f * g.val * ((tvmSL hfu a)⁻¹ : SpecialLinearGroup n F).val = _
  rw [tvmSL_inv_val]

/-- If `g` commutes with its conjugate by `1 + a u fᵀ`, then for every vector `v`
`-a (f v) g²u + (2 a f(g v) - a² (f v) f(g u)) g u = (a f(g² v) - a² f(g u) f(g v)) u`. -/
theorem key_vec (g : SpecialLinearGroup n F) {u f : n → F} (hfu : f ⬝ᵥ u = 0) (a : F)
    (hy : g.val * ((tvmSL hfu a) * g * (tvmSL hfu a)⁻¹).val =
      ((tvmSL hfu a) * g * (tvmSL hfu a)⁻¹).val * g.val) (v : n → F) :
    (-(a * (f ⬝ᵥ v))) • (g.val *ᵥ g.val *ᵥ u) +
      (2 * a * (f ⬝ᵥ g.val *ᵥ v) - a ^ 2 * (f ⬝ᵥ v) * (f ⬝ᵥ g.val *ᵥ u)) • (g.val *ᵥ u) =
    (a * (f ⬝ᵥ g.val *ᵥ g.val *ᵥ v) - a ^ 2 * (f ⬝ᵥ g.val *ᵥ u) * (f ⬝ᵥ g.val *ᵥ v)) • u := by
  rw [coe_conj_tvmSL] at hy
  have h := congrArg (fun M => M *ᵥ v) hy
  simp only [← Matrix.mulVec_mulVec] at h
  simp only [tvm_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul] at h
  linear_combination (norm := module) h

end Transvection

section NotCommute

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

omit [DecidableEq n] in
theorem dual_eq_dotProduct (φ : Module.Dual F (n → F)) : ∃ f : n → F, ∀ w, φ w = f ⬝ᵥ w := by
  classical
  refine ⟨fun j => φ (fun k => if j = k then 1 else 0), fun w => ?_⟩
  rw [LinearMap.pi_apply_eq_sum_univ φ w]
  simp [dotProduct, mul_comm]

/-- **Linear algebra behind Remark 6.12.** A nonscalar `g ∈ SL_n(F)` does not commute with all of
its conjugates by transvections, unless `n = 2` and `|F| = 2`. -/
theorem exists_conj_not_commute [Finite F] {g : SpecialLinearGroup n F}
    (hg : ∀ c : F, g.val ≠ c • 1) (hF : 3 ≤ Nat.card F ∨ 3 ≤ Fintype.card n) :
    ∃ y : SpecialLinearGroup n F, g.val * (y * g * y⁻¹).val ≠ (y * g * y⁻¹).val * g.val := by
  classical
  have : Fintype F := Fintype.ofFinite F
  by_contra hcomm
  push Not at hcomm
  obtain ⟨u, hu⟩ : ∃ u : n → F, LinearIndependent F ![u, g.val *ᵥ u] := by
    by_contra hno
    push Not at hno
    obtain ⟨c, hc⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
      (f := Matrix.mulVecLin g.val) (fun v => hno v)
    refine hg c (Matrix.ext_of_mulVec_single fun j => ?_)
    have := congrArg (fun L => L (Pi.single j 1)) hc
    simp only [Matrix.mulVecLin_apply, LinearMap.smul_apply, Module.End.one_apply,
      Matrix.mulVec_single_one] at this
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    simpa [Matrix.mulVec_single_one] using this
  set W := g.val *ᵥ u with hW
  set W2 := g.val *ᵥ W with hW2
  have hind := LinearIndependent.pair_iff.1 hu
  have hspan : ∀ t d : F, t • W = d • u → t = 0 := fun t d h =>
    (hind (-d) t (by rw [neg_smul, h, neg_add_cancel])).2
  have hWmem : W ∉ Submodule.span F {u} := by
    intro h
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h
    have := hind (-r) 1 (by rw [neg_smul, one_smul, ← hr]; simp)
    exact one_ne_zero this.2
  obtain ⟨φ, hφW, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hWmem inferInstance
  obtain ⟨f, hf⟩ := dual_eq_dotProduct φ
  have hfu : f ⬝ᵥ u = 0 := by
    rw [← hf]
    have : φ u ∈ (Submodule.span F {u}).map φ :=
      Submodule.mem_map_of_mem (Submodule.subset_span rfl)
    rwa [hφ, Submodule.mem_bot] at this
  have hc : f ⬝ᵥ W ≠ 0 := by rwa [← hf]
  set c := f ⬝ᵥ W with hcdef
  have hcomm' : ∀ (a : F) (v : n → F), _ := fun a v => key_vec g hfu a (hcomm _) v
  set v₀ : n → F := c⁻¹ • W with hv₀
  have hα : f ⬝ᵥ v₀ = 1 := by rw [hv₀, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hc]
  by_cases h3F : 3 ≤ Nat.card F
  · -- at least three elements: two values of `a`
    obtain ⟨a₀, ha0, ha1⟩ : ∃ a₀ : F, a₀ ≠ 0 ∧ a₀ ≠ 1 := by
      by_contra hno
      push Not at hno
      have : (Finset.univ : Finset F) ⊆ {0, 1} := fun x _ => by
        by_cases hx : x = 0
        · simp [hx]
        · simp [hno x hx]
      have h2 := Finset.card_le_card this
      have h3' : (Finset.univ : Finset F).card = Nat.card F := by
        rw [Finset.card_univ, Nat.card_eq_fintype_card]
      have h4 : ({0, 1} : Finset F).card ≤ 2 := Finset.card_le_two
      omega
    have E1 := hcomm' 1 v₀
    have E2 := hcomm' a₀ v₀
    rw [hα] at E1 E2
    set β := f ⬝ᵥ g.val *ᵥ v₀
    set γ := f ⬝ᵥ g.val *ᵥ g.val *ᵥ v₀
    have key : ((a₀ ^ 2 - a₀) * c) • W = ((a₀ ^ 2 - a₀) * c * β) • u := by
      linear_combination (norm := module) a₀ • E1 - E2
    have := hspan _ _ key
    rcases mul_eq_zero.1 this with h | h
    · have : a₀ * (a₀ - 1) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h | h
      · exact ha0 h
      · exact ha1 (by linear_combination h)
    · exact hc h
  · -- `|F| = 2`, `n ≥ 3`
    have hn3 : 3 ≤ Fintype.card n := hF.resolve_left h3F
    have hcard2 : Nat.card F = 2 := by
      have : 1 < Nat.card F := Finite.one_lt_card
      omega
    have h2 : (2 : F) = 0 := by
      have h : 2 • (1 : F) = 0 :=
        (addOrderOf_dvd_iff_nsmul_eq_zero).1 (hcard2 ▸ addOrderOf_dvd_natCard (1 : F))
      simpa using h
    -- a functional vanishing on `u` and `W`
    obtain ⟨x, hx⟩ : ∃ x : n → F, x ∉ Submodule.span F (Set.range ![u, W]) := by
      by_contra hno
      push Not at hno
      have htop : Submodule.span F (Set.range ![u, W]) = ⊤ :=
        top_unique fun x _ => hno x
      have h1 : Module.finrank F (Submodule.span F (Set.range ![u, W])) ≤ 2 := by
        have := finrank_range_le_card (R := F) (![u, W] : Fin 2 → (n → F))
        simpa [Set.finrank] using this
      rw [htop, finrank_top, Module.finrank_pi] at h1
      omega
    obtain ⟨φ₂, hφ₂x, hφ₂⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
    obtain ⟨f₂, hf₂⟩ := dual_eq_dotProduct φ₂
    have hf₂u : f₂ ⬝ᵥ u = 0 := by
      rw [← hf₂]
      have : φ₂ u ∈ (Submodule.span F (Set.range ![u, W])).map φ₂ :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨0, rfl⟩)
      rwa [hφ₂, Submodule.mem_bot] at this
    have hf₂W : f₂ ⬝ᵥ W = 0 := by
      rw [← hf₂]
      have : φ₂ W ∈ (Submodule.span F (Set.range ![u, W])).map φ₂ :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨1, rfl⟩)
      rwa [hφ₂, Submodule.mem_bot] at this
    have hx0 : f₂ ⬝ᵥ x ≠ 0 := by rwa [← hf₂]
    set v₂ : n → F := (f₂ ⬝ᵥ x)⁻¹ • x with hv₂
    have hα₂ : f₂ ⬝ᵥ v₂ = 1 := by rw [hv₂, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hx0]
    have E1 := key_vec g hfu 1 (hcomm _) v₀
    have E2 := key_vec g hf₂u 1 (hcomm _) v₂
    rw [hα] at E1
    rw [hα₂] at E2
    have hc2 : f₂ ⬝ᵥ g.val *ᵥ u = 0 := hf₂W
    rw [hc2] at E2
    have h2W : (2 : F) • W = 0 := by rw [h2, zero_smul]
    set β := f ⬝ᵥ g.val *ᵥ v₀
    set γ := f ⬝ᵥ g.val *ᵥ g.val *ᵥ v₀
    set β₂ := f₂ ⬝ᵥ g.val *ᵥ v₂
    set γ₂ := f₂ ⬝ᵥ g.val *ᵥ g.val *ᵥ v₂
    have key : (-c) • W = (γ - c * β - γ₂) • u := by
      linear_combination (norm := module) E1 - E2 - (β - β₂) • h2W
    exact hc (neg_eq_zero.1 (hspan _ _ key))

end NotCommute

section Rank

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]

omit [DecidableEq n] in
theorem Matrix.rank_sub_le_add (A B : Matrix n n K) : (A - B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank]
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rintro _ ⟨v, rfl⟩
  rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec]
  exact Submodule.sub_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩

/-- Commutators: if `G' = X G X⁻¹` and `G - λ` has rank `t`, then `G G' - G' G` has rank at most
`2 t`. -/
theorem Matrix.rank_commutator_le (G X X' : Matrix n n K) (lam : K) (hX : X * X' = 1)
    (hX' : X' * X = 1) :
    (G * (X * G * X') - (X * G * X') * G).rank ≤ 2 * (G - lam • 1).rank := by
  set Θ := G - lam • 1 with hΘ
  set Θ' := X * Θ * X' with hΘ'
  have hdX : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det _).1 ⟨⟨X, X', hX, hX'⟩, rfl⟩
  have hdX' : IsUnit X'.det := (Matrix.isUnit_iff_isUnit_det _).1 ⟨⟨X', X, hX', hX⟩, rfl⟩
  have hrank : Θ'.rank = Θ.rank := by
    rw [hΘ', Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdX',
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdX]
  have hG : G = Θ + lam • 1 := by rw [hΘ]; abel
  have hG' : X * G * X' = Θ' + lam • 1 := by
    rw [hΘ', hΘ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hX]
    abel
  have e : G * (X * G * X') - (X * G * X') * G = Θ * Θ' - Θ' * Θ := by
    rw [hG', hG]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, smul_add, smul_smul]
    abel
  rw [e]
  refine (Matrix.rank_sub_le_add _ _).trans ?_
  have h1 := Matrix.rank_mul_le_right Θ Θ'
  have h2 := Matrix.rank_mul_le_left Θ' Θ
  omega

end Rank

section Reduction

open Module
open scoped Pointwise commutatorElement

variable {n : Type} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

/-- The conjugation action of `SL_n(F)` on `M_n(F)`. -/
noncomputable def matConjRep (n F : Type*) [Fintype n] [DecidableEq n] [Field F] :
    Representation F (SpecialLinearGroup n F) (Matrix n n F) where
  toFun x := (LinearMap.mulLeft F x.val).comp (LinearMap.mulRight F (x⁻¹).val)
  map_one' := by
    ext Y : 1
    simp
  map_mul' x y := by
    ext Y : 1
    simp [mul_assoc]

theorem matConjRep_apply (x : SpecialLinearGroup n F) (Y : Matrix n n F) :
    matConjRep n F x Y = x.val * Y * (x⁻¹).val := by
  simp [matConjRep, mul_assoc]

/-- Escape (`lem:escape`) applied to the conjugation action: if `g` does not commute with some
conjugate of itself, it does not commute with `x g x⁻¹` for some `x ∈ A ^ m`, `m < n²`. -/
theorem exists_mem_pow_not_commute {A : Set (SpecialLinearGroup n F)} (hA : IsSymmGen A)
    (g : SpecialLinearGroup n F)
    (hy : ∃ y : SpecialLinearGroup n F, g.val * (y * g * y⁻¹).val ≠ (y * g * y⁻¹).val * g.val) :
    ∃ m < Fintype.card n * Fintype.card n, ∃ x ∈ A ^ m, ⁅g, x * g * x⁻¹⁆ ≠ 1 := by
  obtain ⟨y, hy⟩ := hy
  obtain ⟨i, j, hij⟩ : ∃ i j, (g.val * (y * g * y⁻¹).val - (y * g * y⁻¹).val * g.val) i j ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hy (sub_eq_zero.1 (Matrix.ext fun i j => hno i j))
  let φ : Dual F (Matrix n n F) :=
    (Matrix.entryLinearMap F F i j).comp (LinearMap.mulLeft F g.val - LinearMap.mulRight F g.val)
  have hφ : ∀ x : SpecialLinearGroup n F, φ (matConjRep n F x g.val) =
      (g.val * (x * g * x⁻¹).val - (x * g * x⁻¹).val * g.val) i j := by
    intro x
    simp [φ, matConjRep_apply, mul_assoc]
  obtain ⟨m, hm, ⟨x, hxA, hx⟩, hle⟩ := exists_mem_pow_dual_ne_zero (matConjRep n F) hA g.val φ
    (y := y) (by rw [hφ]; exact hij)
  refine ⟨m, ?_, x, hxA, fun h => hx ?_⟩
  · refine hm.trans_le (hle.trans ?_)
    rw [Module.finrank_matrix]
    simp
  · rw [hφ, sub_eq_zero.2 ?_]
    · rfl
    · have := commutatorElement_eq_one_iff_mul_comm.1 h
      exact congrArg Subtype.val this

/-- The commutator `[g, x g x⁻¹]` has support at most `2 s`, if `g` has an eigenspace of
codimension at most `s` (over the algebraic closure). -/
theorem supp_commutator_conj_le [Finite F] (g x : SpecialLinearGroup n F) {s : ℕ}
    (lam : AlgebraicClosure F)
    (hrank : (g.val.map (algebraMap F (AlgebraicClosure F)) - lam • 1).rank ≤ s) :
    (⁅g, x * g * x⁻¹⁆ : SpecialLinearGroup n F).val.supp ≤ 2 * s := by
  set g' := x * g * x⁻¹ with hg'
  have h1 : (⁅g, g'⁆ : SpecialLinearGroup n F).val.supp =
      (g.val * g'.val - g'.val * g.val).rank := by
    have := Matrix.supp_commutator (SpecialLinearGroup.toGL g) (SpecialLinearGroup.toGL g')
    rw [← map_commutatorElement] at this
    rw [show (⁅g, g'⁆ : SpecialLinearGroup n F).val =
      (SpecialLinearGroup.toGL ⁅g, g'⁆).val from rfl, this]
    change ((g.val - 1) * (g'.val - 1) - (g'.val - 1) * (g.val - 1)).rank = _
    congr 1
    noncomm_ring
  rw [h1, ← Matrix.rank_map_fieldHom (algebraMap F (AlgebraicClosure F))
    (g.val * g'.val - g'.val * g.val)]
  have hx : x.val * (x⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel x)
  have hx' : (x⁻¹).val * x.val = 1 := congrArg Subtype.val (inv_mul_cancel x)
  have := Matrix.rank_commutator_le (g.val.map (algebraMap F (AlgebraicClosure F)))
    (x.val.map (algebraMap F (AlgebraicClosure F)))
    ((x⁻¹).val.map (algebraMap F (AlgebraicClosure F))) lam
    (by rw [← Matrix.map_mul, hx, Matrix.map_one _ (map_zero _) (map_one _)])
    (by rw [← Matrix.map_mul, hx', Matrix.map_one _ (map_zero _) (map_one _)])
  have e : (g.val * g'.val - g'.val * g.val).map (algebraMap F (AlgebraicClosure F)) =
      g.val.map (algebraMap F (AlgebraicClosure F)) *
        (x.val.map (algebraMap F (AlgebraicClosure F)) *
          g.val.map (algebraMap F (AlgebraicClosure F)) *
          (x⁻¹).val.map (algebraMap F (AlgebraicClosure F))) -
      (x.val.map (algebraMap F (AlgebraicClosure F)) *
          g.val.map (algebraMap F (AlgebraicClosure F)) *
          (x⁻¹).val.map (algebraMap F (AlgebraicClosure F))) *
        g.val.map (algebraMap F (AlgebraicClosure F)) := by
    have hg'v : g'.val = x.val * g.val * (x⁻¹).val := rfl
    rw [hg'v]
    simp only [← RingHom.mapMatrix_apply, map_sub, map_mul]
  rw [e]
  omega

end Reduction

section Final

open scoped Pointwise commutatorElement

/-- **Remark 6.12** (`rem:eigenspace`): if the bound `(n log q) ^ C(s)` of Theorem 1.3 holds for
all `s ≥ 2` over the field `F` (for either value of `C` given there), then it holds for the
eigenspace notion of support, with `s` replaced by `2 s`: if `A` contains a nonscalar `g` with an
eigenspace of codimension at most `s`, i.e. `rank (g - λ) ≤ s` for some `λ ∈ F̄_q`, then
`diam ≤ (n log q) ^ (C (2 s) + 4)`. -/
theorem cayleyDiam_le_of_eigenspace {F : Type} [Field F] [Finite F] {C : ℕ → ℝ}
    (hC : ∀ s : ℕ, 2 ≤ s → ∀ (n : ℕ)
      (A : Set (SpecialLinearGroup (Fin n) F)), IsSymmGen A →
      (∃ h ∈ A, h ≠ 1 ∧ h.val.supp ≤ s) →
      (cayleyDiam (SpecialLinearGroup (Fin n) F) A : ℝ) ≤
        ((n : ℝ) * Real.logb 2 (Nat.card F)) ^ C s)
    {s : ℕ} (hs : 1 ≤ s) {n : ℕ}
    {A : Set (SpecialLinearGroup (Fin n) F)} (hA : IsSymmGen A)
    (hex : ∃ g ∈ A, (∀ c : F, g.val ≠ c • 1) ∧ ∃ lam : AlgebraicClosure F,
      (g.val.map (algebraMap F (AlgebraicClosure F)) - lam • 1).rank ≤ s) :
    (cayleyDiam (SpecialLinearGroup (Fin n) F) A : ℝ) ≤
      ((n : ℝ) * Real.logb 2 (Nat.card F)) ^ (C (2 * s) + 4) := by
  obtain ⟨g, hgA, hgns, lam, hrank⟩ := hex
  have hn2 : 2 ≤ n := by
    by_contra hlt
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · exact hgns 0 (by ext i; exact i.elim0)
    · exact hgns (g.val 0 0) (by
        ext i j
        fin_cases i
        fin_cases j
        simp)
  have hn0 : 0 < n := by omega
  have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
  have hL := one_le_logb_nat hq2
  have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hbase : (1 : ℝ) ≤ n * Real.logb 2 (Nat.card F) := by nlinarith
  have hg1 : g ≠ 1 := fun h => hgns 1 (by rw [h]; simp)
  by_cases hsmall : n ≤ 2 * s
  · have hsupp : g.val.supp ≤ 2 * s := by
      refine le_trans ?_ hsmall
      unfold Matrix.supp
      have := Matrix.rank_le_card_width (g.val - 1)
      rwa [Fintype.card_fin] at this
    refine (hC (2 * s) (by omega) n A hA ⟨g, hgA, hg1, hsupp⟩).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
  · push Not at hsmall
    have hn3 : 3 ≤ Fintype.card (Fin n) := by simp; omega
    obtain ⟨y, hy⟩ := exists_conj_not_commute (n := Fin n) hgns (Or.inr hn3)
    obtain ⟨m, hm, x, hxA, hcomm⟩ := exists_mem_pow_not_commute hA g ⟨y, hy⟩
    simp only [Fintype.card_fin] at hm
    set c : SpecialLinearGroup (Fin n) F := ⁅g, x * g * x⁻¹⁆ with hc
    have hcmem : c ∈ A ^ (4 * m + 4) := by
      have h1 : g ∈ A ^ 1 := by simpa using hgA
      have h2 : x * g * x⁻¹ ∈ A ^ (2 * m + 1) := conj_mem_pow hA hxA hgA
      have h3 : g⁻¹ ∈ A ^ 1 := by simpa using hA.inv_mem hgA
      have h4 : (x * g * x⁻¹)⁻¹ ∈ A ^ (2 * m + 1) := by
        rw [show (x * g * x⁻¹)⁻¹ = x * g⁻¹ * x⁻¹ by group]
        exact conj_mem_pow hA hxA (hA.inv_mem hgA)
      have hexp : 4 * m + 4 = 1 + (2 * m + 1) + 1 + (2 * m + 1) := by ring
      rw [hexp, pow_add, pow_add, pow_add, hc, commutatorElement_def]
      exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul h1 h2) h3) h4
    have hcmem' : c ∈ A ^ (4 * n * n) :=
      Set.pow_subset_pow_right hA.one_mem (by nlinarith) hcmem
    have hcsupp : c.val.supp ≤ 2 * s := supp_commutator_conj_le g x lam hrank
    have hc1 : c ≠ 1 := hcomm
    have hdiam := hC (2 * s) (by omega) n (A ^ (4 * n * n))
      (hA.pow (by positivity)) ⟨c, hcmem', hc1, hcsupp⟩
    have hle := cayleyDiam_le_mul (G := SpecialLinearGroup (Fin n) F) hA
      (m := 4 * n * n) (by positivity)
    have hle' : (cayleyDiam (SpecialLinearGroup (Fin n) F) A : ℝ) ≤
        (4 * n * n : ℕ) * (cayleyDiam (SpecialLinearGroup (Fin n) F) (A ^ (4 * n * n)) : ℝ) := by
      exact_mod_cast hle
    set b : ℝ := (n : ℝ) * Real.logb 2 (Nat.card F) with hb
    have hb0 : 0 < b := by linarith
    have h4 : ((4 * n * n : ℕ) : ℝ) ≤ b ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hnb : (n : ℝ) ≤ b := by rw [hb]; nlinarith
      calc ((4 * n * n : ℕ) : ℝ) = 4 * (n : ℝ) * n := by push_cast; ring
        _ ≤ (n : ℝ) ^ 4 := by
            have hn22 : (4 : ℝ) ≤ n * n := by nlinarith
            nlinarith [mul_self_nonneg (n : ℝ),
              mul_nonneg (mul_self_nonneg (n : ℝ)) (by linarith : (0 : ℝ) ≤ (n : ℝ) * n - 4)]
        _ ≤ b ^ 4 := pow_le_pow_left₀ (by positivity) hnb 4
    calc (cayleyDiam (SpecialLinearGroup (Fin n) F) A : ℝ)
        ≤ (4 * n * n : ℕ) * (cayleyDiam (SpecialLinearGroup (Fin n) F) (A ^ (4 * n * n)) : ℝ) :=
          hle'
      _ ≤ b ^ (4 : ℝ) * b ^ C (2 * s) := mul_le_mul h4 hdiam (by positivity) (by positivity)
      _ = b ^ (C (2 * s) + 4) := by rw [Real.rpow_add hb0, mul_comm]

end Final

/-- **Remark 6.12** (`rem:eigenspace`), with both values of `C(s)` of Theorem 1.3. -/
theorem cayleyDiam_le_main_eigenspace (hHalasi : HalasiThm.{0}) (hCollins : CollinsThm)
    (hNori : NoriThmC) (hGur : GuralnickThm) (hLie : LieDimThm) (hBR : BoundedRankThm)
    (hBD : ∃ B K : ℕ → ℕ, BajpaiDonaThm B K) (hSt : SteinbergThm) (hHe : HeintzThm)
    (hSL : BoundedRankSLThm) (hSU : BoundedRankSUThm) :
    (∃ C : ℕ → ℝ, (∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, 2 ≤ s →
        C s ≤ Real.exp (Real.exp (c * ((s : ℝ) ^ 10 * Real.logb 2 s)))) ∧
      ∀ s : ℕ, 1 ≤ s → ∀ (n : ℕ) (F : Type) [Field F] [Finite F]
      (A : Set (SpecialLinearGroup (Fin n) F)), IsSymmGen A →
      (∃ g ∈ A, (∀ c : F, g.val ≠ c • 1) ∧ ∃ lam : AlgebraicClosure F,
        (g.val.map (algebraMap F (AlgebraicClosure F)) - lam • 1).rank ≤ s) →
      (cayleyDiam (SpecialLinearGroup (Fin n) F) A : ℝ) ≤
        ((n : ℝ) * Real.logb 2 (Nat.card F)) ^ (C (2 * s) + 4)) ∧
    (∃ C : ℕ → ℝ, (∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, 2 ≤ s → C s ≤ Real.exp (c * (s * Real.logb 2 s))) ∧
      ∀ s : ℕ, 1 ≤ s → ∀ (n p : ℕ) [Fact p.Prime]
      (A : Set (SpecialLinearGroup (Fin n) (ZMod p))), IsSymmGen A →
      (∃ g ∈ A, (∀ c : ZMod p, g.val ≠ c • 1) ∧ ∃ lam : AlgebraicClosure (ZMod p),
        (g.val.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) - lam • 1).rank ≤ s) →
      (cayleyDiam (SpecialLinearGroup (Fin n) (ZMod p)) A : ℝ) ≤
        ((n : ℝ) * Real.logb 2 p) ^ (C (2 * s) + 4)) := by
  obtain ⟨⟨C, hgr, hmain⟩, ⟨C', hgr', hmain'⟩⟩ := cayleyDiam_le_main hHalasi hCollins hNori hGur
    hLie hBR hBD hSt hHe hSL hSU
  refine ⟨⟨C, hgr, fun s hs n F _ _ A hA hex => ?_⟩, ⟨C', hgr', fun s hs n p _ A hA hex => ?_⟩⟩
  · exact cayleyDiam_le_of_eigenspace (fun s' hs' n' A' hA' hex' => hmain s' hs' n' F A' hA' hex')
      hs hA hex
  · have := cayleyDiam_le_of_eigenspace (F := ZMod p) (C := C')
      (fun s' hs' n' A' hA' hex' => by
        rw [Nat.card_zmod]
        exact hmain' s' hs' n' p A' hA' hex') hs hA hex
    rwa [Nat.card_zmod] at this
