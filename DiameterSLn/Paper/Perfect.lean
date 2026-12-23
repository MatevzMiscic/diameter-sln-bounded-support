import DiameterSLn.Paper.UnitaryPerfect
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.IsPerfect
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push

/-!
# `SL_N` and `SU_N(q')` are perfect (`lem:perfect-su`)

Inside `SL_N` of an algebraically closed field of characteristic `p`, the group `SU_N(p ^ e)` is
`Matrix.SpecialLinearGroup.unitary` for the `e`-th power of the Frobenius map, as in the paper's
footnote: the `x` with `Fr^e(x) xᵀ = 1`.

## Main results

* `Matrix.SpecialLinearGroup.isPerfect`: `SL_N(F)` is perfect for `N ≥ 3`.
* `Matrix.SpecialLinearGroup.isPerfect_unitary`: `SU_N(p ^ e)` is perfect for `N ≥ 4`, `e ≥ 1`.
-/

open Matrix Matrix.SpecialLinearGroup
open scoped commutatorElement

namespace Matrix.SpecialLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem transvection_mul_transvection {F : Type*} [Field F] {i j l : n} (hil : i ≠ l)
    (hlj : l ≠ j) (hij : i ≠ j) (c : F) :
    transvection hil 1 * transvection hlj c =
      transvection hij c * (transvection hlj c * transvection hil 1) := by
  refine Subtype.ext ?_
  change (1 + Matrix.single i l 1) * (1 + Matrix.single l j c) =
    (1 + Matrix.single i j c) * ((1 + Matrix.single l j c) * (1 + Matrix.single i l 1))
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_one,
    Matrix.single_mul_single_same, one_mul,
    Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
    Matrix.single_mul_single_of_ne _ _ _ _ hlj.symm, add_zero]
  abel

/-- `SL_N(F)` is perfect for `N ≥ 3`. -/
theorem isPerfect (F : Type*) [Field F] (hn : 3 ≤ Fintype.card n) :
    Group.IsPerfect (SpecialLinearGroup n F) := by
  refine ⟨?_⟩
  rw [← top_le_iff, ← closure_transvection, Subgroup.closure_le]
  rintro _ ⟨i, j, hij, c, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l ∉ ({i, j} : Finset n) := by
    by_contra hcon
    push Not at hcon
    have h1 := Finset.card_le_card fun l (_ : l ∈ Finset.univ) => hcon l
    rw [Finset.card_univ, Finset.card_pair hij] at h1
    omega
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  have h1 := transvection_mul_transvection (Ne.symm hl.1) hl.2 hij c
  have h2 : transvection hij c = ⁅transvection (Ne.symm hl.1) (1 : F), transvection hl.2 c⁆ := by
    rw [commutatorElement_def, h1]
    group
  rw [h2]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

section Frobenius

variable (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (e : ℕ)

/-- The field with `p ^ (2 e)` elements, as the fixed field of the square of `Fr^e`. -/
abbrev hermField : Subfield K :=
  RingHom.eqLocusField ((iterateFrobenius K p e).comp (iterateFrobenius K p e)) (RingHom.id K)

variable {K p e}

theorem mem_hermField {x : K} : x ∈ hermField K p e ↔
    iterateFrobenius K p e (iterateFrobenius K p e x) = x := Iff.rfl

variable (K p e)

/-- The involution `Fr^e` of the field with `p ^ (2 e)` elements. -/
def hermInvolution : hermField K p e →+* hermField K p e :=
  ((iterateFrobenius K p e).comp (hermField K p e).subtype).codRestrict (hermField K p e)
    fun x => congrArg (iterateFrobenius K p e) (mem_hermField.1 x.2)

variable {K p e}

theorem coe_hermInvolution (x : hermField K p e) :
    (hermInvolution K p e x : K) = iterateFrobenius K p e x := rfl

theorem isHermitianField_hermInvolution [IsAlgClosed K] (he : 1 ≤ e) :
    IsHermitianField (hermInvolution K p e) := by
  set τ := iterateFrobenius K p e with hτ
  have hq : 1 < p ^ e := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  have hτx : ∀ x, τ x = x ^ p ^ e := fun x => iterateFrobenius_def ..
  refine ⟨fun a => Subtype.ext (mem_hermField.1 a.2), fun a ha => ?_, ?_, ?_⟩
  · have ha' : τ a = a := congrArg Subtype.val ha
    by_cases ha0 : (a : K) = 0
    · exact ⟨0, Subtype.ext (by simp [ha0])⟩
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (a : K) (Nat.succ_pos (p ^ e))
    have hx' : x * τ x = a := by rw [hτx, ← pow_succ', hx]
    have hx0 : τ x ≠ 0 := fun h0 => ha0 (by rw [← hx', h0, mul_zero])
    have hxm : τ (τ x) = x := by
      have h1 := congrArg τ hx'
      rw [map_mul, ha', ← hx', mul_comm x] at h1
      exact mul_left_cancel₀ hx0 h1
    exact ⟨⟨x, hxm⟩, Subtype.ext hx'⟩
  · obtain ⟨x, hx⟩ := IsAlgClosed.exists_root
      (Polynomial.X ^ p ^ e + (Polynomial.X - Polynomial.C 1) : Polynomial K) (by
        rw [Polynomial.degree_add_eq_left_of_degree_lt (by
          rw [Polynomial.degree_X_sub_C, Polynomial.degree_X_pow]
          exact_mod_cast hq), Polynomial.degree_X_pow]
        exact_mod_cast (by omega : p ^ e ≠ 0))
    have hx' : x + τ x = 1 := by
      simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_C] at hx
      rw [hτx]
      linear_combination hx
    have hxm : τ (τ x) = x := by
      have h1 := congrArg τ hx'
      rw [map_add, map_one] at h1
      linear_combination h1 - hx'
    exact ⟨⟨x, hxm⟩, Subtype.ext hx'⟩
  · obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (Nat.sub_pos_of_lt hq)
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [zero_pow (Nat.sub_pos_of_lt hq).ne'] at hx
      exact one_ne_zero (neg_eq_zero.1 hx.symm)
    have hx' : τ x = -x := by
      rw [hτx, ← Nat.sub_add_cancel hq.le, pow_succ, hx, neg_one_mul]
    have hxm : τ (τ x) = x := by rw [hx', map_neg, hx', neg_neg]
    exact ⟨⟨x, hxm⟩, fun h0 => hx0 (congrArg Subtype.val h0), Subtype.ext hx'⟩

/-- The special unitary group over the closure comes from the field with `p ^ (2 e)` elements. -/
theorem unitary_eq_map :
    (unitary (iterateFrobenius K p e) : Subgroup (SpecialLinearGroup n K)) =
      (unitary (hermInvolution K p e)).map (SpecialLinearGroup.map (hermField K p e).subtype) := by
  set τ := iterateFrobenius K p e
  have hval : ∀ g : SpecialLinearGroup n (hermField K p e),
      (SpecialLinearGroup.map (hermField K p e).subtype g).val.map τ *
        (SpecialLinearGroup.map (hermField K p e).subtype g).valᵀ =
      (g.val.map (hermInvolution K p e) * g.valᵀ).map (hermField K p e).subtype := fun g => by
    rw [Matrix.map_mul]
    rfl
  ext g
  constructor
  · intro hg
    have h1 : g.val.map τ * g.valᵀ = 1 := hg
    have h2 : (g.val.map τ).map τ * (g.val.map τ)ᵀ = 1 := by
      have := congrArg (fun M : Matrix n n K => M.map τ) h1
      simp only [Matrix.map_mul, Matrix.map_one _ (map_zero τ) (map_one τ)] at this
      exact this
    have h3 : g.val * (g.val.map τ)ᵀ = 1 := by
      have := congrArg Matrix.transpose h1
      rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at this
    have h4 : (g.val.map τ).map τ = g.val := by
      have h5 : (g.val.map τ)ᵀ * g.val = 1 := mul_eq_one_comm.1 h3
      calc (g.val.map τ).map τ = (g.val.map τ).map τ * ((g.val.map τ)ᵀ * g.val) := by
            rw [h5, Matrix.mul_one]
        _ = g.val := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
    let M : Matrix n n (hermField K p e) :=
      Matrix.of fun i j => ⟨g.val i j, congrFun (congrFun h4 i) j⟩
    have hM : M.map (hermField K p e).subtype = g.val := rfl
    have hdet : M.det = 1 := (hermField K p e).subtype.injective (by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hM, map_one]
      exact g.2)
    refine ⟨⟨M, hdet⟩, ?_, Subtype.ext hM⟩
    refine Matrix.map_injective (hermField K p e).subtype.injective ?_
    change (M.map (hermInvolution K p e) * Mᵀ).map (hermField K p e).subtype = _
    rw [← hval ⟨M, hdet⟩]
    exact h1.trans (Matrix.map_one _ (map_zero _) (map_one _)).symm
  · rintro ⟨g, hg, rfl⟩
    change _ * _ = _
    rw [hval g, mem_unitary.1 hg, Matrix.map_one _ (map_zero _) (map_one _)]

/-- **`SU_N(q')` is perfect** (`lem:perfect-su`) for `N ≥ 4` and every power `q' = p ^ e` of `p`. -/
theorem isPerfect_unitary [IsAlgClosed K] (he : 1 ≤ e) (hn : 4 ≤ Fintype.card n) :
    Group.IsPerfect (unitary (iterateFrobenius K p e) : Subgroup (SpecialLinearGroup n K)) := by
  rw [Subgroup.isPerfect_iff, unitary_eq_map, ← Subgroup.map_commutator]
  congr 1
  exact le_antisymm commutator_le_unitary
    (unitary_le_commutator (isHermitianField_hermInvolution he) hn)

end Frobenius

end Matrix.SpecialLinearGroup
