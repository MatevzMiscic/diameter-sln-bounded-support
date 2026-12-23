import DiameterSLn.Paper.Basic
import Mathlib.Algebra.Lie.Classical
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Module
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs

/-!
# The adjoint representation on trace-zero matrices

## Main definitions

* `Matrix.adRep`: the representation `Ad(g) Z = g Z g⁻¹` of `GL_n(F)` on `sl_n(F)`.
* `Matrix.AdIrreducible`, `Matrix.AdAbsIrreducible`: (absolute) irreducibility of `Ad(H)`.

## Main results

* `Representation.isIrreducible_iff`: irreducibility in terms of invariant submodules.
* `Matrix.adRep_isIrreducible`: `sl_n(F)` is an irreducible `SL_n(F)`-module if the characteristic
  does not divide `n` (`lem:hiss`).
-/

open Module LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

theorem Representation.isIrreducible_iff {k G V : Type*} [Monoid G] [Field k] [AddCommGroup V]
    [Module k V] (ρ : Representation k G V) :
    ρ.IsIrreducible ↔ Nontrivial V ∧
      ∀ L : Submodule k V, (∀ g, ∀ v ∈ L, ρ g v ∈ L) → L = ⊥ ∨ L = ⊤ := by
  constructor
  · intro h
    refine ⟨?_, fun L hL => ?_⟩
    · by_contra hV
      rw [not_nontrivial_iff_subsingleton] at hV
      obtain ⟨x, y, hxy⟩ := h.toNontrivial
      exact hxy (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
    · rcases h.eq_bot_or_eq_top ⟨L, fun g v hv => hL g v hv⟩ with h | h
      · exact Or.inl (congrArg Subrepresentation.toSubmodule h)
      · exact Or.inr (congrArg Subrepresentation.toSubmodule h)
  · rintro ⟨hV, h⟩
    refine { exists_pair_ne := ⟨⊥, ⊤, fun H => ?_⟩, eq_bot_or_eq_top := fun L => ?_ }
    · exact bot_ne_top (α := Submodule k V) (congrArg Subrepresentation.toSubmodule H)
    · rcases h L.toSubmodule (fun g v hv => L.apply_mem_toSubmodule g hv) with h | h
      · exact Or.inl (Subrepresentation.toSubmodule_injective h)
      · exact Or.inr (Subrepresentation.toSubmodule_injective h)

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

variable (n F) in
/-- The adjoint representation `Ad(g) Z = g Z g⁻¹` of `GL_n(F)` on the space `sl_n(F)` of trace-zero
matrices (§5.1). -/
def adRep : Representation F (GL n F) (sl n F) where
  toFun g :=
    { toFun Z := ⟨g.val * Z.val * (g⁻¹ : GL n F).val, LinearMap.mem_ker.2 (by
        rw [traceLinearMap_apply, trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
        exact LinearMap.mem_ker.1 Z.2)⟩
      map_add' Z Z' := Subtype.ext (by simp [mul_add, add_mul])
      map_smul' c Z := Subtype.ext (by simp) }
  map_one' := LinearMap.ext fun Z => Subtype.ext (by simp)
  map_mul' g g' := LinearMap.ext fun Z => Subtype.ext (by simp [mul_assoc])

@[simp]
theorem coe_adRep_apply (g : GL n F) (Z : sl n F) :
    (adRep n F g Z : Matrix n n F) = g.val * Z.val * (g⁻¹ : GL n F).val := rfl

theorem mem_sl_iff {Z : Matrix n n F} : Z ∈ sl n F ↔ Z.trace = 0 := LinearMap.mem_ker

/-- Conjugation by the elementary matrix `1 + c E_ij`. -/
theorem transvection_conj {i j : n} (hij : i ≠ j) (c : F) (Z : Matrix n n F) :
    (SpecialLinearGroup.transvection hij c).val * Z *
        ((SpecialLinearGroup.transvection hij c)⁻¹).val =
      Z + (c • (Matrix.single i j 1 * Z - Z * Matrix.single i j 1) -
        c ^ 2 • (Matrix.single i j 1 * Z * Matrix.single i j 1)) := by
  rw [SpecialLinearGroup.transvection_inv, SpecialLinearGroup.transvection_coe,
    SpecialLinearGroup.transvection_coe]
  have e1 : Matrix.single i j c = c • Matrix.single i j (1 : F) := by simp
  have e2 : Matrix.single i j (-c) = -(c • Matrix.single i j (1 : F)) := by
    rw [← e1]
    ext a b
    simp only [Matrix.single_apply, Matrix.neg_apply]
    split_ifs <;> simp
  rw [e1, e2]
  generalize Matrix.single i j (1 : F) = E
  simp only [add_mul, mul_add, one_mul, mul_one, mul_neg, smul_mul_assoc, mul_smul_comm]
  module

theorem single_one_mul_apply (i j a b : n) (Z : Matrix n n F) :
    (Matrix.single i j (1 : F) * Z : Matrix n n F) a b = if i = a then Z j b else 0 := by
  by_cases ha : i = a
  · subst ha
    simp
  · simp [Matrix.mul_apply, ha]

theorem mul_single_one_apply (i j a b : n) (Z : Matrix n n F) :
    (Z * Matrix.single i j (1 : F) : Matrix n n F) a b = if j = b then Z a i else 0 := by
  by_cases hb : j = b
  · subst hb
    simp
  · simp [Matrix.mul_apply, hb]

/-- The matrices `E_kl` with `k ≠ l` and `E_kk - E_ll` span `sl_n(F)`. -/
theorem mem_of_trace_eq_zero (L : Submodule F (Matrix n n F))
    (h1 : ∀ k l : n, k ≠ l → Matrix.single k l (1 : F) ∈ L)
    (h2 : ∀ k l : n, Matrix.single k k (1 : F) - Matrix.single l l 1 ∈ L) {Z : Matrix n n F}
    (hZ : Z.trace = 0) : Z ∈ L := by
  rcases isEmpty_or_nonempty n with _ | ⟨⟨i₀⟩⟩
  · rw [Subsingleton.elim Z 0]
    exact L.zero_mem
  have hZtr : ∑ i, Z i i = 0 := hZ
  have hdecomp : Z = (∑ a, ∑ b, if a = b then 0 else Z a b • Matrix.single a b (1 : F)) +
      ∑ a, Z a a • (Matrix.single a a (1 : F) - Matrix.single i₀ i₀ 1) := by
    have h3 : ∑ a, Z a a • (Matrix.single a a (1 : F) - Matrix.single i₀ i₀ 1) =
        ∑ a, Z a a • Matrix.single a a (1 : F) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hZtr, zero_smul, sub_zero]
    rw [h3, ← Finset.sum_add_distrib]
    conv_lhs => rw [Matrix.matrix_eq_sum_single Z]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h4 : ∀ b, Matrix.single a b (Z a b) =
        (if a = b then 0 else Z a b • Matrix.single a b (1 : F)) +
          if a = b then Z a b • Matrix.single a b (1 : F) else 0 := fun b => by
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun b _ => h4 b, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp
  rw [hdecomp]
  refine L.add_mem (Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_)
    (Submodule.sum_mem _ fun a _ => L.smul_mem _ (h2 a i₀))
  split_ifs with hab
  · exact L.zero_mem
  · exact L.smul_mem _ (h1 a b hab)

open Matrix.SpecialLinearGroup in
/-- `sl_n(F)` is an irreducible `SL_n(F)`-module if `n ≥ 2`, the characteristic of `F` does not
divide `n`, and `F` has more than two elements (`lem:hiss`; the paper uses it for algebraically
closed fields). -/
theorem adRep_isIrreducible [Nontrivial n] (hn : (Fintype.card n : F) ≠ 0)
    (hF : ∃ c : F, c ≠ 0 ∧ c ≠ 1) :
    Representation.IsIrreducible
      ((adRep n F).comp (toGL : SpecialLinearGroup n F →* GL n F)) := by
  rw [Representation.isIrreducible_iff]
  obtain ⟨i₀, j₀, hij₀⟩ := exists_pair_ne n
  refine ⟨⟨⟨0, LieAlgebra.SpecialLinear.single i₀ j₀ hij₀ 1, fun h => ?_⟩⟩, fun L hL => ?_⟩
  · have := congrFun (congrFun (congrArg Subtype.val h) i₀) j₀
    simp at this
  rw [or_iff_not_imp_left]
  intro hL0
  obtain ⟨Z₀, hZ₀, hZ₀0⟩ := (Submodule.ne_bot_iff L).1 hL0
  -- work with matrices
  let L' : Submodule F (Matrix n n F) := L.map (sl n F).toSubmodule.subtype
  have hL'mem : ∀ Z, Z ∈ L' → ∃ hZ : Z ∈ sl n F, (⟨Z, hZ⟩ : sl n F) ∈ L := by
    rintro _ ⟨Z, hZ, rfl⟩
    exact ⟨Z.2, hZ⟩
  have hconj : ∀ Z ∈ L', ∀ (i j : n), i ≠ j → ∀ c : F,
      c • (Matrix.single i j 1 * Z - Z * Matrix.single i j 1) -
        c ^ 2 • (Matrix.single i j 1 * Z * Matrix.single i j 1) ∈ L' := by
    rintro _ ⟨Z, hZ, rfl⟩ i j hij c
    have h1 := hL (SpecialLinearGroup.transvection hij c) Z hZ
    have h2 : (Z.val + (c • (Matrix.single i j 1 * Z.val - Z.val * Matrix.single i j 1) -
        c ^ 2 • (Matrix.single i j 1 * Z.val * Matrix.single i j 1))) ∈ L' := by
      refine ⟨_, h1, ?_⟩
      exact transvection_conj hij c Z.val
    have h3 := L'.sub_mem h2 ⟨Z, hZ, rfl⟩
    rwa [Submodule.subtype_apply, add_sub_cancel_left] at h3
  obtain ⟨c, hc0, hc1⟩ := hF
  -- `E Z E ∈ L` and `[E, Z] ∈ L`
  have hEZE : ∀ Z ∈ L', ∀ (i j : n), i ≠ j →
      Matrix.single i j 1 * Z * Matrix.single i j 1 ∈ L' := by
    intro Z hZ i j hij
    have h1 := L'.sub_mem (L'.smul_mem c (hconj Z hZ i j hij 1)) (hconj Z hZ i j hij c)
    have h2 : c • ((1 : F) • (Matrix.single i j 1 * Z - Z * Matrix.single i j 1) -
        (1 : F) ^ 2 • (Matrix.single i j 1 * Z * Matrix.single i j 1)) -
        (c • (Matrix.single i j 1 * Z - Z * Matrix.single i j 1) -
        c ^ 2 • (Matrix.single i j 1 * Z * Matrix.single i j 1)) =
        (c * (c - 1)) • (Matrix.single i j 1 * Z * Matrix.single i j 1) := by
      module
    rw [h2] at h1
    exact (L'.smul_mem_iff (mul_ne_zero hc0 (sub_ne_zero.2 hc1))).1 h1
  have hbr : ∀ Z ∈ L', ∀ (i j : n), i ≠ j →
      Matrix.single i j 1 * Z - Z * Matrix.single i j 1 ∈ L' := by
    intro Z hZ i j hij
    have := L'.add_mem (hconj Z hZ i j hij 1) (hEZE Z hZ i j hij)
    simpa using this
  have hentry : ∀ Z ∈ L', ∀ (i j : n), i ≠ j → Z j i ≠ 0 → Matrix.single i j (1 : F) ∈ L' := by
    intro Z hZ i j hij h0
    have h1 := hEZE Z hZ i j hij
    have h2 : Matrix.single i j 1 * Z * Matrix.single i j 1 =
        Z j i • Matrix.single i j (1 : F) := by
      rw [Matrix.single_mul_mul_single]
      simp
    rw [h2] at h1
    exact (L'.smul_mem_iff h0).1 h1
  -- some elementary matrix lies in `L`
  obtain ⟨i, j, hij, hE⟩ : ∃ i j : n, i ≠ j ∧ Matrix.single i j (1 : F) ∈ L' := by
    have hZ' : Z₀.val ∈ L' := ⟨Z₀, hZ₀, rfl⟩
    by_cases hdiag : ∀ i j, i ≠ j → Z₀.val j i = 0
    · have : ∃ i j, Z₀.val i i ≠ Z₀.val j j := by
        by_contra hcon
        push Not at hcon
        refine hZ₀0 (Subtype.ext (Matrix.ext fun a b => ?_))
        by_cases hab : a = b
        · subst hab
          have htr : Z₀.val.trace = 0 := mem_sl_iff.1 Z₀.2
          rw [Matrix.trace, Finset.sum_congr rfl (fun i _ => by
            rw [Matrix.diag_apply, hcon i a])] at htr
          simpa [hn] using htr
        · exact hdiag b a (Ne.symm hab)
      obtain ⟨i, j, hne⟩ := this
      have hij : i ≠ j := fun h => hne (h ▸ rfl)
      refine ⟨i, j, hij, ?_⟩
      have h1 := hbr _ hZ' i j hij
      have h2 : Matrix.single i j 1 * Z₀.val - Z₀.val * Matrix.single i j 1 =
          (Z₀.val j j - Z₀.val i i) • Matrix.single i j (1 : F) := by
        ext a b
        rw [Matrix.sub_apply, single_one_mul_apply, mul_single_one_apply, Matrix.smul_apply,
          Matrix.single_apply]
        by_cases ha : i = a <;> by_cases hb : j = b
        · subst ha hb
          simp
        · subst ha
          simp [hb, hdiag b j (Ne.symm hb)]
        · subst hb
          simp [ha, hdiag i a ha]
        · simp [ha, hb]
      rw [h2] at h1
      exact (L'.smul_mem_iff (sub_ne_zero.2 (Ne.symm hne))).1 h1
    · push Not at hdiag
      obtain ⟨i, j, hij, h0⟩ := hdiag
      exact ⟨i, j, hij, hentry _ hZ' i j hij h0⟩
  -- hence all of them
  have hswap : ∀ i j : n, i ≠ j → Matrix.single i j (1 : F) ∈ L' →
      Matrix.single j i (1 : F) ∈ L' := fun i j hij h =>
    hentry _ h j i (Ne.symm hij) (by simp)
  have hrow : ∀ i j k : n, i ≠ j → k ≠ j → Matrix.single i j (1 : F) ∈ L' →
      Matrix.single k j (1 : F) ∈ L' := by
    intro i j k hij hkj h
    by_cases hki : k = i
    · exact hki ▸ h
    · have := hbr _ h k i hki
      rwa [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hkj),
        sub_zero, one_mul] at this
  have hcol : ∀ i j k : n, i ≠ j → i ≠ k → Matrix.single i j (1 : F) ∈ L' →
      Matrix.single i k (1 : F) ∈ L' := fun i j k hij hik h =>
    hswap _ _ (Ne.symm hik) (hrow _ _ _ (Ne.symm hij) (Ne.symm hik) (hswap _ _ hij h))
  have hall : ∀ k l : n, k ≠ l → Matrix.single k l (1 : F) ∈ L' := by
    intro k l hkl
    by_cases hkj : k = j
    · subst hkj
      exact hcol _ _ _ (Ne.symm hij) hkl (hswap _ _ hij hE)
    · exact hcol _ _ _ hkj hkl (hrow _ _ _ hij hkj hE)
  have hdiff : ∀ k l : n, Matrix.single k k (1 : F) - Matrix.single l l 1 ∈ L' := by
    intro k l
    by_cases hkl : k = l
    · simp [hkl]
    · have := hbr _ (hall l k (Ne.symm hkl)) k l hkl
      rwa [Matrix.single_mul_single_same, Matrix.single_mul_single_same, one_mul] at this
  refine Submodule.eq_top_iff'.2 fun Z => ?_
  have hmem : Z.val ∈ L' :=
    mem_of_trace_eq_zero L' hall (fun k l => hdiff k l) (mem_sl_iff.1 Z.2)
  exact (hL'mem _ hmem).2

/-- `Ad(H)` acts irreducibly on `sl_n(F)`. -/
def AdIrreducible (H : Subgroup (SpecialLinearGroup n F)) : Prop :=
  Representation.IsIrreducible ((adRep n F).comp (SpecialLinearGroup.toGL.comp H.subtype))

/-- `Ad(H)` acts absolutely irreducibly on `sl_n(F)`, that is, irreducibly on `sl_n` over an
algebraic closure (§5.1). -/
def AdAbsIrreducible (H : Subgroup (SpecialLinearGroup n F)) : Prop :=
  AdIrreducible (H.map (SpecialLinearGroup.map (algebraMap F (AlgebraicClosure F))))

/-- Irreducibility of `Ad(H)` in terms of spaces of matrices. -/
theorem AdIrreducible.eq_bot_or_le {H : Subgroup (SpecialLinearGroup n F)} (hH : AdIrreducible H)
    (L : Submodule F (Matrix n n F)) (hL0 : ∀ Z ∈ L, Z.trace = 0)
    (hL : ∀ g ∈ H, ∀ Z ∈ L, g.val * Z * (g⁻¹).val ∈ L) :
    L = ⊥ ∨ ∀ Z : Matrix n n F, Z.trace = 0 → Z ∈ L := by
  rcases ((Representation.isIrreducible_iff _).1 hH).2 (L.comap (sl n F).toSubmodule.subtype)
    (fun g Z hZ => hL g g.2 Z.val hZ) with h | h
  · left
    refine (Submodule.eq_bot_iff L).2 fun Z hZ => ?_
    have : (⟨Z, mem_sl_iff.2 (hL0 Z hZ)⟩ : sl n F) ∈
        L.comap (sl n F).toSubmodule.subtype := hZ
    rw [h, Submodule.mem_bot] at this
    exact congrArg Subtype.val this
  · right
    intro Z hZ
    have : (⟨Z, mem_sl_iff.2 hZ⟩ : sl n F) ∈ L.comap (sl n F).toSubmodule.subtype := by
      rw [h]
      trivial
    exact this

theorem AdIrreducible.nontrivial {H : Subgroup (SpecialLinearGroup n F)} (hH : AdIrreducible H) :
    Nontrivial n := by
  by_contra hn
  rw [not_nontrivial_iff_subsingleton] at hn
  have h1 := ((Representation.isIrreducible_iff _).1 hH).1
  refine not_subsingleton (sl n F) ⟨fun X Y => Subtype.ext (Matrix.ext fun a b => ?_)⟩
  have key : ∀ Z : sl n F, Z.val a b = 0 := fun Z => by
    have hZ := mem_sl_iff.1 Z.2
    rw [Matrix.trace, Fintype.sum_subsingleton _ a, Matrix.diag_apply] at hZ
    rwa [Subsingleton.elim b a]
  rw [key X, key Y]

end Matrix
