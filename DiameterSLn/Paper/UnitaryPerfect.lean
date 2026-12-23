import DiameterSLn.Paper.Siegel
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.Ring

/-!
# Perfectness of the special unitary group

We show that every element of the special unitary group of a hermitian space of dimension at least
four lies in the commutator subgroup, by moving hyperbolic pairs with Siegel transformations and
induction on the set of coordinates which are not fixed.

## Main results

* `Matrix.SpecialLinearGroup.unitary_le_commutator`
-/

open Matrix Matrix.SpecialLinearGroup
open scoped commutatorElement

namespace Matrix

variable {n k : Type*} [Fintype n] [DecidableEq n] [Field k] {σ : k →+* k}

/-- `M` fixes the basis vectors outside `S`. -/
def FixesOff (S : Finset n) (M : Matrix n n k) : Prop :=
  ∀ i ∉ S, M *ᵥ Pi.single i 1 = Pi.single i 1

/-- The vector `x` is supported in `S`. -/
def SuppIn (S : Finset n) (x : n → k) : Prop := ∀ i ∉ S, x i = 0

omit [Fintype n] [DecidableEq n] in
theorem SuppIn.add {S : Finset n} {x y : n → k} (hx : SuppIn S x) (hy : SuppIn S y) :
    SuppIn S (x + y) := fun i hi => by rw [Pi.add_apply, hx i hi, hy i hi, add_zero]

omit [Fintype n] [DecidableEq n] in
theorem SuppIn.sub {S : Finset n} {x y : n → k} (hx : SuppIn S x) (hy : SuppIn S y) :
    SuppIn S (x - y) := fun i hi => by rw [Pi.sub_apply, hx i hi, hy i hi, sub_zero]

omit [Fintype n] [DecidableEq n] in
theorem SuppIn.smul {S : Finset n} {x : n → k} (hx : SuppIn S x) (a : k) : SuppIn S (a • x) :=
  fun i hi => by rw [Pi.smul_apply, hx i hi, smul_zero]

omit [Fintype n] [DecidableEq n] in
theorem suppIn_zero (S : Finset n) : SuppIn S (0 : n → k) := fun _ _ => rfl

omit [Fintype n] in
theorem suppIn_single {S : Finset n} {i : n} (hi : i ∈ S) : SuppIn S (Pi.single i (1 : k)) :=
  fun j hj => Pi.single_eq_of_ne (by rintro rfl; exact hj hi) _

theorem FixesOff.mul {S : Finset n} {M M' : Matrix n n k} (h : FixesOff S M)
    (h' : FixesOff S M') : FixesOff S (M * M') := fun i hi => by
  rw [← Matrix.mulVec_mulVec, h' i hi, h i hi]

theorem FixesOff.inv {S : Finset n} {g : SpecialLinearGroup n k} (h : FixesOff S g.val) :
    FixesOff S (g⁻¹).val := fun i hi => by
  have h1 : (g⁻¹).val * g.val = 1 := congrArg Subtype.val (inv_mul_cancel g)
  conv_lhs => rw [← h i hi]
  rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]

theorem fixesOff_siegel {S : Finset n} {u y : n → k} (hu : SuppIn S u) (hy : SuppIn S y) (c : k) :
    FixesOff S (siegel σ u y c) := fun i hi => by
  rw [siegel_mulVec, herm_single_left, herm_single_left, hu i hi, hy i hi, map_zero, zero_smul,
    zero_smul, add_zero, sub_zero]

theorem FixesOff.suppIn {S : Finset n} {g : SpecialLinearGroup n k} (hg : g ∈ unitary σ)
    (h : FixesOff S g.val) {x : n → k} (hx : SuppIn S x) : SuppIn S (g.val *ᵥ x) := fun i hi => by
  rw [← herm_single_right (σ := σ) (g.val *ᵥ x) i]
  conv_lhs => rw [← h i hi]
  rw [mem_unitary_iff.1 hg, herm_single_right, hx i hi]

theorem commutator_le_unitary :
    ⁅(unitary σ : Subgroup (SpecialLinearGroup n k)),
      (unitary σ : Subgroup (SpecialLinearGroup n k))⁆ ≤ unitary σ :=
  Subgroup.commutator_le.2 fun g hg h hh => by
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem hg hh) (inv_mem hg)) (inv_mem hh)

/-- A hyperbolic pair supported in `S`. -/
structure IsHypPair (σ : k →+* k) (S : Finset n) (u v : n → k) : Prop where
  left_supp : SuppIn S u
  right_supp : SuppIn S v
  left : herm σ u u = 0
  right : herm σ v v = 0
  pair : herm σ u v = 1
  pair' : herm σ v u = 1

omit [DecidableEq n] in
theorem IsHypPair.symm {S : Finset n} {u v : n → k} (h : IsHypPair σ S u v) :
    IsHypPair σ S v u := ⟨h.2, h.1, h.4, h.3, h.6, h.5⟩

omit [DecidableEq n] in
theorem IsHypPair.mk' (hσ : ∀ a, σ (σ a) = a) {S : Finset n} {u v : n → k} (h1 : SuppIn S u)
    (h2 : SuppIn S v) (h3 : herm σ u u = 0) (h4 : herm σ v v = 0) (h5 : herm σ u v = 1) :
    IsHypPair σ S u v := ⟨h1, h2, h3, h4, h5, by rw [← map_herm hσ, h5, map_one]⟩

/-- An element of the commutator subgroup fixing the coordinates outside `S` takes `(u, v)` to
`(u', v')`. -/
def Moves (σ : k →+* k) (S : Finset n) (u v u' v' : n → k) : Prop :=
  ∃ g ∈ ⁅(unitary σ : Subgroup (SpecialLinearGroup n k)), unitary σ⁆, FixesOff S g.val ∧
    g.val *ᵥ u = u' ∧ g.val *ᵥ v = v'

theorem Moves.trans {S : Finset n} {u v u' v' u'' v'' : n → k} (h : Moves σ S u v u' v')
    (h' : Moves σ S u' v' u'' v'') : Moves σ S u v u'' v'' := by
  obtain ⟨g, hg, h1, h2, h3⟩ := h
  obtain ⟨g', hg', h1', h2', h3'⟩ := h'
  refine ⟨g' * g, mul_mem hg' hg, h1'.mul h1, ?_, ?_⟩
  · change (g'.val * g.val) *ᵥ u = u''
    rw [← Matrix.mulVec_mulVec, h2, h2']
  · change (g'.val * g.val) *ᵥ v = v''
    rw [← Matrix.mulVec_mulVec, h3, h3']

variable (H : IsHermitianField σ) (hn : 4 ≤ Fintype.card n) {S : Finset n} {u v u' v' : n → k}
include H hn

theorem moves_left (h : IsHypPair σ S u v) (h' : IsHypPair σ S u' v) : Moves σ S u v u' v := by
  have hσ := H.involutive
  obtain ⟨g, hg, hgS⟩ := siegel_mem_commMat H hn (u := v) (y := u' - u) (c := -herm σ u u')
    h.right (by rw [herm_sub_left, h.pair, h'.pair, sub_self]) (by
      herm_simp
      rw [map_neg, map_herm hσ, h.left, h'.left]
      ring)
  refine ⟨g, hg, hgS ▸ fixesOff_siegel h.right_supp (h'.left_supp.sub h.left_supp) _, ?_, ?_⟩
  · rw [hgS, siegel_mulVec, herm_sub_right, h.left, h.pair]
    module
  · rw [hgS, siegel_mulVec, herm_sub_right, h.right, h.pair', h'.pair']
    module

theorem moves_right (h : IsHypPair σ S u v) (h' : IsHypPair σ S u v') : Moves σ S u v u v' := by
  obtain ⟨g, hg, h1, h2, h3⟩ := moves_left H hn h.symm h'.symm
  exact ⟨g, hg, h1, h3, h2⟩

omit [DecidableEq n] hn in
/-- A unit vector orthogonal to a hyperbolic pair, in dimension at least three. -/
theorem IsHypPair.exists_unit (hS : 3 ≤ S.card) (h : IsHypPair σ S u v) :
    ∃ y, SuppIn S y ∧ herm σ y u = 0 ∧ herm σ y v = 0 ∧ herm σ y y = 1 := by
  classical
  have hσ := H.involutive
  obtain ⟨t, ht⟩ := H.exists_trace
  obtain ⟨a, ha0, haS, hau, hav⟩ : ∃ a : n → k, a ≠ 0 ∧ SuppIn S a ∧ herm σ a u = 0 ∧
      herm σ a v = 0 := by
    let f : (n → k) →ₗ[k] ({i // i ∉ S} ⊕ Fin 2 → k) :=
      { toFun x := Sum.elim (fun i => x i.1) ![herm σ x u, herm σ x v]
        map_add' x y := by
          funext i
          rcases i with i | i
          · rfl
          · fin_cases i <;> simp [herm_add_left]
        map_smul' r x := by
          funext i
          rcases i with i | i
          · rfl
          · fin_cases i <;> simp [herm_smul_left] }
    have hcard : Fintype.card {i // i ∉ S} = Fintype.card n - S.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have hle : S.card ≤ Fintype.card n := Finset.card_le_univ S
    obtain ⟨x, hx, hx0⟩ := (LinearMap.ker f).ne_bot_iff.1
      (LinearMap.ker_ne_bot_of_finrank_lt (f := f) (by
        rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
          Fintype.card_sum, hcard, Fintype.card_fin]
        omega))
    have h1 : f x = 0 := hx
    exact ⟨x, hx0, fun i hi => congrFun h1 (Sum.inl ⟨i, hi⟩), congrFun h1 (Sum.inr 0),
      congrFun h1 (Sum.inr 1)⟩
  by_cases haa : herm σ a a = 0
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 ha0
    have hiS : i ∈ S := by
      by_contra hcon
      exact hi (haS i hcon)
    set x : n → k := Pi.single i 1
    set z := x - herm σ x v • u - herm σ x u • v with hz
    have hzS : SuppIn S z := ((suppIn_single hiS).sub (h.left_supp.smul _)).sub
      (h.right_supp.smul _)
    have hzu : herm σ z u = 0 := by
      rw [hz]
      herm_simp
      rw [h.left, h.pair']
      ring
    have hzv : herm σ z v = 0 := by
      rw [hz]
      herm_simp
      rw [h.right, h.pair]
      ring
    have haz : herm σ a z ≠ 0 := by
      rw [hz]
      herm_simp
      rw [hau, hav, mul_zero, mul_zero, sub_zero, sub_zero, herm_single_right]
      exact hi
    obtain ⟨p, q, h1, h2, h3⟩ := exists_partner hσ ht haa haz
    set a' := p • z + q • a with ha'
    have ha'u : herm σ a' u = 0 := by
      rw [ha', herm_add_left, herm_smul_left, herm_smul_left, hzu, hau]
      ring
    have ha'v : herm σ a' v = 0 := by
      rw [ha', herm_add_left, herm_smul_left, herm_smul_left, hzv, hav]
      ring
    refine ⟨a + t • a', haS.add (((hzS.smul _).add (haS.smul _)).smul _), ?_, ?_, ?_⟩
    · rw [herm_add_left, herm_smul_left, hau, ha'u, mul_zero, add_zero]
    · rw [herm_add_left, herm_smul_left, hav, ha'v, mul_zero, add_zero]
    · herm_simp
      rw [haa, h1, h2, h3]
      linear_combination ht
  · obtain ⟨r, hr⟩ := H.exists_norm (herm σ a a)⁻¹ (by rw [map_inv₀, map_herm hσ])
    refine ⟨r • a, haS.smul r, ?_, ?_, ?_⟩
    · rw [herm_smul_left, hau, mul_zero]
    · rw [herm_smul_left, hav, mul_zero]
    · rw [herm_smul_left, herm_smul_right, ← mul_assoc, hr, inv_mul_cancel₀ haa]

/-- Scaling a hyperbolic pair, in dimension at least three. -/
theorem moves_smul (hS : 3 ≤ S.card) (h : IsHypPair σ S u v) {c : k} (hc : c ≠ 0) :
    Moves σ S u v (c • u) ((σ c)⁻¹ • v) := by
  have hσ := H.involutive
  obtain ⟨t, ht⟩ := H.exists_trace
  obtain ⟨y, hyS, hyu, hyv, hyy⟩ := h.exists_unit H hS
  have huy : herm σ u y = 0 := by rw [← map_herm hσ, hyu, map_zero]
  have hvy : herm σ v y = 0 := by rw [← map_herm hσ, hyv, map_zero]
  obtain ⟨d, hd⟩ : ∃ d, d + σ d = -1 := ⟨-t, by rw [map_neg]; linear_combination -ht⟩
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [map_zero, add_zero] at hd
    exact one_ne_zero (neg_eq_zero.1 hd.symm)
  have hσd0 : σ d ≠ 0 := fun h0 => hd0 ((map_eq_zero σ).1 h0)
  set A := c⁻¹ with hA
  set D := d * σ d with hD
  have hD0 : D ≠ 0 := mul_ne_zero hd0 hσd0
  have hDσ : σ D = D := by rw [hD, map_mul, hσ, mul_comm]
  set m := σ A - d * (1 - σ A) with hm
  have hmσ : σ m = A - σ d * (1 - A) := by
    simp only [hm, map_sub, map_mul, map_one, hσ]
  set C := (1 - A) * (1 - σ A) with hC
  have hCσ : σ C = C := by
    simp only [hC, map_sub, map_mul, map_one, hσ]
    ring
  obtain ⟨Y, hY⟩ := H.exists_norm (m * σ m - C * D) (by
    rw [map_sub, map_mul, map_mul, hσ, hDσ, hCσ]
    ring)
  set X := (Y - σ m) / D
  have hX : D * X = Y - σ m := mul_div_cancel₀ _ hD0
  have hX' : D * σ X = σ Y - m := by
    have := congrArg σ hX
    rwa [map_mul, map_sub, hσ, hDσ] at this
  have hE : σ A * X + (1 - A - d * X) * (1 - σ A - σ d * σ X) + σ X * A = 0 := by
    refine mul_left_cancel₀ hD0 ?_
    rw [mul_zero]
    have h1 : D * (σ A * X + (1 - A - d * X) * (1 - σ A - σ d * σ X) + σ X * A) =
        (D * X) * (D * σ X) + m * (D * X) + σ m * (D * σ X) + C * D := by
      rw [hmσ, hm, hC, hD]
      ring
    rw [h1, hX, hX']
    linear_combination hY
  set u₁ := u + y + d • v with hu₁
  set v₁ := σ A • v + (1 - σ A - σ d * σ X) • y + σ X • u with hv₁
  have P₁ : IsHypPair σ S u₁ v := by
    refine .mk' hσ ((h.left_supp.add hyS).add (h.right_supp.smul _)) h.right_supp ?_ h.right ?_
    · rw [hu₁]
      herm_simp
      rw [h.left, h.right, h.pair, h.pair', hyu, hyv, huy, hvy, hyy]
      linear_combination hd
    · rw [hu₁]
      herm_simp
      rw [h.right, h.pair, hyv]
      ring
  have hv₁S : SuppIn S v₁ :=
    ((h.right_supp.smul _).add (hyS.smul _)).add (h.left_supp.smul _)
  have hv₁0 : herm σ v₁ v₁ = 0 := by
    rw [hv₁]
    herm_simp
    rw [h.left, h.right, h.pair, h.pair', hyu, hyv, huy, hvy, hyy]
    simp only [map_sub, map_mul, map_one, hσ]
    linear_combination hE
  have P₂ : IsHypPair σ S u₁ v₁ := by
    refine .mk' hσ P₁.left_supp hv₁S P₁.left hv₁0 ?_
    rw [hu₁, hv₁]
    herm_simp
    rw [h.left, h.right, h.pair, h.pair', hyu, hyv, huy, hvy, hyy]
    simp only [map_sub, map_mul, map_one, hσ]
    ring
  have P₃ : IsHypPair σ S (c • u) v₁ := by
    refine .mk' hσ (h.left_supp.smul _) hv₁S ?_ hv₁0 ?_
    · herm_simp
      rw [h.left, mul_zero, mul_zero]
    · rw [hv₁]
      herm_simp
      rw [h.left, h.pair, huy, hσ, hA]
      field_simp
      ring
  have P₄ : IsHypPair σ S (c • u) ((σ c)⁻¹ • v) := by
    refine .mk' hσ (h.left_supp.smul _) (h.right_supp.smul _) P₃.left ?_ ?_
    · herm_simp
      rw [h.right, mul_zero, mul_zero]
    · herm_simp
      rw [h.pair, map_inv₀, hσ, mul_one, inv_mul_cancel₀ hc]
  exact (((moves_left H hn h P₁).trans (moves_right H hn P₁ P₂)).trans
    (moves_left H hn P₂.symm.symm P₃)).trans (moves_right H hn P₃ P₄)

/-- The commutator subgroup is transitive on hyperbolic pairs, in dimension at least three. -/
theorem moves_pair (hS : 3 ≤ S.card) (h : IsHypPair σ S u v) (h' : IsHypPair σ S u' v') :
    Moves σ S u v u' v' := by
  have hσ := H.involutive
  have key : ∀ {w : n → k}, IsHypPair σ S w v → herm σ w v' ≠ 0 → Moves σ S w v u' v' := by
    intro w hw hne
    have hc : (herm σ w v')⁻¹ ≠ 0 := inv_ne_zero hne
    have P₁ : IsHypPair σ S ((herm σ w v')⁻¹ • w) ((σ (herm σ w v')⁻¹)⁻¹ • v) := by
      refine .mk' hσ (hw.left_supp.smul _) (hw.right_supp.smul _) ?_ ?_ ?_
      · herm_simp
        rw [hw.left, mul_zero, mul_zero]
      · herm_simp
        rw [hw.right, mul_zero, mul_zero]
      · herm_simp
        rw [hw.pair, map_inv₀, hσ, mul_one, inv_mul_cancel₀ hc]
    have P₂ : IsHypPair σ S ((herm σ w v')⁻¹ • w) v' :=
      .mk' hσ P₁.left_supp h'.right_supp P₁.left h'.right
        (by rw [herm_smul_left, inv_mul_cancel₀ hne])
    exact ((moves_smul H hn hS hw hc).trans (moves_right H hn P₁ P₂)).trans
      (moves_left H hn P₂ h')
  by_cases h0 : herm σ u v' = 0
  swap
  · exact key h h0
  obtain ⟨w, hw, hne⟩ : ∃ w, IsHypPair σ S w v ∧ herm σ w v' ≠ 0 := by
    by_cases h1 : herm σ v v' = 0
    · set y := u' - herm σ u' v • u - herm σ u' u • v with hy
      have hyS : SuppIn S y := (h'.left_supp.sub (h.left_supp.smul _)).sub (h.right_supp.smul _)
      have hyu : herm σ y u = 0 := by
        rw [hy]
        herm_simp
        rw [h.left, h.pair']
        ring
      have hyv : herm σ y v = 0 := by
        rw [hy]
        herm_simp
        rw [h.right, h.pair]
        ring
      have huy : herm σ u y = 0 := by rw [← map_herm hσ, hyu, map_zero]
      have hvy : herm σ v y = 0 := by rw [← map_herm hσ, hyv, map_zero]
      have hyv' : herm σ y v' = 1 := by
        rw [hy]
        herm_simp
        rw [h'.pair, h0, h1]
        ring
      obtain ⟨d, hd⟩ := H.exists_trace_eq (a := -herm σ y y) (by rw [map_neg, map_herm hσ])
      refine ⟨u + y + d • v, .mk' hσ ((h.left_supp.add hyS).add (h.right_supp.smul _))
        h.right_supp ?_ h.right ?_, ?_⟩
      · herm_simp
        rw [h.left, h.right, h.pair, h.pair', hyu, hyv, huy, hvy]
        linear_combination hd
      · herm_simp
        rw [h.right, h.pair, hyv]
        ring
      · herm_simp
        rw [h0, h1, hyv']
        simp
    · obtain ⟨s, hs0, hs⟩ := H.exists_skew
      refine ⟨u + s • v, .mk' hσ (h.left_supp.add (h.right_supp.smul _)) h.right_supp ?_ h.right
        ?_, ?_⟩
      · herm_simp
        rw [h.left, h.right, h.pair, h.pair', hs]
        ring
      · herm_simp
        rw [h.right, h.pair]
        ring
      · rw [herm_add_left, herm_smul_left, h0, zero_add]
        exact mul_ne_zero hs0 h1
  exact (moves_left H hn h hw).trans (key hw hne)

omit H hn in
/-- Two matrices which agree on all basis vectors are equal. -/
theorem ext_single {M M' : Matrix n n k}
    (h : ∀ i, M *ᵥ Pi.single i 1 = M' *ᵥ Pi.single i 1) : M = M' := by
  ext i j
  simpa using congrFun (h j) i

omit hn in
/-- A hyperbolic pair spanning the plane of two basis vectors. -/
theorem exists_hypPair {i j : n} (hij : i ≠ j) (hi : i ∈ S) (hj : j ∈ S) :
    ∃ u v : n → k, IsHypPair σ S u v ∧ ∃ a b c : k,
      (Pi.single i 1 : n → k) = v + a • u ∧ (Pi.single j 1 : n → k) = b • u + c • v := by
  have hσ := H.involutive
  obtain ⟨t, ht⟩ := H.exists_trace
  obtain ⟨z, hz⟩ := H.exists_norm (-1) (by rw [map_neg, map_one])
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hz
    exact one_ne_zero (neg_eq_zero.1 hz.symm)
  set e : n → k := Pi.single i 1 with he
  set f : n → k := Pi.single j 1 with hf
  have hee : herm σ e e = 1 := by rw [he, herm_single_right, Pi.single_eq_same]
  have hff : herm σ f f = 1 := by rw [hf, herm_single_right, Pi.single_eq_same]
  have hef : herm σ e f = 0 := by rw [hf, herm_single_right, he, Pi.single_eq_of_ne hij.symm]
  have hfe : herm σ f e = 0 := by rw [he, herm_single_right, hf, Pi.single_eq_of_ne hij]
  have hu : SuppIn S (e + z • f) := (suppIn_single hi).add ((suppIn_single hj).smul z)
  refine ⟨e + z • f, e - t • (e + z • f), .mk' hσ hu ((suppIn_single hi).sub (hu.smul t))
    ?_ ?_ ?_, t, z⁻¹ * (1 - t), -z⁻¹, by module, ?_⟩
  · herm_simp
    rw [hee, hff, hef, hfe]
    linear_combination hz
  · herm_simp
    rw [hee, hff, hef, hfe]
    linear_combination t * σ t * hz - ht
  · herm_simp
    rw [hee, hff, hef, hfe]
    linear_combination (-σ t) * hz
  · have h1 : (z⁻¹ * z) • f = f := by rw [inv_mul_cancel₀ hz0, one_smul]
    linear_combination (norm := module) -h1

/-- The plane: an element of the special unitary group fixing all but two coordinates and a vector
of a hyperbolic pair. -/
theorem mem_commutator_of_fix {g : SpecialLinearGroup n k} (hg : g ∈ unitary σ)
    (hgS : FixesOff S g.val) (h : IsHypPair σ S u v)
    (hspan : ∀ x, SuppIn S x → x = herm σ x v • u + herm σ x u • v)
    (hgu : g.val *ᵥ u = u) : g ∈ ⁅(unitary σ : Subgroup (SpecialLinearGroup n k)), unitary σ⁆ := by
  have hσ := H.involutive
  have hgv := hspan _ (hgS.suppIn hg h.right_supp)
  set γ := herm σ (g.val *ᵥ v) v
  have h1 : herm σ (g.val *ᵥ v) u = 1 := by
    conv_lhs => rw [← hgu]
    rw [mem_unitary_iff.1 hg, h.pair']
  rw [h1, one_smul] at hgv
  have h2 : γ + σ γ = 0 := by
    have h3 := mem_unitary_iff.1 hg v v
    rw [hgv] at h3
    simp only [herm_add_left, herm_add_right, herm_smul_left, herm_smul_right, h.left, h.right,
      h.pair, h.pair'] at h3
    linear_combination h3
  obtain ⟨g', hg', hgS'⟩ := siegel_mem_commMat H hn (u := u) (y := 0) (c := -γ) h.left
    (herm_zero_left _) (by rw [map_neg, herm_zero_left]; linear_combination -h2)
  have hu : g'.val *ᵥ u = u := by
    rw [hgS', siegel_mulVec, h.left, herm_zero_right]
    module
  have hv : g'.val *ᵥ v = g.val *ᵥ v := by
    rw [hgv, hgS', siegel_mulVec, h.pair', herm_zero_right]
    module
  have : g = g' := Subtype.ext (ext_single fun i => by
    by_cases hi : i ∈ S
    · rw [hspan _ (suppIn_single hi), Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, hu, hv, hgu]
    · rw [hgS i hi, hgS', fixesOff_siegel h.left_supp (suppIn_zero S) _ i hi])
  exact this ▸ hg'

omit H hn in
/-- The determinant of an element fixing all but two coordinates, in a hyperbolic basis. -/
theorem det_eq_of_fixesOff {g : SpecialLinearGroup n k} (hgS : FixesOff S g.val)
    (h : IsHypPair σ S u v)
    (hspan : ∀ x, SuppIn S x → x = herm σ x v • u + herm σ x u • v) :
    herm σ (g.val *ᵥ u) v * herm σ (g.val *ᵥ v) u -
      herm σ (g.val *ᵥ v) v * herm σ (g.val *ᵥ u) u = 1 := by
  have h1 : g.val = rankTwo (g.val *ᵥ u - u) (fun i => σ (v i)) (g.val *ᵥ v - v)
      (fun i => σ (u i)) := by
    have hu : ∀ x, rankTwo (g.val *ᵥ u - u) (fun i => σ (v i)) (g.val *ᵥ v - v)
        (fun i => σ (u i)) *ᵥ x =
        x + herm σ x v • (g.val *ᵥ u - u) + herm σ x u • (g.val *ᵥ v - v) := fun x => by
      rw [rankTwo_mulVec, comp_dotProduct, comp_dotProduct]
    refine ext_single fun i => ?_
    rw [hu]
    by_cases hi : i ∈ S
    · have h2 := hspan _ (suppIn_single hi)
      set x : n → k := Pi.single i 1
      conv_lhs => rw [h2, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      nth_rewrite 3 [h2]
      module
    · rw [hgS i hi, herm_single_left, herm_single_left, h.left_supp i hi, h.right_supp i hi,
        map_zero, zero_smul, zero_smul, add_zero, add_zero]
  have h2 := g.2
  rw [h1, det_rankTwo] at h2
  simp only [comp_dotProduct, herm_sub_left, h.left, h.right, h.pair, h.pair'] at h2
  linear_combination h2

/-- The plane: the general element. -/
theorem mem_commutator_of_plane {g : SpecialLinearGroup n k} (hg : g ∈ unitary σ)
    (hgS : FixesOff S g.val) (h : IsHypPair σ S u v)
    (hspan : ∀ x, SuppIn S x → x = herm σ x v • u + herm σ x u • v) :
    g ∈ ⁅(unitary σ : Subgroup (SpecialLinearGroup n k)), unitary σ⁆ := by
  have hσ := H.involutive
  -- the case in which `g u` is not a multiple of `u`
  have key : ∀ {g : SpecialLinearGroup n k}, g ∈ unitary σ → FixesOff S g.val →
      herm σ (g.val *ᵥ u) u ≠ 0 →
      g ∈ ⁅(unitary σ : Subgroup (SpecialLinearGroup n k)), unitary σ⁆ := by
    intro g hg hgS hβ0
    have hdet := det_eq_of_fixesOff hgS h hspan
    have hgu := hspan _ (hgS.suppIn hg h.left_supp)
    have hgv := hspan _ (hgS.suppIn hg h.right_supp)
    have huu := mem_unitary_iff.1 hg u u
    have huv := mem_unitary_iff.1 hg u v
    have hguS := hgS.suppIn hg h.left_supp
    set α := herm σ (g.val *ᵥ u) v
    set β := herm σ (g.val *ᵥ u) u with hβ
    set γ := herm σ (g.val *ᵥ v) v
    set ε := herm σ (g.val *ᵥ v) u
    have hskew : σ β = -β := by
      have huu' := huu
      rw [hgu] at huu'
      rw [hgu, hgv] at huv
      simp only [herm_add_left, herm_add_right, herm_smul_left, herm_smul_right, h.left, h.right,
        h.pair, h.pair'] at huu' huv
      have hdet' := congrArg σ hdet
      simp only [map_sub, map_mul, map_one] at hdet'
      linear_combination (-σ β) * huv - β * hdet' + σ ε * huu'
    have hwu : herm σ u (g.val *ᵥ u) = -β := by rw [← hskew, hβ, map_herm hσ]
    have hw : herm σ (g.val *ᵥ u - u) (g.val *ᵥ u - u) = 0 := by
      herm_simp
      rw [huu, h.left, hwu, ← hβ]
      ring
    obtain ⟨g', hg', hgS'⟩ := siegel_mem_commMat H hn (u := g.val *ᵥ u - u) (y := 0) (c := β⁻¹)
      hw (herm_zero_left _) (by
        rw [map_inv₀, hskew, herm_zero_left, inv_neg, add_neg_cancel])
    have hg'u : g'.val *ᵥ u = g.val *ᵥ u := by
      have h1 : (β⁻¹ * β) • (g.val *ᵥ u - u) = g.val *ᵥ u - u := by
        rw [inv_mul_cancel₀ hβ0, one_smul]
      rw [hgS', siegel_mulVec, herm_sub_right, hwu, h.left, herm_zero_right]
      linear_combination (norm := module) h1
    have hg'S : FixesOff S g'.val := hgS' ▸ fixesOff_siegel (hguS.sub h.left_supp)
      (suppIn_zero S) _
    have h1 : g'⁻¹ * g ∈ ⁅(unitary σ : Subgroup (SpecialLinearGroup n k)), unitary σ⁆ := by
      refine mem_commutator_of_fix H hn (mul_mem (inv_mem (commutator_le_unitary hg')) hg)
        (hg'S.inv.mul hgS) h hspan ?_
      change ((g'⁻¹).val * g.val) *ᵥ u = u
      have h2 : (g'⁻¹).val * g'.val = 1 := congrArg Subtype.val (inv_mul_cancel g')
      rw [← Matrix.mulVec_mulVec, ← hg'u, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
    have := mul_mem hg' h1
    rwa [mul_inv_cancel_left] at this
  by_cases hβ : herm σ (g.val *ᵥ u) u = 0
  swap
  · exact key hg hgS hβ
  have hgu := hspan _ (hgS.suppIn hg h.left_supp)
  rw [hβ, zero_smul, add_zero] at hgu
  set α := herm σ (g.val *ᵥ u) v
  have hα : α ≠ 0 := by
    intro h0
    have h1 := mem_unitary_iff.1 hg u v
    rw [hgu, h0, zero_smul, herm_zero_left, h.pair] at h1
    exact zero_ne_one h1
  obtain ⟨s, hs0, hs⟩ := H.exists_skew
  obtain ⟨g', hg', hgS'⟩ := siegel_mem_commMat H hn (u := v) (y := 0) (c := s) h.right
    (herm_zero_left _) (by rw [hs, herm_zero_left, add_neg_cancel])
  have h1 := key (mul_mem (commutator_le_unitary hg') hg)
    ((hgS' ▸ fixesOff_siegel h.right_supp (suppIn_zero S) _ : FixesOff S g'.val).mul hgS) (by
      change herm σ ((g'.val * g.val) *ᵥ u) u ≠ 0
      rw [← Matrix.mulVec_mulVec, hgu, hgS', siegel_mulVec]
      herm_simp
      rw [h.left, h.pair, h.pair']
      intro h0
      exact mul_ne_zero hα hs0 (by linear_combination -h0))
  have := mul_mem (inv_mem hg') h1
  rwa [inv_mul_cancel_left] at this

/-- **The special unitary group is perfect** in dimension at least four. -/
theorem SpecialLinearGroup.unitary_le_commutator :
    (unitary σ : Subgroup (SpecialLinearGroup n k)) ≤
      ⁅(unitary σ : Subgroup (SpecialLinearGroup n k)), unitary σ⁆ := by
  have hσ := H.involutive
  have key : ∀ (m : ℕ) (S : Finset n), S.card = m → ∀ g : SpecialLinearGroup n k,
      g ∈ unitary σ → FixesOff S g.val →
      g ∈ ⁅(unitary σ : Subgroup (SpecialLinearGroup n k)), unitary σ⁆ := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro S hSm g hg hgS
    rcases Nat.lt_or_ge S.card 2 with hlt | hge
    · -- at most one coordinate
      have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
      obtain ⟨i, hi⟩ := Finset.card_le_one_iff_subset_singleton.1 (Nat.lt_succ_iff.1 hlt)
      have hfix : ∀ j, j ≠ i → g.val *ᵥ Pi.single j 1 = Pi.single j 1 := fun j hj =>
        hgS j fun h => hj (Finset.mem_singleton.1 (hi h))
      have hFi : FixesOff {i} g.val := fun j hj => hfix j fun h => hj (Finset.mem_singleton.2 h)
      have hsupp := hFi.suppIn hg (suppIn_single (Finset.mem_singleton_self i))
      set e : n → k := Pi.single i 1 with he
      have hge' : g.val *ᵥ e = (g.val *ᵥ e) i • e := by
        funext j
        by_cases hj : j = i
        · subst hj
          rw [Pi.smul_apply, he, Pi.single_eq_same, smul_eq_mul, mul_one]
        · rw [hsupp j fun h => hj (Finset.mem_singleton.1 h), Pi.smul_apply, he,
            Pi.single_eq_of_ne hj, smul_zero]
      have hg1 : g.val = rankTwo (g.val *ᵥ e - e) (fun j => σ (e j)) 0 0 := by
        refine ext_single fun j => ?_
        rw [rankTwo_mulVec, comp_dotProduct, zero_dotProduct, zero_smul, add_zero, he,
          herm_single_right]
        by_cases hj : j = i
        · subst hj
          rw [Pi.single_eq_same, one_smul, add_sub_cancel]
        · rw [hfix j hj, Pi.single_eq_of_ne (Ne.symm hj), zero_smul, add_zero]
      have hdet := g.2
      rw [hg1, det_rankTwo, comp_dotProduct, herm_sub_left, he, herm_single_right,
        herm_single_right, Pi.single_eq_same, zero_dotProduct] at hdet
      have h1 : (g.val *ᵥ e) i = 1 := by
        rw [he]
        simpa using hdet
      rw [h1, one_smul] at hge'
      have : g = 1 := Subtype.ext (ext_single fun j => by
        change _ = (1 : Matrix n n k) *ᵥ _
        rw [Matrix.one_mulVec]
        by_cases hj : j = i
        · subst hj
          exact hge'
        · exact hfix j hj)
      rw [this]
      exact one_mem _
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hge
    obtain ⟨u, v, h, a, b, c, hei, hej⟩ := exists_hypPair H hij hi hj
    rcases Nat.lt_or_ge S.card 3 with hlt | hge3
    · -- a plane
      have hSij : S = {i, j} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hi (Finset.singleton_subset_iff.2 hj))
        (by rw [Finset.card_pair hij]; omega)).symm
      refine mem_commutator_of_plane H hn hg hgS h fun x hx => ?_
      rw [← sub_eq_zero]
      set z := x - (herm σ x v • u + herm σ x u • v) with hz
      have hzS : SuppIn S z := hx.sub ((h.left_supp.smul _).add (h.right_supp.smul _))
      have hzu : herm σ z u = 0 := by
        rw [hz]
        herm_simp
        rw [h.left, h.pair']
        ring
      have hzv : herm σ z v = 0 := by
        rw [hz]
        herm_simp
        rw [h.right, h.pair]
        ring
      funext l
      by_cases hl : l ∈ S
      · rw [hSij, Finset.mem_insert, Finset.mem_singleton] at hl
        rw [← herm_single_right (σ := σ) z l]
        rcases hl with rfl | rfl
        · rw [hei, herm_add_right, herm_smul_right, hzu, hzv, mul_zero, add_zero]
          rfl
        · rw [hej, herm_add_right, herm_smul_right, herm_smul_right, hzu, hzv, mul_zero, mul_zero,
            add_zero]
          rfl
      · exact hzS l hl
    · -- dimension at least three
      have hu := mem_unitary_iff.1 hg
      have h' : IsHypPair σ S (g.val *ᵥ u) (g.val *ᵥ v) :=
        .mk' hσ (hgS.suppIn hg h.left_supp) (hgS.suppIn hg h.right_supp) (by rw [hu, h.left])
          (by rw [hu, h.right]) (by rw [hu, h.pair])
      obtain ⟨g', hg', hgS', h1, h2⟩ := moves_pair H hn hge3 h' h
      have h1' : (g' * g).val *ᵥ u = u := by
        change (g'.val * g.val) *ᵥ u = u
        rw [← Matrix.mulVec_mulVec, h1]
      have h2' : (g' * g).val *ᵥ v = v := by
        change (g'.val * g.val) *ᵥ v = v
        rw [← Matrix.mulVec_mulVec, h2]
      have hlt : ((S.erase i).erase j).card < m := by
        rw [← hSm]
        exact (Finset.card_erase_lt_of_mem (Finset.mem_erase.2 ⟨hij.symm, hj⟩)).trans
          (Finset.card_erase_lt_of_mem hi)
      have h3 := ih _ hlt ((S.erase i).erase j) rfl (g' * g)
        (mul_mem (commutator_le_unitary hg') hg) fun l hl => by
          by_cases hli : l = i
          · rw [hli, hei, Matrix.mulVec_add, Matrix.mulVec_smul, h1', h2']
          by_cases hlj : l = j
          · rw [hlj, hej, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h1', h2']
          exact (hgS'.mul hgS) l fun h4 =>
            hl (Finset.mem_erase.2 ⟨hlj, Finset.mem_erase.2 ⟨hli, h4⟩⟩)
      have := mul_mem (inv_mem hg') h3
      rwa [inv_mul_cancel_left] at this
  exact fun g hg => key _ Finset.univ rfl g hg fun i hi => absurd (Finset.mem_univ i) hi

end Matrix
