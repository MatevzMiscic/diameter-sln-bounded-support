import DiameterSLn.Paper.DiagSL
import DiameterSLn.Paper.Siegel
import DiameterSLn.Paper.SlFixedQ
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Transvections and size of `SL_N(q')` and `SU_N(q')` inside `SL_N(F̄_p)` (§6.4)
-/

open Matrix Matrix.SpecialLinearGroup

section Transvections

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

theorem exists_transvection_mem_slFixed (τ : F →+* F) {a b : n} (hab : a ≠ b) :
    ∃ t ∈ slFixed (n := n) τ, t.IsTransvection := by
  refine ⟨SpecialLinearGroup.transvection hab 1, ?_,
    SpecialLinearGroup.isTransvection_transvection hab one_ne_zero⟩
  rw [mem_slFixed]
  ext i j
  simp [SpecialLinearGroup.transvection, Matrix.transvection, Matrix.single_apply,
    Matrix.one_apply]

end Transvections

section Siegel

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Field k] {σ : k →+* k}

omit [DecidableEq n] in
theorem map_herm' {y : n → k} (hy : ∀ i, σ (σ (y i)) = y i) (x : n → k) :
    σ (herm σ x y) = herm σ y x := by
  simp only [herm, map_sum, map_mul, hy]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- A Siegel transformation is unitary of determinant `1`, for vectors with entries fixed by
`σ ^ 2` (a version of `exists_unitary_siegel` without the assumption that `σ` is an involution
on the whole field). -/
theorem exists_unitary_siegel' {u y : n → k} {c : k} (hσu : ∀ i, σ (σ (u i)) = u i)
    (hσy : ∀ i, σ (σ (y i)) = y i) (hu : herm σ u u = 0) (hy : herm σ y u = 0)
    (hc : c + σ c = herm σ y y) : ∃ g ∈ SpecialLinearGroup.unitary σ, g.val = siegel σ u y c := by
  have hy' : herm σ u y = 0 := by rw [← map_herm' hσu, hy, map_zero]
  refine ⟨⟨siegel σ u y c, ?_⟩, SpecialLinearGroup.mem_unitary_iff.2 fun x z => ?_, rfl⟩
  · rw [siegel, det_rankTwo]
    simp only [comp_dotProduct]
    herm_simp
    rw [hu, hy, hy']
    ring
  · change herm σ (siegel σ u y c *ᵥ x) (siegel σ u y c *ᵥ z) = _
    simp only [siegel_mulVec]
    herm_simp
    rw [hu, hy, hy', ← map_herm' hσu z, ← map_herm' hσy z]
    linear_combination (-(herm σ x u * σ (herm σ z u))) * hc

end Siegel

theorem diagSL_mem_unitary {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Field k]
    {σ : k →+* k} {a b : n} (hab : a ≠ b) (u : kˣ) (h : σ u * u = 1) :
    diagSL hab u ∈ SpecialLinearGroup.unitary σ := by
  rw [SpecialLinearGroup.mem_unitary]
  have hv : ∀ i, σ (diagVec a b (u : k) i) * diagVec a b (u : k) i = 1 := fun i => by
    by_cases h1 : i = a
    · simpa [diagVec, h1] using h
    · by_cases h2 : i = b
      · have hu : (u : k) ≠ 0 := u.ne_zero
        simp only [diagVec, h2, Ne.symm hab, ite_false, ite_true, map_inv₀]
        field_simp
        have : σ u * u = 1 := h
        rw [this]
      · simp [diagVec, h1, h2]
  change (Matrix.diagonal (diagVec a b (u : k))).map σ *
    (Matrix.diagonal (diagVec a b (u : k)))ᵀ = 1
  rw [Matrix.diagonal_map (map_zero σ), Matrix.diagonal_transpose,
    Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [hv]
  · simp [hij]

section Unitary

variable (p : ℕ) [Fact p.Prime] (e : ℕ) {n : Type*} [Fintype n] [DecidableEq n]

theorem exists_pow_eq_neg_one {m : ℕ} (hm : 0 < m) :
    ∃ x : AlgebraicClosure (ZMod p), x ^ m = -1 := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (Polynomial.X ^ m + Polynomial.C 1 :
    Polynomial (AlgebraicClosure (ZMod p))) (by
      rw [Polynomial.degree_X_pow_add_C hm]
      exact_mod_cast hm.ne')
  refine ⟨x, ?_⟩
  simpa [Polynomial.IsRoot, add_eq_zero_iff_eq_neg] using hx

set_option linter.flexible false in
/-- **A transvection of `SU_N(q')`**, inside `SL_N(F̄_p)`. -/
theorem exists_transvection_mem_unitary (he : 1 ≤ e) {a b : n} (hab : a ≠ b) :
    ∃ t ∈ SpecialLinearGroup.unitary (n := n) (iterateFrobenius (AlgebraicClosure (ZMod p)) p e),
      t.IsTransvection := by
  set σ := iterateFrobenius (AlgebraicClosure (ZMod p)) p e with hσ
  have hq : 1 < p ^ e := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  have hσx : ∀ x : AlgebraicClosure (ZMod p), σ x = x ^ p ^ e := fun x => rfl
  obtain ⟨ι, hι⟩ := exists_pow_eq_neg_one p (m := p ^ e + 1) (by omega)
  obtain ⟨c, hc⟩ := exists_pow_eq_neg_one p (m := p ^ e - 1) (by omega)
  have hι0 : ι ≠ 0 := by
    rintro rfl
    simp at hι
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hc
    simp at hc
  have hιq : ι ^ p ^ e = -ι⁻¹ := by
    have : ι ^ p ^ e * ι = -1 := by rw [← pow_succ]; exact hι
    field_simp
    linear_combination this
  have hσσι : σ (σ ι) = ι := by
    rw [hσx, hσx, hιq, neg_pow, neg_one_pow_char_pow (AlgebraicClosure (ZMod p)) p e, inv_pow, hιq]
    field_simp
  have hcσ : c + σ c = 0 := by
    rw [hσx]
    have : c ^ p ^ e = c * c ^ (p ^ e - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [this, hc]
    ring
  let u : n → AlgebraicClosure (ZMod p) := Pi.single a 1 + ι • Pi.single b 1
  have hu_apply : ∀ i, u i = if i = a then 1 else if i = b then ι else 0 := fun i => by
    by_cases h1 : i = a
    · simp [u, h1, hab]
    · by_cases h2 : i = b
      · simp [u, h2, Ne.symm hab]
      · simp [u, h1, h2]
  have hσu : ∀ i, σ (σ (u i)) = u i := fun i => by
    rw [hu_apply]
    split_ifs <;> simp [hσσι]
  have huu : herm σ u u = 0 := by
    simp only [u]
    herm_simp
    rw [herm_single_right, herm_single_right, herm_single_right, herm_single_right]
    simp [hab, Ne.symm hab, hσx]
    rw [← pow_succ, hι]
    ring
  obtain ⟨g, hg, hgv⟩ := exists_unitary_siegel' (σ := σ) (u := u) (y := 0) (c := c) hσu
    (fun i => by simp) huu (herm_zero_left _) (by rw [herm_zero_left]; exact hcσ)
  refine ⟨g, hg, ?_⟩
  have hM : g.val - 1 = vecMulVec (0 - c • u) (fun i => σ (u i)) := by
    rw [hgv, siegel, rankTwo]
    ext i j
    simp [vecMulVec_apply]
    ring
  have hle : (g.val - 1).rank ≤ 1 := by
    rw [hM]
    exact (Matrix.rank_vecMulVec_le _ _).trans_eq rfl
  have hne : g.val ≠ 1 := by
    intro h1
    have := congrFun (congrFun hM a) a
    rw [h1, sub_self] at this
    simp [vecMulVec_apply, hu_apply, hσx] at this
    exact hc0 this
  have hsupp : g.val.supp ≠ 0 := fun h => hne (Matrix.supp_eq_zero.1 h)
  exact le_antisymm hle (Nat.one_le_iff_ne_zero.2 hsupp)


omit [DecidableEq n] in
theorem natCast_pow_add_one_ne_zero (he : 1 ≤ e) : ((p ^ e + 1 : ℕ) : ZMod p) ≠ 0 := by
  have h0 : ((p ^ e : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 (dvd_pow_self p (by omega))
  push_cast at h0 ⊢
  rw [h0]
  simp

/-- `SU_N(q')` has at least `q' + 1` elements: the diagonal matrices `diag(ζ, ζ⁻¹, 1, …)`,
`ζ ^ (q' + 1) = 1`. -/
theorem le_natCard_unitary (he : 1 ≤ e) {a b : n} (hab : a ≠ b)
    [Finite (SpecialLinearGroup.unitary (n := n)
      (iterateFrobenius (AlgebraicClosure (ZMod p)) p e))] :
    p ^ e + 1 ≤ Nat.card (SpecialLinearGroup.unitary (n := n)
      (iterateFrobenius (AlgebraicClosure (ZMod p)) p e)) := by
  set σ := iterateFrobenius (AlgebraicClosure (ZMod p)) p e with hσ
  have : NeZero ((p ^ e + 1 : ℕ) : ZMod p) := ⟨natCast_pow_add_one_ne_zero p e he⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure (ZMod p))
    (p ^ e + 1)
  have hm : 0 < p ^ e + 1 := Nat.succ_pos _
  let u : (AlgebraicClosure (ZMod p))ˣ := (hζ.isUnit hm.ne').unit
  have hmem : ∀ k : ℕ, diagSL hab (u ^ k) ∈ SpecialLinearGroup.unitary σ := by
    intro k
    refine diagSL_mem_unitary hab _ ?_
    have h1 : (ζ ^ k) ^ p ^ e * ζ ^ k = 1 := by
      rw [← pow_mul, mul_comm k, pow_mul, ← mul_pow, ← pow_succ, hζ.pow_eq_one, one_pow]
    simpa [u, hσ, iterateFrobenius_def] using h1
  let f : Fin (p ^ e + 1) → SpecialLinearGroup.unitary σ := fun k => ⟨diagSL hab (u ^ (k : ℕ)),
    hmem k⟩
  have hf : Function.Injective f := by
    intro i j hij
    have h1 := diagSL_injective hab (Subtype.ext_iff.1 hij)
    have h2 : ζ ^ (i : ℕ) = ζ ^ (j : ℕ) := by
      simpa [u] using congrArg
        (fun x : (AlgebraicClosure (ZMod p))ˣ => (x : AlgebraicClosure (ZMod p))) h1
    exact Fin.ext (hζ.pow_inj i.2 j.2 h2)
  simpa using Nat.card_le_card_of_injective f hf

end Unitary
