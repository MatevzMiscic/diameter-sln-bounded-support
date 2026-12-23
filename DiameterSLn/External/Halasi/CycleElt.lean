import DiameterSLn.External.Halasi.Block
import DiameterSLn.External.Halasi.Seed.Gauge
import DiameterSLn.External.Halasi.DicksonEven

/-!
# The cycle element

* **Lemma 14.1** (`weylClosed`, `weylMat_spec`). For transvections `t = 1 + N_t`, `s = 1 + N_s` of
  `SL_n(F)`, `char F = 2`, with weight `tr(N_tN_s) = ρ² ≠ 0`, the closed form
  `W = 1 + (N_tN_s + N_sN_t)/ρ² + (N_t + N_s + N_sN_t)/ρ` satisfies `W² = st`, `W t W⁻¹ = s`
  (any field), and lies in `⟨t, s⟩` (finite field). Membership: `W` lies in the commutative algebra
  `F(1 - e) + Fe + Fk` (`e = (N_tN_s + N_sN_t)/ρ²`, `k = st - 1`), which is reduced in
  characteristic `2`; so `W^m = 1` for `m` the order of `st`, `m` is odd, and `W = (st)^{(m+1)/2}`.
* **Proposition 14.2** (`cycleMat_spec`, `cycleElt`). For a triple with non-zero weights
  `w_ij = r_ij²` and `d = a + b ≠ 0`, `X = W_{3→1}W_{2→3}W_{1→2}` lies in `⟨t_1, t_2, t_3⟩`,
  `X N_1 = N_1 X = λ N_1` (`λ = a/ρ`), and if `d ≠ ρ` then
  `(X - λ)(X - λ⁻²) = (λ² + λ⁻¹) c N_1` with `c = 1 + (e_2 d + e_1² ρ)/(ρ(d + ρ))` (§15), and
  `X^{q-1} = 1 + c N_1`.
* **Corollary 14.2′** (`d3flat_of_good`, `d3flat_of_good'`). Under D3♭'s hypotheses
  (`M_ij ≠ 0`, `det M ≠ 0`; `w_12, w_13 ∉ F_4` is not used) and *good* (`d ≠ ρ`, `c ∉ {0, 1}`),
  `⟨s_1, s_2, s_3⟩` contains `1 + c(s_1 - 1)` with `c ∉ {0, 1}`.

**Method.** The triple is conjugated by `P ∈ GL_3(F)` (columns `u_1, M_12u_2, M_12M_23u_3`) to the
gauge `M_12 = M_23 = 1`, `M_31 = a` (`exists_gauge`). The Jordan-part step
(`pow_eq_one_add_of_quad`) replaces the eigenspace argument of §15.2: `X(1 - cN_1)` satisfies the
separable quadratic `(Y - λ)(Y - λ⁻²) = 0`, so its `(q-1)`-th power is `1`, and `X^{q-1} = (1 +
cN_1)^{q-1} = 1 + cN_1` (`q - 1` odd).
-/

open Matrix Matrix.SpecialLinearGroup

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedDecidableInType false

namespace Cited.Halasi

namespace CycleElt

/-! ### Characteristic `2` normalisation -/

section CharTwo

variable {F : Type*} [Field F]

theorem charP_two (h2 : (2 : F) = 0) : CharP F 2 :=
  CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2

theorem ofNat_c2 [CharP F 2] (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : F) = ((n % 2 : ℕ) : F) := by
  rw [← CharP.cast_eq_mod F (p := 2) n]; rfl

theorem eq_of_add_c2 [CharP F 2] {a b : F} (h : a + b = 0) : a = b := by
  rwa [CharTwo.add_eq_zero] at h

/-- Close a polynomial identity that holds modulo `2` (needs a `CharP F 2` instance). -/
macro "c2" : tactic => `(tactic| (
    apply eq_of_add_c2
    ring_nf
    simp only [ofNat_c2, Nat.reduceMod, Nat.cast_zero, Nat.cast_one, mul_zero, zero_mul, mul_one,
      one_mul, add_zero, zero_add]
    try ring_nf))

end CharTwo

/-! ### Lemma 14.1: the Weyl element of a pair of transvections in closed form -/

section Pair

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

/-- The closed form `1 + (AB + BA)/ρ² + (A + B + BA)/ρ` of the Weyl element `W_{t→s}` for
`A = N_t`, `B = N_s` and `ρ = √w`, `w = tr(N_t N_s)`. -/
def weylMat (A B : Matrix n n F) (ρ : F) : Matrix n n F :=
  1 + (ρ ^ 2)⁻¹ • (A * B + B * A) + ρ⁻¹ • (A + B + B * A)

/-- The relations of `A = N_t`, `B = N_s` for two transvections with weight `w`. -/
structure PairRel (A B : Matrix n n F) (w : F) : Prop where
  AA : A * A = 0
  BB : B * B = 0
  ABA : A * B * A = w • A
  BAB : B * A * B = w • B

namespace PairRel

variable {A B : Matrix n n F} {w : F}

omit [DecidableEq n] in
theorem XAA (h : PairRel A B w) (X : Matrix n n F) : X * A * A = 0 := by
  rw [mul_assoc, h.AA, Matrix.mul_zero]

omit [DecidableEq n] in
theorem XBB (h : PairRel A B w) (X : Matrix n n F) : X * B * B = 0 := by
  rw [mul_assoc, h.BB, Matrix.mul_zero]

omit [DecidableEq n] in
theorem XABA (h : PairRel A B w) (X : Matrix n n F) : X * A * B * A = w • (X * A) := by
  calc X * A * B * A = X * (A * B * A) := by simp only [mul_assoc]
    _ = _ := by rw [h.ABA, Matrix.mul_smul]

omit [DecidableEq n] in
theorem XBAB (h : PairRel A B w) (X : Matrix n n F) : X * B * A * B = w • (X * B) := by
  calc X * B * A * B = X * (B * A * B) := by simp only [mul_assoc]
    _ = _ := by rw [h.BAB, Matrix.mul_smul]

omit [DecidableEq n] in
theorem symm (h : PairRel A B w) : PairRel B A w := ⟨h.BB, h.AA, h.BAB, h.ABA⟩

end PairRel

/-- `e = (AB + BA)/w`, the projection onto `⟨u_t, u_s⟩` along `ker φ_t ∩ ker φ_s`. -/
def eMat (A B : Matrix n n F) (ρ : F) : Matrix n n F := (ρ ^ 2)⁻¹ • (A * B + B * A)

/-- `k = A + B + BA = st - 1`. -/
def kMat (A B : Matrix n n F) : Matrix n n F := A + B + B * A

variable {A B : Matrix n n F} {ρ : F}

theorem weylMat_eq (A B : Matrix n n F) (ρ : F) :
    weylMat A B ρ = 1 + eMat A B ρ + ρ⁻¹ • kMat A B := rfl

section rels

variable (h : PairRel A B (ρ ^ 2)) (hρ : ρ ≠ 0)
include h hρ

theorem e_mul_e : eMat A B ρ * eMat A B ρ = eMat A B ρ := by
  simp only [eMat, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, ← mul_assoc,
    smul_add, smul_smul, h.AA, h.BB, h.ABA, h.BAB, h.XAA, h.XBB, h.XABA, h.XBAB, smul_zero,
    Matrix.zero_mul, add_zero, zero_add]
  match_scalars <;> field_simp

theorem e_mul_k : eMat A B ρ * kMat A B = kMat A B := by
  simp only [eMat, kMat, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    ← mul_assoc, smul_add, smul_smul, h.AA, h.BB, h.ABA, h.BAB, h.XAA, h.XBB, h.XABA, h.XBAB,
    smul_zero, Matrix.zero_mul, add_zero, zero_add]
  match_scalars <;> field_simp

theorem k_mul_e : kMat A B * eMat A B ρ = kMat A B := by
  simp only [eMat, kMat, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    ← mul_assoc, smul_add, smul_smul, h.AA, h.BB, h.ABA, h.BAB, h.XAA, h.XBB, h.XABA, h.XBAB,
    smul_zero, Matrix.zero_mul, add_zero, zero_add]
  match_scalars <;> field_simp

theorem k_mul_k : kMat A B * kMat A B = ρ ^ 2 • eMat A B ρ + ρ ^ 2 • kMat A B := by
  simp only [eMat, kMat, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    ← mul_assoc, smul_add, smul_smul, h.AA, h.BB, h.ABA, h.BAB, h.XAA, h.XBB, h.XABA, h.XBAB,
    smul_zero, Matrix.zero_mul, add_zero, zero_add]
  match_scalars <;> field_simp

theorem A_mul_e : A * eMat A B ρ = A := by
  simp only [eMat, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    ← mul_assoc, smul_add, smul_smul, h.AA, h.BB, h.ABA, h.BAB, h.XAA, h.XBB, h.XABA, h.XBAB,
    smul_zero, Matrix.zero_mul, add_zero, zero_add]
  match_scalars <;> field_simp

theorem e_mul_A : eMat A B ρ * A = A := by
  simp only [eMat, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    ← mul_assoc, smul_add, smul_smul, h.AA, h.BB, h.ABA, h.BAB, h.XAA, h.XBB, h.XABA, h.XBAB,
    smul_zero, Matrix.zero_mul, add_zero, zero_add]
  match_scalars <;> field_simp

end rels

theorem k_mul_A (h : PairRel A B (ρ ^ 2)) : kMat A B * A = B * A := by
  simp only [kMat, Matrix.add_mul, h.AA, h.XAA, Matrix.zero_mul, add_zero, zero_add]

theorem A_mul_k (h : PairRel A B (ρ ^ 2)) : A * kMat A B = A * B + ρ ^ 2 • A := by
  simp only [kMat, Matrix.mul_add, h.AA, ← mul_assoc, h.ABA, zero_add]

theorem B_mul_k (h : PairRel A B (ρ ^ 2)) : B * kMat A B = B * A := by
  simp only [kMat, Matrix.mul_add, h.BB, ← mul_assoc, h.XBB, Matrix.zero_mul, add_zero, zero_add]

/-- `W² = st`. -/
theorem weylMat_sq (h2 : (2 : F) = 0) (h : PairRel A B (ρ ^ 2)) (hρ : ρ ≠ 0) :
    weylMat A B ρ * weylMat A B ρ = (1 + B) * (1 + A) := by
  have := charP_two h2
  rw [weylMat_eq]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, e_mul_e h hρ, e_mul_k h hρ, k_mul_e h hρ, k_mul_k h hρ, smul_add, smul_smul]
  simp only [eMat, kMat, smul_add, smul_smul]
  match_scalars <;> field_simp <;> c2

/-- `W t = s W`, i.e. `W t W⁻¹ = s`. -/
theorem weylMat_conj (h2 : (2 : F) = 0) (h : PairRel A B (ρ ^ 2)) (hρ : ρ ≠ 0) :
    weylMat A B ρ * (1 + A) = (1 + B) * weylMat A B ρ := by
  have := charP_two h2
  have hB : PairRel B A (ρ ^ 2) := h.symm
  have e1 : B * eMat A B ρ = B := by
    have := A_mul_e hB hρ
    rwa [eMat, add_comm (B * A)] at this
  rw [weylMat_eq]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, e_mul_A h hρ, e1, k_mul_A h, B_mul_k h]
  simp only [eMat, kMat, smul_add]
  match_scalars <;> c2

/-! #### The commutative algebra `F(1 - e) + Fe + Fk`, in which `W` lives -/

/-- `α(1 - e) + βe + γk`. -/
def gf (A B : Matrix n n F) (ρ α β γ : F) : Matrix n n F :=
  α • (1 - eMat A B ρ) + β • eMat A B ρ + γ • kMat A B

section gfRels

variable (h : PairRel A B (ρ ^ 2)) (hρ : ρ ≠ 0)
include h hρ

theorem gf_mul (α β γ α' β' γ' : F) :
    gf A B ρ α β γ * gf A B ρ α' β' γ' =
      gf A B ρ (α * α') (β * β' + ρ ^ 2 * γ * γ') (β * γ' + γ * β' + ρ ^ 2 * γ * γ') := by
  simp only [gf, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, e_mul_e h hρ, e_mul_k h hρ, k_mul_e h hρ,
    k_mul_k h hρ, smul_add, smul_smul, smul_sub]
  module

theorem A_gf_A (α β γ : F) : A * gf A B ρ α β γ * A = (γ * ρ ^ 2) • A := by
  simp only [gf, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    A_mul_e h hρ, A_mul_k h, sub_self, smul_zero, zero_add, Matrix.add_mul, Matrix.smul_mul,
    h.AA, h.ABA, smul_add, smul_smul]
  module

theorem gf_mul_A (α β γ : F) : gf A B ρ α β γ * A = β • A + γ • (B * A) := by
  simp only [gf, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    e_mul_A h hρ, k_mul_A h, sub_self, smul_zero, zero_add]

end gfRels

theorem one_eq_gf (A B : Matrix n n F) (ρ : F) : (1 : Matrix n n F) = gf A B ρ 1 1 0 := by
  simp only [gf, one_smul, zero_smul, add_zero, sub_add_cancel]

theorem weylMat_eq_gf (h2 : (2 : F) = 0) (A B : Matrix n n F) (ρ : F) :
    weylMat A B ρ = gf A B ρ 1 0 ρ⁻¹ := by
  have : (1 : Matrix n n F) + eMat A B ρ = (1 - eMat A B ρ) + (2 : F) • eMat A B ρ := by module
  rw [weylMat_eq, this, h2, gf]
  simp only [zero_smul, add_zero, one_smul]

/-- In characteristic `2` the algebra `F(1 - e) + Fe + Fk` is reduced: its only square root of
`1` is `1`. -/
theorem gf_eq_one_of_sq (h2 : (2 : F) = 0) (h : PairRel A B (ρ ^ 2)) (hρ : ρ ≠ 0) (hA : A ≠ 0)
    {α β γ : F} (hsq : gf A B ρ α β γ * gf A B ρ α β γ = 1) : gf A B ρ α β γ = 1 := by
  have := charP_two h2
  rw [gf_mul h hρ] at hsq
  have hγ : γ = 0 := by
    have h1 := congrArg (fun X => A * X * A) hsq
    simp only [A_gf_A h hρ, Matrix.mul_one, h.AA] at h1
    have h1' := (smul_eq_zero.1 h1).resolve_right hA
    have : ρ ^ 4 * γ ^ 2 = 0 := by
      have e : β * γ + γ * β + ρ ^ 2 * γ * γ = ρ ^ 2 * γ ^ 2 := by c2
      rw [e] at h1'; linear_combination h1'
    simpa [hρ] using this
  subst hγ
  have hβ : β = 1 := by
    have h1 := congrArg (fun X => X * A) hsq
    simp only [gf_mul_A h hρ, Matrix.one_mul] at h1
    simp only [mul_zero, zero_mul, add_zero, zero_smul] at h1
    have : (β * β - 1) • A = 0 := by rw [sub_smul, h1, one_smul, sub_self]
    have hb := (smul_eq_zero.1 this).resolve_right hA
    exact DicksonEven.sq_inj h2 (by linear_combination hb)
  subst hβ
  have hsq' : (α * α - 1) • (1 - eMat A B ρ) = 0 := by
    have e := hsq
    simp only [gf, mul_zero, add_zero, zero_smul, mul_one] at e
    linear_combination (norm := module) e
  rcases smul_eq_zero.1 hsq' with hα | hα
  · have : α = 1 := DicksonEven.sq_inj h2 (by linear_combination hα)
    subst this; exact (one_eq_gf A B ρ).symm
  · have he : eMat A B ρ = 1 := (sub_eq_zero.1 hα).symm
    simp only [gf, hα, smul_zero, zero_add, zero_smul, add_zero, one_smul, he, sub_self]

theorem weylMat_pow_eq_gf (h2 : (2 : F) = 0) (h : PairRel A B (ρ ^ 2)) (hρ : ρ ≠ 0) (N : ℕ) :
    ∃ α β γ : F, weylMat A B ρ ^ N = gf A B ρ α β γ := by
  induction N with
  | zero => exact ⟨1, 1, 0, by rw [pow_zero, ← one_eq_gf]⟩
  | succ N ih =>
    obtain ⟨α, β, γ, e⟩ := ih
    exact ⟨_, _, _, by rw [pow_succ, e, weylMat_eq_gf h2, gf_mul h hρ]⟩

omit [Fintype n] [DecidableEq n] in
/-- `vecMulVec u (c • f) = c • vecMulVec u f`. -/
theorem vecMulVec_smul' (u f : n → F) (c : F) : vecMulVec u (c • f) = c • vecMulVec u f := by
  ext i j; simp [vecMulVec_apply]; ring

/-- Two rank-one nilpotents `N_t = u_t φ_tᵀ`, `N_s = u_s φ_sᵀ` satisfy the pair relations, with
weight `w = φ_t(u_s) φ_s(u_t)`. -/
theorem pairRel_vecMulVec {ut ft us fs : n → F} (ht : ft ⬝ᵥ ut = 0) (hs : fs ⬝ᵥ us = 0) :
    PairRel (vecMulVec ut ft) (vecMulVec us fs) ((ft ⬝ᵥ us) * (fs ⬝ᵥ ut)) where
  AA := by rw [vecMulVec_mul_vecMulVec, ht, zero_smul, vecMulVec_zero]
  BB := by rw [vecMulVec_mul_vecMulVec, hs, zero_smul, vecMulVec_zero]
  ABA := by
    rw [vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec, smul_dotProduct, smul_eq_mul,
      vecMulVec_smul']
  BAB := by
    rw [vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec, smul_dotProduct, smul_eq_mul,
      vecMulVec_smul', mul_comm]

/-- The pair relations for two transvections, with weight `tr(N_t N_s)`. -/
theorem pairRel_of_isTransvection {t s : SpecialLinearGroup n F} (ht : t.IsTransvection)
    (hs : s.IsTransvection) : PairRel (Nmat t) (Nmat s) (trace (Nmat t * Nmat s)) := by
  obtain ⟨ut, ft, -, -, hft, het⟩ := (isTransvection_iff t).1 ht
  obtain ⟨us, fs, -, -, hfs, hes⟩ := (isTransvection_iff s).1 hs
  have e1 : Nmat t = vecMulVec ut ft := by rw [Nmat, het]; abel
  have e2 : Nmat s = vecMulVec us fs := by rw [Nmat, hes]; abel
  rw [e1, e2, trace_N_mul_N, mul_comm]
  exact pairRel_vecMulVec hft hfs

/-- **Lemma 14.1, matrix part** (any field of characteristic `2`). For transvections `t, s` with
`tr(N_t N_s) = ρ² ≠ 0`, the closed form `W = 1 + (N_tN_s + N_sN_t)/ρ² + (N_t + N_s + N_sN_t)/ρ`
satisfies `W² = st` and `W t = s W`. -/
theorem weylMat_spec (h2 : (2 : F) = 0) {t s : SpecialLinearGroup n F} (ht : t.IsTransvection)
    (hs : s.IsTransvection) {ρ : F} (hρ : ρ ≠ 0) (hw : trace (Nmat t * Nmat s) = ρ ^ 2) :
    weylMat (Nmat t) (Nmat s) ρ * weylMat (Nmat t) (Nmat s) ρ = (s : Matrix n n F) * t ∧
      weylMat (Nmat t) (Nmat s) ρ * (t : Matrix n n F) =
        (s : Matrix n n F) * weylMat (Nmat t) (Nmat s) ρ := by
  have h := pairRel_of_isTransvection ht hs
  rw [hw] at h
  rw [coe_eq_one_add_Nmat s, coe_eq_one_add_Nmat t]
  exact ⟨weylMat_sq h2 h hρ, weylMat_conj h2 h hρ⟩

/-- **Lemma 14.1**. Let `F` be a finite field of characteristic `2` and `t, s ∈ SL_n(F)`
transvections with weight `tr(N_t N_s) = ρ² ≠ 0`. Then the subgroup `⟨t, s⟩` contains the
element `W = W_{t→s}` with matrix `1 + (N_tN_s + N_sN_t)/ρ² + (N_t + N_s + N_sN_t)/ρ`; it
satisfies `W t W⁻¹ = s` and `W² = st` (it is `(st)^{(m+1)/2}`, `m` the odd order of `st`). -/
theorem weylClosed (h2 : (2 : F) = 0) [Finite F] {t s : SpecialLinearGroup n F}
    (ht : t.IsTransvection) (hs : s.IsTransvection) {ρ : F} (hρ : ρ ≠ 0)
    (hw : trace (Nmat t * Nmat s) = ρ ^ 2) :
    ∃ W ∈ Subgroup.closure ({t, s} : Set (SpecialLinearGroup n F)),
      (W : Matrix n n F) = weylMat (Nmat t) (Nmat s) ρ ∧ W * t * W⁻¹ = s ∧ W ^ 2 = s * t := by
  have h := pairRel_of_isTransvection ht hs
  rw [hw] at h
  have hA : Nmat t ≠ 0 := by
    intro h0; rw [h0, Matrix.zero_mul, trace_zero] at hw
    exact hρ (pow_eq_zero_iff two_ne_zero |>.1 hw.symm)
  obtain ⟨hsq, hconj⟩ := weylMat_spec h2 ht hs hρ hw
  set R := weylMat (Nmat t) (Nmat s) ρ with hR
  set r := s * t with hr
  have hpow : ∀ k : ℕ, ((r ^ k : SpecialLinearGroup n F) : Matrix n n F) = R ^ (2 * k) := by
    intro k; rw [Matrix.SpecialLinearGroup.coe_pow, hr, Matrix.SpecialLinearGroup.coe_mul, ← hsq,
      pow_mul, sq]
  have hone : ∀ N : ℕ, r ^ N = 1 → R ^ N = 1 := by
    intro N hN
    obtain ⟨α, β, γ, e⟩ := weylMat_pow_eq_gf h2 h hρ N
    rw [e]
    refine gf_eq_one_of_sq h2 h hρ hA ?_
    rw [← e, ← pow_add, ← two_mul, ← hpow, hN, Matrix.SpecialLinearGroup.coe_one]
  set N := orderOf r with hN
  have hNpos : 0 < N := orderOf_pos r
  have hRN : R ^ N = 1 := hone N (pow_orderOf_eq_one r)
  have hodd : Odd N := by
    rcases Nat.even_or_odd N with ⟨k, hk⟩ | hk
    · exfalso
      have hk0 : 0 < k := by omega
      have : r ^ k = 1 := by
        apply Subtype.ext
        rw [hpow, Matrix.SpecialLinearGroup.coe_one, show 2 * k = N by omega, hRN]
      have := orderOf_le_of_pow_eq_one hk0 this
      omega
    · exact hk
  obtain ⟨j, hj⟩ := hodd
  have hrmem : r ∈ Subgroup.closure ({t, s} : Set (SpecialLinearGroup n F)) :=
    Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
  have hWval : ((r ^ (j + 1) : SpecialLinearGroup n F) : Matrix n n F) = R := by
    rw [hpow, show 2 * (j + 1) = N + 1 by omega, pow_succ, hRN, Matrix.one_mul]
  refine ⟨r ^ (j + 1), Subgroup.pow_mem _ hrmem _, hWval, ?_, ?_⟩
  · rw [mul_inv_eq_iff_eq_mul]
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hWval, hconj]
  · apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_pow, hWval, sq, hsq, Matrix.SpecialLinearGroup.coe_mul]

/-- **Bruhat form** of the Weyl element (characteristic `2`):
`W = (1 + N_t/ρ)(1 + N_s/ρ)(1 + (1 + 1/ρ)N_t)`, i.e. `E_12(1/ρ) E_21(ρ) E_12(1 + 1/ρ)` in the
block of `(t, s)`. -/
theorem weylMat_eq_bruhat (h2 : (2 : F) = 0) (h : PairRel A B (ρ ^ 2)) (hρ : ρ ≠ 0) :
    weylMat A B ρ = (1 + ρ⁻¹ • A) * (1 + ρ⁻¹ • B) * (1 + (1 + ρ⁻¹) • A) := by
  have := charP_two h2
  simp only [weylMat, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, ← mul_assoc, smul_add, smul_smul, h.AA, h.ABA, h.XAA,
    smul_zero, add_zero, add_smul, one_smul]
  match_scalars <;> field_simp <;> c2

/-- **Lemma 14.1 in the form (`weyl_mem_closure`).** -/
theorem weyl_mem_closure [Finite F] (h2 : (2 : F) = 0) {t s : SpecialLinearGroup n F}
    (ht : t.IsTransvection) (hs : s.IsTransvection) (hw : trace (Nmat s * Nmat t) ≠ 0)
    {ρ : F} (hρ : ρ ^ 2 = trace (Nmat s * Nmat t)) :
    ∃ W ∈ Subgroup.closure ({t, s} : Set (SpecialLinearGroup n F)),
      (W : Matrix n n F) = (1 + ρ⁻¹ • Nmat t) * (1 + ρ⁻¹ • Nmat s) * (1 + (1 + ρ⁻¹) • Nmat t) := by
  have hρ0 : ρ ≠ 0 := by rintro rfl; rw [zero_pow two_ne_zero] at hρ; exact hw hρ.symm
  have hw' : trace (Nmat t * Nmat s) = ρ ^ 2 := by rw [trace_mul_comm, hρ]
  obtain ⟨W, hW, eW, -⟩ := weylClosed h2 ht hs hρ0 hw'
  have h := pairRel_of_isTransvection ht hs
  rw [hw'] at h
  exact ⟨W, hW, by rw [eW, weylMat_eq_bruhat h2 h hρ0]⟩

end Pair

/-! ### The gauge triple: explicit `3 × 3` computations -/

section Gauge

variable {F : Type*} [Field F]

/-- Gauge form of `N_1`: row `1` is `(0, w_12, a)`. -/
def gN1 (r12 a : F) : Matrix (Fin 3) (Fin 3) F := !![0, r12 ^ 2, a; 0, 0, 0; 0, 0, 0]
/-- Gauge form of `N_2`: row `2` is `(1, 0, w_23)`. -/
def gN2 (r23 : F) : Matrix (Fin 3) (Fin 3) F := !![0, 0, 0; 1, 0, r23 ^ 2; 0, 0, 0]
/-- Gauge form of `N_3`: row `3` is `(w_13/a, 1, 0)`. -/
def gN3 (r13 a : F) : Matrix (Fin 3) (Fin 3) F := !![0, 0, 0; 0, 0, 0; r13 ^ 2 / a, 1, 0]

/-- The gauge `N_0, N_1, N_2` in terms of the weights `x, z, y`. -/
def gN1' (x a : F) : Matrix (Fin 3) (Fin 3) F := !![0, x, a; 0, 0, 0; 0, 0, 0]
def gN2' (z : F) : Matrix (Fin 3) (Fin 3) F := !![0, 0, 0; 1, 0, z; 0, 0, 0]
def gN3' (y a : F) : Matrix (Fin 3) (Fin 3) F := !![0, 0, 0; 0, 0, 0; y / a, 1, 0]

/-- `W_{1→2}` in the gauge. -/
def W12g (r12 r23 a : F) : Matrix (Fin 3) (Fin 3) F :=
  !![0, r12, (r12 * r23 ^ 2 + a) / r12;
     1 / r12, r12, (r12 * r23 ^ 2 + r12 * a + a) / r12 ^ 2;
     0, 0, 1]
/-- `W_{2→3}` in the gauge. -/
def W23g (r13 r23 a : F) : Matrix (Fin 3) (Fin 3) F :=
  !![1, 0, 0;
     (r13 ^ 2 * r23 + a) / (r23 * a), 0, r23;
     (r13 ^ 2 * r23 ^ 2 + r23 ^ 2 * a + r23 * a) / (r23 ^ 3 * a), 1 / r23, r23]
/-- `W_{3→1}` in the gauge. -/
def W31g (r12 r13 a : F) : Matrix (Fin 3) (Fin 3) F :=
  !![r13, (r12 ^ 2 * r13 + r13 * a + a) / r13 ^ 2, a / r13;
     0, 1, 0;
     r13 / a, (r12 ^ 2 * r13 + a) / (r13 * a), 0]
/-- The cycle element `X = W_{3→1} W_{2→3} W_{1→2}` in the gauge. -/
def Xg (r12 r13 r23 a : F) : Matrix (Fin 3) (Fin 3) F :=
  !![a / (r12 * r13 * r23),
     (r12 ^ 3 * r13 ^ 3 * r23 ^ 3 + r12 ^ 3 * r13 * r23 ^ 2 * a + r12 * r13 ^ 3 * r23 ^ 2 * a +
        r12 * r13 ^ 2 * r23 ^ 3 * a + r12 * r13 * r23 ^ 2 * a ^ 2 + r12 * r13 * r23 * a ^ 2 +
        r12 * r23 ^ 2 * a ^ 2) / (r13 ^ 2 * r23 ^ 3 * a),
     (r12 ^ 4 * r13 ^ 3 * r23 ^ 5 + r12 ^ 3 * r13 ^ 3 * r23 ^ 3 * a +
        r12 ^ 2 * r13 ^ 3 * r23 ^ 4 * a + r12 ^ 2 * r13 ^ 2 * r23 ^ 5 * a +
        r12 ^ 3 * r13 * r23 ^ 2 * a ^ 2 + r12 ^ 2 * r13 * r23 ^ 3 * a ^ 2 +
        r12 * r13 ^ 3 * r23 ^ 2 * a ^ 2 + r12 * r13 ^ 2 * r23 ^ 3 * a ^ 2 +
        r12 * r13 * r23 ^ 4 * a ^ 2 + r12 * r13 * r23 ^ 2 * a ^ 3 + r12 * r13 * r23 * a ^ 3 +
        r12 * r23 ^ 2 * a ^ 3 + r13 * r23 ^ 2 * a ^ 3) / (r12 ^ 2 * r13 ^ 2 * r23 ^ 3 * a);
     0, (r12 * r13 ^ 2 * r23 + r12 * a) / (r23 * a),
     (r12 * r13 ^ 2 * r23 ^ 3 + r13 ^ 2 * r23 * a + a ^ 2) / (r12 * r23 * a);
     0, (r12 ^ 3 * r13 ^ 3 * r23 + r12 ^ 3 * r13 * a + r12 * a ^ 2) / (r13 * r23 * a ^ 2),
     (r12 ^ 3 * r13 ^ 3 * r23 ^ 3 + r12 ^ 2 * r13 ^ 3 * r23 * a + r12 ^ 2 * r13 * a ^ 2 + a ^ 3) /
       (r12 * r13 * r23 * a ^ 2)]

/-- `c` in the gauge (`d = a + ρ²/a`, cleared of the inner denominator). -/
def cg (r12 r13 r23 a : F) : F :=
  1 + ((r12 * r13 + r12 * r23 + r13 * r23) * (a ^ 2 + (r12 * r13 * r23) ^ 2) +
      (r12 + r13 + r23) ^ 2 * (r12 * r13 * r23) * a) /
    ((r12 * r13 * r23) * (a ^ 2 + (r12 * r13 * r23) ^ 2 + a * (r12 * r13 * r23)))

/-- The coefficient `λ(λ + λ⁻²)c` of `N_1`, written without the denominator `d + ρ`. -/
def Kg (r12 r13 r23 a : F) : F :=
  (a + r12 * r13 * r23) * ((r12 * r13 * r23) * (a ^ 2 + (r12 * r13 * r23) ^ 2 +
      a * (r12 * r13 * r23)) + ((r12 * r13 + r12 * r23 + r13 * r23) * (a ^ 2 +
      (r12 * r13 * r23) ^ 2) + (r12 + r13 + r23) ^ 2 * (r12 * r13 * r23) * a)) /
    ((r12 * r13 * r23) ^ 3 * a)

variable (h2 : (2 : F) = 0) {r12 r13 r23 a : F} (h12 : r12 ≠ 0) (h13 : r13 ≠ 0) (h23 : r23 ≠ 0)
  (ha : a ≠ 0)
include h2 h12 h13 h23 ha

set_option linter.flexible false in
theorem weyl12_gauge : weylMat (gN1 r12 a) (gN2 r23) r12 = W12g r12 r23 a := by
  have := charP_two h2
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weylMat, gN1, gN2, W12g, one_apply] <;> (try field_simp) <;> c2

set_option linter.flexible false in
theorem weyl23_gauge : weylMat (gN2 r23) (gN3 r13 a) r23 = W23g r13 r23 a := by
  have := charP_two h2
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weylMat, gN3, gN2, W23g, one_apply] <;> (try field_simp) <;> c2

set_option linter.flexible false in
theorem weyl31_gauge : weylMat (gN3 r13 a) (gN1 r12 a) r13 = W31g r12 r13 a := by
  have := charP_two h2
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weylMat, gN3, gN1, W31g, one_apply] <;> (try field_simp) <;> c2

set_option linter.flexible false in
theorem Xg_eq : W31g r12 r13 a * W23g r13 r23 a * W12g r12 r23 a = Xg r12 r13 r23 a := by
  have := charP_two h2
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [W31g, W23g, W12g, Xg, Matrix.mul_apply, Fin.sum_univ_three] <;> (try field_simp) <;> c2

set_option linter.flexible false in
theorem Xg_mul_gN1 : Xg r12 r13 r23 a * gN1 r12 a = (a / (r12 * r13 * r23)) • gN1 r12 a := by
  have := charP_two h2
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Xg, gN1, Matrix.mul_apply, Fin.sum_univ_three] <;> (try field_simp) <;> c2

set_option linter.flexible false in
theorem gN1_mul_Xg : gN1 r12 a * Xg r12 r13 r23 a = (a / (r12 * r13 * r23)) • gN1 r12 a := by
  have := charP_two h2
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Xg, gN1, Matrix.mul_apply, Fin.sum_univ_three] <;> (try field_simp) <;> c2

set_option linter.flexible false in
-- the nine entries are rational identities of degree about 30; `field_simp` needs the room
set_option maxHeartbeats 1000000 in
/-- **The machine identity of Prop 14.2(ii)**, in the gauge:
`(X + λ)(X + λ⁻²) = K N_1` (characteristic `2`), `K = λ(λ + λ⁻²)c`. -/
theorem Xg_quad :
    (Xg r12 r13 r23 a + (a / (r12 * r13 * r23)) • 1) *
      (Xg r12 r13 r23 a + ((a / (r12 * r13 * r23))⁻¹ ^ 2) • 1) =
      Kg r12 r13 r23 a • gN1 r12 a := by
  have := charP_two h2
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Kg, Xg, gN1, Matrix.mul_apply, Fin.sum_univ_three, one_apply] <;> (try field_simp) <;>
    first | c2 | (left; c2) | (right; c2)

theorem Kg_eq (hD : a ^ 2 + (r12 * r13 * r23) ^ 2 + a * (r12 * r13 * r23) ≠ 0) :
    Kg r12 r13 r23 a = (a / (r12 * r13 * r23)) *
      (a / (r12 * r13 * r23) + (a / (r12 * r13 * r23))⁻¹ ^ 2) * cg r12 r13 r23 a := by
  have := charP_two h2
  have hl : (a / (r12 * r13 * r23)) * (a / (r12 * r13 * r23) + (a / (r12 * r13 * r23))⁻¹ ^ 2) =
      (a + r12 * r13 * r23) * (a ^ 2 + (r12 * r13 * r23) ^ 2 + a * (r12 * r13 * r23)) /
        ((r12 * r13 * r23) ^ 2 * a) := by
    field_simp; c2
  rw [hl]; simp only [Kg, cg]
  generalize a ^ 2 + (r12 * r13 * r23) ^ 2 + a * (r12 * r13 * r23) = D at *
  field_simp

end Gauge

/-! ### Conjugation and the Jordan part -/

section Conj

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

theorem cj_mul {P Q : Matrix n n F} (hQP : Q * P = 1) (X Y : Matrix n n F) :
    P * X * Q * (P * Y * Q) = P * (X * Y) * Q := by
  rw [show P * X * Q * (P * Y * Q) = P * X * (Q * P) * Y * Q by simp only [mul_assoc], hQP,
    Matrix.mul_one, mul_assoc P X Y]

theorem cj_add (P Q X Y : Matrix n n F) : P * (X + Y) * Q = P * X * Q + P * Y * Q := by
  rw [Matrix.mul_add, Matrix.add_mul]

theorem cj_smul (P Q X : Matrix n n F) (c : F) : P * (c • X) * Q = c • (P * X * Q) := by
  rw [Matrix.mul_smul, Matrix.smul_mul]

theorem cj_one {P Q : Matrix n n F} (hPQ : P * Q = 1) : P * 1 * Q = 1 := by
  rw [Matrix.mul_one, hPQ]

theorem weylMat_cj {P Q : Matrix n n F} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (A B : Matrix n n F) (ρ : F) :
    weylMat (P * A * Q) (P * B * Q) ρ = P * weylMat A B ρ * Q := by
  simp only [weylMat, cj_mul hQP, cj_add, cj_smul, cj_one hPQ]

/-- **The Jordan part.** Let `X, P` be matrices with `XP = PX = λP`, `P² = 0`,
`(X - λ)(X - μ) = λ(λ - μ)P`, `λ ≠ μ`, and `λ^N = μ^N = 1`. Then `X^N = 1 + N P`.
(`X(1 - P)` is semisimple with eigenvalues `λ, μ`, and `1 + P` is the unipotent part.) -/
theorem pow_eq_one_add_of_quad (X P : Matrix n n F) {l m : F} (hlm : l ≠ m)
    (hXP : X * P = l • P) (hPX : P * X = l • P) (hPP : P * P = 0)
    (hQ : (X - l • 1) * (X - m • 1) = (l * (l - m)) • P) (N : ℕ) (hlN : l ^ N = 1)
    (hmN : m ^ N = 1) : X ^ N = 1 + (N : F) • P := by
  set Y := X - l • P with hY
  have hQ' : X * X - m • X - l • X + (l * m) • 1 = (l * (l - m)) • P := by
    rw [← hQ]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul]
    module
  have hYP : Y * P = l • P := by
    rw [hY, Matrix.sub_mul, hXP, Matrix.smul_mul, hPP, smul_zero, sub_zero]
  have hPY : P * Y = l • P := by
    rw [hY, Matrix.mul_sub, hPX, Matrix.mul_smul, hPP, smul_zero, sub_zero]
  have hYY : Y * Y = (l + m) • Y - (l * m) • 1 := by
    rw [hY]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hXP, hPX, hPP,
      smul_zero, smul_smul, sub_zero]
    linear_combination (norm := module) hQ'
  have hlm' : l - m ≠ 0 := sub_ne_zero.2 hlm
  set E := (l - m)⁻¹ • (Y - m • 1) with hE
  have hYE : Y = m • 1 + (l - m) • E := by
    rw [hE, smul_smul, mul_inv_cancel₀ hlm', one_smul]; abel
  have hEE : E * E = E := by
    rw [hE]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hYY, smul_smul, smul_sub]
    match_scalars <;> field_simp <;> ring
  have hYpow : ∀ k : ℕ, Y ^ k = m ^ k • 1 + (l ^ k - m ^ k) • E := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih]
      conv_lhs => rw [hYE]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, hEE, smul_smul, smul_add]
      match_scalars <;> ring
  have hYN : Y ^ N = 1 := by rw [hYpow, hlN, hmN, sub_self, zero_smul, add_zero, one_smul]
  have hX : X = Y * (1 + P) := by
    rw [Matrix.mul_add, Matrix.mul_one, hYP, hY, sub_add_cancel]
  have hcomm : Commute Y (1 + P) := by
    change Y * (1 + P) = (1 + P) * Y
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hYP, hPY]
  have h1P : ∀ k : ℕ, (1 + P) ^ k = 1 + (k : F) • P := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        hPP, smul_zero, add_zero, Nat.cast_succ, add_smul, one_smul]
      abel
  rw [hX, hcomm.mul_pow, hYN, Matrix.one_mul, h1P]

end Conj

/-! ### Proposition 14.2: the cycle element -/

section Triple

variable {F : Type*} [Field F]

/-- Weights `w_ij = tr(N_i N_j)` of a triple of elements of `SL_3(F)`. -/
def wt (t : Fin 3 → SpecialLinearGroup (Fin 3) F) (i j : Fin 3) : F :=
  trace (Nmat (t i) * Nmat (t j))

/-- `a = tr(N_1 N_3 N_2) = M_12 M_23 M_31` (`M_ij = φ_j(u_i)`). -/
def aInv (t : Fin 3 → SpecialLinearGroup (Fin 3) F) : F :=
  trace (Nmat (t 0) * Nmat (t 2) * Nmat (t 1))

/-- `b = tr(N_1 N_2 N_3) = M_13 M_32 M_21`. -/
def bInv (t : Fin 3 → SpecialLinearGroup (Fin 3) F) : F :=
  trace (Nmat (t 0) * Nmat (t 1) * Nmat (t 2))

/-- `d = a + b = det M` (characteristic `2`). -/
def dInv (t : Fin 3 → SpecialLinearGroup (Fin 3) F) : F := aInv t + bInv t

/-- **The scalar `c` of §15**: with `r_ij = √w_ij`, `ρ = r_12 r_13 r_23`,
`e_1 = r_12 + r_13 + r_23`, `e_2 = r_12 r_13 + r_12 r_23 + r_13 r_23`,
`c = 1 + (e_2 d + e_1² ρ) / (ρ (d + ρ))`. -/
def cInv (r12 r13 r23 d : F) : F :=
  1 + ((r12 * r13 + r12 * r23 + r13 * r23) * d + (r12 + r13 + r23) ^ 2 * (r12 * r13 * r23)) /
    ((r12 * r13 * r23) * (d + r12 * r13 * r23))

/-- The cycle element `X = W_{3→1} W_{2→3} W_{1→2}` (closed forms of Lemma 14.1). -/
def cycleMat (t : Fin 3 → SpecialLinearGroup (Fin 3) F) (r12 r13 r23 : F) :
    Matrix (Fin 3) (Fin 3) F :=
  weylMat (Nmat (t 2)) (Nmat (t 0)) r13 * weylMat (Nmat (t 1)) (Nmat (t 2)) r23 *
    weylMat (Nmat (t 0)) (Nmat (t 1)) r12

theorem trace_vecMulVec_three {n : Type*} [Fintype n] (a b c f g h : n → F) :
    trace (vecMulVec a f * vecMulVec b g * vecMulVec c h) = (f ⬝ᵥ b) * (g ⬝ᵥ c) * (h ⬝ᵥ a) := by
  rw [vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec, trace_vecMulVec]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm a h]

theorem vecMulVec_mul_apply {n : Type*} [Fintype n] (x y : n → F) (U : Matrix n n F) (k l : n) :
    (vecMulVec x y * U) k l = x k * (y ⬝ᵥ fun j => U j l) := by
  simp [Matrix.mul_apply, vecMulVec_apply, dotProduct, Finset.mul_sum, mul_assoc]

/-- **Reduction to the gauge.** A triple of transvections with non-zero weights `w_ij = r_ij²`
and `d ≠ 0` is conjugate, by some `P ∈ GL_3(F)`, to the gauge triple `gN1, gN2, gN3`
(basis `u_1, M_12 u_2, M_12 M_23 u_3`). -/
theorem exists_gauge (t : Fin 3 → SpecialLinearGroup (Fin 3) F)
    (ht : ∀ i, (t i).IsTransvection) {r12 r13 r23 : F} (h12 : wt t 0 1 = r12 ^ 2)
    (h13 : wt t 0 2 = r13 ^ 2) (h23 : wt t 1 2 = r23 ^ 2) (hr12 : r12 ≠ 0) (hr13 : r13 ≠ 0)
    (hr23 : r23 ≠ 0) (hd : dInv t ≠ 0) :
    ∃ P Q : Matrix (Fin 3) (Fin 3) F, P * Q = 1 ∧ Q * P = 1 ∧
      Nmat (t 0) = P * gN1 r12 (aInv t) * Q ∧ Nmat (t 1) = P * gN2 r23 * Q ∧
      Nmat (t 2) = P * gN3 r13 (aInv t) * Q ∧ aInv t ≠ 0 ∧
      aInv t * bInv t = (r12 * r13 * r23) ^ 2 := by
  choose u f hu hf hfu hval using fun i => (isTransvection_iff (t i)).1 (ht i)
  have hN : ∀ i, Nmat (t i) = vecMulVec (u i) (f i) := fun i => by rw [Nmat, hval]; abel
  set M : Fin 3 → Fin 3 → F := fun i j => f j ⬝ᵥ u i with hM
  have hw : ∀ i j, wt t i j = M i j * M j i := fun i j => by
    rw [wt, hN, hN, trace_N_mul_N]
  have ha : aInv t = M 0 1 * M 1 2 * M 2 0 := by
    rw [aInv, hN, hN, hN, trace_vecMulVec_three]; simp only [hM]; ring
  have hb : bInv t = M 1 0 * M 2 1 * M 0 2 := by
    rw [bInv, hN, hN, hN, trace_vecMulVec_three]
  have hMd : ∀ i, M i i = 0 := fun i => hfu i
  have h12' : r12 ^ 2 = M 0 1 * M 1 0 := by rw [← h12, hw]
  have h13' : r13 ^ 2 = M 0 2 * M 2 0 := by rw [← h13, hw]
  have h23' : r23 ^ 2 = M 1 2 * M 2 1 := by rw [← h23, hw]
  have hne : ∀ x y : F, x * y = r12 ^ 2 ∨ x * y = r13 ^ 2 ∨ x * y = r23 ^ 2 → x ≠ 0 ∧ y ≠ 0 := by
    intro x y hxy
    have : x * y ≠ 0 := by
      rcases hxy with h | h | h <;> rw [h] <;> exact pow_ne_zero 2 ‹_›
    exact ⟨left_ne_zero_of_mul this, right_ne_zero_of_mul this⟩
  obtain ⟨h01, h10⟩ := hne (M 0 1) (M 1 0) (Or.inl h12'.symm)
  obtain ⟨h02, h20⟩ := hne (M 0 2) (M 2 0) (Or.inr (Or.inl h13'.symm))
  obtain ⟨h12n, h21⟩ := hne (M 1 2) (M 2 1) (Or.inr (Or.inr h23'.symm))
  have ha0 : aInv t ≠ 0 := by rw [ha]; exact mul_ne_zero (mul_ne_zero h01 h12n) h20
  set α : Fin 3 → F := ![1, M 0 1, M 0 1 * M 1 2] with hα
  set P : Matrix (Fin 3) (Fin 3) F := Matrix.of fun k i => α i * u i k with hP
  have hcol : ∀ l, (fun j => P j l) = α l • u l := fun l => by
    ext j; simp [hP]
  have hNP : ∀ i k l, (Nmat (t i) * P) k l = u i k * (α l * M l i) := by
    intro i k l
    rw [hN, vecMulVec_mul_apply, hcol, dotProduct_smul, smul_eq_mul]
  -- the conjugation identities `P gN_i = N_i P`
  have hP1 : P * gN1 r12 (aInv t) = Nmat (t 0) * P := by
    ext k l; rw [hNP]
    fin_cases l <;> simp [Matrix.mul_apply, Fin.sum_univ_three, hP, hα, gN1, hMd, h12', ha] <;>
      ring
  have hP2 : P * gN2 r23 = Nmat (t 1) * P := by
    ext k l; rw [hNP]
    fin_cases l <;> simp [Matrix.mul_apply, Fin.sum_univ_three, hP, hα, gN2, hMd, h23'] <;>
      ring
  have hP3 : P * gN3 r13 (aInv t) = Nmat (t 2) * P := by
    ext k l; rw [hNP]
    fin_cases l <;> simp [Matrix.mul_apply, Fin.sum_univ_three, hP, hα, gN3, hMd, h13', ha] <;>
      field_simp <;> ring
  -- `P` is invertible
  set Φ : Matrix (Fin 3) (Fin 3) F := Matrix.of fun i k => f i k with hΦ
  have hΦP : Φ * P = Matrix.of fun i l => α l * M l i := by
    ext i l
    simp only [Matrix.mul_apply, hΦ, hP, Matrix.of_apply, hM, dotProduct]
    rw [Finset.mul_sum]; congr 1; ext k; ring
  have hdet : (Φ * P).det ≠ 0 := by
    have hdM : dInv t = M 0 1 * M 1 2 * M 2 0 + M 1 0 * M 2 1 * M 0 2 := by rw [dInv, ha, hb]
    have : (Φ * P).det = M 0 1 ^ 2 * M 1 2 * dInv t := by
      rw [hΦP, Matrix.det_fin_three, hdM]
      simp [hMd, hα]
      ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h01) h12n) hd
  have hdetP : IsUnit P.det := by
    rw [Matrix.det_mul] at hdet
    exact (right_ne_zero_of_mul hdet).isUnit
  have hPQ : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hdetP
  have hQP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hdetP
  have hconj : ∀ (G N : Matrix (Fin 3) (Fin 3) F), P * G = N * P → N = P * G * P⁻¹ := by
    intro G N h
    rw [h, mul_assoc, hPQ, Matrix.mul_one]
  refine ⟨P, P⁻¹, hPQ, hQP, hconj _ _ hP1, hconj _ _ hP2, hconj _ _ hP3, ha0, ?_⟩
  rw [ha, hb, mul_pow, mul_pow, h12', h13', h23']
  ring

/-- **Proposition 14.2, matrix part** (any field of characteristic `2`). Let `t_1, t_2, t_3` be
transvections of `SL_3(F)` with weights `w_ij = tr(N_iN_j) = r_ij² ≠ 0` and `d = a + b ≠ 0`. Put
`ρ = r_12 r_13 r_23`, `λ = a/ρ` and `X = W_{3→1} W_{2→3} W_{1→2}` (`cycleMat`). Then
(i) `X N_1 = N_1 X = λ N_1` (so `X` commutes with `t_1`, `X u_1 = λ u_1`, `φ_1 X = λ φ_1`);
(ii) if `d ≠ ρ`, then `(X - λ)(X - λ⁻²) = (λ² + λ⁻¹) c N_1` with
`c = 1 + (e_2 d + e_1² ρ)/(ρ (d + ρ))` (`cInv`). -/
theorem cycleMat_spec (h2 : (2 : F) = 0) (t : Fin 3 → SpecialLinearGroup (Fin 3) F)
    (ht : ∀ i, (t i).IsTransvection) {r12 r13 r23 : F} (h12 : wt t 0 1 = r12 ^ 2)
    (h13 : wt t 0 2 = r13 ^ 2) (h23 : wt t 1 2 = r23 ^ 2) (hr12 : r12 ≠ 0) (hr13 : r13 ≠ 0)
    (hr23 : r23 ≠ 0) (hd : dInv t ≠ 0) :
    cycleMat t r12 r13 r23 * Nmat (t 0) = (aInv t / (r12 * r13 * r23)) • Nmat (t 0) ∧
    Nmat (t 0) * cycleMat t r12 r13 r23 = (aInv t / (r12 * r13 * r23)) • Nmat (t 0) ∧
    (dInv t ≠ r12 * r13 * r23 →
      (cycleMat t r12 r13 r23 - (aInv t / (r12 * r13 * r23)) • 1) *
        (cycleMat t r12 r13 r23 - ((aInv t / (r12 * r13 * r23))⁻¹ ^ 2) • 1) =
      (((aInv t / (r12 * r13 * r23)) ^ 2 + (aInv t / (r12 * r13 * r23))⁻¹) *
        cInv r12 r13 r23 (dInv t)) • Nmat (t 0)) := by
  have := charP_two h2
  obtain ⟨P, Q, hPQ, hQP, e1, e2, e3, ha0, hab⟩ :=
    exists_gauge t ht h12 h13 h23 hr12 hr13 hr23 hd
  set a := aInv t with ha
  set ρ := r12 * r13 * r23 with hρ
  have hρ0 : ρ ≠ 0 := mul_ne_zero (mul_ne_zero hr12 hr13) hr23
  have hX : cycleMat t r12 r13 r23 = P * Xg r12 r13 r23 a * Q := by
    rw [cycleMat, e1, e2, e3, weylMat_cj hPQ hQP, weylMat_cj hPQ hQP, weylMat_cj hPQ hQP,
      weyl12_gauge h2 hr12 hr13 hr23 ha0, weyl23_gauge h2 hr12 hr13 hr23 ha0,
      weyl31_gauge h2 hr12 hr13 hr23 ha0, cj_mul hQP, cj_mul hQP, Xg_eq h2 hr12 hr13 hr23 ha0]
  refine ⟨?_, ?_, ?_⟩
  · rw [hX, e1, cj_mul hQP, Xg_mul_gN1 h2 hr12 hr13 hr23 ha0, cj_smul]
  · rw [hX, e1, cj_mul hQP, gN1_mul_Xg h2 hr12 hr13 hr23 ha0, cj_smul]
  · intro hdρ
    have hb : bInv t = ρ ^ 2 / a := by rw [← hab]; field_simp
    have hdρ' : dInv t + ρ ≠ 0 := fun h => hdρ (eq_of_add_c2 h)
    have hD : a ^ 2 + ρ ^ 2 + a * ρ ≠ 0 := by
      intro h; apply hdρ'
      rw [dInv, ← ha, hb]; field_simp; linear_combination h
    have hc : cInv r12 r13 r23 (dInv t) = cg r12 r13 r23 a := by
      rw [cInv, cg, dInv, ← ha, hb]
      rw [dInv, ← ha, hb] at hdρ'
      field_simp
      ring
    have hsub : ∀ (Y : Matrix (Fin 3) (Fin 3) F) (c : F), Y - c • 1 = Y + c • 1 := by
      intro Y c; rw [sub_eq_add_neg, ← neg_smul, CharTwo.neg_eq]
    have hl : (a / ρ) ^ 2 + (a / ρ)⁻¹ = a / ρ * (a / ρ + (a / ρ)⁻¹ ^ 2) := by
      field_simp
    rw [hsub, hsub, hc, hl, ← Kg_eq h2 hr12 hr13 hr23 ha0 hD, hX, e1]
    have h1 : ∀ c : F, c • (1 : Matrix (Fin 3) (Fin 3) F) = P * (c • 1) * Q := by
      intro c; rw [cj_smul, cj_one hPQ]
    rw [h1 (a / ρ), h1 ((a / ρ)⁻¹ ^ 2), ← cj_add, ← cj_add, cj_mul hQP,
      Xg_quad h2 hr12 hr13 hr23 ha0, cj_smul]

/-- `λ³ ≠ 1`: if `a b = ρ² ≠ 0`, `d = a + b ∉ {0, ρ}`, then `a/ρ ≠ (a/ρ)⁻²`. -/
theorem lam_ne (h2 : (2 : F) = 0) {a b ρ : F} (ha : a ≠ 0) (hρ : ρ ≠ 0) (hab : a * b = ρ ^ 2)
    (hd : a + b ≠ 0) (hdρ : a + b ≠ ρ) : a / ρ ≠ (a / ρ)⁻¹ ^ 2 := by
  have := charP_two h2
  intro h
  have hb : b = ρ ^ 2 / a := by rw [← hab]; field_simp
  have h3 : a ^ 3 = ρ ^ 3 := by
    field_simp at h; linear_combination h
  have hfac : (a + ρ) * (a ^ 2 + ρ ^ 2 + a * ρ) = 0 := by
    have e : (a + ρ) * (a ^ 2 + ρ ^ 2 + a * ρ) = a ^ 3 + ρ ^ 3 := by c2
    rw [e, h3]; c2
  rcases mul_eq_zero.1 hfac with h1 | h1
  · apply hd
    have haρ : a = ρ := eq_of_add_c2 h1
    rw [hb, haρ]; field_simp; c2
  · apply hdρ
    rw [hb]; field_simp
    apply eq_of_add_c2; linear_combination h1

/-- `c = 1 ⟺ e_2 d = e_1² ρ` (characteristic `2`, `ρ ≠ 0`, `d ≠ ρ`). -/
theorem cInv_eq_one_iff (h2 : (2 : F) = 0) {r12 r13 r23 d : F} (hρ : r12 * r13 * r23 ≠ 0)
    (hdρ : d ≠ r12 * r13 * r23) :
    cInv r12 r13 r23 d = 1 ↔
      (r12 * r13 + r12 * r23 + r13 * r23) * d = (r12 + r13 + r23) ^ 2 * (r12 * r13 * r23) := by
  have := charP_two h2
  have hdρ' : d + r12 * r13 * r23 ≠ 0 := fun h => hdρ (eq_of_add_c2 h)
  rw [cInv, add_eq_left, div_eq_zero_iff, or_iff_left (mul_ne_zero hρ hdρ'),
    CharTwo.add_eq_zero]

/-- `c = 0 ⟺ d (ρ + e_2) = ρ (ρ + e_1²)` (characteristic `2`, `ρ ≠ 0`, `d ≠ ρ`). -/
theorem cInv_eq_zero_iff (h2 : (2 : F) = 0) {r12 r13 r23 d : F} (hρ : r12 * r13 * r23 ≠ 0)
    (hdρ : d ≠ r12 * r13 * r23) :
    cInv r12 r13 r23 d = 0 ↔ d * (r12 * r13 * r23 + (r12 * r13 + r12 * r23 + r13 * r23)) =
      (r12 * r13 * r23) * (r12 * r13 * r23 + (r12 + r13 + r23) ^ 2) := by
  have := charP_two h2
  have hdρ' : d + r12 * r13 * r23 ≠ 0 := fun h => hdρ (eq_of_add_c2 h)
  have h1 : r12 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hρ)
  have h2' : r13 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hρ)
  have h3 : r23 ≠ 0 := right_ne_zero_of_mul hρ
  have key : cInv r12 r13 r23 d = (d * (r12 * r13 * r23 + (r12 * r13 + r12 * r23 + r13 * r23)) +
      (r12 * r13 * r23) * (r12 * r13 * r23 + (r12 + r13 + r23) ^ 2)) /
      (r12 * r13 * r23 * (d + r12 * r13 * r23)) := by
    rw [cInv]; field_simp; ring
  rw [key, div_eq_zero_iff, or_iff_left (mul_ne_zero hρ hdρ'), CharTwo.add_eq_zero]

/-- **Proposition 14.2** (§15.2]). Let `F` be a finite field of characteristic `2` and `t_1, t_2,
t_3 ∈ SL_3(F)` transvections with weights `w_ij = tr(N_iN_j) = r_ij² ≠ 0` and `d = a + b ≠ 0`
(`a = tr(N_1N_3N_2)`, `b = tr(N_1N_2N_3)`). Put `ρ = r_12 r_13 r_23`. Then `⟨t_1, t_2, t_3⟩`
contains `X = W_{3→1} W_{2→3} W_{1→2}` (matrix `cycleMat`), `X` commutes with `t_1`, `X N_1 =
(a/ρ) N_1`, and if `d ≠ ρ` (i.e. `λ³ ≠ 1`, `λ = a/ρ`), then the power `X^{q-1}` (`q = |F|`) is
the unipotent Jordan part `1 + c N_1` of `X`, with `c = 1 + (e_2 d + e_1² ρ)/(ρ(d + ρ))`. -/
theorem cycleElt (h2 : (2 : F) = 0) [Finite F] (t : Fin 3 → SpecialLinearGroup (Fin 3) F)
    (ht : ∀ i, (t i).IsTransvection) {r12 r13 r23 : F} (h12 : wt t 0 1 = r12 ^ 2)
    (h13 : wt t 0 2 = r13 ^ 2) (h23 : wt t 1 2 = r23 ^ 2) (hr12 : r12 ≠ 0) (hr13 : r13 ≠ 0)
    (hr23 : r23 ≠ 0) (hd : dInv t ≠ 0) :
    ∃ X ∈ Subgroup.closure (Set.range t),
      (X : Matrix (Fin 3) (Fin 3) F) = cycleMat t r12 r13 r23 ∧ X * t 0 = t 0 * X ∧
      (X : Matrix (Fin 3) (Fin 3) F) * Nmat (t 0) = (aInv t / (r12 * r13 * r23)) • Nmat (t 0) ∧
      (dInv t ≠ r12 * r13 * r23 →
        ((X ^ (Nat.card F - 1) : SpecialLinearGroup (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) =
          1 + cInv r12 r13 r23 (dInv t) • Nmat (t 0)) := by
  have := charP_two h2
  obtain ⟨hXN, hNX, hquad⟩ := cycleMat_spec h2 t ht h12 h13 h23 hr12 hr13 hr23 hd
  obtain ⟨-, -, -, -, -, -, -, ha0, hab⟩ := exists_gauge t ht h12 h13 h23 hr12 hr13 hr23 hd
  have hsub : ∀ i j, Subgroup.closure ({t i, t j} : Set (SpecialLinearGroup (Fin 3) F)) ≤
      Subgroup.closure (Set.range t) := fun i j =>
    Subgroup.closure_mono (by rintro x (rfl | rfl) <;> simp)
  obtain ⟨W12, hW12, eW12, -⟩ := weylClosed h2 (ht 0) (ht 1) hr12 h12
  obtain ⟨W23, hW23, eW23, -⟩ := weylClosed h2 (ht 1) (ht 2) hr23 h23
  obtain ⟨W31, hW31, eW31, -⟩ :=
    weylClosed h2 (ht 2) (ht 0) hr13 (by rw [trace_mul_comm]; exact h13)
  have hXval : ((W31 * W23 * W12 : SpecialLinearGroup (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) =
      cycleMat t r12 r13 r23 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, eW12, eW23, eW31,
      cycleMat]
  set ρ := r12 * r13 * r23 with hρ
  set l := aInv t / ρ with hl
  have hρ0 : ρ ≠ 0 := mul_ne_zero (mul_ne_zero hr12 hr13) hr23
  refine ⟨W31 * W23 * W12, mul_mem (mul_mem (hsub _ _ hW31) (hsub _ _ hW23)) (hsub _ _ hW12),
    hXval, ?_, by rw [hXval]; exact hXN, ?_⟩
  · have key : ((W31 * W23 * W12 : SpecialLinearGroup (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) *
        (t 0 : Matrix (Fin 3) (Fin 3) F) =
        (t 0 : Matrix (Fin 3) (Fin 3) F) * (W31 * W23 * W12 : SpecialLinearGroup (Fin 3) F) := by
      rw [hXval, coe_eq_one_add_Nmat (t 0), Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
        Matrix.one_mul, hXN, hNX]
    exact Subtype.ext (by simpa only [Matrix.SpecialLinearGroup.coe_mul] using key)
  · intro hdρ
    set c := cInv r12 r13 r23 (dInv t) with hc
    have hlm : l ≠ l⁻¹ ^ 2 := lam_ne h2 ha0 hρ0 hab hd hdρ
    have hl0 : l ≠ 0 := div_ne_zero ha0 hρ0
    have hPP : Nmat (t 0) * Nmat (t 0) = 0 := (pairRel_of_isTransvection (ht 0) (ht 0)).AA
    let _ := Fintype.ofFinite F
    have hN : (Nat.card F - 1 : ℕ) = Fintype.card F - 1 := by rw [Nat.card_eq_fintype_card]
    have hlN : l ^ (Nat.card F - 1) = 1 := by
      rw [hN]; exact FiniteField.pow_card_sub_one_eq_one l hl0
    have hmN : (l⁻¹ ^ 2) ^ (Nat.card F - 1) = 1 := by
      rw [hN]; exact FiniteField.pow_card_sub_one_eq_one _ (pow_ne_zero 2 (inv_ne_zero hl0))
    have hcast : ((Nat.card F - 1 : ℕ) : F) = 1 := by
      have h1 : 1 ≤ Nat.card F := Nat.card_pos
      rw [Nat.cast_sub h1, Nat.card_eq_fintype_card, FiniteField.cast_card_eq_zero, Nat.cast_one,
        zero_sub, CharTwo.neg_eq]
    rw [Matrix.SpecialLinearGroup.coe_pow, hXval,
      pow_eq_one_add_of_quad (cycleMat t r12 r13 r23) (c • Nmat (t 0)) hlm
        (by rw [Matrix.mul_smul, hXN, smul_comm])
        (by rw [Matrix.smul_mul, hNX, smul_comm])
        (by rw [Matrix.smul_mul, Matrix.mul_smul, hPP, smul_zero, smul_zero])
        (by
          rw [hquad hdρ, smul_smul]
          congr 1
          have e : l * (l - l⁻¹ ^ 2) = l ^ 2 + l⁻¹ := by
            rw [sub_eq_add_neg, ← CharTwo.neg_eq (l⁻¹ ^ 2), neg_neg]
            field_simp
          rw [e])
        _ hlN hmN, hcast, one_smul]

/-- **Corollary 14.2′** (D3♭ for good triples). Let `F` be a finite field of characteristic `2` and
`s_1, s_2, s_3 ∈ SL_3(F)` transvections with weights `w_ij = r_ij² ≠ 0` and `d ≠ 0` (D3♭'s
hypotheses `M_ij ≠ 0`, `det M ≠ 0`; the hypothesis `w_12, w_13 ∉ F_4` of D3♭ is not needed). If
the triple is *good*, `d ≠ ρ` and `c ∉ {0, 1}`, then `⟨s_1, s_2, s_3⟩` contains `1 + c(s_1 - 1)`
with `c ∉ {0, 1}`. -/
theorem d3flat_of_good (h2 : (2 : F) = 0) [Finite F] (s : Fin 3 → SpecialLinearGroup (Fin 3) F)
    (hs : ∀ i, (s i).IsTransvection) {r12 r13 r23 : F} (h12 : wt s 0 1 = r12 ^ 2)
    (h13 : wt s 0 2 = r13 ^ 2) (h23 : wt s 1 2 = r23 ^ 2) (hr12 : r12 ≠ 0) (hr13 : r13 ≠ 0)
    (hr23 : r23 ≠ 0) (hd : dInv s ≠ 0) (hdρ : dInv s ≠ r12 * r13 * r23)
    (hc0 : cInv r12 r13 r23 (dInv s) ≠ 0) (hc1 : cInv r12 r13 r23 (dInv s) ≠ 1) :
    ∃ c : F, c ≠ 0 ∧ c ≠ 1 ∧ ∃ g ∈ Subgroup.closure (Set.range s),
      (g : Matrix (Fin 3) (Fin 3) F) = 1 + c • Nmat (s 0) := by
  obtain ⟨X, hX, -, -, -, hpow⟩ := cycleElt h2 s hs h12 h13 h23 hr12 hr13 hr23 hd
  exact ⟨_, hc0, hc1, X ^ (Nat.card F - 1), Subgroup.pow_mem _ hX _, hpow hdρ⟩

/-- **Corollary 14.2′, D3♭ form**: the square roots `r_ij = √w_ij` exist and are unique in a
finite field of characteristic `2`; if every choice of them (i.e. the unique one) makes the triple
good, then `⟨s_1, s_2, s_3⟩` contains `1 + c(s_1 - 1)` with `c ∉ {0, 1}`. -/
theorem d3flat_of_good' (h2 : (2 : F) = 0) [Finite F] (s : Fin 3 → SpecialLinearGroup (Fin 3) F)
    (hs : ∀ i, (s i).IsTransvection) (hw12 : wt s 0 1 ≠ 0) (hw13 : wt s 0 2 ≠ 0)
    (hw23 : wt s 1 2 ≠ 0) (hd : dInv s ≠ 0)
    (hgood : ∀ r12 r13 r23 : F, r12 ^ 2 = wt s 0 1 → r13 ^ 2 = wt s 0 2 → r23 ^ 2 = wt s 1 2 →
      dInv s ≠ r12 * r13 * r23 ∧ cInv r12 r13 r23 (dInv s) ≠ 0 ∧
        cInv r12 r13 r23 (dInv s) ≠ 1) :
    ∃ c : F, c ≠ 0 ∧ c ≠ 1 ∧ ∃ g ∈ Subgroup.closure (Set.range s),
      (g : Matrix (Fin 3) (Fin 3) F) = 1 + c • Nmat (s 0) := by
  have := charP_two h2
  have hsq : ∀ w : F, ∃ r : F, r ^ 2 = w := fun w => by
    obtain ⟨r, hr⟩ := FiniteField.isSquare_of_char_two (ringChar.eq F 2) w
    exact ⟨r, by rw [hr, sq]⟩
  obtain ⟨r12, h12⟩ := hsq (wt s 0 1)
  obtain ⟨r13, h13⟩ := hsq (wt s 0 2)
  obtain ⟨r23, h23⟩ := hsq (wt s 1 2)
  have hne : ∀ {r w : F}, r ^ 2 = w → w ≠ 0 → r ≠ 0 := fun hr hw h0 => by
    rw [h0, zero_pow two_ne_zero] at hr; exact hw hr.symm
  obtain ⟨hdρ, hc0, hc1⟩ := hgood r12 r13 r23 h12 h13 h23
  exact d3flat_of_good h2 s hs h12.symm h13.symm h23.symm (hne h12 hw12) (hne h13 hw13)
    (hne h23 hw23) hd hdρ hc0 hc1

/-! ### The gauge and `cycle_root_mem` -/

theorem Nmat_tg0 (x y z a : F) : Nmat (tg x y z a 0 1) = gN1' x a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Nmat, tg_coe, gaugeM, gN1', vecMulVec_apply]

theorem Nmat_tg1 (x y z a : F) : Nmat (tg x y z a 1 1) = gN2' z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Nmat, tg_coe, gaugeM, gN2', vecMulVec_apply]

theorem Nmat_tg2 (x y z a : F) : Nmat (tg x y z a 2 1) = gN3' y a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Nmat, tg_coe, gaugeM, gN3', vecMulVec_apply]

theorem tg_isTransvection {x y z a : F} (ha : a ≠ 0) (i : Fin 3) :
    (tg x y z a i 1).IsTransvection := by
  rw [isTransvection_iff]
  refine ⟨Pi.single i 1, fun k => gaugeM x y z a k i, by simp, ?_, gaugeM_dot x y z a i,
    by rw [tg_coe, one_smul]⟩
  intro h
  fin_cases i
  · have := congrFun h 2; simp [gaugeM] at this; exact ha this
  · have := congrFun h 0; simp [gaugeM] at this
  · have := congrFun h 1; simp [gaugeM] at this

/-- **Cor 14.2′ in the form.** Over a finite field of characteristic `2`, for a good gauge triple,
`GenG` contains `t_0(c) = 1 + c N_0` for some `c ∉ {0, 1}`. -/
theorem cycle_root_mem [Finite F] (h2 : (2 : F) = 0) {x y z a : F} (ha : a ≠ 0)
    (hg : Good x y z (triD x y z a)) :
    ∃ c : F, c ≠ 0 ∧ c ≠ 1 ∧ tg x y z a 0 c ∈ GenG x y z a := by
  have := charP_two h2
  have hsq : ∀ w : F, ∃ r : F, r ^ 2 = w := fun w => by
    obtain ⟨r, hr⟩ := FiniteField.isSquare_of_char_two (ringChar.eq F 2) w
    exact ⟨r, by rw [hr, sq]⟩
  obtain ⟨rx, rfl⟩ := hsq x
  obtain ⟨ry, rfl⟩ := hsq y
  obtain ⟨rz, rfl⟩ := hsq z
  have hxyz := hg.xyz
  have hrx : rx ≠ 0 := by rintro rfl; simp at hxyz
  have hry : ry ≠ 0 := by rintro rfl; simp at hxyz
  have hrz : rz ≠ 0 := by rintro rfl; simp at hxyz
  set t : Fin 3 → SpecialLinearGroup (Fin 3) F :=
    ![tg (rx ^ 2) (ry ^ 2) (rz ^ 2) a 0 1, tg (rx ^ 2) (ry ^ 2) (rz ^ 2) a 1 1,
      tg (rx ^ 2) (ry ^ 2) (rz ^ 2) a 2 1] with htdef
  have hN0 : Nmat (t 0) = gN1' (rx ^ 2) a := Nmat_tg0 _ _ _ _
  have hN1 : Nmat (t 1) = gN2' (rz ^ 2) := Nmat_tg1 _ _ _ _
  have hN2 : Nmat (t 2) = gN3' (ry ^ 2) a := Nmat_tg2 _ _ _ _
  have ht : ∀ i, (t i).IsTransvection := by
    intro i; fin_cases i <;>
      exact tg_isTransvection ha _
  have h12 : wt t 0 1 = rx ^ 2 := by
    rw [wt, hN0, hN1]; simp [gN1', gN2', Matrix.trace_fin_three, Matrix.mul_apply,
      Fin.sum_univ_three]
  have h13 : wt t 0 2 = ry ^ 2 := by
    rw [wt, hN0, hN2]; simp [gN1', gN3', Matrix.trace_fin_three, Matrix.mul_apply,
      Fin.sum_univ_three]; field_simp
  have h23 : wt t 1 2 = rz ^ 2 := by
    rw [wt, hN1, hN2]; simp [gN2', gN3', Matrix.trace_fin_three, Matrix.mul_apply,
      Fin.sum_univ_three]
  have hdD : dInv t = triD (rx ^ 2) (ry ^ 2) (rz ^ 2) a := by
    rw [dInv, aInv, bInv, hN0, hN1, hN2, triD]
    simp [gN1', gN2', gN3', Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]
    field_simp
  set d := triD (rx ^ 2) (ry ^ 2) (rz ^ 2) a with hd
  set ρ := rx * ry * rz with hρ
  have hρ0 : ρ ≠ 0 := mul_ne_zero (mul_ne_zero hrx hry) hrz
  have hdρ : d ≠ ρ := by
    intro h; apply hg.e0
    have e : E0 (rx ^ 2) (ry ^ 2) (rz ^ 2) d = (d + ρ) ^ 2 := by simp only [E0, hρ]; c2
    rw [e, h]; c2
  have hc1 : cInv rx ry rz d ≠ 1 := by
    intro h; apply hg.e1
    rw [cInv_eq_one_iff h2 hρ0 hdρ] at h
    have e : E1 (rx ^ 2) (ry ^ 2) (rz ^ 2) d = ((rx * ry + rx * rz + ry * rz) * d +
        (rx + ry + rz) ^ 2 * (rx * ry * rz)) ^ 2 := by simp only [E1]; c2
    rw [e, h]; c2
  have hc0 : cInv rx ry rz d ≠ 0 := by
    intro h; apply hg.e2
    rw [cInv_eq_zero_iff h2 hρ0 hdρ] at h
    have e : E2 (rx ^ 2) (ry ^ 2) (rz ^ 2) d = (d * (rx * ry * rz + (rx * ry + rx * rz + ry * rz)) +
        (rx * ry * rz) * (rx * ry * rz + (rx + ry + rz) ^ 2)) ^ 2 := by simp only [E2]; c2
    rw [e, h]; c2
  rw [← hdD] at hdρ hc0 hc1
  obtain ⟨X, hX, -, -, -, hpow⟩ :=
    cycleElt h2 t ht h12 h13 h23 hrx hry hrz (by rw [hdD]; exact hg.d)
  refine ⟨cInv rx ry rz (dInv t), hc0, hc1, ?_⟩
  have hrange : Set.range t = {tg (rx ^ 2) (ry ^ 2) (rz ^ 2) a 0 1,
      tg (rx ^ 2) (ry ^ 2) (rz ^ 2) a 1 1, tg (rx ^ 2) (ry ^ 2) (rz ^ 2) a 2 1} := by
    ext g; constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [htdef]
    · rintro (rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  have heq : tg (rx ^ 2) (ry ^ 2) (rz ^ 2) a 0 (cInv rx ry rz (dInv t)) = X ^ (Nat.card F - 1) := by
    apply Subtype.ext
    rw [hpow hdρ, tg_coe]
    simp only [htdef, Matrix.cons_val_zero, Nmat, tg_coe, one_smul, add_sub_cancel_left]
  rw [heq, GenG, ← hrange]
  exact Subgroup.pow_mem _ hX _

end Triple

end CycleElt

end Cited.Halasi
