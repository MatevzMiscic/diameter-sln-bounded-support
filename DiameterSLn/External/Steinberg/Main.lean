import DiameterSLn.External.Statements.LarsenPink
import DiameterSLn.External.Steinberg.FrobPower
import DiameterSLn.External.Steinberg.Lang
import DiameterSLn.External.Steinberg.Hermitian

/-!
# `SteinbergThm` from the classification of automorphisms of `PGL_N(F̄_p)` (step L3)

`AutClassification F n o`: every automorphism of the abstract group `PGL_N(F)` is
`Int(h) ∘ f̃ ∘ γ^ε` (Steinberg, *Lectures on Chevalley groups*, Thm 30, type A). `AbstractAut.lean` proves it
for `F = F̄_p`, `N ≥ 3`. Here we deduce `SteinbergThm` from it.

## Proof

Let `σ` be a Steinberg endomorphism of `PGL_N(K)`, `K = F̄_p`. It is bijective
(`steinbergEquiv`), so the classification gives `σ = Int(h) ∘ f̃ ∘ γ^ε`, and
`steinberg_eq_frobenius_twist` (S5) turns `f` into `Fr^e`, `e ≥ 1`.

* `ε` even: `γ^ε = 1` and `σ(Ad x) = Ad(h Fr(x) h⁻¹)`. Lang (`exists_eq_mul_map`) gives
  `z = h Fr(z)`; conjugating by `z⁻¹` turns the condition `Ad(h Fr(x) h⁻¹) = Ad x` into
  `Ad(Fr X) = Ad X` with `X = z⁻¹ x z`, i.e. `Fr(X) = λ X`; rescaling by `μ` with
  `μ ^ (q - 1) = λ⁻¹` gives `μ X ∈ GL_N(q)` (`adGL_eq_iff_exists_glFixed`). Writing `z = c g⁻¹`
  with `g ∈ SL_N` (`exists_eq_smul_inv_sl`) gives `Fix σ = Ad(g⁻¹ GL_N(q) g)`
  (`exists_sl_adGL_frob_iff`).
* `ε` odd: `γ^ε = γ` and `σ(Ad x) = Ad(h y h⁻¹)` with `y = Fr(x)^{-T}`; this is
  `exists_sl_adGL_twist_iff` (L2, `Hermitian.lean`), with `GU_N(q) = guFixed Fr^e`.

## Main results (namespace `Cited.Steinberg`)

* `AutClassification`, `adGL_eq_iff_exists_glFixed`, `exists_sl_adGL_frob_iff`,
  `fixedPGL_eq_of_forall`, `steinbergThm_of_classification`.
-/

open Matrix

namespace Cited.Steinberg

/-- **The classification of automorphisms of `PGL_N(F)`** (Steinberg, *Lectures*, Thm 30, type A):
every automorphism of the abstract group `PGL_N(F)` is `Int(h) ∘ f̃ ∘ γ^ε`, with `h ∈ GL_N(F)`,
`f ∈ Aut(F)` acting on entries and `γ` the inverse transpose. -/
def AutClassification (F : Type*) [Field F] [IsAlgClosed F] (n : Type*) [Fintype n]
    [DecidableEq n] (o : n) : Prop :=
  ∀ σ : PGL F o ≃* PGL F o, ∃ (h : GL n F) (f : F ≃+* F) (ε : ℕ),
    ∀ A, σ A = (MulAut.conj (toPGL o h) * pglMapEquiv o f * gammaPGL o ^ ε : MulAut (PGL F o)) A

section Untwisted

variable {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p] {e : ℕ}
  {n : Type*} [Fintype n] [DecidableEq n]

/-- **The standard Frobenius.** If `w = Fr(x)`, then `Ad w = Ad x` iff `Ad x = Ad y` for some
`y ∈ GL_N(q)`, i.e. `Fr(y) = y`; the scalar is removed with `μ ^ (q - 1) = λ⁻¹`. -/
theorem adGL_eq_iff_exists_glFixed (he : 1 ≤ e) (o : n) {x w : GL n K}
    (hw : w.val = x.val.map (iterateFrobenius K p e)) :
    adGL o w = adGL o x ↔ ∃ y ∈ glFixed (iterateFrobenius K p e), adGL o y = adGL o x := by
  set φ := iterateFrobenius K p e with hφ
  have hφy : ∀ y, φ y = y ^ p ^ e := fun y => iterateFrobenius_def p e y
  have hmap : ∀ (c : K) (A : Matrix n n K), (c • A).map φ = φ c • A.map φ := fun c A => by
    ext i j; simp
  have hq : 1 ≤ p ^ e - 1 := by
    have hp := (Fact.out : p.Prime).two_le
    have : 2 ≤ p ^ e := hp.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < p) he)
    omega
  have hq1 : p ^ e - 1 + 1 = p ^ e := by omega
  have : Nonempty n := ⟨o⟩
  constructor
  · intro h
    obtain ⟨l, hl⟩ := (adGL_eq_adGL_iff_smul o).1 h
    have hl0 : l ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hl
      exact w.ne_zero hl
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq l⁻¹ (by omega : 0 < p ^ e - 1)
    have hμ0 : μ ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at hμ
      exact inv_ne_zero hl0 hμ.symm
    let Y : GL n K := Units.map (algebraMap K (Matrix n n K)).toMonoidHom (Units.mk0 μ hμ0) * x
    have hY : Y.val = μ • x.val := by
      change algebraMap K (Matrix n n K) μ * x.val = _
      rw [Algebra.smul_def]
    refine ⟨Y, ?_, (adGL_eq_adGL_iff_smul o).2 ⟨μ, hY⟩⟩
    rw [mem_glFixed, hY, hmap, ← hw, hl, smul_smul, hφy, ← hq1, pow_succ, hμ, mul_assoc,
      mul_comm μ l, ← mul_assoc, inv_mul_cancel₀ hl0, one_mul]
  · rintro ⟨y, hy, hyx⟩
    obtain ⟨ν, hν⟩ := (adGL_eq_adGL_iff_smul o).1 hyx
    have hν0 : ν ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hν
      exact y.ne_zero hν
    rw [mem_glFixed, hν, hmap] at hy
    have hφν : φ ν ≠ 0 := (map_ne_zero φ).2 hν0
    refine (adGL_eq_adGL_iff_smul o).2 ⟨(φ ν)⁻¹ * ν, ?_⟩
    rw [hw, mul_smul, ← hy, smul_smul, inv_mul_cancel₀ hφν, one_smul]

/-- **Lang, in the form used for `SteinbergThm`.** For every `h̃ ∈ GL_N(K)` there is
`g ∈ SL_N(K)` such that for every `x ∈ GL_N(K)` and `y = Fr(x)`:
`Ad(h̃ y h̃⁻¹) = Ad x` iff `Ad x ∈ Ad(g⁻¹ GL_N(q) g)`. So the fixed points of
`Ad x ↦ Ad(h̃ Fr(x) h̃⁻¹)` are `Ad(g⁻¹ (glFixed Fr^e) g)`. -/
theorem exists_sl_adGL_frob_iff (he : 1 ≤ e) (o : n) (h : GL n K) :
    ∃ g : SpecialLinearGroup n K, ∀ x y : GL n K,
      y.val = x.val.map (iterateFrobenius K p e) →
      (adGL o (h * y * h⁻¹) = adGL o x ↔
        adGL o x ∈ ((glFixed (iterateFrobenius K p e)).map
          (MulAut.conj (SpecialLinearGroup.toGL g)⁻¹).toMonoidHom).map (adGL o)) := by
  set φ := iterateFrobenius K p e with hφ
  set Φ : GL n K →* GL n K := GeneralLinearGroup.map φ with hΦ
  have hΦv : ∀ a : GL n K, (Φ a).val = a.val.map φ := fun a => rfl
  have hq : 2 ≤ p ^ e := (Fact.out : p.Prime).two_le.trans
    (by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos he)
  obtain ⟨z, hz⟩ := exists_eq_mul_map hq (fun y => iterateFrobenius_def p e y) h
  obtain ⟨c, g, _, hzg⟩ := exists_eq_smul_inv_sl z
  refine ⟨g, fun x y hy => ?_⟩
  set G := SpecialLinearGroup.toGL g
  have hzΦ : z = h * Φ z := Units.ext (by rw [Units.val_mul, hΦv]; exact hz)
  have hyΦ : y = Φ x := Units.ext (by rw [hΦv]; exact hy)
  -- `z⁻¹ (h̃ y h̃⁻¹) z = Fr(z⁻¹ x z)`.
  have hP : z⁻¹ * (h * y * h⁻¹) * z = Φ (z⁻¹ * x * z) := by
    have hh : h = z * (Φ z)⁻¹ := by rw [eq_mul_inv_iff_mul_eq, ← hzΦ]
    rw [hyΦ, map_mul, map_mul, map_inv, hh]
    group
  have hconj : ∀ a b : GL n K, adGL o (z⁻¹ * a * z) = adGL o (z⁻¹ * b * z) ↔
      adGL o a = adGL o b := fun a b => by
    simp only [map_mul, mul_left_inj, mul_right_inj]
  have hzG : adGL o z = adGL o G⁻¹ := (adGL_eq_adGL_iff_smul o).2 ⟨c, hzg⟩
  rw [← hconj, hP, adGL_eq_iff_exists_glFixed he o (hΦv _)]
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    exists_exists_and_eq_and]
  refine exists_congr fun Y => and_congr_right fun _ => ?_
  have e2 : z⁻¹ * (z * Y * z⁻¹) * z = Y := by group
  have e3 : adGL o (G⁻¹ * Y * G⁻¹⁻¹) = adGL o (z * Y * z⁻¹) := by
    simp only [map_mul, map_inv, hzG]
  rw [e3, ← hconj (z * Y * z⁻¹) x, e2]

end Untwisted

section Assembly

variable {K : Type*} [Field K] [IsAlgClosed K] {n : Type*} [Fintype n] [DecidableEq n]

/-- If `σ(Ad x) = Ad x ↔ Ad x ∈ Ad(H)` for all `x ∈ GL_N(K)`, then `Fix σ = Ad(H)`. -/
theorem fixedPGL_eq_of_forall (o : n) {σ : PGL K o →* PGL K o} (H : Subgroup (GL n K))
    (hx : ∀ x : GL n K, σ (toPGL o x) = toPGL o x ↔ adGL o x ∈ H.map (adGL o)) :
    fixedPGL o σ = H.map (adGL o) := by
  ext A
  constructor
  · intro hA
    obtain ⟨hAP, -⟩ := (mem_fixedPGL o).1 hA
    obtain ⟨x, rfl⟩ : A ∈ (adGL o).range := by rw [range_adGL]; exact hAP
    exact (hx x).1 ((adGL_mem_fixedPGL_iff o).1 hA)
  · intro hA
    obtain ⟨y, -, rfl⟩ := Subgroup.mem_map.1 hA
    exact (adGL_mem_fixedPGL_iff o).2 ((hx y).2 hA)

theorem toPGL_eq_toPGL_iff_adGL (o : n) {x y : GL n K} :
    toPGL o x = toPGL o y ↔ adGL o x = adGL o y := by
  rw [← Subtype.coe_inj, coe_toPGL, coe_toPGL]

end Assembly

/-- **`SteinbergThm` from the classification** of the automorphisms of `PGL_N(F̄_p)`. -/
theorem steinbergThm_of_classification
    (hC : ∀ (p : ℕ) [Fact p.Prime] (n : Type) [Fintype n] [DecidableEq n] (o : n),
      4 ≤ Fintype.card n → AutClassification (AlgebraicClosure (ZMod p)) n o) :
    SteinbergThm := by
  intro p _ n _ _ o hn σ hσ
  set K := AlgebraicClosure (ZMod p)
  obtain ⟨h, f, ε, hdec⟩ := hC p n o hn (steinbergEquiv hσ)
  have hdec' : ∀ A, σ A =
      (MulAut.conj (toPGL o h) * pglMapEquiv o f * gammaPGL o ^ ε : MulAut (PGL K o)) A :=
    fun A => by rw [← steinbergEquiv_apply hσ]; exact hdec A
  obtain ⟨e, m, he, -, -, -, hσe, -⟩ := steinberg_eq_frobenius_twist (by omega) hσ hdec'
  rcases Nat.even_or_odd ε with hε | hε
  · obtain ⟨g, hg⟩ := exists_sl_adGL_frob_iff (K := K) (p := p) he o h
    refine ⟨g, e, _, he, Or.inl rfl, fixedPGL_eq_of_forall o _ fun x => ?_⟩
    rw [hσe, gammaPGL_pow_even o hε, mul_one, MulAut.mul_apply, pglMapEquiv_toPGL,
      ← toPGL_conj, toPGL_eq_toPGL_iff_adGL]
    exact hg x _ rfl
  · obtain ⟨g, hg⟩ := exists_sl_adGL_twist_iff (K := K) (p := p) he o h
    refine ⟨g, e, _, he, Or.inr rfl, fixedPGL_eq_of_forall o _ fun x => ?_⟩
    rw [hσe, gammaPGL_pow_odd o hε, MulAut.mul_apply, MulAut.mul_apply, gammaPGL_toPGL,
      pglMapEquiv_toPGL, ← toPGL_conj, toPGL_eq_toPGL_iff_adGL]
    refine hg x _ ?_
    set φ := iterateFrobenius K p e
    have hone : (1 : Matrix n n K).map φ = 1 := Matrix.map_one _ (map_zero φ) (map_one φ)
    change ((x⁻¹).valᵀ).map φ * (x.val.map φ)ᵀ = 1
    rw [Matrix.transpose_map, ← Matrix.transpose_mul, ← Matrix.map_mul, Units.mul_inv, hone,
      Matrix.transpose_one]

end Cited.Steinberg
