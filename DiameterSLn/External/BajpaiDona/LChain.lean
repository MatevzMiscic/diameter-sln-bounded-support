import DiameterSLn.External.BajpaiDona.EndGame
import DiameterSLn.External.BajpaiDona.Ladder
import DiameterSLn.External.BajpaiDona.FieldV
import DiameterSLn.External.BajpaiDona.RankOne
import DiameterSLn.External.BajpaiDona.TraceField
import DiameterSLn.External.BajpaiDona.RegUnip

/-!
# Bajpai–Dona, type A: the L-chain (F3), modulo the existence of a regular unipotent

* `lc_exists_conj_semidirect` (L8.1, L8.2): from a regular unipotent, a conjugate `c Γ c⁻¹`
  (`c ∈ SL_N`) with a regular `u ∈ U` and `Γ ∩ B = (Γ ∩ U)(Γ ∩ T)` (`LcRegU`, `LcSemi`, the
  hypotheses of `Ladder.lean`), via `toGL`; `lc_conj_torus`: both survive conjugation by `T`.
* `lc_chain` (L8.3–L8.5): Ladder's `|Γ ∩ T|` bound and `Γ ∩ V ≠ 1` (`torusSL = fvTorus`,
  `lc_torusSL_eq`), then `fieldV_normalised`; the conjugations compose (`lcMap_conj_map_conj`).
* `RegUnipHyp` (L7.5/L7.6 as a Prop); `lc_tfThmA1` (A1T): `TfThmA1 F̄_p K₂` from the chain at
  `N = 2` and `rk1_thmA1_conj` (`Δ ⊄ B` from `AdIrred` via the line `k E_12`; `2|Δ| < |Δ ∩ B|²`
  from `|Δ ∩ B| = |Δ ∩ U| |Δ ∩ T| ≥ q_V · q/c_T` and R6).
* `lChainThm_of_regUnip` (F3): for `N ≥ 4`, a linear order on `n` (`lcLinearOrder`, keeping the
  given `DecidableEq`), `i₀ = min`, `i₁ = max`, the chain, L11.2 (`tau_mem_of_tfThmA1`, R7), and
  `FieldData` (sizes raised to `δ`). `bajpaiDonaThm_of_regUnip`.
* Unconditional: `regUnipHyp` (from `exists_regUnip_mem`), `lChainThm`, `bajpaiDonaThm`,
  `exists_bajpaiDonaThm`.
-/

open Matrix BDH Cited.Steinberg
open Cited.Halasi (E12 E21)

set_option linter.unusedSectionVars false

namespace Cited.BajpaiDona

/-! ### Generalities -/

section Gen

theorem lcMap_conj_map_conj {G : Type*} [Group G] (Γ : Subgroup G) (a b : G) :
    (Γ.map (MulAut.conj a).toMonoidHom).map (MulAut.conj b).toMonoidHom =
      Γ.map (MulAut.conj (b * a)).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.conj_apply, mul_assoc]

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k]

theorem lcMap_conj_map_toGL (Γ : Subgroup (SpecialLinearGroup n k)) (a : SpecialLinearGroup n k) :
    (Γ.map (MulAut.conj a).toMonoidHom).map SpecialLinearGroup.toGL =
      (Γ.map SpecialLinearGroup.toGL).map
        (MulAut.conj (SpecialLinearGroup.toGL a)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.conj_apply]

theorem lc_torusSL_eq [LinearOrder n] :
    (torusSL : Subgroup (SpecialLinearGroup n k)) = fvTorus n k := by
  ext g
  rw [mem_torusSL, mem_diagGL]
  rfl

omit [DecidableEq n] in
/-- `x^δ < |Γ|` gives `x < q`. -/
theorem lc_lt_qOf {G : Type*} [Group G] (hn : 2 ≤ Fintype.card n) (Γ : Subgroup G) {x : ℝ}
    (hx : x ^ slDim n < Nat.card Γ) : x < qOf n Γ := by
  have h4 : 4 ≤ Fintype.card n ^ 2 := by nlinarith
  have hδR : (0 : ℝ) < slDim n := by
    exact_mod_cast (show 0 < slDim n by unfold slDim; omega)
  have hq : qOf n Γ ^ slDim n = (Nat.card Γ : ℝ) := by
    rw [qOf_pow, div_self hδR.ne', Real.rpow_one]
  by_contra h
  push Not at h
  have hq0 : 0 ≤ qOf n Γ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have := pow_le_pow_left₀ hq0 h (slDim n)
  rw [hq] at this
  linarith

theorem lc_terms (N : ℕ) :
    Cstar N ≤ constR N ∧ (N.factorial + 2) * Cstar N * CtupN N ≤ constR N ∧
      Cstar N ^ 2 ≤ constR N ∧ constCT N * Cstar N ≤ constR N ∧
      Cone N * constCV N ^ 2 ≤ constR N ∧ 2 * constCV N ^ 2 * constCT N ^ 2 ≤ constR N := by
  simp only [constR, le_max_iff, le_refl, true_or, or_true, and_self]

end Gen

/-! ### L8.1, L8.2: the normal form -/

section NormalForm

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n] [LinearOrder n]

local notation "𝕂" => AlgebraicClosure (ZMod p)

/-- The hypothesis `hu` of L8.3/L8.4 for `Γ`. -/
def LcRegU (Γ : Subgroup (SpecialLinearGroup n 𝕂)) : Prop :=
  ∃ u ∈ Γ, SpecialLinearGroup.toGL u ∈ unipGL ∧ IsRegUnip (SpecialLinearGroup.toGL u)

/-- The hypothesis `hsemi` of L8.3/L8.4 for `Γ`: `Γ ∩ B = (Γ ∩ U)(Γ ∩ T)`. -/
def LcSemi (Γ : Subgroup (SpecialLinearGroup n 𝕂)) : Prop :=
  ∀ b ∈ Γ.map SpecialLinearGroup.toGL ⊓ upperGL,
    ∃ x ∈ Γ.map SpecialLinearGroup.toGL ⊓ unipGL,
    ∃ t ∈ Γ.map SpecialLinearGroup.toGL ⊓ diagGL, b = x * t

/-- **L8.1 + L8.2.** A finite `Γ` containing a regular unipotent is conjugate in `SL_N` to a group
containing a regular `u ∈ U` and with `Γ ∩ B = (Γ ∩ U)(Γ ∩ T)`. -/
theorem lc_exists_conj_semidirect [Nonempty n] (Γ : Subgroup (SpecialLinearGroup n 𝕂)) [Finite Γ]
    {u : SpecialLinearGroup n 𝕂} (huΓ : u ∈ Γ)
    (hu1 : ((u : Matrix n n 𝕂) - 1) ^ Fintype.card n = 0)
    (hu2 : ((u : Matrix n n 𝕂) - 1) ^ (Fintype.card n - 1) ≠ 0) :
    ∃ c : SpecialLinearGroup n 𝕂, LcRegU (Γ.map (MulAut.conj c).toMonoidHom) ∧
      LcSemi (Γ.map (MulAut.conj c).toMonoidHom) := by
  have hreg : IsRegUnip (SpecialLinearGroup.toGL u) := ⟨⟨_, hu1⟩, hu2⟩
  obtain ⟨g, hgdet, hgU, -⟩ := exists_det_eq_one_conj_mem_unipGL hreg
  set g' : SpecialLinearGroup n 𝕂 := ⟨g.val, hgdet⟩
  have hg' : SpecialLinearGroup.toGL g' = g := Units.ext rfl
  set Γ₁ := Γ.map (MulAut.conj g'⁻¹).toMonoidHom with hΓ₁
  have : Finite Γ₁ := fv_finite_map_conj _ _
  have : Finite (Γ₁.map SpecialLinearGroup.toGL) :=
    Finite.of_equiv _ (Γ₁.equivMapOfInjective _ SpecialLinearGroup.toGL_injective).toEquiv
  obtain ⟨v, hvU, hsemi, -⟩ := exists_mem_unipGL_semidirect p (Γ₁.map SpecialLinearGroup.toGL)
  set v' : SpecialLinearGroup n 𝕂 := ⟨v.val, det_eq_one_of_mem_unipGL hvU⟩
  have hv' : SpecialLinearGroup.toGL v' = v := Units.ext rfl
  refine ⟨v'⁻¹ * g'⁻¹, ?_, ?_⟩
  · set u₁ := g'⁻¹ * u * g'
    have hu₁ : SpecialLinearGroup.toGL u₁ = g⁻¹ * SpecialLinearGroup.toGL u * g := by
      simp [u₁, hg']
    have hr1 : IsRegUnip (SpecialLinearGroup.toGL u₁) := by
      have := hreg.conj g⁻¹; rwa [inv_inv, ← hu₁] at this
    obtain ⟨h1, h2⟩ := conj_mem_unipGL_and_isRegUnip (hu₁ ▸ hgU) hr1 hvU
    refine ⟨v'⁻¹ * u₁ * v', ?_, ?_, ?_⟩
    · rw [fv_mem_map_conj_iff]
      simpa [u₁, mul_assoc] using huΓ
    · simpa [hv'] using h1
    · simpa [hv'] using h2
  · intro b hb
    rw [← lcMap_conj_map_conj, lcMap_conj_map_toGL, ← hΓ₁, map_inv, hv'] at hb ⊢
    exact hsemi b hb

omit [LinearOrder n] in
theorem lc_inv_conj_mem {Γ : Subgroup (SpecialLinearGroup n 𝕂)} {d g : SpecialLinearGroup n 𝕂}
    (hg : g ∈ Γ) : d * g * d⁻¹ ∈ Γ.map (MulAut.conj d).toMonoidHom := by
  rw [fv_mem_map_conj_iff]; simpa [mul_assoc] using hg

/-- Conjugation by `d ∈ T` keeps `LcRegU` and `LcSemi`. -/
theorem lc_conj_torus {Γ : Subgroup (SpecialLinearGroup n 𝕂)} {d : SpecialLinearGroup n 𝕂}
    (hd : d ∈ fvTorus n 𝕂) (hu : LcRegU Γ) (hs : LcSemi Γ) :
    LcRegU (Γ.map (MulAut.conj d).toMonoidHom) ∧ LcSemi (Γ.map (MulAut.conj d).toMonoidHom) := by
  have htor : ∀ g : SpecialLinearGroup n 𝕂, SpecialLinearGroup.toGL g ∈ diagGL →
      SpecialLinearGroup.toGL (d * g * d⁻¹) ∈ diagGL := fun g hg => by
    rw [← mem_torusSL, lc_torusSL_eq] at hg ⊢
    exact (fv_torus_conj_mem_torus_iff hd g).2 hg
  refine ⟨?_, ?_⟩
  · obtain ⟨u, huΓ, huU, hr⟩ := hu
    refine ⟨d * u * d⁻¹, lc_inv_conj_mem huΓ, (fv_torus_conj_mem_unipGL_iff hd u).2 huU, ?_⟩
    have := hr.conj (SpecialLinearGroup.toGL d)
    simpa using this
  · rintro b ⟨⟨g, hg, rfl⟩, hb⟩
    replace hg : d⁻¹ * g * d ∈ Γ := fv_mem_map_conj_iff.1 hg
    have hdi := inv_mem hd
    have hb' : SpecialLinearGroup.toGL (d⁻¹ * g * d⁻¹⁻¹) ∈ upperGL :=
      (fv_torus_conj_mem_upperGL_iff hdi g).2 hb
    rw [inv_inv] at hb'
    obtain ⟨_, ⟨⟨x₀, hx₀, rfl⟩, hxU⟩, _, ⟨⟨t₀, ht₀, rfl⟩, htT⟩, he⟩ := hs _ ⟨⟨_, hg, rfl⟩, hb'⟩
    have he' : d⁻¹ * g * d = x₀ * t₀ := by
      apply SpecialLinearGroup.toGL_injective; rw [he, map_mul]
    refine ⟨SpecialLinearGroup.toGL (d * x₀ * d⁻¹),
      ⟨⟨_, lc_inv_conj_mem hx₀, rfl⟩, (fv_torus_conj_mem_unipGL_iff hd x₀).2 hxU⟩,
      SpecialLinearGroup.toGL (d * t₀ * d⁻¹), ⟨⟨_, lc_inv_conj_mem ht₀, rfl⟩, htor _ htT⟩, ?_⟩
    rw [← map_mul]
    congr 1
    calc g = d * (d⁻¹ * g * d) * d⁻¹ := by group
      _ = _ := by rw [he']; group

end NormalForm

/-! ### L8.3–L8.5: the chain up to the field `F_V` -/

section Chain

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n] [LinearOrder n]

local notation "𝕂" => AlgebraicClosure (ZMod p)

/-- **L8.1–L8.5.** For `Γ` finite, `AdIrred`, containing a regular unipotent, under R4 and R5,
some conjugate `Γ' = c Γ c⁻¹` contains a regular `u ∈ U`, has `Γ' ∩ B = (Γ' ∩ U)(Γ' ∩ T)`, and
`Γ' ∩ V = x(F_V)` with `|F_V| = p^r` and `q / c_V < q_V ≤ C_1 q`. -/
theorem lc_chain (hn : 2 ≤ Fintype.card n) {i₀ i₁ : n} (hi₀ : IsBot i₀) (hi₁ : IsTop i₁)
    (hij : i₀ ≠ i₁) (Γ : Subgroup (SpecialLinearGroup n 𝕂)) [Finite Γ]
    (hΓ : AdIrred (Γ : Set (SpecialLinearGroup n 𝕂)))
    {u : SpecialLinearGroup n 𝕂} (huΓ : u ∈ Γ)
    (hu1 : ((u : Matrix n n 𝕂) - 1) ^ Fintype.card n = 0)
    (hu2 : ((u : Matrix n n 𝕂) - 1) ^ (Fintype.card n - 1) ≠ 0)
    (hR4 : (cT (Fintype.card n) : ℝ) * Cstar (Fintype.card n) < qOf n Γ)
    (hR5 : (Cone (Fintype.card n) : ℝ) *
      ((cT (Fintype.card n) * Cstar (Fintype.card n) : ℕ) : ℝ) ^ 2 ≤ qOf n Γ) :
    ∃ c : SpecialLinearGroup n 𝕂,
      LcRegU (Γ.map (MulAut.conj c).toMonoidHom) ∧ LcSemi (Γ.map (MulAut.conj c).toMonoidHom) ∧
      AdIrred ((Γ.map (MulAut.conj c).toMonoidHom : Subgroup _) :
        Set (SpecialLinearGroup n 𝕂)) ∧
      (∃ r : ℕ, 1 ≤ r ∧ Nat.card (fvField p hij (Γ.map (MulAut.conj c).toMonoidHom)) = p ^ r) ∧
      (∀ b : 𝕂, xEl hij b ∈ Γ.map (MulAut.conj c).toMonoidHom ↔
        b ∈ fvField p hij (Γ.map (MulAut.conj c).toMonoidHom)) ∧
      qOf n Γ / ((cT (Fintype.card n) * Cstar (Fintype.card n) : ℕ) : ℝ) <
        Nat.card (fvField p hij (Γ.map (MulAut.conj c).toMonoidHom)) ∧
      (Nat.card (fvField p hij (Γ.map (MulAut.conj c).toMonoidHom)) : ℝ) ≤
        (Cone (Fintype.card n) : ℝ) * qOf n Γ := by
  have : Nonempty n := ⟨i₀⟩
  obtain ⟨c₁, hu₁, hs₁⟩ := lc_exists_conj_semidirect (p := p) Γ huΓ hu1 hu2
  set Γ₁ := Γ.map (MulAut.conj c₁).toMonoidHom with hΓ₁
  have : Finite Γ₁ := fv_finite_map_conj _ _
  have hirr₁ := adIrred_map_conj hΓ c₁
  have hq₁ : qOf n Γ₁ = qOf n Γ := fv_qOf_map_conj _ _
  have hT₁ := qOf_pow_le_cT_mul_card_inf_torusSL hn Γ₁ hirr₁ hu₁ hs₁
  rw [lc_torusSL_eq] at hT₁
  obtain ⟨v, hvΓ, hv1, a, -, hva⟩ :=
    exists_mem_ne_one_eq_one_add_single hn Γ₁ hirr₁ hu₁ hs₁ (hq₁ ▸ hR4) hi₀ hi₁
  have hV : Γ₁ ⊓ fvV 𝕂 hij ≠ ⊥ := by
    intro h
    have hv : v ∈ Γ₁ ⊓ fvV 𝕂 hij := ⟨hvΓ, ⟨a, Subtype.ext (by rw [xEl_coe, hva])⟩⟩
    rw [h, Subgroup.mem_bot] at hv
    exact hv1 hv
  obtain ⟨d, hd, hF, hcard, hx, hlow, hup, -, hirr₂, -, -⟩ :=
    fieldV_normalised (p := p) hij Γ₁ hirr₁ hV hT₁ (hq₁ ▸ hR5)
  obtain ⟨hu₂, hs₂⟩ := lc_conj_torus hd hu₁ hs₁
  have e : Γ₁.map (MulAut.conj d).toMonoidHom = Γ.map (MulAut.conj (d * c₁)).toMonoidHom :=
    lcMap_conj_map_conj _ _ _
  rw [fv_qOf_map_conj, hq₁] at hlow hup
  refine ⟨d * c₁, ?_⟩
  rw [← e]
  exact ⟨hu₂, hs₂, hirr₂, hcard, hx, hlow, hup⟩

end Chain

/-! ### The regular unipotent (L7.5, L7.6) as a hypothesis -/

variable (p : ℕ) [Fact p.Prime] in
/-- **L7.5/L7.6 as a hypothesis** (proved separately): a finite `AdIrred` subgroup
`Γ ≤ SL_N(F̄_p)`, `N ≥ 2`, with `q > (N!+2) C_* C_tup` (R2) and `q > C_*²` (R3) contains a
regular unipotent `u`: `(u - 1)^N = 0`, `(u - 1)^(N-1) ≠ 0`. -/
def RegUnipHyp : Prop :=
  ∀ {n : Type} [Fintype n] [DecidableEq n], 2 ≤ Fintype.card n →
    ∀ (Γ : Subgroup (SpecialLinearGroup n (AlgebraicClosure (ZMod p)))) [Finite Γ],
      AdIrred (Γ : Set (SpecialLinearGroup n (AlgebraicClosure (ZMod p)))) →
      (((Fintype.card n).factorial + 2 : ℕ) : ℝ) * Cstar (Fintype.card n) *
          CtupN (Fintype.card n) < qOf n Γ →
      ((Cstar (Fintype.card n) ^ 2 : ℕ) : ℝ) < qOf n Γ →
      ∃ u ∈ Γ, ((u : Matrix n n (AlgebraicClosure (ZMod p))) - 1) ^ Fintype.card n = 0 ∧
        ((u : Matrix n n (AlgebraicClosure (ZMod p))) - 1) ^ (Fintype.card n - 1) ≠ 0

/-! ### Theorem A1 (A1T) from the chain at `N = 2` -/

section A1

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => AlgebraicClosure (ZMod p)

theorem lc_mem_upperSL_two {k : Type} [Field k] {g : SpecialLinearGroup (Fin 2) k} :
    g ∈ (upperGL.comap SpecialLinearGroup.toGL : Subgroup (SpecialLinearGroup (Fin 2) k)) ↔
      (g : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := by
  rw [Subgroup.mem_comap, mem_upperGL]
  refine ⟨fun h => h 1 0 (by decide), fun h i j hji => ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all

/-- **Theorem A1 from `RegUnipHyp`**, in the form `TfThmA1 F̄_p K₂` consumed by L11.2. -/
theorem lc_tfThmA1 (hR : RegUnipHyp p) : TfThmA1 𝕂 constK2 := by
  intro Δ hΔ _ hirr hK
  have : Finite Δ := hΔ.to_subtype
  have hN : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  have hn : 2 ≤ Fintype.card (Fin 2) := hN.ge
  have hδ : slDim (Fin 2) = 3 := by rw [slDim, hN]; norm_num
  set q := qOf (Fin 2) Δ with hqdef
  have hq : (constR 2 : ℝ) < q := by
    refine lc_lt_qOf hn Δ ?_
    rw [hδ]
    have : constR 2 ^ 3 < constK2 := Nat.pow_lt_pow_left (by simp [constQ0A]) (by norm_num)
    exact_mod_cast this.trans hK
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := lc_terms 2
  obtain ⟨u, huΔ, hu1, hu2⟩ := hR hn Δ hirr
    (by rw [hN]; exact lt_of_le_of_lt (by exact_mod_cast t2) hq)
    (by rw [hN]; exact lt_of_le_of_lt (by exact_mod_cast t3) hq)
  have hij : (0 : Fin 2) ≠ 1 := by decide
  have hbot : IsBot (0 : Fin 2) := fun x => Fin.zero_le x
  have htop : IsTop (1 : Fin 2) := fun x => Fin.le_last x
  have hcT : cT 2 = constCT 2 := rfl
  have hR4 : (cT (Fintype.card (Fin 2)) : ℝ) * Cstar (Fintype.card (Fin 2)) < q := by
    rw [hN, hcT]; exact lt_of_le_of_lt (by exact_mod_cast t4) hq
  have hR5 : (Cone (Fintype.card (Fin 2)) : ℝ) *
      ((cT (Fintype.card (Fin 2)) * Cstar (Fintype.card (Fin 2)) : ℕ) : ℝ) ^ 2 ≤ q := by
    rw [hN, hcT]; exact (lt_of_le_of_lt (by exact_mod_cast t5) hq).le
  obtain ⟨c, hu', hs', hirr', -, hx, hlow, -⟩ :=
    lc_chain (p := p) hn hbot htop hij Δ hirr huΔ hu1 hu2 hR4 hR5
  set Γ' := Δ.map (MulAut.conj c).toMonoidHom with hΓ'
  have : Finite Γ' := fv_finite_map_conj _ _
  have hmem : ∀ g, g ∈ Γ' ↔ c⁻¹ * g * c⁻¹⁻¹ ∈ Δ := fun g => by
    rw [inv_inv]; exact fv_mem_map_conj_iff
  set F' : Subfield 𝕂 := (fvField p hij Γ').toSubfield
  have hfin : Finite F' := finite_fvField (p := p) (hij := hij) (Γ := Γ')
  set A : ℕ := Nat.card (fvField p hij Γ')
  have hA : Nat.card F' = A := rfl
  rw [hN, hcT] at hlow
  -- constants
  have hC1 : (1 : ℝ) ≤ Cstar 2 := by exact_mod_cast one_le_Cstar le_rfl
  have hcT1 : (1 : ℝ) ≤ constCT 2 := by
    have := one_le_Cstar (N := 2) le_rfl
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by unfold constCT; positivity)
  set V : ℝ := ((constCT 2 * Cstar 2 : ℕ) : ℝ) with hV
  have hV1 : (1 : ℝ) ≤ V := by rw [hV]; push_cast; nlinarith
  have hVpos : (0 : ℝ) < V := by linarith
  have hAV : q < A * V := by rwa [div_lt_iff₀ hVpos] at hlow
  -- `|F'| ≥ 4`
  have hF4 : 4 ≤ Nat.card F' := by
    have hCone : Cone 2 = 216 := by norm_num [Cone]
    have h5 : (216 : ℝ) * V ^ 2 < q := by
      have : ((Cone 2 * constCV 2 ^ 2 : ℕ) : ℝ) < q := lt_of_le_of_lt (by exact_mod_cast t5) hq
      rw [hCone] at this
      simpa [constCV, hV] using this
    have : (3 : ℝ) < A := by nlinarith
    rw [hA]; exact_mod_cast this
  -- the counting
  have hcount : 2 * Nat.card Δ < Nat.card {g : SpecialLinearGroup (Fin 2) 𝕂 //
      c⁻¹ * g * c⁻¹⁻¹ ∈ Δ ∧ g ∈ rk1Borel 𝕂} ^ 2 := by
    have hS : Nat.card {g : SpecialLinearGroup (Fin 2) 𝕂 //
        c⁻¹ * g * c⁻¹⁻¹ ∈ Δ ∧ g ∈ rk1Borel 𝕂} =
        Nat.card ↥(Γ' ⊓ upperGL.comap SpecialLinearGroup.toGL) :=
      Nat.card_congr (Equiv.subtypeEquivRight fun g => by
        rw [Subgroup.mem_inf, lc_mem_upperSL_two, rk1_mem_borel, hmem])
    rw [hS, card_inf_comap_toGL, card_inf_upperGL_eq _ hs', ← card_inf_comap_toGL,
      ← card_inf_comap_toGL]
    have hfU : Finite ↥(Γ' ⊓ unipGL.comap SpecialLinearGroup.toGL) :=
      Finite.of_injective _ (Subgroup.inclusion_injective inf_le_left)
    have hU : A ≤ Nat.card ↥(Γ' ⊓ unipGL.comap SpecialLinearGroup.toGL) := by
      refine Nat.card_le_card_of_injective (fun a => ⟨xEl hij (a : 𝕂), (hx a).2 a.2, ?_⟩) ?_
      · change SpecialLinearGroup.toGL (xEl hij (a : 𝕂)) ∈ unipGL
        rw [mem_unipGL]
        refine ⟨fun i j hji => ?_, fun i => ?_⟩
        · fin_cases i <;> fin_cases j <;> first | exact absurd hji (by decide) |
            simp [SpecialLinearGroup.toGL, xEl_coe]
        · fin_cases i <;> simp [SpecialLinearGroup.toGL, xEl_coe]
      · intro a b h
        exact Subtype.ext (fv_xEl_injective hij (congrArg Subtype.val h))
    have hT := qOf_pow_le_cT_mul_card_inf_torusSL hn Γ' hirr' hu' hs'
    rw [fv_qOf_map_conj, hN, pow_one, hcT] at hT
    set T := Nat.card ↥(Γ' ⊓ diagGL.comap SpecialLinearGroup.toGL)
    have hT' : q ≤ (constCT 2 : ℝ) * T := hT
    have hΔq : (Nat.card Δ : ℝ) = q ^ 3 := by rw [← hδ, qOf_pow_slDim hn]
    have h6 : 2 * V ^ 2 * (constCT 2 : ℝ) ^ 2 < q := by
      have : ((2 * constCV 2 ^ 2 * constCT 2 ^ 2 : ℕ) : ℝ) < q :=
        lt_of_le_of_lt (by exact_mod_cast t6) hq
      simpa [constCV, hV] using this
    have hq0 : 0 < q := lt_of_lt_of_le (by positivity) h6.le
    have hCT0 : (0 : ℝ) < constCT 2 := by linarith
    have h3 : q * q < (A * V) * (T * constCT 2) :=
      mul_lt_mul hAV (by linarith) hq0 (by positivity)
    have h4 : (q * q) ^ 2 < ((A * V) * (T * constCT 2)) ^ 2 :=
      pow_lt_pow_left₀ h3 (by positivity) two_ne_zero
    have h5 : 2 * (V * constCT 2) ^ 2 * q ^ 3 < (q * q) ^ 2 := by
      have := mul_lt_mul_of_pos_right h6 (pow_pos hq0 3)
      nlinarith
    have key : (2 * q ^ 3) * (V * constCT 2) ^ 2 < ((A : ℝ) * T) ^ 2 * (V * constCT 2) ^ 2 := by
      nlinarith
    have key' : 2 * q ^ 3 < ((A : ℝ) * T) ^ 2 := lt_of_mul_lt_mul_right key (by positivity)
    have hfin2 : (2 * Nat.card Δ : ℝ) < ((A * T : ℕ) : ℝ) ^ 2 := by
      rw [hΔq]; push_cast; exact key'
    have : 2 * Nat.card Δ < (A * T) ^ 2 := by exact_mod_cast hfin2
    exact lt_of_lt_of_le this (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hU) 2)
  refine rk1_thmA1_conj Δ hΔ c⁻¹ F' hfin hF4 (fun t => ?_) ?_ ?_ hcount
  · exact (hmem _).symm.trans (hx t)
  · intro g hg hgB
    have hg' : g ∈ Γ' := (hmem g).2 hg
    have hup : SpecialLinearGroup.toGL g ∈ upperGL := lc_mem_upperSL_two.2 hgB
    obtain ⟨_, ⟨⟨x₀, hx₀, rfl⟩, hxU⟩, _, ⟨⟨t₀, ht₀, rfl⟩, htT⟩, he⟩ := hs' _ ⟨⟨g, hg', rfl⟩, hup⟩
    have hgx : g = x₀ * t₀ := by
      apply SpecialLinearGroup.toGL_injective; rw [he, map_mul]
    have h10 : (x₀ : Matrix (Fin 2) (Fin 2) 𝕂) 1 0 = 0 := (mem_unipGL.1 hxU).1 1 0 (by decide)
    have h00 : (x₀ : Matrix (Fin 2) (Fin 2) 𝕂) 0 0 = 1 := (mem_unipGL.1 hxU).2 0
    have h11 : (x₀ : Matrix (Fin 2) (Fin 2) 𝕂) 1 1 = 1 := (mem_unipGL.1 hxU).2 1
    have hx₀E : x₀ = E12 ((x₀ : Matrix (Fin 2) (Fin 2) 𝕂) 0 1) := by
      ext a b
      rw [rk1_E12_coe]
      fin_cases a <;> fin_cases b <;> simp [h10, h00, h11]
    have d01 : (t₀ : Matrix (Fin 2) (Fin 2) 𝕂) 0 1 = 0 := mem_diagGL.1 htT 0 1 (by decide)
    have d10 : (t₀ : Matrix (Fin 2) (Fin 2) 𝕂) 1 0 = 0 := mem_diagGL.1 htT 1 0 (by decide)
    refine ⟨(x₀ : Matrix (Fin 2) (Fin 2) 𝕂) 0 1, t₀, (hmem t₀).1 ht₀, d01, d10, ?_⟩
    rw [hgx]
    exact congrArg (· * t₀) hx₀E
  · by_contra hcon
    push Not at hcon
    have hall : ∀ g ∈ Γ', (g : Matrix (Fin 2) (Fin 2) 𝕂) 1 0 = 0 := fun g hg =>
      hcon g ((hmem g).1 hg)
    set E : Matrix (Fin 2) (Fin 2) 𝕂 := single 0 1 1
    have key := hirr' (Submodule.span 𝕂 {E}) (by
      intro γ hγ Z hZ
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hZ
      have h1 := hall γ hγ
      refine Submodule.mem_span_singleton.2
        ⟨a * ((γ : Matrix (Fin 2) (Fin 2) 𝕂) 0 0 * (γ : Matrix (Fin 2) (Fin 2) 𝕂) 0 0), ?_⟩
      rw [rk1_inv_coe]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [E, Matrix.mul_apply, Fin.sum_univ_two, h1, single_apply]; ring)
    rcases key with h | h
    · obtain ⟨s, hs⟩ := h E (Submodule.mem_span_singleton_self E)
      have := congrFun (congrFun hs 0) 1
      simp [E] at this
    · have hmemE := h (single 1 0 1) (by simp [Matrix.trace])
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hmemE
      have := congrFun (congrFun ha 1) 0
      simp [E] at this

end A1

/-! ### F3: the L-chain for `N ≥ 4` -/

section Main

/-- A linear order on `n` whose `DecidableEq` is the given one. -/
@[reducible] noncomputable def lcLinearOrder (n : Type) [Fintype n] [DecidableEq n] :
    LinearOrder n :=
  letI base : LinearOrder n :=
    LinearOrder.lift' (Fintype.equivFin n) (Fintype.equivFin n).injective
  { base with
    toDecidableEq := ‹DecidableEq n›
    compare := fun a b => @compareOfLessAndEq n a b _ _ ‹DecidableEq n›
    compare_eq_compareOfLessAndEq := fun _ _ => rfl }

/-- **The L-chain modulo the existence of a regular unipotent (L7.5/L7.6).** -/
theorem lChainThm_of_regUnip (hR : ∀ (p : ℕ) [Fact p.Prime], RegUnipHyp p) : LChainThm := by
  intro p _ n _ _ o hn H hfin hH
  have : Finite H := hfin
  let : LinearOrder n := lcLinearOrder n
  set N := Fintype.card n with hNdef
  have hne : (Finset.univ : Finset n).Nonempty := ⟨o, Finset.mem_univ o⟩
  set i₀ := Finset.univ.min' hne
  set i₁ := Finset.univ.max' hne
  have hi₀ : IsBot i₀ := fun x => Finset.min'_le _ _ (Finset.mem_univ x)
  have hi₁ : IsTop i₁ := fun x => Finset.le_max' _ _ (Finset.mem_univ x)
  have hij : i₀ ≠ i₁ := by
    intro h
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card n)
    exact hab ((le_antisymm ((hi₁ a).trans h.symm.le) (hi₀ a)).trans
      (le_antisymm ((hi₁ b).trans h.symm.le) (hi₀ b)).symm)
  have hirr := adIrred_of_isSufficientlyGeneral o (by omega) hH (Bstab_le_constB _)
  have hcardH : constK N < Nat.card H :=
    hH.lt_card.trans_le (Nat.le_of_dvd Nat.card_pos (Subgroup.card_map_dvd _ _))
  set q := qOf n H with hqdef
  have hq : (constQ0 N : ℝ) < q := by
    refine lc_lt_qOf (by omega) H ?_
    rw [slDim]
    unfold constK at hcardH
    exact_mod_cast hcardH
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := lc_terms N
  have hRq : (constR N : ℝ) < q :=
    lt_trans (by exact_mod_cast constR_lt_constQ0 N) hq
  obtain ⟨u, huH, hu1, hu2⟩ := hR p (by omega) H hirr
    (lt_of_le_of_lt (by exact_mod_cast t2) hRq) (lt_of_le_of_lt (by exact_mod_cast t3) hRq)
  have hcT : cT N = constCT N := rfl
  have hR4 : (cT N : ℝ) * Cstar N < q := by
    rw [hcT]; exact lt_of_le_of_lt (by exact_mod_cast t4) hRq
  have hR5 : (Cone N : ℝ) * ((cT N * Cstar N : ℕ) : ℝ) ^ 2 ≤ q := by
    rw [hcT]; exact (lt_of_le_of_lt (by exact_mod_cast t5) hRq).le
  obtain ⟨c, -, -, -, ⟨r, hr1, hcard⟩, hx, hlow, hup⟩ :=
    lc_chain (p := p) (by omega) hi₀ hi₁ hij H hirr huH hu1 hu2 hR4 hR5
  set Γ' := H.map (MulAut.conj c).toMonoidHom with hΓ'
  have : Finite Γ' := fv_finite_map_conj _ _
  set F := fvField p hij Γ' with hFdef
  set A : ℕ := Nat.card F with hAdef
  rw [hcT] at hlow
  set V : ℝ := ((constCT N * Cstar N : ℕ) : ℝ) with hV
  have hVpos : (0 : ℝ) < V := by
    have := one_le_Cstar (N := N) (by omega)
    rw [hV]; exact_mod_cast Nat.mul_pos (by unfold constCT; positivity) (by omega)
  have hAV : q < A * V := by rwa [div_lt_iff₀ hVpos] at hlow
  -- R7: `q_V > Q_0^A(2)²`
  have hR7 : V * (constQ0A 2 ^ 2 : ℕ) < q := by
    have := constCV_mul_Q0A_two_lt N hn
    have h' : ((constCV N * constQ0A 2 ^ 2 : ℕ) : ℝ) < q :=
      lt_trans (by exact_mod_cast this) hq
    simpa [constCV, hV] using h'
  have hAQ : constQ0A 2 ^ 2 < A := by
    have : ((constQ0A 2 ^ 2 : ℕ) : ℝ) < A := by
      by_contra h
      push Not at h
      have := mul_le_mul_of_nonneg_left h hVpos.le
      linarith [mul_comm (A : ℝ) V]
    exact_mod_cast this
  have hQ2 : 2 ≤ constQ0A 2 := by
    have := (lc_terms 2).1
    have := one_le_Cstar (N := 2) le_rfl
    unfold constQ0A; omega
  have hA' : Nat.card F.toSubfield = A := rfl
  have h3 : 3 ≤ Nat.card F.toSubfield := by
    rw [hA']
    have : 4 ≤ constQ0A 2 ^ 2 := by nlinarith
    omega
  have hK2 : constK2 < Nat.card F.toSubfield ^ 2 := by
    rw [hA', constK2]
    calc constQ0A 2 ^ 3 ≤ (constQ0A 2 ^ 2) ^ 2 := by
          rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      _ < A ^ 2 := Nat.pow_lt_pow_left hAQ (by norm_num)
  have htau := tau_mem_of_tfThmA1 hij Γ' (Set.toFinite _) F.toSubfield hx h3 constK2 hK2
    (lc_tfThmA1 (hR p))
  have hqΓ' : qOf n Γ' = q := fv_qOf_map_conj _ _
  have hΓq : (Nat.card Γ' : ℝ) = q ^ slDim n := by rw [← hqΓ', qOf_pow_slDim (by omega)]
  have hδ : slDim n ≠ 0 := by
    have : 4 ≤ N ^ 2 := by nlinarith
    change N ^ 2 - 1 ≠ 0
    omega
  have hq0 : 0 ≤ q := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨c, i₀, i₁, F.toSubfield, r, ⟨hij, hr1, fun x hxF => ?_, hcard, htau, ?_, ?_⟩⟩
  · have : Finite F := finite_fvField
    let := Fintype.ofFinite F
    have h := FiniteField.pow_card (⟨x, hxF⟩ : F)
    have hA2 : Nat.card F = p ^ r := hcard
    rw [Fintype.card_eq_nat_card, hA2] at h
    simpa using congrArg Subtype.val h
  · rw [← hcard]
    have h1 : (A : ℝ) ^ slDim n ≤ ((Cone N : ℝ) * q) ^ slDim n :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hup _
    rw [mul_pow, ← hΓq] at h1
    exact_mod_cast h1
  · rw [← hcard]
    have h1 : q ^ slDim n < (V * A) ^ slDim n :=
      pow_lt_pow_left₀ (by linarith [mul_comm (A : ℝ) V]) hq0 hδ
    rw [← hΓq] at h1
    have e : V * A = ((constCV N * A : ℕ) : ℝ) := by rw [hV, constCV]; push_cast; ring
    rw [e] at h1
    exact_mod_cast h1

/-- **Theorem 6.1 (`BajpaiDonaThm`) modulo the existence of a regular unipotent (L7.5/L7.6).** -/
theorem bajpaiDonaThm_of_regUnip (hR : ∀ (p : ℕ) [Fact p.Prime], RegUnipHyp p) :
    ∃ B K : ℕ → ℕ, BajpaiDonaThm B K :=
  ⟨constB, constK, bajpaiDona_of_lChainThm (lChainThm_of_regUnip hR)⟩

/-- **L7.5/L7.6** (`exists_regUnip_mem`, `RegUnip.lean`) discharges `RegUnipHyp`. -/
theorem regUnipHyp (p : ℕ) [Fact p.Prime] : RegUnipHyp p :=
  fun hn Γ _ hΓ hq2 hq3 => exists_regUnip_mem hn Γ hΓ hq2 hq3

/-- **The L-chain**, unconditionally. -/
theorem lChainThm : LChainThm := lChainThm_of_regUnip regUnipHyp

/-- **Theorem 6.1 (`thm:bajpaidona`, `BajpaiDonaThm`)** with `B = constB`, `K = constK`. -/
theorem bajpaiDonaThm : BajpaiDonaThm constB constK := bajpaiDona_of_lChainThm lChainThm

theorem exists_bajpaiDonaThm : ∃ B K : ℕ → ℕ, BajpaiDonaThm B K :=
  ⟨constB, constK, bajpaiDonaThm⟩

end Main

end Cited.BajpaiDona
