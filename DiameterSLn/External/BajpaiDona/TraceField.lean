import DiameterSLn.External.BajpaiDona.SL2Sub
import DiameterSLn.External.BoundedRank.DimEst.AdIrred

/-!
# Bajpai–Dona, type A: `τ(Γ) ⊆ F_V`

Setting. `k` is a field, `Γ ≤ SL_n(k)` finite, `i ≠ j` (the `1, N`), and
`F ⊆ k` a subfield with `Γ ∩ V = x(F)`, i.e. `x(a) ∈ Γ ↔ a ∈ F` (L8.5, a hypothesis here), and
`|F| ≥ 3`. Theorem A1 is the hypothesis `TfThmA1 k K₂` (post-normalisation form), and
`q_V² > K₂` (R7) is `hK`.

Proof (`tau_mem_of_tfThmA1`). Off `Ω`, `τ(γ) = 0 ∈ F`. On `Ω`:
* `Δ'' = tfDelta = φ_γ⁻¹(Γ) · {±1}` is a finite subgroup of `SL_2(k)` containing `−1`,
  `u(F)` and `l(τ F)` (`E12_mem_tfDelta`, `E21_mem_tfDelta`); `Δ'' ∩ U = u(F)`
  (`mem_of_E12_mem_tfDelta`, with the `{±1}` handling);
* `Δ''` is `AdIrred` (`adIrred_tfDelta`; conjugation by `u(1), u(a₂)` and `l(τ), l(τ a₂)`,
  Vandermonde, then `BDH.scalar_or_traceZero_le_of_core`);
* `|Δ''| ≥ q_V²` (`sq_card_le_card_tfDelta`, `u(a) l(τ b)` determines `(a, b)`).
Theorem A1 gives `c, F'`. Then:
* `tr(g)² ∈ F'` for `g ∈ Δ''` (`tr²/det` is invariant under scalars and conjugation);
* `F' ⊆ F`: `g₁ := c⁻¹ u(1) c = μ g₀` has `μ ∈ F'` (`μ = 2/tr g₀`, or `μ² = 1/det g₀` and
  perfectness if `p = 2`), so `1 + b (g₁ − 1) = c⁻¹ u(b) c ∈ SL_2(F')` for `b ∈ F'`, hence
  `u(b) ∈ Δ''` and `b ∈ F`;
* `(2 ± τ)² = tr(u(±1) l(τ))² ∈ F' ⊆ F`, so `8τ ∈ F`, and `τ ∈ F` (`p ≠ 2`), resp.
  `τ² ∈ F` and `τ ∈ F` (`p = 2`, `F` finite hence perfect).
-/

open Matrix Matrix.SpecialLinearGroup
open Cited.Halasi (E12 E21)

namespace Cited.BajpaiDona

/-- **Theorem A1 as a hypothesis** (post-normalisation form). Every finite `Δ ≤ SL_2(k)` with `−1
∈ Δ`, `AdIrred Δ` and `|Δ| > K₂` satisfies `c SL_2(F') c⁻¹ ⊆ Δ ⊆ c (k^* GL_2(F') ∩ SL_2(k))
c⁻¹` for some `c ∈ SL_2(k)` and some finite subfield `F' ⊆ k` with `|F'| ≥ 4`. -/
def TfThmA1 (k : Type) [Field k] (K₂ : ℕ) : Prop :=
  ∀ Δ : Subgroup (SpecialLinearGroup (Fin 2) k),
    (Δ : Set (SpecialLinearGroup (Fin 2) k)).Finite →
    (∃ g ∈ Δ, (g : Matrix (Fin 2) (Fin 2) k) = -1) →
    BDH.AdIrred (Δ : Set (SpecialLinearGroup (Fin 2) k)) → K₂ < Nat.card Δ →
    ∃ (c : SpecialLinearGroup (Fin 2) k) (F' : Subfield k), Finite F' ∧ 4 ≤ Nat.card F' ∧
      (∀ g : SpecialLinearGroup (Fin 2) k,
        (∀ a b, (g : Matrix (Fin 2) (Fin 2) k) a b ∈ F') → c * g * c⁻¹ ∈ Δ) ∧
      (∀ g ∈ Δ, ∃ (μ : k) (g₀ : Matrix (Fin 2) (Fin 2) k), (∀ a b, g₀ a b ∈ F') ∧
        g₀.det ≠ 0 ∧
        ((c⁻¹ * g * c : SpecialLinearGroup (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) = μ • g₀)

section TraceField

variable {k : Type} [Field k]

/-! ### Generalities -/

/-- In characteristic `2`, a finite subfield is closed under square roots. -/
theorem tf_mem_of_sq_mem (K : Subfield k) [Finite K] (h2 : (2 : k) = 0) {x : k}
    (hx : x ^ 2 ∈ K) : x ∈ K := by
  have key : ∀ x y : k, x ^ 2 = y ^ 2 → x = y := by
    intro x y h
    have : (x - y) ^ 2 = 0 := by
      have e : (x - y) ^ 2 = (x ^ 2 - y ^ 2) - 2 * y * (x - y) := by ring
      rw [e, h, h2]
      ring
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  have hinj : Function.Injective (fun z : K => z ^ 2) := by
    intro z w h
    apply Subtype.ext
    apply key
    exact_mod_cast congrArg Subtype.val h
  obtain ⟨z, hz⟩ := (Finite.injective_iff_surjective.1 hinj) ⟨x ^ 2, hx⟩
  have hz' : ((z : k)) ^ 2 = x ^ 2 := by
    have := congrArg Subtype.val hz
    simpa using this
  rw [← key _ _ hz']
  exact z.2

/-- `−1 ∈ SL_2(k)`. -/
def tfNegOne : SpecialLinearGroup (Fin 2) k :=
  ⟨-1, by simp [Matrix.det_neg]⟩

theorem tfNegOne_coe : ((tfNegOne : SpecialLinearGroup (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) =
    -1 := rfl

theorem tfNegOne_mul_comm (g : SpecialLinearGroup (Fin 2) k) :
    tfNegOne * g = g * tfNegOne := by
  apply Subtype.ext
  simp [tfNegOne_coe]

theorem tfNegOne_mul_self : (tfNegOne : SpecialLinearGroup (Fin 2) k) * tfNegOne = 1 := by
  apply Subtype.ext
  simp [tfNegOne_coe]

theorem tfNegOne_eq_one (h2 : (2 : k) = 0) : (tfNegOne : SpecialLinearGroup (Fin 2) k) = 1 := by
  apply Subtype.ext
  have : (-1 : k) = 1 := by
    rw [neg_eq_iff_add_eq_zero, one_add_one_eq_two, h2]
  rw [tfNegOne_coe, Matrix.SpecialLinearGroup.coe_one,
    ← neg_one_smul k (1 : Matrix (Fin 2) (Fin 2) k),
    this, one_smul]

theorem tf_E12_coe (t : k) :
    ((E12 t : SpecialLinearGroup (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) =
      1 + t • single 0 1 (1 : k) := by
  rw [smul_single, smul_eq_mul, mul_one]
  rfl

theorem tf_E21_coe (t : k) :
    ((E21 t : SpecialLinearGroup (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) =
      1 + t • single 1 0 (1 : k) := by
  rw [smul_single, smul_eq_mul, mul_one]
  rfl

theorem tf_E12_add (a b : k) : (E12 (a + b) : SpecialLinearGroup (Fin 2) k) = E12 a * E12 b := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, tf_E12_coe, tf_E12_coe, tf_E12_coe]
  ext x y
  fin_cases x <;> fin_cases y <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, single_apply, Matrix.one_apply]
  ring

theorem tf_E12_E21_apply01 (a c : k) :
    ((E12 a * E21 c : SpecialLinearGroup (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) 0 1 = a := by
  rw [Matrix.SpecialLinearGroup.coe_mul, tf_E12_coe, tf_E21_coe]
  simp [Matrix.mul_apply, single_apply, Matrix.one_apply]

theorem tf_E12_E21_apply10 (a c : k) :
    ((E12 a * E21 c : SpecialLinearGroup (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) 1 0 = c := by
  rw [Matrix.SpecialLinearGroup.coe_mul, tf_E12_coe, tf_E21_coe]
  simp [Matrix.mul_apply, single_apply, Matrix.one_apply]

theorem tf_trace_E12_E21 (a c : k) :
    trace ((E12 a * E21 c : SpecialLinearGroup (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) =
      2 + a * c := by
  rw [Matrix.SpecialLinearGroup.coe_mul, tf_E12_coe, tf_E21_coe]
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, single_apply,
    Matrix.one_apply]
  ring

/-! ### `Δ''` -/

variable {n : Type} [Fintype n] [DecidableEq n] {i j : n}

/-- **`Δ'' = φ_γ⁻¹(Γ) · {±1}`** (`= φ_γ⁻¹(Γ ∩ H(γ)) · {±1}`, as `φ_γ` has image `H(γ)`). -/
def tfDelta (hij : i ≠ j) (Γ : Subgroup (SpecialLinearGroup n k))
    (γ : SpecialLinearGroup n k) (hγ : tau i j γ ≠ 0) :
    Subgroup (SpecialLinearGroup (Fin 2) k) where
  carrier := {g | phi hij γ hγ g ∈ Γ ∨ phi hij γ hγ (tfNegOne * g) ∈ Γ}
  mul_mem' := by
    intro a b ha hb
    have e1 : tfNegOne * (a * b) = (tfNegOne * a) * b := (mul_assoc _ _ _).symm
    have e2 : tfNegOne * (a * b) = a * (tfNegOne * b) := by
      rw [← mul_assoc, tfNegOne_mul_comm a, mul_assoc]
    have e3 : a * b = (tfNegOne * a) * (tfNegOne * b) := by
      symm
      rw [mul_assoc, ← mul_assoc a, ← tfNegOne_mul_comm a, mul_assoc, ← mul_assoc,
        tfNegOne_mul_self, one_mul]
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact Or.inl (by rw [map_mul]; exact Γ.mul_mem ha hb)
    · exact Or.inr (by rw [e2, map_mul]; exact Γ.mul_mem ha hb)
    · exact Or.inr (by rw [e1, map_mul]; exact Γ.mul_mem ha hb)
    · exact Or.inl (by rw [e3, map_mul]; exact Γ.mul_mem ha hb)
  one_mem' := Or.inl (by rw [map_one]; exact Γ.one_mem)
  inv_mem' := by
    intro a ha
    have e : tfNegOne * a⁻¹ = (tfNegOne * a)⁻¹ := by
      rw [_root_.mul_inv_rev, tfNegOne_mul_comm]
      congr 1
      rw [eq_comm, inv_eq_iff_mul_eq_one, tfNegOne_mul_self]
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rcases ha with ha | ha
    · exact Or.inl (by rw [map_inv]; exact Γ.inv_mem ha)
    · exact Or.inr (by rw [e, map_inv]; exact Γ.inv_mem ha)

section Delta

variable (hij : i ≠ j) {Γ : Subgroup (SpecialLinearGroup n k)} {γ : SpecialLinearGroup n k}
  (hγ : tau i j γ ≠ 0)
include hij hγ

theorem mem_tfDelta_iff (g : SpecialLinearGroup (Fin 2) k) :
    g ∈ tfDelta hij Γ γ hγ ↔ phi hij γ hγ g ∈ Γ ∨ phi hij γ hγ (tfNegOne * g) ∈ Γ :=
  Iff.rfl

theorem negOne_mem_tfDelta : tfNegOne ∈ tfDelta hij Γ γ hγ :=
  Or.inr (by rw [tfNegOne_mul_self, map_one]; exact Γ.one_mem)

theorem finite_tfDelta (hΓ : (Γ : Set (SpecialLinearGroup n k)).Finite) :
    (tfDelta hij Γ γ hγ : Set (SpecialLinearGroup (Fin 2) k)).Finite := by
  have h1 : (phi hij γ hγ ⁻¹' (Γ : Set _)).Finite :=
    hΓ.preimage (phi_injective hij hγ).injOn
  have hinj : Function.Injective (fun g => phi hij γ hγ (tfNegOne * g)) :=
    (phi_injective hij hγ).comp (mul_right_injective _)
  have h2 : ((fun g => phi hij γ hγ (tfNegOne * g)) ⁻¹' (Γ : Set _)).Finite :=
    hΓ.preimage hinj.injOn
  exact (h1.union h2).subset fun g hg => hg

variable {F : Subfield k} (hF : ∀ a : k, xEl hij a ∈ Γ ↔ a ∈ F)
include hF

theorem E12_mem_tfDelta {a : k} (ha : a ∈ F) : E12 a ∈ tfDelta hij Γ γ hγ :=
  Or.inl (by rw [phi_u]; exact (hF a).2 ha)

theorem E21_mem_tfDelta (hγΓ : γ ∈ Γ) {b : k} (hb : b ∈ F) :
    E21 (tau i j γ * b) ∈ tfDelta hij Γ γ hγ :=
  Or.inl (by rw [phi_l]; exact Γ.mul_mem (Γ.mul_mem hγΓ ((hF b).2 hb)) (Γ.inv_mem hγΓ))

/-- **`Δ'' ∩ U = u(F)`** (with the `{±1}` handling). -/
theorem mem_of_E12_mem_tfDelta {b : k} (hb : E12 b ∈ tfDelta hij Γ γ hγ) : b ∈ F := by
  rcases hb with hb | hb
  · rw [phi_u] at hb
    exact (hF b).1 hb
  · by_cases h2 : (2 : k) = 0
    · rw [tfNegOne_eq_one h2, one_mul, phi_u] at hb
      exact (hF b).1 hb
    · have hsq : (tfNegOne * E12 b) * (tfNegOne * E12 b) = E12 (b + b) := by
        rw [tf_E12_add, mul_assoc, ← mul_assoc (E12 b), ← tfNegOne_mul_comm, ← mul_assoc,
          ← mul_assoc, tfNegOne_mul_self, one_mul]
      have h := Γ.mul_mem hb hb
      rw [← map_mul, hsq, phi_u] at h
      have hbb : b + b ∈ F := (hF _).1 h
      have : b = (b + b) / 2 := by field_simp; ring
      rw [this]
      exact F.div_mem hbb (by rw [← one_add_one_eq_two]; exact F.add_mem F.one_mem F.one_mem)

/-- **`|Δ''| ≥ q_V²`**: `u(a) l(τ b)` determines `(a, b)`. -/
theorem sq_card_le_card_tfDelta (hΓ : (Γ : Set (SpecialLinearGroup n k)).Finite)
    (hγΓ : γ ∈ Γ) : Nat.card F ^ 2 ≤ Nat.card (tfDelta hij Γ γ hγ) := by
  have : Finite (tfDelta hij Γ γ hγ) := (finite_tfDelta hij hγ hΓ).to_subtype
  let f : F × F → tfDelta hij Γ γ hγ := fun p =>
    ⟨E12 (p.1 : k) * E21 (tau i j γ * p.2),
      (tfDelta hij Γ γ hγ).mul_mem (E12_mem_tfDelta hij hγ hF p.1.2)
        (E21_mem_tfDelta hij hγ hF hγΓ p.2.2)⟩
  have hf : Function.Injective f := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have h' := congrArg (fun g : tfDelta hij Γ γ hγ =>
      ((g : SpecialLinearGroup (Fin 2) k) : Matrix (Fin 2) (Fin 2) k)) h
    have h01 := congrFun (congrFun h' 0) 1
    have h10 := congrFun (congrFun h' 1) 0
    simp only [f, tf_E12_E21_apply01, tf_E12_E21_apply10] at h01 h10
    have hb : (b : k) = b' := mul_left_cancel₀ hγ h10
    exact Prod.ext (Subtype.ext h01) (Subtype.ext hb)
  have := Nat.card_le_card_of_injective f hf
  rwa [Nat.card_prod, ← sq] at this

/-- **`Δ''` is `AdIrred`**: conjugation by `u(1), u(a₂)` and `l(τ), l(τ a₂)`, `a₂ ∈ F ∖ {0, 1}`
(Vandermonde, `BDH.bracket_mem_and_smul_single_mem`), then the core lemma. -/
theorem adIrred_tfDelta (hγΓ : γ ∈ Γ) {a₂ : k} (ha₂ : a₂ ∈ F) (ha₂0 : a₂ ≠ 0) (ha₂1 : a₂ ≠ 1) :
    BDH.AdIrred (tfDelta hij Γ γ hγ : Set (SpecialLinearGroup (Fin 2) k)) := by
  intro W hW
  have hconj : ∀ g ∈ (tfDelta hij Γ γ hγ : Set (SpecialLinearGroup (Fin 2) k)),
      ∀ {a b : Fin 2}, a ≠ b → ∀ {t : k},
      (g : Matrix (Fin 2) (Fin 2) k) = 1 + t • single a b (1 : k) →
      ∀ Z ∈ W, (1 + t • single a b (1 : k)) * Z * (1 - t • single a b (1 : k)) ∈ W := by
    intro g hg a b hab t hgt Z hZ
    have := hW g hg Z hZ
    rwa [hgt, BDH.coe_inv_eq_one_sub_smul_single hab hgt] at this
  refine BDH.scalar_or_traceZero_le_of_core (by simp) W ?_
  intro a b hab Z hZ
  have hcases : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
    fin_cases a <;> fin_cases b <;> simp_all
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine BDH.bracket_mem_and_smul_single_mem one_ne_zero ha₂0 (Ne.symm ha₂1) W 0 1 ?_ hZ
    intro t ht
    have htF : t ∈ F := by
      rcases ht with rfl | rfl
      · exact F.one_mem
      · exact ha₂
    exact hconj _ (E12_mem_tfDelta hij hγ hF htF) hab (tf_E12_coe t)
  · have hτ2 : tau i j γ * a₂ ≠ 0 := mul_ne_zero hγ ha₂0
    have hne : tau i j γ ≠ tau i j γ * a₂ := by
      intro h
      apply ha₂1
      exact (mul_left_cancel₀ hγ (h.symm.trans (mul_one _).symm))
    refine BDH.bracket_mem_and_smul_single_mem hγ hτ2 hne W 1 0 ?_ hZ
    intro t ht
    obtain ⟨s, hs, rfl⟩ : ∃ s ∈ F, t = tau i j γ * s := by
      rcases ht with rfl | rfl
      · exact ⟨1, F.one_mem, (mul_one _).symm⟩
      · exact ⟨a₂, ha₂, rfl⟩
    exact hconj _ (E21_mem_tfDelta hij hγ hF hγΓ hs) hab (tf_E21_coe _)

end Delta

/-! ### Consequences of Theorem A1 -/

section A1

variable {Δ : Subgroup (SpecialLinearGroup (Fin 2) k)} {c : SpecialLinearGroup (Fin 2) k}
  {F' : Subfield k}

theorem tf_trace_conj (g : SpecialLinearGroup (Fin 2) k) :
    trace ((c⁻¹ * g * c : SpecialLinearGroup (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) =
      trace (g : Matrix (Fin 2) (Fin 2) k) := by
  have hc : (c : Matrix (Fin 2) (Fin 2) k) * ((c⁻¹ : SpecialLinearGroup (Fin 2) k) :
      Matrix (Fin 2) (Fin 2) k) = 1 := congrArg Subtype.val (mul_inv_cancel c)
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_cycle,
    hc, Matrix.one_mul]

theorem tf_trace_mem (g₀ : Matrix (Fin 2) (Fin 2) k) (h : ∀ a b, g₀ a b ∈ F') :
    trace g₀ ∈ F' := by
  rw [Matrix.trace_fin_two]
  exact F'.add_mem (h 0 0) (h 1 1)

theorem tf_det_mem (g₀ : Matrix (Fin 2) (Fin 2) k) (h : ∀ a b, g₀ a b ∈ F') :
    g₀.det ∈ F' := by
  rw [Matrix.det_fin_two]
  exact F'.sub_mem (F'.mul_mem (h 0 0) (h 1 1)) (F'.mul_mem (h 0 1) (h 1 0))

/-- On `c (k^* GL_2(F') ∩ SL_2) c⁻¹`, `tr² = tr²/det` takes values in `F'`. -/
theorem tf_sq_trace_mem
    (hup : ∀ g ∈ Δ, ∃ (μ : k) (g₀ : Matrix (Fin 2) (Fin 2) k), (∀ a b, g₀ a b ∈ F') ∧
      g₀.det ≠ 0 ∧
      ((c⁻¹ * g * c : SpecialLinearGroup (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) = μ • g₀)
    {g : SpecialLinearGroup (Fin 2) k} (hg : g ∈ Δ) :
    trace (g : Matrix (Fin 2) (Fin 2) k) ^ 2 ∈ F' := by
  obtain ⟨μ, g₀, hg₀, hdet, he⟩ := hup g hg
  have hd : μ ^ 2 * g₀.det = 1 := by
    have := (c⁻¹ * g * c : SpecialLinearGroup (Fin 2) k).2
    rw [he, Matrix.det_smul, Fintype.card_fin] at this
    exact this
  have ht : trace (g : Matrix (Fin 2) (Fin 2) k) = μ * trace g₀ := by
    rw [← tf_trace_conj (c := c), he, Matrix.trace_smul, smul_eq_mul]
  have : trace (g : Matrix (Fin 2) (Fin 2) k) ^ 2 = trace g₀ ^ 2 / g₀.det := by
    rw [ht, eq_div_iff hdet, mul_pow, mul_comm (μ ^ 2), mul_assoc, hd, mul_one]
  rw [this]
  exact F'.div_mem (F'.pow_mem (tf_trace_mem g₀ hg₀) 2) (tf_det_mem g₀ hg₀)

/-- **`F' ⊆ F`**, from `u(1) ∈ Δ`, both inclusions of Theorem A1, and `Δ ∩ U ⊆ u(F)`. -/
theorem tf_subfield_le {F : Subfield k} [Finite F']
    (hlow : ∀ g : SpecialLinearGroup (Fin 2) k,
      (∀ a b, (g : Matrix (Fin 2) (Fin 2) k) a b ∈ F') → c * g * c⁻¹ ∈ Δ)
    (hup : ∀ g ∈ Δ, ∃ (μ : k) (g₀ : Matrix (Fin 2) (Fin 2) k), (∀ a b, g₀ a b ∈ F') ∧
      g₀.det ≠ 0 ∧
      ((c⁻¹ * g * c : SpecialLinearGroup (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) = μ • g₀)
    (hu1 : E12 1 ∈ Δ) (hU : ∀ b : k, E12 b ∈ Δ → b ∈ F) {b : k} (hb : b ∈ F') : b ∈ F := by
  set S : Matrix (Fin 2) (Fin 2) k := ((c⁻¹ : SpecialLinearGroup (Fin 2) k) :
    Matrix (Fin 2) (Fin 2) k) * single 0 1 (1 : k) * (c : Matrix (Fin 2) (Fin 2) k) with hS
  have hci : ((c⁻¹ : SpecialLinearGroup (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) *
      (c : Matrix (Fin 2) (Fin 2) k) = 1 := congrArg Subtype.val (inv_mul_cancel c)
  have hconj : ∀ t : k, ((c⁻¹ * E12 t * c : SpecialLinearGroup (Fin 2) k) :
      Matrix (Fin 2) (Fin 2) k) = 1 + t • S := by
    intro t
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, tf_E12_coe,
      Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_one, hci, hS, Matrix.mul_smul, Matrix.smul_mul]
  obtain ⟨μ, g₀, hg₀, hdet, he⟩ := hup _ hu1
  -- `μ ∈ F'`.
  have hd : μ ^ 2 * g₀.det = 1 := by
    have := (c⁻¹ * E12 1 * c : SpecialLinearGroup (Fin 2) k).2
    rw [he, Matrix.det_smul, Fintype.card_fin] at this
    exact this
  have hμ : μ ∈ F' := by
    by_cases h2 : (2 : k) = 0
    · apply tf_mem_of_sq_mem F' h2
      have : μ ^ 2 = (g₀.det)⁻¹ := eq_inv_of_mul_eq_one_left hd
      rw [this]
      exact F'.inv_mem (tf_det_mem g₀ hg₀)
    · have ht : μ * trace g₀ = 2 := by
        have h := tf_trace_conj (c := c) (E12 (1 : k))
        rw [he, Matrix.trace_smul, smul_eq_mul, tf_E12_coe, trace_add, trace_one, trace_smul,
          trace_single_eq_of_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1)] at h
        rw [h]
        simp
      have htr : trace g₀ ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at ht
        exact h2 ht.symm
      have : μ = 2 / trace g₀ := by rw [eq_div_iff htr, ht]
      rw [this]
      have h2F : (2 : k) ∈ F' := by
        rw [← one_add_one_eq_two]; exact F'.add_mem F'.one_mem F'.one_mem
      exact F'.div_mem h2F (tf_trace_mem g₀ hg₀)
  -- `S = μ g₀ − 1` has entries in `F'`.
  have hSF : ∀ x y, S x y ∈ F' := by
    have hS1 : S = μ • g₀ - 1 := by
      rw [← he, hconj, one_smul, add_sub_cancel_left]
    intro x y
    rw [hS1, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    refine F'.sub_mem (F'.mul_mem hμ (hg₀ x y)) ?_
    rw [Matrix.one_apply]
    split_ifs
    · exact F'.one_mem
    · exact F'.zero_mem
  -- `c⁻¹ u(b) c ∈ SL_2(F')`, so `u(b) ∈ Δ`.
  have hmem := hlow (c⁻¹ * E12 b * c) (by
    intro x y
    rw [hconj, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    refine F'.add_mem ?_ (F'.mul_mem hb (hSF x y))
    split_ifs
    · exact F'.one_mem
    · exact F'.zero_mem)
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_assoc, mul_inv_cancel,
    mul_one] at hmem
  exact hU b hmem

end A1

/-! ### The trace field -/

/-- **`τ(Γ) ⊆ F_V`.** Let `Γ ≤ SL_n(k)` be finite, `F ⊆ k` a subfield with `|F| ≥ 3` and `Γ ∩ V =
x(F)` (L8.5), and assume Theorem A1 (`TfThmA1 k K₂`) with `q_V² = |F|² > K₂` (R7). Then `τ(γ)
∈ F` for every `γ ∈ Γ`. -/
theorem tau_mem_of_tfThmA1 (hij : i ≠ j) (Γ : Subgroup (SpecialLinearGroup n k))
    (hΓ : (Γ : Set (SpecialLinearGroup n k)).Finite) (F : Subfield k)
    (hF : ∀ a : k, xEl hij a ∈ Γ ↔ a ∈ F) (hF3 : 3 ≤ Nat.card F) (K₂ : ℕ)
    (hK : K₂ < Nat.card F ^ 2) (hA1 : TfThmA1 k K₂) :
    ∀ γ ∈ Γ, tau i j γ ∈ F := by
  intro γ hγΓ
  by_cases hγ : tau i j γ = 0
  · rw [hγ]; exact F.zero_mem
  -- `F` is finite.
  have hFfin : Finite F := by
    have : Finite Γ := hΓ.to_subtype
    refine Finite.of_injective (fun a : F => (⟨xEl hij (a : k), (hF a).2 a.2⟩ : Γ)) ?_
    intro a b h
    have h' := congrArg (fun g : Γ => ((g : SpecialLinearGroup n k) : Matrix n n k) i j) h
    simpa [xEl_coe, single_apply, hij] using h'
  -- `a₂ ∈ F ∖ {0, 1}`.
  obtain ⟨a₂, ha₂, ha₂0, ha₂1⟩ : ∃ a₂ ∈ F, a₂ ≠ 0 ∧ a₂ ≠ 1 := by
    classical
    by_contra hc
    push Not at hc
    have hinj : Function.Injective (fun a : F => decide ((a : k) = 0)) := by
      intro a b h
      apply Subtype.ext
      by_cases ha : (a : k) = 0 <;> by_cases hb : (b : k) = 0
      · rw [ha, hb]
      · simp [ha, hb] at h
      · simp [ha, hb] at h
      · rw [hc a a.2 ha, hc b b.2 hb]
    have := Nat.card_le_card_of_injective _ hinj
    simp at this
    omega
  set Δ := tfDelta hij Γ γ hγ
  have hfin := finite_tfDelta hij hγ hΓ
  have hneg : ∃ g ∈ Δ, (g : Matrix (Fin 2) (Fin 2) k) = -1 :=
    ⟨tfNegOne, negOne_mem_tfDelta hij hγ, rfl⟩
  have hirr := adIrred_tfDelta hij hγ hF hγΓ ha₂ ha₂0 ha₂1
  have hcard : K₂ < Nat.card Δ := hK.trans_le (sq_card_le_card_tfDelta hij hγ hF hΓ hγΓ)
  obtain ⟨c, F', hF'fin, -, hlow, hup⟩ := hA1 Δ hfin hneg hirr hcard
  have := hF'fin
  have hle : ∀ b ∈ F', b ∈ F := fun b hb =>
    tf_subfield_le hlow hup (E12_mem_tfDelta hij hγ hF F.one_mem)
      (fun b hb => mem_of_E12_mem_tfDelta hij hγ hF hb) hb
  -- `(2 ± τ)² ∈ F`.
  have hsq : ∀ a ∈ F, (2 + a * tau i j γ) ^ 2 ∈ F := by
    intro a ha
    have hg : E12 a * E21 (tau i j γ * 1) ∈ Δ :=
      Δ.mul_mem (E12_mem_tfDelta hij hγ hF ha) (E21_mem_tfDelta hij hγ hF hγΓ F.one_mem)
    have := tf_sq_trace_mem hup hg
    rw [tf_trace_E12_E21, mul_one] at this
    exact hle _ this
  have hp := hsq 1 F.one_mem
  by_cases h2 : (2 : k) = 0
  · rw [h2, zero_add, one_mul] at hp
    exact tf_mem_of_sq_mem F h2 hp
  · have hm := hsq (-1) (F.neg_mem F.one_mem)
    have h8 : 8 * tau i j γ ∈ F := by
      have := F.sub_mem hp hm
      have e : (2 + 1 * tau i j γ) ^ 2 - (2 + -1 * tau i j γ) ^ 2 = 8 * tau i j γ := by ring
      rwa [e] at this
    have h8ne : (8 : k) ≠ 0 := by
      have : (8 : k) = 2 * 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero (mul_ne_zero h2 h2) h2
    have h8F : (8 : k) ∈ F := by
      have : (8 : k) = ((8 : ℕ) : k) := by norm_num
      rw [this]
      exact natCast_mem F 8
    have : tau i j γ = 8 * tau i j γ / 8 := by field_simp
    rw [this]
    exact F.div_mem h8 h8F

end TraceField

end Cited.BajpaiDona
