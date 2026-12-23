import DiameterSLn.External.Halasi.Block

/-!
# Bajpai–Dona, type A: Theorem A1 (the orbit argument on `P¹`)

Let `k` be a field, `Δ ≤ SL_2(k)` finite, `F' ⊆ k` a subfield, `u(t) = E12 t`, `l(t) = E21 t`,
`B = rk1Borel k` the upper triangular subgroup. Assume
* `hU : u(t) ∈ Δ ↔ t ∈ F'` (`Δ ∩ U = u(F')`);
* `hB`: every `g ∈ Δ ∩ B` is `u(t) d` with `d ∈ Δ` diagonal (`Δ ∩ B = (Δ∩U)(Δ∩T)`);
* `hnotB : Δ ⊄ B`;
* `hcount : 2 |Δ| < |Δ ∩ B|²` (this is `|Δ·∞| = |Δ|/|Δ∩B| < |Δ∩B|/2`, step 3; R6 delivers it).

Then (`rk1_thmA1`) `SL_2(F') ⊆ Δ ⊆ k^* GL_2(F')`; the upper inclusion is stated as: every
`g ∈ Δ` has a `λ ≠ 0` with `λ⁻¹ g ∈ Mat_2(F')`.

The proof follows steps 1–6, with the action on `P¹(k)` written in matrix terms
(`g·∞ = g₀₀/g₁₀`, `∞` if `g₁₀ = 0`):
* `rk1_borel_shape`, `rk1_diag_sq_mem` (steps 1–2 input): `g ∈ Δ ∩ B` is
  `[[s, t s⁻¹], [0, s⁻¹]]` with `t, s² ∈ F'`.
* `rk1_stab_pm_one` (step 2): if `g·∞ ∉ F'`, then `h ∈ Δ ∩ B` with `g⁻¹ h g ∈ B` is `±1`.
* `rk1_orbit_mem` (step 3): `g·∞ ∈ F'` whenever `g ∈ Δ ∖ B`, by counting the fibres of
  `(h₁, h₂) ↦ h₁ g h₂` on `(Δ∩B)²` (each has at most `2` elements).
* `rk1_upper` (step 5): the scalar is `g₁₀` (or `g₀₀` if `g ∈ B`); instead of matching
  `g` on `∞, 0, 1` we use `g·∞, g⁻¹·∞, (g u(1) g⁻¹)·∞ ∈ F'`.
* `rk1_lower_E21`, `rk1_lower` (steps 4 and 6): `l(F') ⊆ Δ` by conjugating `u(F')` with
  `u(-g·∞) g`, then `SL_2(F') ⊆ ⟨u(F'), l(F')⟩` by the explicit Bruhat formula.

Neither `k` algebraically closed, nor `F'` finite, nor `|F'| ≥ 4`, nor `-1 ∈ Δ` is needed.
-/

open Matrix Matrix.SpecialLinearGroup
open Cited.Halasi (E12 E21)

namespace Cited.BajpaiDona

variable {k : Type*} [Field k]

/-- The upper triangular subgroup `B ≤ SL_2(k)`, the stabiliser of `∞ ∈ P¹(k)`. -/
def rk1Borel (k : Type*) [Field k] : Subgroup (SpecialLinearGroup (Fin 2) k) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) k) 1 0 = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, coe_mul, mul_apply, Fin.sum_univ_two] at *
    have : (a : Matrix (Fin 2) (Fin 2) k) 1 1 * (b : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := by
      rw [hb, mul_zero]
    rw [ha, zero_mul, zero_add, this]
  one_mem' := by simp
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, coe_inv, adjugate_fin_two] at *
    simp [ha]

theorem rk1_mem_borel {g : SpecialLinearGroup (Fin 2) k} :
    g ∈ rk1Borel k ↔ (g : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := Iff.rfl

theorem rk1_E12_coe (t : k) : (E12 t : Matrix (Fin 2) (Fin 2) k) = !![1, t; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [E12, transvection_coe, one_apply]

theorem rk1_E21_coe (t : k) : (E21 t : Matrix (Fin 2) (Fin 2) k) = !![1, 0; t, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [E21, transvection_coe, one_apply]

theorem rk1_det (g : SpecialLinearGroup (Fin 2) k) :
    (g : Matrix (Fin 2) (Fin 2) k) 0 0 * (g : Matrix (Fin 2) (Fin 2) k) 1 1 -
      (g : Matrix (Fin 2) (Fin 2) k) 0 1 * (g : Matrix (Fin 2) (Fin 2) k) 1 0 = 1 := by
  rw [← det_fin_two]; exact g.2

theorem rk1_inv_coe (g : SpecialLinearGroup (Fin 2) k) :
    ((g⁻¹ : SpecialLinearGroup (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) =
      !![(g : Matrix (Fin 2) (Fin 2) k) 1 1, -(g : Matrix (Fin 2) (Fin 2) k) 0 1;
        -(g : Matrix (Fin 2) (Fin 2) k) 1 0, (g : Matrix (Fin 2) (Fin 2) k) 0 0] := by
  rw [coe_inv, adjugate_fin_two]

/-- Entries of `g u(t) g⁻¹`. -/
theorem rk1_conj_E12 (g : SpecialLinearGroup (Fin 2) k) (t : k) :
    ((g * E12 t * g⁻¹ : SpecialLinearGroup (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) =
      !![1 - t * (g : Matrix (Fin 2) (Fin 2) k) 0 0 * (g : Matrix (Fin 2) (Fin 2) k) 1 0,
          t * (g : Matrix (Fin 2) (Fin 2) k) 0 0 ^ 2;
        -(t * (g : Matrix (Fin 2) (Fin 2) k) 1 0 ^ 2),
          1 + t * (g : Matrix (Fin 2) (Fin 2) k) 0 0 * (g : Matrix (Fin 2) (Fin 2) k) 1 0] := by
  have hd := rk1_det g
  rw [coe_mul, coe_mul, rk1_inv_coe, rk1_E12_coe, eta_fin_two (g : Matrix (Fin 2) (Fin 2) k)]
  simp only [mul_fin_two, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> first | ring1 | linear_combination hd

section Hyp

variable {Δ : Subgroup (SpecialLinearGroup (Fin 2) k)} {F' : Subfield k}

/-- Step 1 input: a diagonal `d ∈ Δ` has `d₀₀² ∈ F'`, since `d u(1) d⁻¹ = u(d₀₀²)`. -/
theorem rk1_diag_sq_mem (hU : ∀ t : k, E12 t ∈ Δ ↔ t ∈ F') {d : SpecialLinearGroup (Fin 2) k}
    (hd : d ∈ Δ) (h10 : (d : Matrix (Fin 2) (Fin 2) k) 1 0 = 0) :
    (d : Matrix (Fin 2) (Fin 2) k) 0 0 ^ 2 ∈ F' := by
  have hmem : d * E12 1 * d⁻¹ ∈ Δ := Δ.mul_mem (Δ.mul_mem hd ((hU 1).2 F'.one_mem)) (Δ.inv_mem hd)
  have heq : d * E12 1 * d⁻¹ = E12 ((d : Matrix (Fin 2) (Fin 2) k) 0 0 ^ 2) := by
    ext i j
    rw [rk1_conj_E12, rk1_E12_coe, h10]
    fin_cases i <;> fin_cases j <;> simp
  rw [heq] at hmem
  exact (hU _).1 hmem

/-- Steps 1–2 input: the shape of `g ∈ Δ ∩ B`: `g = [[s, t s⁻¹], [0, s⁻¹]]`, `t, s² ∈ F'`. -/
theorem rk1_borel_shape (hU : ∀ t : k, E12 t ∈ Δ ↔ t ∈ F')
    (hB : ∀ g ∈ Δ, g ∈ rk1Borel k → ∃ t : k, ∃ d ∈ Δ,
      (d : Matrix (Fin 2) (Fin 2) k) 0 1 = 0 ∧ (d : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 ∧
      g = E12 t * d)
    {g : SpecialLinearGroup (Fin 2) k} (hg : g ∈ Δ) (hgB : g ∈ rk1Borel k) :
    ∃ s t : k, s ≠ 0 ∧ t ∈ F' ∧ s ^ 2 ∈ F' ∧
      (g : Matrix (Fin 2) (Fin 2) k) = !![s, t * s⁻¹; 0, s⁻¹] := by
  obtain ⟨t, d, hd, h01, h10, rfl⟩ := hB g hg hgB
  have ht : t ∈ F' := (hU t).1 (by
    have := Δ.mul_mem hg (Δ.inv_mem hd)
    rwa [mul_inv_cancel_right] at this)
  have hdet := rk1_det d
  rw [h01, h10, mul_zero, sub_zero] at hdet
  have hs : (d : Matrix (Fin 2) (Fin 2) k) 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  have h11 : (d : Matrix (Fin 2) (Fin 2) k) 1 1 = ((d : Matrix (Fin 2) (Fin 2) k) 0 0)⁻¹ :=
    eq_inv_of_mul_eq_one_right hdet
  refine ⟨(d : Matrix (Fin 2) (Fin 2) k) 0 0, t, hs, ht, rk1_diag_sq_mem hU hd h10, ?_⟩
  rw [coe_mul, rk1_E12_coe, eta_fin_two (d : Matrix (Fin 2) (Fin 2) k), h01, h10, h11,
    mul_fin_two]
  simp

/-- Step 2: if `g·∞ = g₀₀/g₁₀ ∉ F'`, the stabiliser of `g·∞` in `Δ ∩ B` is in `{±1}`. -/
theorem rk1_stab_pm_one (hU : ∀ t : k, E12 t ∈ Δ ↔ t ∈ F')
    (hB : ∀ g ∈ Δ, g ∈ rk1Borel k → ∃ t : k, ∃ d ∈ Δ,
      (d : Matrix (Fin 2) (Fin 2) k) 0 1 = 0 ∧ (d : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 ∧
      g = E12 t * d)
    {g : SpecialLinearGroup (Fin 2) k} (hc : (g : Matrix (Fin 2) (Fin 2) k) 1 0 ≠ 0)
    (hz : (g : Matrix (Fin 2) (Fin 2) k) 0 0 / (g : Matrix (Fin 2) (Fin 2) k) 1 0 ∉ F')
    {h : SpecialLinearGroup (Fin 2) k} (hh : h ∈ Δ) (hhB : h ∈ rk1Borel k)
    (hgh : g⁻¹ * h * g ∈ rk1Borel k) : h = 1 ∨ h = -1 := by
  obtain ⟨s, t, hs, ht, hs2F, hhm⟩ := rk1_borel_shape hU hB hh hhB
  set a := (g : Matrix (Fin 2) (Fin 2) k) 0 0
  set c := (g : Matrix (Fin 2) (Fin 2) k) 1 0
  have key : c * (a * (s⁻¹ - s) - t * s⁻¹ * c) = 0 := by
    have := hgh
    rw [rk1_mem_borel, coe_mul, coe_mul, rk1_inv_coe, hhm,
      eta_fin_two (g : Matrix (Fin 2) (Fin 2) k)] at this
    simp only [mul_fin_two, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one] at this
    rw [← this]; ring
  have key' : a * (1 - s ^ 2) = t * c := by
    have := (mul_eq_zero.1 key).resolve_left hc
    field_simp at this
    linear_combination this
  have hs2 : s ^ 2 = 1 := by
    by_contra hs2
    apply hz
    have h1 : (1 : k) - s ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm hs2)
    have : a / c = t / (1 - s ^ 2) := by
      rw [div_eq_div_iff hc h1]; linear_combination key'
    rw [this]
    exact F'.div_mem ht (F'.sub_mem F'.one_mem hs2F)
  rw [hs2, sub_self, mul_zero] at key'
  have ht0 : t = 0 := ((mul_eq_zero.1 key'.symm).resolve_right hc)
  have hsinv : s⁻¹ = s := by
    exact inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hs2)
  rcases (mul_self_eq_one_iff (a := s)).mp (by rw [← sq]; exact hs2) with rfl | rfl
  · left; ext i j; rw [hhm, ht0]; fin_cases i <;> fin_cases j <;> simp
  · right; ext i j; rw [hhm, ht0, coe_neg]; fin_cases i <;> fin_cases j <;> simp

/-- Step 3, the count: if the stabiliser of `g·∞` in `H` has at most two elements, the map
`(h₁, h₂) ↦ h₁ g h₂` from `H × H` to `Δ` has fibres of size at most `2`, so `|H|² ≤ 2|Δ|`. -/
theorem rk1_card_sq_le {G : Type*} [Group G] {Δ H : Subgroup G} [Finite Δ] (hHΔ : H ≤ Δ)
    {g : G} (hg : g ∈ Δ) {z₁ z₂ : G} (hz : ∀ h ∈ H, g⁻¹ * h * g ∈ H → h = z₁ ∨ h = z₂) :
    Nat.card H ^ 2 ≤ 2 * Nat.card Δ := by
  classical
  have hΔf : (Δ : Set G).Finite := Set.toFinite _
  have hHf : (H : Set G).Finite := hΔf.subset hHΔ
  set sH := hHf.toFinset
  set sΔ := hΔf.toFinset
  set f : G × G → G := fun p => p.1 * g * p.2
  have hH : Nat.card H = sH.card := by
    rw [← Set.ncard_eq_toFinset_card _ hHf, ← Nat.card_coe_set_eq]; rfl
  have hΔ : Nat.card Δ = sΔ.card := by
    rw [← Set.ncard_eq_toFinset_card _ hΔf, ← Nat.card_coe_set_eq]; rfl
  have himg : (sH ×ˢ sH).image f ⊆ sΔ := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
    rw [Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hp
    rw [Set.Finite.mem_toFinset]
    exact Δ.mul_mem (Δ.mul_mem (hHΔ hp.1) hg) (hHΔ hp.2)
  have hfib : ∀ y ∈ (sH ×ˢ sH).image f, ((sH ×ˢ sH).filter fun p => f p = y).card ≤ 2 := by
    intro y hy
    obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.1 hy
    rw [Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hp₀
    have hsub : ((sH ×ˢ sH).filter fun p => f p = f p₀) ⊆
        {(p₀.1 * z₁, g⁻¹ * z₁⁻¹ * g * p₀.2), (p₀.1 * z₂, g⁻¹ * z₂⁻¹ * g * p₀.2)} := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset,
        Set.Finite.mem_toFinset] at hp
      obtain ⟨⟨hp1, hp2⟩, hpf⟩ := hp
      have hconj : g⁻¹ * (p₀.1⁻¹ * p.1) * g = p₀.2 * p.2⁻¹ := by
        simp only [f] at hpf
        rw [show p₀.2 = g⁻¹ * p₀.1⁻¹ * (p₀.1 * g * p₀.2) by group, ← hpf]; group
      have hmem : p₀.1⁻¹ * p.1 ∈ H := H.mul_mem (H.inv_mem hp₀.1) hp1
      have hmem' : g⁻¹ * (p₀.1⁻¹ * p.1) * g ∈ H := by
        rw [hconj]; exact H.mul_mem hp₀.2 (H.inv_mem hp2)
      have h2 : p.2 = g⁻¹ * (p₀.1⁻¹ * p.1)⁻¹ * g * p₀.2 := by
        rw [show g⁻¹ * (p₀.1⁻¹ * p.1)⁻¹ * g = (g⁻¹ * (p₀.1⁻¹ * p.1) * g)⁻¹ by group, hconj]
        group
      rcases hz _ hmem hmem' with h | h
      · rw [Finset.mem_insert]; left
        rw [h] at h2
        ext
        · rw [← h]; group
        · exact h2
      · rw [Finset.mem_insert, Finset.mem_singleton]; right
        rw [h] at h2
        ext
        · rw [← h]; group
        · exact h2
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  calc Nat.card H ^ 2 = (sH ×ˢ sH).card := by rw [Finset.card_product, hH, sq]
    _ ≤ 2 * ((sH ×ˢ sH).image f).card := Finset.card_le_mul_card_image _ _ hfib
    _ ≤ 2 * Nat.card Δ := by rw [hΔ]; exact Nat.mul_le_mul_left _ (Finset.card_le_card himg)

/-- Step 3: `Δ·∞ ⊆ P¹(F')`, i.e. `g₀₀/g₁₀ ∈ F'` for `g ∈ Δ ∖ B`. -/
theorem rk1_orbit_mem [Finite Δ] (hU : ∀ t : k, E12 t ∈ Δ ↔ t ∈ F')
    (hB : ∀ g ∈ Δ, g ∈ rk1Borel k → ∃ t : k, ∃ d ∈ Δ,
      (d : Matrix (Fin 2) (Fin 2) k) 0 1 = 0 ∧ (d : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 ∧
      g = E12 t * d)
    (hcount : 2 * Nat.card Δ < Nat.card ↥(Δ ⊓ rk1Borel k) ^ 2)
    {g : SpecialLinearGroup (Fin 2) k} (hg : g ∈ Δ) (hc : (g : Matrix (Fin 2) (Fin 2) k) 1 0 ≠ 0) :
    (g : Matrix (Fin 2) (Fin 2) k) 0 0 / (g : Matrix (Fin 2) (Fin 2) k) 1 0 ∈ F' := by
  by_contra hz
  have := rk1_card_sq_le (Δ := Δ) (H := Δ ⊓ rk1Borel k) inf_le_left hg (z₁ := 1) (z₂ := -1)
    (fun h hh hgh => rk1_stab_pm_one hU hB hc hz (Subgroup.mem_inf.1 hh).1
      (Subgroup.mem_inf.1 hh).2 (Subgroup.mem_inf.1 hgh).2)
  omega

/-- From `Δ·∞ ⊆ P¹(F')`: for `g ∈ Δ ∖ B`, `g·∞ = a/c`, `g⁻¹·∞ = -d/c` and
`(g u(1) g⁻¹)·∞ = a/c - 1/c²` lie in `F'`, so `a/c, d/c, 1/c² ∈ F'`. -/
theorem rk1_entries_mem
    (hP : ∀ g ∈ Δ, (g : Matrix (Fin 2) (Fin 2) k) 1 0 ≠ 0 →
      (g : Matrix (Fin 2) (Fin 2) k) 0 0 / (g : Matrix (Fin 2) (Fin 2) k) 1 0 ∈ F')
    (hU : ∀ t : k, E12 t ∈ Δ ↔ t ∈ F')
    {g : SpecialLinearGroup (Fin 2) k} (hg : g ∈ Δ) (hc : (g : Matrix (Fin 2) (Fin 2) k) 1 0 ≠ 0) :
    (g : Matrix (Fin 2) (Fin 2) k) 0 0 / (g : Matrix (Fin 2) (Fin 2) k) 1 0 ∈ F' ∧
    (g : Matrix (Fin 2) (Fin 2) k) 1 1 / (g : Matrix (Fin 2) (Fin 2) k) 1 0 ∈ F' ∧
    ((g : Matrix (Fin 2) (Fin 2) k) 1 0 ^ 2)⁻¹ ∈ F' := by
  set a := (g : Matrix (Fin 2) (Fin 2) k) 0 0
  set c := (g : Matrix (Fin 2) (Fin 2) k) 1 0
  have hac := hP g hg hc
  refine ⟨hac, ?_, ?_⟩
  · have h := hP g⁻¹ (Δ.inv_mem hg) (by rw [rk1_inv_coe]; simpa using hc)
    rw [rk1_inv_coe] at h
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one] at h
    have := F'.neg_mem h
    rwa [div_neg, neg_neg] at this
  · have hmem : g * E12 1 * g⁻¹ ∈ Δ :=
      Δ.mul_mem (Δ.mul_mem hg ((hU 1).2 F'.one_mem)) (Δ.inv_mem hg)
    have h := hP _ hmem (by rw [rk1_conj_E12]; simpa using hc)
    rw [rk1_conj_E12] at h
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one] at h
    have heq : (c ^ 2)⁻¹ = a / c - (1 - 1 * a * c) / -(1 * c ^ 2) := by
      field_simp; ring
    rw [heq]
    exact F'.sub_mem hac h

/-- Step 5 (upper inclusion): `Δ ⊆ k^* GL_2(F')`. -/
theorem rk1_upper (hU : ∀ t : k, E12 t ∈ Δ ↔ t ∈ F')
    (hB : ∀ g ∈ Δ, g ∈ rk1Borel k → ∃ t : k, ∃ d ∈ Δ,
      (d : Matrix (Fin 2) (Fin 2) k) 0 1 = 0 ∧ (d : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 ∧
      g = E12 t * d)
    (hP : ∀ g ∈ Δ, (g : Matrix (Fin 2) (Fin 2) k) 1 0 ≠ 0 →
      (g : Matrix (Fin 2) (Fin 2) k) 0 0 / (g : Matrix (Fin 2) (Fin 2) k) 1 0 ∈ F')
    {g : SpecialLinearGroup (Fin 2) k} (hg : g ∈ Δ) :
    ∃ μ : k, μ ≠ 0 ∧ ∀ i j, μ⁻¹ * (g : Matrix (Fin 2) (Fin 2) k) i j ∈ F' := by
  by_cases hc : (g : Matrix (Fin 2) (Fin 2) k) 1 0 = 0
  · obtain ⟨s, t, hs, ht, hs2, hgm⟩ := rk1_borel_shape hU hB hg hc
    refine ⟨s, hs, fun i j => ?_⟩
    rw [hgm]
    fin_cases i <;> fin_cases j
    · simp [hs, F'.one_mem]
    · convert F'.div_mem ht hs2 using 1; simp; field_simp
    · simp [F'.zero_mem]
    · convert F'.div_mem F'.one_mem hs2 using 1; simp; field_simp
  · obtain ⟨had, hdd, hcc⟩ := rk1_entries_mem hP hU hg hc
    have hd := rk1_det g
    refine ⟨_, hc, fun i j => ?_⟩
    fin_cases i <;> fin_cases j
    · simpa [div_eq_inv_mul] using had
    · have heq : ((g : Matrix (Fin 2) (Fin 2) k) 1 0)⁻¹ * (g : Matrix (Fin 2) (Fin 2) k) 0 1 =
          (g : Matrix (Fin 2) (Fin 2) k) 0 0 / (g : Matrix (Fin 2) (Fin 2) k) 1 0 *
          ((g : Matrix (Fin 2) (Fin 2) k) 1 1 / (g : Matrix (Fin 2) (Fin 2) k) 1 0) -
          ((g : Matrix (Fin 2) (Fin 2) k) 1 0 ^ 2)⁻¹ := by
        field_simp; linear_combination -hd
      simpa [heq] using F'.sub_mem (F'.mul_mem had hdd) hcc
    · simp [hc, F'.one_mem]
    · simpa [div_eq_inv_mul] using hdd

/-- Steps 4 and 6, first half: `l(F') ⊆ Δ`, by conjugating `u(F')` with `u(-g·∞) g`. -/
theorem rk1_lower_E21 (hU : ∀ t : k, E12 t ∈ Δ ↔ t ∈ F')
    (hP : ∀ g ∈ Δ, (g : Matrix (Fin 2) (Fin 2) k) 1 0 ≠ 0 →
      (g : Matrix (Fin 2) (Fin 2) k) 0 0 / (g : Matrix (Fin 2) (Fin 2) k) 1 0 ∈ F')
    (hnotB : ¬ Δ ≤ rk1Borel k) {t : k} (ht : t ∈ F') : E21 t ∈ Δ := by
  obtain ⟨g, hg, hc⟩ := Set.not_subset.1 hnotB
  rw [SetLike.mem_coe, rk1_mem_borel] at hc
  obtain ⟨hac, -, hcc⟩ := rk1_entries_mem hP hU hg hc
  set a := (g : Matrix (Fin 2) (Fin 2) k) 0 0
  set c := (g : Matrix (Fin 2) (Fin 2) k) 1 0
  set g' := E12 (-(a / c)) * g
  have hg' : g' ∈ Δ := Δ.mul_mem ((hU _).2 (F'.neg_mem hac)) hg
  have h00 : (g' : Matrix (Fin 2) (Fin 2) k) 0 0 = 0 := by
    simp only [g', coe_mul, rk1_E12_coe, mul_apply, Fin.sum_univ_two]
    simp [a, c, hc]
  have h10 : (g' : Matrix (Fin 2) (Fin 2) k) 1 0 = c := by
    simp only [g', coe_mul, rk1_E12_coe, mul_apply, Fin.sum_univ_two]
    simp [c]
  have heq : E21 t = g' * E12 (-(t * (c ^ 2)⁻¹)) * g'⁻¹ := by
    ext i j
    rw [rk1_conj_E12, rk1_E21_coe, h00, h10]
    fin_cases i <;> fin_cases j <;> simp
    field_simp
  rw [heq]
  exact Δ.mul_mem (Δ.mul_mem hg' ((hU _).2 (F'.neg_mem (F'.mul_mem ht hcc)))) (Δ.inv_mem hg')

/-- Step 6, second half: `SL_2(F') = ⟨u(F'), l(F')⟩`, by the explicit Bruhat formula
`g = u((a-1)/c) l(c) u((d-1)/c)` for `c ≠ 0`, and `g = (g l(1)) l(1)⁻¹` for `c = 0`. -/
theorem rk1_lower (hU : ∀ t : k, E12 t ∈ Δ ↔ t ∈ F') (hL : ∀ t ∈ F', E21 t ∈ Δ)
    {g : SpecialLinearGroup (Fin 2) k} (hF : ∀ i j, (g : Matrix (Fin 2) (Fin 2) k) i j ∈ F') :
    g ∈ Δ := by
  have key : ∀ g : SpecialLinearGroup (Fin 2) k, (∀ i j, (g : Matrix (Fin 2) (Fin 2) k) i j ∈ F') →
      (g : Matrix (Fin 2) (Fin 2) k) 1 0 ≠ 0 → g ∈ Δ := by
    intro g hF hc
    have hd := rk1_det g
    have heq : g = E12 (((g : Matrix (Fin 2) (Fin 2) k) 0 0 - 1) /
        (g : Matrix (Fin 2) (Fin 2) k) 1 0) * E21 ((g : Matrix (Fin 2) (Fin 2) k) 1 0) *
        E12 (((g : Matrix (Fin 2) (Fin 2) k) 1 1 - 1) / (g : Matrix (Fin 2) (Fin 2) k) 1 0) := by
      ext i j
      simp only [coe_mul, rk1_E12_coe, rk1_E21_coe, mul_fin_two]
      fin_cases i <;> fin_cases j <;> simp <;> field_simp <;>
        first | ring1 | linear_combination hd | linear_combination -hd
    rw [heq]
    exact Δ.mul_mem (Δ.mul_mem ((hU _).2 (F'.div_mem (F'.sub_mem (hF 0 0) F'.one_mem) (hF 1 0)))
      (hL _ (hF 1 0))) ((hU _).2 (F'.div_mem (F'.sub_mem (hF 1 1) F'.one_mem) (hF 1 0)))
  by_cases hc : (g : Matrix (Fin 2) (Fin 2) k) 1 0 = 0
  · have hd := rk1_det g
    rw [hc, mul_zero, sub_zero] at hd
    have hmem : g * E21 1 ∈ Δ := by
      apply key
      · intro i j
        simp only [coe_mul, rk1_E21_coe, mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp
        · exact F'.add_mem (hF 0 0) (hF 0 1)
        · exact hF 0 1
        · exact F'.add_mem (hF 1 0) (hF 1 1)
        · exact hF 1 1
      · simp only [coe_mul, rk1_E21_coe, mul_apply, Fin.sum_univ_two]
        simp [hc]
        exact right_ne_zero_of_mul_eq_one hd
    have := Δ.mul_mem hmem (Δ.inv_mem (hL 1 F'.one_mem))
    rwa [mul_inv_cancel_right] at this
  · exact key g hF hc

/-- **Theorem A1** (§4 Part A1T), post-L8 form. Let `Δ ≤ SL_2(k)` be finite and `F' ⊆ k` a
subfield with `Δ ∩ U = u(F')` (`hU`), `Δ ∩ B = (Δ ∩ U)(Δ ∩ T)` (`hB`), `Δ ⊄ B` (`hnotB`) and
`2|Δ| < |Δ ∩ B|²` (`hcount`; equivalently `|Δ·∞| < |Δ ∩ B|/2`). Then `SL_2(F') ⊆ Δ ⊆ k^*
GL_2(F') ∩ SL_2(k)`. -/
theorem rk1_thmA1 [Finite Δ] (hU : ∀ t : k, E12 t ∈ Δ ↔ t ∈ F')
    (hB : ∀ g ∈ Δ, g ∈ rk1Borel k → ∃ t : k, ∃ d ∈ Δ,
      (d : Matrix (Fin 2) (Fin 2) k) 0 1 = 0 ∧ (d : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 ∧
      g = E12 t * d)
    (hnotB : ¬ Δ ≤ rk1Borel k)
    (hcount : 2 * Nat.card Δ < Nat.card ↥(Δ ⊓ rk1Borel k) ^ 2) :
    (∀ g : SpecialLinearGroup (Fin 2) k,
        (∀ i j, (g : Matrix (Fin 2) (Fin 2) k) i j ∈ F') → g ∈ Δ) ∧
    (∀ g ∈ Δ, ∃ μ : k, μ ≠ 0 ∧ ∀ i j, μ⁻¹ * (g : Matrix (Fin 2) (Fin 2) k) i j ∈ F') := by
  have hP := fun g hg hc => rk1_orbit_mem (F' := F') hU hB hcount (g := g) hg hc
  exact ⟨fun g hF => rk1_lower hU (fun t ht => rk1_lower_E21 hU hP hnotB ht) hF,
    fun g hg => rk1_upper hU hB hP hg⟩

/-- **Theorem A1, in the form consumed by L11.2** (the conclusion is that of `TfThmA1` in
`TraceField.lean`). The output of L7/L8 at `N = 2` is the conjugating `c` and the field `F'`
(finite, `|F'| ≥ 4`), with the hypotheses of `rk1_thmA1` for `c⁻¹ Δ c`: `c u(t) c⁻¹ ∈ Δ ↔ t ∈ F'`,
`c⁻¹ Δ c ∩ B = (c⁻¹ Δ c ∩ U)(c⁻¹ Δ c ∩ T)`, `c⁻¹ Δ c ⊄ B` and `2|Δ| < |c⁻¹ Δ c ∩ B|²`. Then
`c SL_2(F') c⁻¹ ⊆ Δ ⊆ c (k^* GL_2(F')) c⁻¹`. -/
theorem rk1_thmA1_conj (Δ : Subgroup (SpecialLinearGroup (Fin 2) k))
    (hΔ : (Δ : Set (SpecialLinearGroup (Fin 2) k)).Finite) (c : SpecialLinearGroup (Fin 2) k)
    (F' : Subfield k) (hF' : Finite F') (hF4 : 4 ≤ Nat.card F')
    (hU : ∀ t : k, c * E12 t * c⁻¹ ∈ Δ ↔ t ∈ F')
    (hB : ∀ g : SpecialLinearGroup (Fin 2) k, c * g * c⁻¹ ∈ Δ → g ∈ rk1Borel k →
      ∃ t : k, ∃ d : SpecialLinearGroup (Fin 2) k, c * d * c⁻¹ ∈ Δ ∧
        (d : Matrix (Fin 2) (Fin 2) k) 0 1 = 0 ∧ (d : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 ∧
        g = E12 t * d)
    (hnotB : ∃ g : SpecialLinearGroup (Fin 2) k, c * g * c⁻¹ ∈ Δ ∧
      (g : Matrix (Fin 2) (Fin 2) k) 1 0 ≠ 0)
    (hcount : 2 * Nat.card Δ <
      Nat.card {g : SpecialLinearGroup (Fin 2) k // c * g * c⁻¹ ∈ Δ ∧ g ∈ rk1Borel k} ^ 2) :
    ∃ (c : SpecialLinearGroup (Fin 2) k) (F' : Subfield k), Finite F' ∧ 4 ≤ Nat.card F' ∧
      (∀ g : SpecialLinearGroup (Fin 2) k,
        (∀ a b, (g : Matrix (Fin 2) (Fin 2) k) a b ∈ F') → c * g * c⁻¹ ∈ Δ) ∧
      (∀ g ∈ Δ, ∃ (μ : k) (g₀ : Matrix (Fin 2) (Fin 2) k), (∀ a b, g₀ a b ∈ F') ∧
        g₀.det ≠ 0 ∧
        ((c⁻¹ * g * c : SpecialLinearGroup (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) = μ • g₀) := by
  set Δ' := Δ.comap (MulAut.conj c).toMonoidHom
  have hmem : ∀ g, g ∈ Δ' ↔ c * g * c⁻¹ ∈ Δ := fun g => Iff.rfl
  have e : Δ' ≃ Δ :=
    { toFun := fun g => ⟨c * g * c⁻¹, (hmem g).1 g.2⟩
      invFun := fun x => ⟨c⁻¹ * x * c, (hmem _).2 (by simp [mul_assoc, x.2])⟩
      left_inv := fun g => by ext1; simp [mul_assoc]
      right_inv := fun x => by ext1; simp [mul_assoc] }
  have : Finite Δ := hΔ.to_subtype
  have : Finite Δ' := Finite.of_equiv _ e.symm
  have hcard : Nat.card Δ' = Nat.card Δ := Nat.card_congr e
  have hcardB : Nat.card ↥(Δ' ⊓ rk1Borel k) =
      Nat.card {g : SpecialLinearGroup (Fin 2) k // c * g * c⁻¹ ∈ Δ ∧ g ∈ rk1Borel k} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun g => Subgroup.mem_inf)
  obtain ⟨hlow, hup⟩ := rk1_thmA1 (Δ := Δ') (F' := F') hU
    (fun g hg hgB => by
      obtain ⟨t, d, hd, h01, h10, rfl⟩ := hB g hg hgB
      exact ⟨t, d, hd, h01, h10, rfl⟩)
    (fun hle => by
      obtain ⟨g, hg, hc⟩ := hnotB
      exact hc (hle hg))
    (by rw [hcard, hcardB]; exact hcount)
  refine ⟨c, F', hF', hF4, fun g hg => hlow g hg, fun g hg => ?_⟩
  have hg' : c⁻¹ * g * c ∈ Δ' := (hmem _).2 (by simpa [mul_assoc] using hg)
  obtain ⟨μ, hμ, hF⟩ := hup _ hg'
  refine ⟨μ, μ⁻¹ • ((c⁻¹ * g * c : SpecialLinearGroup (Fin 2) k) : Matrix (Fin 2) (Fin 2) k),
    fun a b => by simpa using hF a b, ?_, ?_⟩
  · rw [det_smul, (c⁻¹ * g * c).2, mul_one]
    exact pow_ne_zero _ (inv_ne_zero hμ)
  · rw [smul_smul, mul_inv_cancel₀ hμ, one_smul]

end Hyp

end Cited.BajpaiDona
