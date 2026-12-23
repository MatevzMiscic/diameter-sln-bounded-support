import DiameterSLn.External.Halasi.RootGroup

/-!
# Halasi seed: BDH for `SL_3` on subfields

## Statements

* `SL3DiamBound F B`: for every subfield `L ⊆ F`, every symmetric generating set `S` of
  `SL_3(L)` has `S ^ B = SL_3(L)`.
* `sl3Bound c q = ⌈2 ^ (2 ^ (9 log₂ 3 · c)) (log₂ q) ^ (9 log₂ 3 · c)⌉`, and
  `sl3DiamBound_of_BDH`: there is `c ≥ 0` with `SL3DiamBound F (sl3Bound c q)` for every finite
  field `F`, `q = |F|` (from `BDH.boundedRankSLThm` with `d = 3`).
* `range_map_subtype_subset_pow`: if `SL3DiamBound F B`, `K ⊆ F` is a subfield and `T ⊆ SL_3(F)` is
  symmetric, contains `1` and generates the image `SL_3(K)` of `SL_3(K ↪ F)`, then `SL_3(K) ⊆ T ^
  B`. (stated with the image written out, it applies to `SL3Over K` by unfolding.)
-/

open Matrix Matrix.SpecialLinearGroup
open scoped Pointwise

namespace Cited.Halasi

variable {F : Type*} [Field F]

/-- BDH for `SL_3`: for every subfield `L ⊆ F`, every symmetric generating set `S` of `SL_3(L)`
has `S ^ B = SL_3(L)`. -/
def SL3DiamBound (F : Type*) [Field F] (B : ℕ) : Prop :=
  ∀ (L : Subfield F) (S : Set (Matrix.SpecialLinearGroup (Fin 3) L)), IsSymmGen S →
    S ^ B = Set.univ

/-- The `SL_3` bound `B_3(q) = ⌈2 ^ (2 ^ (9 log₂ 3 · c)) (log₂ q) ^ (9 log₂ 3 · c)⌉`. -/
noncomputable def sl3Bound (c : ℝ) (q : ℕ) : ℕ :=
  ⌈(2 : ℝ) ^ ((2 : ℝ) ^ (9 * Real.logb 2 3 * c)) * Real.logb 2 q ^ (9 * Real.logb 2 3 * c)⌉₊

theorem boundedRankBound_three (c : ℝ) (q : ℕ) :
    boundedRankBound c 3 q = (2 : ℝ) ^ ((2 : ℝ) ^ (9 * Real.logb 2 3 * c)) *
      Real.logb 2 q ^ (9 * Real.logb 2 3 * c) := by
  have h : c * (((3 : ℕ) : ℝ) ^ 2 * Real.logb 2 ((3 : ℕ) : ℝ)) = 9 * Real.logb 2 3 * c := by
    rw [Nat.cast_ofNat]; ring
  simp only [boundedRankBound, h]

/-- **BDH for `SL_3`** (`BDH.boundedRankSLThm` with `d = 3`), in the form `SL3DiamBound`, with a
constant `c ≥ 0` (so that the bound is monotone in `q`). -/
theorem sl3DiamBound_of_BDH :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (F : Type) [Field F] [Finite F],
      SL3DiamBound F (sl3Bound c (Nat.card F)) := by
  obtain ⟨c, hc⟩ := BDH.boundedRankSLThm
  refine ⟨max c 0, le_max_right _ _, fun F _ _ L S hS => ?_⟩
  have h := hc (Fin 3) (by simp) L S hS
  rw [Fintype.card_fin, boundedRankBound_three] at h
  have hL2 : (2 : ℝ) ≤ Nat.card L := by exact_mod_cast Finite.one_lt_card
  have hLF : (Nat.card L : ℝ) ≤ Nat.card F := by
    exact_mod_cast Nat.card_le_card_of_injective _ Subtype.val_injective
  have hx1 : 1 ≤ Real.logb 2 (Nat.card L) := by
    rw [← Real.logb_self_eq_one (b := 2) one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two two_pos hL2
  have hxy : Real.logb 2 (Nat.card L) ≤ Real.logb 2 (Nat.card F) :=
    Real.logb_le_logb_of_le one_lt_two (by linarith) hLF
  have hκ : 0 ≤ 9 * Real.logb 2 3 := by
    have : 0 ≤ Real.logb 2 3 := Real.logb_nonneg one_lt_two (by norm_num)
    linarith
  have he : 9 * Real.logb 2 3 * c ≤ 9 * Real.logb 2 3 * max c 0 :=
    mul_le_mul_of_nonneg_left (le_max_left c 0) hκ
  have he0 : 0 ≤ 9 * Real.logb 2 3 * max c 0 := mul_nonneg hκ (le_max_right c 0)
  have hb : (2 : ℝ) ^ ((2 : ℝ) ^ (9 * Real.logb 2 3 * c)) *
        Real.logb 2 (Nat.card L) ^ (9 * Real.logb 2 3 * c) ≤
      (2 : ℝ) ^ ((2 : ℝ) ^ (9 * Real.logb 2 3 * max c 0)) *
        Real.logb 2 (Nat.card F) ^ (9 * Real.logb 2 3 * max c 0) := by
    apply mul_le_mul
    · exact Real.rpow_le_rpow_of_exponent_le one_le_two
        (Real.rpow_le_rpow_of_exponent_le one_le_two he)
    · exact (Real.rpow_le_rpow_of_exponent_le hx1 he).trans
        (Real.rpow_le_rpow (by linarith) hxy he0)
    · exact Real.rpow_nonneg (by linarith) _
    · exact Real.rpow_nonneg (by norm_num) _
  have hd : cayleyDiam _ S ≤ sl3Bound (max c 0) (Nat.card F) := by
    have := (h.trans hb).trans (Nat.le_ceil _)
    exact_mod_cast this
  exact hS.cayleyDiam_le_iff.1 hd

/-- **`SL_3(K)` inside `SL_3(F)` has diameter `≤ B`** for every symmetric generating set `T ∋ 1`
(`SL3Over_subset_pow`, with `SL3Over K = (SL_3(K ↪ F)).range` written out). -/
theorem range_map_subtype_subset_pow {B : ℕ} (hB : SL3DiamBound F B) (K : Subfield F)
    {T : Set (SpecialLinearGroup (Fin 3) F)} (h1 : 1 ∈ T) (hinv : T⁻¹ = T)
    (hT : Subgroup.closure T = (Matrix.SpecialLinearGroup.map (n := Fin 3) K.subtype).range) :
    (((Matrix.SpecialLinearGroup.map (n := Fin 3) K.subtype).range :
      Subgroup (SpecialLinearGroup (Fin 3) F)) : Set (SpecialLinearGroup (Fin 3) F)) ⊆
      T ^ B := by
  set φ := Matrix.SpecialLinearGroup.map (n := Fin 3) K.subtype with hφ
  have hinj : Function.Injective φ := by
    intro g h hgh
    ext i j
    have := congrArg (fun x : SpecialLinearGroup (Fin 3) F => (x : Matrix (Fin 3) (Fin 3) F) i j)
      hgh
    simpa [φ] using this
  have hTr : T ⊆ φ.range := by
    rw [← hT]; exact Subgroup.subset_closure
  set S : Set (SpecialLinearGroup (Fin 3) K) := φ ⁻¹' T with hS
  have himS : φ '' S = T := Set.image_preimage_eq_of_subset hTr
  have hSsymm : IsSymmGen S := by
    refine ⟨?_, ?_, ?_⟩
    · simp [S, h1]
    · ext g
      simp only [S, Set.mem_inv, Set.mem_preimage, map_inv]
      rw [← Set.mem_inv, hinv]
    · rw [eq_top_iff]
      intro g _
      have hg : φ g ∈ Subgroup.closure T := by rw [hT]; exact ⟨g, rfl⟩
      rw [← himS, ← MonoidHom.map_closure] at hg
      obtain ⟨g', hg', hgg'⟩ := hg
      rwa [← hinj hgg']
  have hpow := hB K S hSsymm
  rintro _ ⟨g, rfl⟩
  have hg : g ∈ S ^ B := by rw [hpow]; trivial
  have : φ '' (S ^ B) = T ^ B := by rw [Set.image_pow, himS]
  rw [← this]
  exact ⟨g, hg, rfl⟩

end Cited.Halasi
