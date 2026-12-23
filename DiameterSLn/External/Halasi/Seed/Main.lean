import DiameterSLn.External.Halasi.Main
import DiameterSLn.External.Halasi.Seed.Block3
import DiameterSLn.External.Halasi.Seed.RootField
import DiameterSLn.External.Halasi.Seed.LinRecog
import DiameterSLn.External.Halasi.Seed.BDH3
import DiameterSLn.External.Halasi.Seed.Choose
import DiameterSLn.External.Halasi.Seed.Q4

/-!
# Halasi seed: assembly of `HalasiSeed` and `HalasiThm`

* `seed_root_ge_eight` (the chain for `q ≥ 8`): `F` finite of characteristic `2`, `q ≥ 8`,
  `|n| ≥ 3`, `A` a symmetric generating set of `SL_n(F)` containing `s = 1 + u fᵀ`, and
  `SL3DiamBound F B`. Then some `c ∉ {0, 1}` lies in `rootSet A hfu ((2 D + 1) B)`,
  `D = max (|n|² ⌊log₂ q⌋) ((|n|² + 1)^13)`. Steps:
  1. `exists_partner_unbad`: `r ∈ C_{|n|² ⌊log₂ q⌋}` with weight `x ∉ F_2 ∪ F_{√q}`;
  2. `exists_good_third`: `a ∈ C_{(|n|²+1)^13}` with `(x, y, z, d)` good;
  3. `exists_block3`: `ι : SL_3(F) →* SL_n(F)` with `ι(t_0(c)) = 1 + c N_s`, `ι(t_1(1)) = r`,
     `ι(t_2(1)) = a`;
  4. `CycleElt.cycle_root_mem`: `t_0(c) ∈ GenG` for some `c ∉ {0, 1}`;
  5. `gauge_rootField`: a subfield `K ∋ x, y, z, a_T` with all `t_i(K) ⊆ GenG`;
  6. `genG_eq_SL3Over`: `GenG = SL_3(K)`;
  7. `range_map_subtype_subset_pow` with `T = {1, t_0(1), t_1(1), t_2(1)}` (symmetric: the
     generators are involutions): `t_0(c) ∈ T ^ B`;
  8. `ι '' T ⊆ C_D ⊆ A ^ (2D + 1)` (`conjSet_subset_pow`), and `image_pow_subset`.
* `seed_len_le`: every such length (and the `q = 4` length `18 (2 (|n|² + 1)^5 + 1)` of
  `seed_card_four`) is at most `K · X^(26 + κ)`, `X = n log₂ q`, `κ = 9 log₂ 3 · c`,
  `K = (2^14 + 1)(2^(2^κ) + 1)`; then `absorb_const`.
* `halasiSeed : HalasiSeed` with exponent `seedExp c = log₂ K + 26 + κ`, `c ≥ 0` the constant
  of `sl3DiamBound_of_BDH`; `halasiThm : HalasiThm.{u}` (`halasiThm_of_seed_univ`).
-/

open Matrix Matrix.SpecialLinearGroup
open scoped Pointwise

namespace Cited.Halasi

/-! ### The chain for `q ≥ 8` -/

section Chain

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

/-- The gauge generators are involutions in characteristic `2`. -/
theorem tg_one_inv (h2 : (2 : F) = 0) (x y z a : F) (i : Fin 3) :
    (tg x y z a i 1)⁻¹ = tg x y z a i 1 :=
  inv_eq_of_mul_eq_one_right (tg_one_mul_self x y z a h2 i)

/-- **The seed for `q ≥ 8`**, with any `SL_3` diameter bound `B`. -/
theorem seed_root_ge_eight [Finite F] (h2 : (2 : F) = 0) (hq : 8 ≤ Nat.card F)
    (hn : 3 ≤ Fintype.card n) {A : Set (SpecialLinearGroup n F)} (hA : IsSymmGen A)
    {u f : n → F} (hfu : f ⬝ᵥ u = 0) (hu : u ≠ 0) (hf : f ≠ 0) (hsA : tvmSL hfu 1 ∈ A)
    {B : ℕ} (hB : SL3DiamBound F B) :
    ∃ c ∈ rootSet A hfu ((2 * max (Fintype.card n * Fintype.card n * Nat.log 2 (Nat.card F))
        ((Fintype.card n * Fintype.card n + 1) ^ 13) + 1) * B), c ≠ 0 ∧ c ≠ 1 := by
  set N := Fintype.card n
  set D := max (N * N * Nat.log 2 (Nat.card F)) ((N * N + 1) ^ 13) with hDdef
  set s := tvmSL hfu 1 with hsdef
  have hNs : Nmat s = vecMulVec u f := Nmat_tvmSL hfu
  have hs : s.IsTransvection :=
    (isTransvection_iff _).2 ⟨u, f, hu, hf, hfu, by simp [s, tvmSL_coe]⟩
  have hlen : conjSet A D ⊆ A ^ (2 * D + 1) := by
    have := conjSet_subset_pow hA.inv_eq D
    rwa [Set.insert_eq_of_mem hA.one_mem] at this
  -- step 1: the partner `r`
  obtain ⟨r, hrC, hr, hx2, hxk⟩ :=
    exists_partner_unbad h2 (by omega) hn hA hfu hu hf hsA
  obtain ⟨hx0, hx1⟩ := ne_zero_ne_one_of_sq_ne_self hx2
  -- step 2: the third transvection `a`
  obtain ⟨a, haC, ha, hgood⟩ := exists_good_third h2 hq hn hA hfu hu hf hsA hr hx0 hx1
  dsimp only at hgood
  obtain ⟨hxyz, hd, he0, he1, he2⟩ := hgood
  set x := trace (Nmat r * vecMulVec u f) with hxdef
  set y := trace (Nmat a * vecMulVec u f) with hydef
  set z := trace (Nmat a * Nmat r) with hzdef
  set d := trace (Nmat a * (vecMulVec u f * Nmat r + Nmat r * vecMulVec u f)) with hddef
  have hy0 : y ≠ 0 := by intro h; apply hxyz; rw [h]; ring
  have hz0 : z ≠ 0 := by intro h; apply hxyz; rw [h]; ring
  -- step 3: the block
  have hblock := exists_block3 hs hr ha (by rw [hNs]; exact hx0) (by rw [hNs]; exact hy0) hz0
    (by rw [hNs]; exact hd)
  simp only [hNs] at hblock
  obtain ⟨haT, hD, ι, hι0, hι1, hι2⟩ := hblock
  set aT := trace (vecMulVec u f * Nmat a * Nmat r) with haTdef
  -- step 4: the cycle element
  have hgood' : Good x y z (triD x y z aT) := by
    have e : triD x y z aT = d := hD
    rw [e]
    exact ⟨hxyz, hd, he0, he1, he2⟩
  obtain ⟨c, hc0, hc1, hcG⟩ := CycleElt.cycle_root_mem h2 haT hgood'
  -- step 5: the root field
  obtain ⟨K, hxK, hyK, hzK, haK, hroot⟩ := gauge_rootField h2 haT hxyz
    (fun h => hd (hD.symm.trans h)) hxk ⟨c, hc0, hc1, hcG⟩
  -- step 6: `GenG = SL_3(K)`
  have hG : GenG x y z aT = SL3Over K :=
    genG_eq_SL3Over h2 K hxK hyK hzK haK haT (by rw [hD]; exact hd) hroot
  -- step 7: BDH for `SL_3(K)`
  set T : Set (SpecialLinearGroup (Fin 3) F) :=
    {1, tg x y z aT 0 1, tg x y z aT 1 1, tg x y z aT 2 1} with hTdef
  have hinvT : ∀ g ∈ T, g⁻¹ ∈ T := by
    rintro g (rfl | rfl | rfl | rfl)
    · simp [T]
    · rw [tg_one_inv h2]; simp [T]
    · rw [tg_one_inv h2]; simp [T]
    · rw [tg_one_inv h2]; simp [T]
  have hTinv : T⁻¹ = T := by
    ext g
    rw [Set.mem_inv]
    exact ⟨fun h => by simpa using hinvT _ h, hinvT g⟩
  have hTcl : Subgroup.closure T = GenG x y z aT := Subgroup.closure_insert_one _
  have hTB : ((SL3Over K : Subgroup _) : Set (SpecialLinearGroup (Fin 3) F)) ⊆ T ^ B :=
    range_map_subtype_subset_pow hB K (by simp [T]) hTinv (hTcl.trans hG)
  have hcT : tg x y z aT 0 c ∈ T ^ B := hTB (by rw [← hG]; exact hcG)
  -- step 8: lengths through `ι`
  have hιT : ι '' T ⊆ A ^ (2 * D + 1) := by
    refine Set.Subset.trans ?_ hlen
    rintro _ ⟨g, hg, rfl⟩
    rcases hg with rfl | rfl | rfl | rfl
    · rw [map_one]; exact self_subset_conjSet A D hA.one_mem
    · have : ι (tg x y z aT 0 1) = s := by
        apply Subtype.ext
        rw [hι0, one_smul, ← hNs, Nmat, add_sub_cancel]
      rw [this]; exact self_subset_conjSet A D hsA
    · rw [hι1]; exact conjSet_mono A (le_max_left _ _) hrC
    · rw [hι2]; exact conjSet_mono A (le_max_right _ _) haC
  have himg := image_pow_subset ι hιT B
  refine ⟨c, ?_, hc0, hc1⟩
  have hιc : ι (tg x y z aT 0 c) = tvmSL hfu c := by
    apply Subtype.ext
    rw [hι0, tvmSL_coe]
  change tvmSL hfu c ∈ A ^ ((2 * D + 1) * B)
  rw [← hιc]
  exact himg ⟨_, hcT, rfl⟩

end Chain

/-! ### The polylogarithmic bound -/

section Bound

/-- `κ(c) = 9 log₂ 3 · c`, the exponent of `sl3Bound c`. -/
noncomputable def seedKappa (c : ℝ) : ℝ := 9 * Real.logb 2 3 * c

/-- `K(c) = (2^14 + 1)(2^(2^κ) + 1)`. -/
noncomputable def seedConst (c : ℝ) : ℝ := (2 ^ 14 + 1) * ((2 : ℝ) ^ ((2 : ℝ) ^ seedKappa c) + 1)

/-- The exponent of the seed, `log₂ K(c) + 26 + κ(c)`. -/
noncomputable def seedExp (c : ℝ) : ℝ := Real.logb 2 (seedConst c) + (26 + seedKappa c)

theorem seedKappa_nonneg {c : ℝ} (hc : 0 ≤ c) : 0 ≤ seedKappa c := by
  have : 0 ≤ Real.logb 2 3 := Real.logb_nonneg one_lt_two (by norm_num)
  unfold seedKappa; positivity

theorem one_le_seedConst (c : ℝ) : 1 ≤ seedConst c := by
  have : 0 ≤ (2 : ℝ) ^ ((2 : ℝ) ^ seedKappa c) := by positivity
  unfold seedConst; nlinarith

theorem two_le_logb_card {F : Type*} [Field F] [Finite F] (hq : 4 ≤ Nat.card F) :
    2 ≤ Real.logb 2 (Nat.card F) := by
  have h4 : (4 : ℝ) ≤ Nat.card F := by exact_mod_cast hq
  have : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, Real.logb_rpow two_pos (by norm_num)]
  calc (2 : ℝ) = Real.logb 2 4 := this.symm
    _ ≤ _ := Real.logb_le_logb_of_le one_lt_two (by norm_num) h4

/-- `K X^26 X^κ = K X^(26 + κ)`. -/
theorem seed_rpow_split {X : ℝ} (hX : 0 < X) (c : ℝ) :
    seedConst c * (X ^ 26 * X ^ seedKappa c) = seedConst c * X ^ ((26 : ℝ) + seedKappa c) := by
  rw [Real.rpow_add hX, ← Real.rpow_natCast]; norm_num

/-- **Absorbing the constant**: `ℓ ≤ K X^(26 + κ)` gives `ℓ ≤ X^(seedExp c)`. -/
theorem seed_absorb {c : ℝ} {n : ℕ} (hn : 3 ≤ n) {F : Type*} [Field F] [Finite F]
    (hq : 4 ≤ Nat.card F) {ℓ : ℝ}
    (hℓ : ℓ ≤ seedConst c * (n * Real.logb 2 (Nat.card F)) ^ ((26 : ℝ) + seedKappa c)) :
    ℓ ≤ (n * Real.logb 2 (Nat.card F)) ^ seedExp c := by
  have hL := two_le_logb_card hq
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hX : 2 ≤ (n : ℝ) * Real.logb 2 (Nat.card F) := by nlinarith
  exact hℓ.trans (absorb_const hX (one_le_seedConst c))

/-- The length of the chain for `q ≥ 8` is at most `K X^(26 + κ)`. -/
theorem seed_len_ge_eight_le {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 3 ≤ n) {F : Type*} [Field F]
    [Finite F] (hq : 4 ≤ Nat.card F) :
    (((2 * max (n * n * Nat.log 2 (Nat.card F)) ((n * n + 1) ^ 13) + 1) *
        sl3Bound c (Nat.card F) : ℕ) : ℝ) ≤
      seedConst c * (n * Real.logb 2 (Nat.card F)) ^ ((26 : ℝ) + seedKappa c) := by
  set L := Real.logb 2 (Nat.card F)
  set X := (n : ℝ) * L with hXdef
  have hL := two_le_logb_card hq
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hX1 : 1 ≤ X := by nlinarith
  have hX0 : 0 < X := by linarith
  have hLX : L ≤ X := by nlinarith
  have hκ := seedKappa_nonneg hc
  have hlg : (Nat.log 2 (Nat.card F) : ℝ) ≤ L := natLog_card_le
  have hX2 : X ^ 2 ≤ X ^ 26 := pow_le_pow_right₀ hX1 (by norm_num)
  have hnn : (n : ℝ) * n ≤ X ^ 2 := by
    have : (n : ℝ) * n ≤ (n * n) * (L * L) := le_mul_of_one_le_right (by positivity) (by nlinarith)
    rw [hXdef]; nlinarith
  have h1 : ((n * n * Nat.log 2 (Nat.card F) : ℕ) : ℝ) ≤ 2 ^ 13 * X ^ 26 := by
    push_cast
    have : (n : ℝ) * n * Nat.log 2 (Nat.card F) ≤ X ^ 2 := by
      rw [hXdef]
      have h0 : (0 : ℝ) ≤ Nat.log 2 (Nat.card F) := by positivity
      have : (n : ℝ) * n * Nat.log 2 (Nat.card F) ≤ n * n * L := by gcongr
      nlinarith
    have : 0 ≤ X ^ 26 := by positivity
    nlinarith
  have h2 : (((n * n + 1) ^ 13 : ℕ) : ℝ) ≤ 2 ^ 13 * X ^ 26 := by
    push_cast
    have hb : (n : ℝ) * n + 1 ≤ 2 * X ^ 2 := by nlinarith
    calc ((n : ℝ) * n + 1) ^ 13 ≤ (2 * X ^ 2) ^ 13 := pow_le_pow_left₀ (by positivity) hb 13
      _ = 2 ^ 13 * X ^ 26 := by ring
  have hmax : ((2 * max (n * n * Nat.log 2 (Nat.card F)) ((n * n + 1) ^ 13) + 1 : ℕ) : ℝ) ≤
      (2 ^ 14 + 1) * X ^ 26 := by
    have hm : ((max (n * n * Nat.log 2 (Nat.card F)) ((n * n + 1) ^ 13) : ℕ) : ℝ) ≤
        2 ^ 13 * X ^ 26 := by
      rw [Nat.cast_max]; exact max_le h1 h2
    have : 1 ≤ X ^ 26 := one_le_pow₀ hX1
    push_cast at hm ⊢
    nlinarith
  have hB : (sl3Bound c (Nat.card F) : ℝ) ≤ ((2 : ℝ) ^ ((2 : ℝ) ^ seedKappa c) + 1) *
      X ^ seedKappa c := by
    have hz : 0 ≤ (2 : ℝ) ^ ((2 : ℝ) ^ seedKappa c) * L ^ seedKappa c := by
      have : 0 ≤ L := by linarith
      positivity
    have h1 := Nat.ceil_lt_add_one hz
    have h2 : L ^ seedKappa c ≤ X ^ seedKappa c := Real.rpow_le_rpow (by linarith) hLX hκ
    have h3 : 1 ≤ X ^ seedKappa c := Real.one_le_rpow hX1 hκ
    have h4 : (0 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ seedKappa c) := by positivity
    unfold sl3Bound
    change ((⌈(2 : ℝ) ^ ((2 : ℝ) ^ seedKappa c) * L ^ seedKappa c⌉₊ : ℕ) : ℝ) ≤ _
    nlinarith
  rw [← seed_rpow_split hX0, Nat.cast_mul]
  calc _ ≤ ((2 ^ 14 + 1) * X ^ 26) * (((2 : ℝ) ^ ((2 : ℝ) ^ seedKappa c) + 1) *
        X ^ seedKappa c) := mul_le_mul hmax hB (by positivity) (by positivity)
    _ = _ := by unfold seedConst; ring

/-- The `q = 4` length `18 (2 (n² + 1)^5 + 1)` is at most `K X^(26 + κ)`. -/
theorem seed_len_four_le {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 3 ≤ n) {F : Type*} [Field F]
    [Finite F] (hq : 4 ≤ Nat.card F) :
    ((18 * (2 * (n * n + 1) ^ 5 + 1) : ℕ) : ℝ) ≤
      seedConst c * (n * Real.logb 2 (Nat.card F)) ^ ((26 : ℝ) + seedKappa c) := by
  set L := Real.logb 2 (Nat.card F)
  set X := (n : ℝ) * L with hXdef
  have hL := two_le_logb_card hq
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hX1 : 1 ≤ X := by nlinarith
  have hX0 : 0 < X := by linarith
  have hκ := seedKappa_nonneg hc
  have hnn : (n : ℝ) * n ≤ X ^ 2 := by
    have : (n : ℝ) * n ≤ (n * n) * (L * L) := le_mul_of_one_le_right (by positivity) (by nlinarith)
    rw [hXdef]; nlinarith
  have hb : (n : ℝ) * n + 1 ≤ 2 * X ^ 2 := by nlinarith
  have h5 : ((n : ℝ) * n + 1) ^ 5 ≤ 2 ^ 5 * X ^ 10 := by
    calc ((n : ℝ) * n + 1) ^ 5 ≤ (2 * X ^ 2) ^ 5 := pow_le_pow_left₀ (by positivity) hb 5
      _ = 2 ^ 5 * X ^ 10 := by ring
  have h10 : X ^ 10 ≤ X ^ 26 := pow_le_pow_right₀ hX1 (by norm_num)
  have h1 : 1 ≤ X ^ 10 := one_le_pow₀ hX1
  have h3 : 1 ≤ X ^ seedKappa c := Real.one_le_rpow hX1 hκ
  have hK : 1170 ≤ seedConst c := by
    have : 1 ≤ (2 : ℝ) ^ ((2 : ℝ) ^ seedKappa c) :=
      Real.one_le_rpow one_le_two (by positivity)
    unfold seedConst; nlinarith
  rw [← seed_rpow_split hX0]
  push_cast
  have : 0 ≤ X ^ 26 := by positivity
  calc (18 : ℝ) * (2 * ((n : ℝ) * n + 1) ^ 5 + 1) ≤ 1170 * X ^ 26 := by nlinarith
    _ ≤ seedConst c * X ^ 26 := by gcongr
    _ ≤ seedConst c * (X ^ 26 * X ^ seedKappa c) := by
      have : 0 ≤ seedConst c := by linarith
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) h3) this

end Bound

/-! ### Assembly -/

/-- **The seed for `q ≥ 8`**, with the explicit exponent `seedExp c`, `c` the constant of
`sl3DiamBound_of_BDH`. -/
theorem seed_ge_eight : ∃ C : ℝ, ∀ (n : ℕ), 3 ≤ n → ∀ (F : Type) [Field F] [Finite F],
    ringChar F = 2 → 8 ≤ Nat.card F →
    ∀ (A : Set (Matrix.SpecialLinearGroup (Fin n) F)), IsSymmGen A →
    ∀ (u f : Fin n → F) (hfu : f ⬝ᵥ u = 0), u ≠ 0 → f ≠ 0 → tvmSL hfu 1 ∈ A →
      ∃ ℓ : ℕ, (ℓ : ℝ) ≤ (n * Real.logb 2 (Nat.card F)) ^ C ∧
        ∃ a ∈ rootSet A hfu ℓ, a ≠ 0 ∧ a ≠ 1 := by
  obtain ⟨c, hc, hB⟩ := sl3DiamBound_of_BDH
  refine ⟨seedExp c, fun n hn F _ _ hch hq A hA u f hfu hu hf hsA => ?_⟩
  have h2 : (2 : F) = 0 := by
    have := ringChar.Nat.cast_ringChar (R := F); rw [hch] at this; exact_mod_cast this
  obtain ⟨a, ha, ha0, ha1⟩ := seed_root_ge_eight h2 hq (by simpa using hn) hA hfu hu hf hsA
    (hB F)
  rw [Fintype.card_fin] at ha
  exact ⟨_, seed_absorb hn (by omega) (seed_len_ge_eight_le hc hn (by omega)), a, ha, ha0, ha1⟩

/-- **`HalasiSeed`** (characteristic `2`, `q ≥ 4`): `q = 4` by `seed_card_four`, `q ≥ 8` by the
chain. -/
theorem halasiSeed : HalasiSeed := by
  obtain ⟨c, hc, hB⟩ := sl3DiamBound_of_BDH
  refine ⟨seedExp c, fun n hn F _ _ hch hq A hA u f hfu hu hf hsA => ?_⟩
  have h2 : (2 : F) = 0 := by
    have := ringChar.Nat.cast_ringChar (R := F); rw [hch] at this; exact_mod_cast this
  by_cases h4 : Nat.card F = 4
  · obtain ⟨a, ha, ha0, ha1⟩ := seed_card_four h2 h4 (by simpa using hn) hA hfu hu hf hsA
    rw [Fintype.card_fin] at ha
    exact ⟨_, seed_absorb hn hq (seed_len_four_le hc hn hq), a, ha, ha0, ha1⟩
  · have h8 : 8 ≤ Nat.card F := by
      cases nonempty_fintype F
      have : CharP F 2 := hch ▸ ringChar.charP F
      obtain ⟨k, -, hk⟩ := FiniteField.card F 2
      rw [Nat.card_eq_fintype_card, hk] at hq h4 ⊢
      have hk3 : 3 ≤ (k : ℕ) := by
        by_contra h
        interval_cases h' : (k : ℕ) <;> simp_all
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (k : ℕ) := Nat.pow_le_pow_right (by norm_num) hk3
    obtain ⟨a, ha, ha0, ha1⟩ := seed_root_ge_eight h2 h8 (by simpa using hn) hA hfu hu hf hsA
      (hB F)
    rw [Fintype.card_fin] at ha
    exact ⟨_, seed_absorb hn hq (seed_len_ge_eight_le hc hn hq), a, ha, ha0, ha1⟩

/-- **Halasi's theorem** (`HalasiThm`, every universe),
proved from BDH (`BDH.boundedRankSLThm`) and the characteristic-`2` seed. -/
theorem halasiThm : HalasiThm.{u} := halasiThm_of_seed_univ halasiSeed

end Cited.Halasi
