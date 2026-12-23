import DiameterSLn.External.Halasi.Paths
import DiameterSLn.External.Halasi.Cycles
import DiameterSLn.External.Halasi.RootGroupEven
import DiameterSLn.External.Statements.Halasi

/-!
# Halasi, Theorem 1.5 and the assembly of `HalasiThm`

## Theorem 1.5 of [H] (chain `X → Y_1 → Y_2 → Y_4 → SL_n(F)`)

* `T5len N q = (2m + 1)(2N - 1) · ((2N - 1) · 12) · (29^{⌈log₂ N⌉} · (186 · 4 (N - 1)))`,
  `m = Nat.clog 2 (q^(N·N)) = ⌈N² log₂ q⌉`: the lengths `Y_1 ⊆ X^{≤ 2m+1}` (`Y1_subset_pow`),
  `Y_2 ⊆ Y_1^{2N-1}` (`cor_4_7_Y1`), `Y_4 ⊆ Y_2^{(2N-1)·12}` (`Y4_subset_pow_of`),
  `Y_4^{29^{⌈log₂ N⌉}·186·4(N-1)} = SL_n(F)` (`pow_eq_univ_of_pathHyp_linear`).
* `pow_eq_univ_T5` (**Theorem 1.5**): `F` finite, `|n| ≥ 3`, `X = X⁻¹`, `⟨X⟩ = SL_n(F)`, `t`
  proper with `t^K ⊆ X` ⟹ `(insert 1 X) ^ T5len |n| q = univ`.
* `pow_eq_univ_of_rootGroup_subset` (global form): `A` symmetric generating, `t^K ⊆ A^L` ⟹
  `A ^ (L · T5len |n| q) = univ`; `cayleyDiam_le_of_rootSet`: `rootSet A h ℓ = F` ⟹
  `diam ≤ ℓ · T5len |n| q`.

## Polynomial bounds and assembly

* `T5len_le : T5len N q ≤ 3106944 · y^10`, `y = N (⌊log₂ q⌋ + 1)`; `rootLenOdd_le`,
  `rootLenEven_le : ℓ ≤ y (ℓ₀ + 68 y^10) (B + 1)²`; `real_bound`, `absorb_const`.
* `cayleyDiam_le_rpow` (`n ≥ 3`): `diam ≤ (n log₂ q)^{halasiExp c C₀}`,
  `halasiExp c C₀ = log₂ K(c) + C₀ + 21 + 8c`,
  `K(c) = max 1 (2 (1 + 68·2^10) · 3106944 · 2^10 · (2^{2^{4c}} + 2)²)`, `c ≥ 0` the constant of
  `sl2DiamBound_of_BDH`.
* `sl2_cayleyDiam_le` (`n = 2`, BDH): exponent `log₂ 2^{2^{4c'}} + 4c'`, `c' = max c_BDH 0`.
* `halasi_odd_or_two`: `HalasiThm`'s conclusion for `char F ≠ 2` or `q = 2` (no hypothesis).
* `HalasiSeed` (the characteristic-`2`, `q ≥ 4` seed) and `halasiThm_of_seed : HalasiSeed →
  HalasiThm.{0}`; `halasiThm_univ : HalasiThm.{0} → HalasiThm.{u}` (transfer through
  `Shrink`), `halasiThm_of_seed_univ`.
-/

open Matrix Matrix.SpecialLinearGroup Module
open scoped Pointwise

set_option linter.unusedSectionVars false

namespace Cited.Halasi

universe u

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

open TvData

/-! ### Theorem 1.5 -/

/-- The length of Theorem 1.5: with `N = |n|`, `q = |F|` and `m = ⌈N² log₂ q⌉`,
`(2m + 1) (2N - 1) · 12 (2N - 1) · 29^{⌈log₂ N⌉} · 186 · 4 (N - 1)`. -/
def T5len (N q : ℕ) : ℕ :=
  (2 * Nat.clog 2 (q ^ (N * N)) + 1) * (2 * N - 1) * ((2 * N - 1) * 12) *
    (29 ^ Nat.clog 2 N * (186 * (4 * (N - 1))))

theorem submonoid_closure_eq_top_of_inv {G : Type*} [Group G] {X : Set G} (hXinv : X⁻¹ = X)
    (hX : Subgroup.closure X = ⊤) : Submonoid.closure X = ⊤ := by
  have h := congrArg Subgroup.toSubmonoid hX
  rw [Subgroup.closure_toSubmonoid, hXinv, Set.union_self] at h
  rw [h]; rfl

theorem rootGroup_subset_rootHull_pow {W : Set (SpecialLinearGroup n F)} {a : TvData n F}
    (h1 : (1 : SpecialLinearGroup n F) ∈ W) (h : a.rootGroup ⊆ W) {N : ℕ} (hN : 1 ≤ N) :
    a.rootGroup ⊆ rootHull (W ^ N) :=
  rootGroup_subset_rootHull fun _ hg =>
    Set.pow_subset_pow_right h1 hN (by rw [pow_one]; exact h hg)

/-- **Theorem 1.5** of [H]: `F` finite, `|n| ≥ 3`, `X = X⁻¹` generating `SL_n(F)`, and a
transvection `t` with `t^K ⊆ X`. Then `X^{≤ T5len |n| q} = SL_n(F)`. -/
theorem pow_eq_univ_T5 [Finite F] (hn : 3 ≤ Fintype.card n) {X : Set (SpecialLinearGroup n F)}
    (hXinv : X⁻¹ = X) (hX : Subgroup.closure X = ⊤) {t : TvData n F} (ht : t.Proper)
    (htX : t.rootGroup ⊆ X) :
    (insert 1 X) ^ T5len (Fintype.card n) (Nat.card F) = Set.univ := by
  cases nonempty_fintype F
  have hXm := submonoid_closure_eq_top_of_inv hXinv hX
  set N := Fintype.card n with hNdef
  set m := Nat.clog 2 (Fintype.card F ^ (N * N)) with hmdef
  have hm : Fintype.card F ^ (N * N) ≤ 2 ^ m := Nat.le_pow_clog one_lt_two _
  obtain ⟨Y2, hY1Y2, hY2pow, hK, hYT, a, b, ha, hb, hab, haY, hbY, -, -⟩ :=
    cor_4_7_Y1 hn hXm ht hm
  have hY2X : Y2 ⊆ (insert 1 X) ^ ((2 * m + 1) * (2 * N - 1)) :=
    subset_pow_mul (Y1_subset_pow hXinv htX m) hY2pow
  have hclY2 : Subgroup.closure Y2 = ⊤ :=
    eq_top_iff.2 ((closure_Y1_eq_top hn hXm ht hm).ge.trans (Subgroup.closure_mono hY1Y2))
  have hP := pathHyp_Y4 hK hYT hclY2 ha hb hab haY hbY
  have hZ := Y4_subset_pow_of hY2X
  have h12 : (1 : SpecialLinearGroup n F) ∈ Y2 := by
    have := hK a haY 0; rwa [rt_zero] at this
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hnm : N - 1 ≤ m := by
    have h2 : 2 ^ (N * N) ≤ 2 ^ m :=
      (Nat.pow_le_pow_left hq _).trans hm
    have := (Nat.pow_le_pow_iff_right (le_refl 2)).1 h2
    have : N ≤ N * N := Nat.le_mul_self N
    omega
  have hN1 : 1 ≤ 2 * N - 1 := by omega
  have mem : ∀ g ∈ (insert 1 X) ^ (N - 1), (t.conjBy g).toSL ∈ Y4 Y2 := by
    intro g hg
    have hc : (t.conjBy g).toSL ∈ Y2 := hY1Y2 (toSL_conjBy_mem_Y1 hg hnm)
    have h3 : (t.conjBy g).rootGroup ⊆ Y3 Y2 :=
      rootGroup_subset_rootHull_pow h12 (by rintro _ ⟨d, rfl⟩; exact hK _ hc d) hN1
    have h13 : (1 : SpecialLinearGroup n F) ∈ Y3 Y2 := h3 (one_mem_rootGroup _)
    exact rootGroup_subset_rootHull_pow h13 h3 (by norm_num) (toSL_mem_rootGroup _)
  have hc : ∃ b : n → TvData n F, (∀ i, (b i).Proper ∧ (b i).toSL ∈ Y4 Y2) ∧
      LinearIndependent F fun i => (b i).v := by
    obtain ⟨g, hg, hli⟩ := exists_basis_centres hXm ht.1
    exact ⟨fun i => t.conjBy (g i), fun i => ⟨ht.conjBy _, mem _ (hg i)⟩, hli⟩
  have ha' : ∃ b : n → TvData n F, (∀ i, (b i).Proper ∧ (b i).toSL ∈ Y4 Y2) ∧
      LinearIndependent F fun i => (b i).φ := by
    obtain ⟨g, hg, hli⟩ := exists_basis_axes hXm ht.2
    exact ⟨fun i => t.conjBy (g i), fun i => ⟨ht.conjBy _, mem _ (hg i)⟩, hli⟩
  refine Set.eq_univ_of_univ_subset ?_
  rw [← pow_eq_univ_of_pathHyp_linear hP hc ha', Nat.card_eq_fintype_card]
  exact subset_pow_mul hZ subset_rfl

theorem toSL_ne_one {t : TvData n F} (ht : t.Proper) : t.toSL ≠ 1 := by
  intro h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ht.1
  obtain ⟨j, hj⟩ := Function.ne_iff.1 ht.2
  have := congrArg
    (fun g : SpecialLinearGroup n F => (g : Matrix n n F) i j - (1 : Matrix n n F) i j) h
  simp only [coe_toSL, Matrix.add_apply, add_sub_cancel_left, vecMulVec_apply,
    Matrix.SpecialLinearGroup.coe_one, sub_self] at this
  exact mul_ne_zero hi hj this

/-- **Theorem 1.5, global form**: `A` a symmetric generating set of `SL_n(F)`, `|n| ≥ 3`, `F`
finite, `t` a transvection whose root group `t^K` lies in `A ^ L`. Then
`A ^ (L · T5len |n| q) = SL_n(F)`. -/
theorem pow_eq_univ_of_rootGroup_subset [Finite F] (hn : 3 ≤ Fintype.card n)
    {A : Set (SpecialLinearGroup n F)} (hA : IsSymmGen A) {t : TvData n F} (ht : t.Proper)
    {L : ℕ} (hL : t.rootGroup ⊆ A ^ L) :
    A ^ (L * T5len (Fintype.card n) (Nat.card F)) = Set.univ := by
  have hL0 : L ≠ 0 := by
    rintro rfl
    have := hL (toSL_mem_rootGroup t)
    rw [pow_zero, Set.mem_one] at this
    exact toSL_ne_one ht this
  have hA' := hA.pow hL0
  have h := pow_eq_univ_T5 hn hA'.inv_eq hA'.closure_eq ht hL
  rwa [Set.insert_eq_of_mem hA'.one_mem, ← pow_mul] at h

/-- Theorem 1.5 for a transvection `1 + u φᵀ ∈ A` whose root set at length `ℓ` is all of `F`:
`diam(SL_n(F), A) ≤ ℓ · T5len |n| q`. -/
theorem cayleyDiam_le_of_rootSet [Finite F] (hn : 3 ≤ Fintype.card n)
    {A : Set (SpecialLinearGroup n F)} (hA : IsSymmGen A) {u f : n → F} (hu : u ≠ 0)
    (hf : f ≠ 0) (hfu : f ⬝ᵥ u = 0) {ℓ : ℕ} (hℓ : rootSet A hfu ℓ = Set.univ) :
    cayleyDiam (SpecialLinearGroup n F) A ≤ ℓ * T5len (Fintype.card n) (Nat.card F) := by
  let t : TvData n F := ⟨u, f, hfu⟩
  have hL : t.rootGroup ⊆ A ^ ℓ := by
    rintro _ ⟨c, rfl⟩
    have : c ∈ rootSet A hfu ℓ := hℓ ▸ Set.mem_univ c
    exact this
  exact cayleyDiam_le hA.one_mem (pow_eq_univ_of_rootGroup_subset hn hA ⟨hu, hf⟩ hL)

/-! ### Arithmetic of the lengths -/

theorem clog_pow_le (N q : ℕ) : Nat.clog 2 (q ^ (N * N)) ≤ N * N * (Nat.log 2 q + 1) := by
  apply Nat.clog_le_of_le_pow
  calc q ^ (N * N) ≤ (2 ^ (Nat.log 2 q + 1)) ^ (N * N) :=
        Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by norm_num) q).le _
    _ = 2 ^ (N * N * (Nat.log 2 q + 1)) := by rw [← pow_mul, mul_comm]

theorem pow_clog_le (N : ℕ) (hN : 1 ≤ N) : 29 ^ Nat.clog 2 N ≤ 29 * N ^ 5 := by
  have h1 : Nat.clog 2 N ≤ Nat.log 2 N + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by norm_num) N).le
  have h2 : 29 ^ Nat.log 2 N ≤ N ^ 5 := by
    calc 29 ^ Nat.log 2 N ≤ (2 ^ 5) ^ Nat.log 2 N := Nat.pow_le_pow_left (by norm_num) _
      _ = (2 ^ Nat.log 2 N) ^ 5 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ N ^ 5 := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _
  calc 29 ^ Nat.clog 2 N ≤ 29 ^ (Nat.log 2 N + 1) := Nat.pow_le_pow_right (by norm_num) h1
    _ = 29 * 29 ^ Nat.log 2 N := by rw [pow_succ, mul_comm]
    _ ≤ 29 * N ^ 5 := Nat.mul_le_mul_left _ h2

/-- `T5len N q ≤ 3106944 · (N (⌊log₂ q⌋ + 1))^10`. -/
theorem T5len_le (N q : ℕ) (hN : 1 ≤ N) :
    T5len N q ≤ 3106944 * (N * (Nat.log 2 q + 1)) ^ 10 := by
  set y := N * (Nat.log 2 q + 1) with hy
  have hNy : N ≤ y := Nat.le_mul_of_pos_right N (by omega)
  have hy1 : 1 ≤ y := hN.trans hNy
  have hm : Nat.clog 2 (q ^ (N * N)) ≤ y ^ 2 := by
    refine (clog_pow_le N q).trans ?_
    rw [hy, sq]
    calc N * N * (Nat.log 2 q + 1) ≤ N * N * (Nat.log 2 q + 1) * (Nat.log 2 q + 1) :=
          Nat.le_mul_of_pos_right _ (by omega)
      _ = N * (Nat.log 2 q + 1) * (N * (Nat.log 2 q + 1)) := by ring
  have h1 : 2 * Nat.clog 2 (q ^ (N * N)) + 1 ≤ 3 * y ^ 2 := by
    have : 1 ≤ y ^ 2 := Nat.one_le_pow _ _ hy1
    omega
  have h2 : 2 * N - 1 ≤ 2 * y := by omega
  have h3 : (2 * N - 1) * 12 ≤ 24 * y := by omega
  have h4 : 29 ^ Nat.clog 2 N * (186 * (4 * (N - 1))) ≤ 21576 * y ^ 6 := by
    calc 29 ^ Nat.clog 2 N * (186 * (4 * (N - 1))) ≤ (29 * y ^ 5) * (744 * y) := by
          exact Nat.mul_le_mul
            ((pow_clog_le N hN).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hNy 5)))
            (by omega)
      _ = 21576 * y ^ 6 := by ring
  calc T5len N q ≤ (3 * y ^ 2) * (2 * y) * (24 * y) * (21576 * y ^ 6) := by
        unfold T5len; gcongr
    _ = 3106944 * y ^ 10 := by ring

theorem rootLenOdd_le (N lg B : ℕ) (hN : 1 ≤ N) :
    rootLenOdd N lg B ≤ N * (lg + 1) * (0 + 68 * (N * (lg + 1)) ^ 10) * (B + 1) ^ 2 := by
  set y := N * (lg + 1) with hy
  have hNy : N ≤ y := Nat.le_mul_of_pos_right N (by omega)
  have hlg : lg ≤ y := (Nat.le_succ lg).trans (Nat.le_mul_of_pos_left _ hN)
  have hy1 : 1 ≤ y := hN.trans hNy
  have ha : 2 * (N * N + 1) ^ 5 + 1 ≤ 65 * y ^ 10 := by
    have h1 : N * N + 1 ≤ 2 * y ^ 2 := by
      have : N * N ≤ y ^ 2 := by rw [sq]; exact Nat.mul_le_mul hNy hNy
      have : 1 ≤ y ^ 2 := Nat.one_le_pow _ _ hy1
      omega
    have h2 : (N * N + 1) ^ 5 ≤ 32 * y ^ 10 := by
      calc (N * N + 1) ^ 5 ≤ (2 * y ^ 2) ^ 5 := Nat.pow_le_pow_left h1 5
        _ = 32 * y ^ 10 := by ring
    have : 1 ≤ y ^ 10 := Nat.one_le_pow _ _ hy1
    omega
  have hb : 2 * (N * N * lg) + 1 ≤ 3 * y ^ 10 := by
    have h1 : N * N * lg ≤ y ^ 10 := by
      calc N * N * lg ≤ y * y * y := by gcongr
        _ = y ^ 3 := by ring
        _ ≤ y ^ 10 := Nat.pow_le_pow_right hy1 (by norm_num)
    have : 1 ≤ y ^ 10 := Nat.one_le_pow _ _ hy1
    omega
  have hmax : max ((2 * (N * N + 1) ^ 5 + 1) * B) (2 * (N * N * lg) + 1) ≤
      68 * y ^ 10 * (B + 1) := by
    refine max_le ?_ ?_
    · calc (2 * (N * N + 1) ^ 5 + 1) * B ≤ (65 * y ^ 10) * (B + 1) := by gcongr; omega
        _ ≤ 68 * y ^ 10 * (B + 1) := by gcongr; norm_num
    · calc 2 * (N * N * lg) + 1 ≤ 3 * y ^ 10 * 1 := by omega
        _ ≤ 68 * y ^ 10 * (B + 1) := by gcongr <;> omega
  unfold rootLenOdd
  calc lg * (max ((2 * (N * N + 1) ^ 5 + 1) * B) (2 * (N * N * lg) + 1) * B) ≤
      y * (68 * y ^ 10 * (B + 1) * (B + 1)) := by gcongr; omega
    _ = y * (0 + 68 * y ^ 10) * (B + 1) ^ 2 := by ring

theorem rootLenEven_le (N lg ℓ₀ B : ℕ) (hN : 1 ≤ N) :
    rootLenEven N lg ℓ₀ B ≤ N * (lg + 1) * (ℓ₀ + 68 * (N * (lg + 1)) ^ 10) * (B + 1) ^ 2 := by
  set y := N * (lg + 1) with hy
  have hNy : N ≤ y := Nat.le_mul_of_pos_right N (by omega)
  have hlg : lg ≤ y := (Nat.le_succ lg).trans (Nat.le_mul_of_pos_left _ hN)
  have hy1 : 1 ≤ y := hN.trans hNy
  have hb : 2 * (N * N * lg) + 1 ≤ 68 * y ^ 10 := by
    have h1 : N * N * lg ≤ y ^ 10 := by
      calc N * N * lg ≤ y * y * y := by gcongr
        _ = y ^ 3 := by ring
        _ ≤ y ^ 10 := Nat.pow_le_pow_right hy1 (by norm_num)
    have : 1 ≤ y ^ 10 := Nat.one_le_pow _ _ hy1
    omega
  have hmax : max ℓ₀ (2 * (N * N * lg) + 1) ≤ ℓ₀ + 68 * y ^ 10 := max_le (by omega) (by omega)
  have hB : B ≤ (B + 1) ^ 2 := by nlinarith
  unfold rootLenEven
  calc lg * (max ℓ₀ (2 * (N * N * lg) + 1) * B) ≤ y * ((ℓ₀ + 68 * y ^ 10) * (B + 1) ^ 2) := by
        gcongr
    _ = y * (ℓ₀ + 68 * y ^ 10) * (B + 1) ^ 2 := by ring

theorem absorb_const {x K e : ℝ} (hx : 2 ≤ x) (hK : 1 ≤ K) :
    K * x ^ e ≤ x ^ (Real.logb 2 K + e) := by
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_add hx0]
  gcongr
  calc K = 2 ^ Real.logb 2 K := (Real.rpow_logb two_pos (by norm_num) (by linarith)).symm
    _ ≤ x ^ Real.logb 2 K :=
      Real.rpow_le_rpow (by norm_num) hx (Real.logb_nonneg one_lt_two hK)

theorem one_le_logb_card {F : Type*} [Field F] [Finite F] : 1 ≤ Real.logb 2 (Nat.card F) := by
  have hq : (2 : ℝ) ≤ Nat.card F := by exact_mod_cast Finite.one_lt_card
  rw [← Real.logb_self_eq_one (b := 2) one_lt_two]
  exact Real.logb_le_logb_of_le one_lt_two two_pos hq

theorem natLog_card_le {F : Type*} [Field F] [Finite F] :
    (Nat.log 2 (Nat.card F) : ℝ) ≤ Real.logb 2 (Nat.card F) := by
  have := Real.natLog_le_logb (Nat.card F) 2
  simpa using this

theorem sl2Bound_succ_le {c x : ℝ} (hc : 0 ≤ c) (q : ℕ) (hq1 : 1 ≤ Real.logb 2 q)
    (hqx : Real.logb 2 q ≤ x) :
    ((sl2Bound c q + 1 : ℕ) : ℝ) ≤ ((2 : ℝ) ^ ((2 : ℝ) ^ (4 * c)) + 2) * x ^ (4 * c) := by
  have hx1 : 1 ≤ x := hq1.trans hqx
  have hz : 0 ≤ (2 : ℝ) ^ ((2 : ℝ) ^ (4 * c)) * Real.logb 2 q ^ (4 * c) := by
    have : 0 ≤ Real.logb 2 (q : ℝ) := by linarith
    positivity
  have h1 := Nat.ceil_lt_add_one hz
  have h2 : Real.logb 2 q ^ (4 * c) ≤ x ^ (4 * c) :=
    Real.rpow_le_rpow (by linarith) hqx (by linarith)
  have h3 : 1 ≤ x ^ (4 * c) := Real.one_le_rpow hx1 (by linarith)
  have h4 : (0 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ (4 * c)) := by positivity
  push_cast
  unfold sl2Bound
  nlinarith

theorem real_bound {x y ℓ₀ B K1 K2 C₀ c D : ℝ} (hx : 2 ≤ x) (hy0 : 0 ≤ y) (hy : y ≤ 2 * x)
    (hℓ0 : 0 ≤ ℓ₀) (hℓ : ℓ₀ ≤ x ^ C₀) (hC₀ : 0 ≤ C₀) (hB0 : 0 ≤ B)
    (hB : B ≤ K2 * x ^ (4 * c)) (hK1 : 0 ≤ K1)
    (hD : D ≤ y * (ℓ₀ + 68 * y ^ 10) * B ^ 2 * (K1 * y ^ 10)) :
    D ≤ (2 * (1 + 68 * 2 ^ 10) * K1 * 2 ^ 10 * K2 ^ 2) * x ^ (C₀ + 21 + 8 * c) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hy10 : y ^ 10 ≤ 2 ^ 10 * x ^ 10 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hy0 hy 10
  have hxa : x ^ C₀ ≤ x ^ (C₀ + 10) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hxb : x ^ 10 ≤ x ^ (C₀ + 10) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have e1 : ℓ₀ + 68 * y ^ 10 ≤ (1 + 68 * 2 ^ 10) * x ^ (C₀ + 10) := by nlinarith
  have e2 : B ^ 2 ≤ K2 ^ 2 * x ^ (8 * c) := by
    calc B ^ 2 ≤ (K2 * x ^ (4 * c)) ^ 2 := pow_le_pow_left₀ hB0 hB 2
      _ = K2 ^ 2 * x ^ (8 * c) := by
        rw [mul_pow, sq (x ^ (4 * c)), ← Real.rpow_add hx0]; ring_nf
  have e3 : K1 * y ^ 10 ≤ K1 * (2 ^ 10 * x ^ 10) := mul_le_mul_of_nonneg_left hy10 hK1
  have hpow : x ^ (C₀ + 21 + 8 * c) = x * x ^ (C₀ + 10) * x ^ (8 * c) * x ^ 10 := by
    rw [show C₀ + 21 + 8 * c = 1 + (C₀ + 10) + 8 * c + ((10 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_one, Real.rpow_natCast]
  refine hD.trans ?_
  rw [hpow]
  have h1 : 0 ≤ ℓ₀ + 68 * y ^ 10 := by positivity
  have h2 : 0 ≤ (1 + 68 * 2 ^ 10 : ℝ) * x ^ (C₀ + 10) := by positivity
  calc y * (ℓ₀ + 68 * y ^ 10) * B ^ 2 * (K1 * y ^ 10) ≤
      (2 * x) * ((1 + 68 * 2 ^ 10) * x ^ (C₀ + 10)) * (K2 ^ 2 * x ^ (8 * c)) *
        (K1 * (2 ^ 10 * x ^ 10)) := by
        gcongr
    _ = _ := by ring

/-! ### Polynomial bounds -/

/-- The constant `K(c) = max 1 (2 (1 + 68 · 2^10) · 3106944 · 2^10 · (2^(2^(4c)) + 2)²)`. -/
noncomputable def halasiConst (c : ℝ) : ℝ :=
  max 1 (2 * (1 + 68 * 2 ^ 10) * 3106944 * 2 ^ 10 * ((2 : ℝ) ^ ((2 : ℝ) ^ (4 * c)) + 2) ^ 2)

/-- The exponent `log₂ K(c) + C₀ + 21 + 8c` for `n ≥ 3`. -/
noncomputable def halasiExp (c C₀ : ℝ) : ℝ := Real.logb 2 (halasiConst c) + (C₀ + 21 + 8 * c)

/-- **The case `n ≥ 3`, quantitative**: `A` symmetric generating, `1 + u φᵀ ∈ A` a transvection
whose root set at length `ℓ` is all of `F`, with
`ℓ ≤ y (ℓ₀ + 68 y^10) (B + 1)²`, `y = n (⌊log₂ q⌋ + 1)`, `B = sl2Bound c q` and
`ℓ₀ ≤ (n log₂ q)^C₀`. Then `diam ≤ (n log₂ q) ^ halasiExp c C₀`. -/
theorem cayleyDiam_le_rpow {c C₀ : ℝ} (hc : 0 ≤ c) (hC₀ : 0 ≤ C₀) [Finite F]
    (hn : 3 ≤ Fintype.card n) {A : Set (SpecialLinearGroup n F)} (hA : IsSymmGen A)
    {u f : n → F} (hu : u ≠ 0) (hf : f ≠ 0) (hfu : f ⬝ᵥ u = 0) {ℓ ℓ₀ : ℕ}
    (hℓ : rootSet A hfu ℓ = Set.univ)
    (hℓle : ℓ ≤ Fintype.card n * (Nat.log 2 (Nat.card F) + 1) *
      (ℓ₀ + 68 * (Fintype.card n * (Nat.log 2 (Nat.card F) + 1)) ^ 10) *
        (sl2Bound c (Nat.card F) + 1) ^ 2)
    (hℓ₀ : (ℓ₀ : ℝ) ≤ (Fintype.card n * Real.logb 2 (Nat.card F)) ^ C₀) :
    (cayleyDiam (SpecialLinearGroup n F) A : ℝ) ≤
      (Fintype.card n * Real.logb 2 (Nat.card F)) ^ halasiExp c C₀ := by
  set N := Fintype.card n
  set q := Nat.card F
  set y := N * (Nat.log 2 q + 1)
  set x : ℝ := N * Real.logb 2 q with hxdef
  set B := sl2Bound c q + 1
  have hL1 : 1 ≤ Real.logb 2 (q : ℝ) := one_le_logb_card
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hn
  have hx : 2 ≤ x := by nlinarith
  have hqx : Real.logb 2 (q : ℝ) ≤ x := by nlinarith
  have hy : (y : ℝ) ≤ 2 * x := by
    have := natLog_card_le (F := F)
    simp only [y, hxdef]; push_cast; nlinarith
  have hD : cayleyDiam (SpecialLinearGroup n F) A ≤
      y * (ℓ₀ + 68 * y ^ 10) * B ^ 2 * (3106944 * y ^ 10) :=
    (cayleyDiam_le_of_rootSet hn hA hu hf hfu hℓ).trans
      (Nat.mul_le_mul hℓle (T5len_le N q (by omega)))
  have hD' : (cayleyDiam (SpecialLinearGroup n F) A : ℝ) ≤
      (y : ℝ) * ((ℓ₀ : ℝ) + 68 * (y : ℝ) ^ 10) * (B : ℝ) ^ 2 * (3106944 * (y : ℝ) ^ 10) := by
    exact_mod_cast hD
  have h := real_bound hx (Nat.cast_nonneg _) hy (Nat.cast_nonneg _) hℓ₀ hC₀ (Nat.cast_nonneg _)
    (sl2Bound_succ_le hc q hL1 hqx) (by norm_num) hD'
  refine h.trans ((mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity)).trans ?_)
  exact absorb_const hx (le_max_left _ _)

/-- **The case `n = 2`** (BDH for `SL_2`, `BDH.boundedRankSLThm`):
`diam(SL_2(F), A) ≤ (2 log₂ q) ^ C₂` with `C₂ = log₂ (2^(2^(4c))) + 4c = 2^(4c) + 4c`, `c ≥ 0`. -/
theorem sl2_cayleyDiam_le : ∃ C : ℝ, ∀ (F : Type) [Field F] [Finite F]
    (A : Set (Matrix.SpecialLinearGroup (Fin 2) F)), IsSymmGen A →
    (cayleyDiam (Matrix.SpecialLinearGroup (Fin 2) F) A : ℝ) ≤
      ((2 : ℕ) * Real.logb 2 (Nat.card F)) ^ C := by
  obtain ⟨c₀, hc₀⟩ := BDH.boundedRankSLThm
  set c := max c₀ 0
  refine ⟨Real.logb 2 ((2 : ℝ) ^ ((2 : ℝ) ^ (4 * c))) + 4 * c, fun F _ _ A hA => ?_⟩
  have h := hc₀ (Fin 2) (by simp) F A hA
  rw [Fintype.card_fin, boundedRankBound_two] at h
  have hL1 := one_le_logb_card (F := F)
  set x : ℝ := ((2 : ℕ) : ℝ) * Real.logb 2 (Nat.card F) with hxdef
  have hx : 2 ≤ x := by simp only [hxdef]; push_cast; linarith
  have hLx : Real.logb 2 (Nat.card F) ≤ x := by simp only [hxdef]; push_cast; linarith
  have he : 4 * c₀ ≤ 4 * c := by linarith [le_max_left c₀ 0]
  have he0 : 0 ≤ 4 * c := by linarith [le_max_right c₀ 0]
  have hb : (2 : ℝ) ^ ((2 : ℝ) ^ (4 * c₀)) * Real.logb 2 (Nat.card F) ^ (4 * c₀) ≤
      (2 : ℝ) ^ ((2 : ℝ) ^ (4 * c)) * x ^ (4 * c) := by
    apply mul_le_mul
    · exact Real.rpow_le_rpow_of_exponent_le one_le_two
        (Real.rpow_le_rpow_of_exponent_le one_le_two he)
    · exact (Real.rpow_le_rpow_of_exponent_le hL1 he).trans
        (Real.rpow_le_rpow (by linarith) hLx he0)
    · exact Real.rpow_nonneg (by linarith) _
    · exact Real.rpow_nonneg (by norm_num) _
  exact (h.trans hb).trans (absorb_const hx (Real.one_le_rpow one_le_two (by positivity)))

/-- **Assembly**: for any class `P` of finite fields, the Halasi bound holds for fields in `P`,
provided the seed exists for the fields of `P` of characteristic `2` with `q ≠ 2` (with
`ℓ₀ ≤ (n log₂ q)^C₀`). -/
theorem halasi_core {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (P : ∀ (F : Type) [Field F], Prop)
    (hseed : ∀ (n : ℕ), 3 ≤ n → ∀ (F : Type) [Field F] [Finite F], P F → (2 : F) = 0 →
      Nat.card F ≠ 2 → ∀ (A : Set (Matrix.SpecialLinearGroup (Fin n) F)), IsSymmGen A →
      ∀ (u f : Fin n → F) (hfu : f ⬝ᵥ u = 0), u ≠ 0 → f ≠ 0 → tvmSL hfu 1 ∈ A →
      ∃ ℓ₀ : ℕ, (ℓ₀ : ℝ) ≤ (n * Real.logb 2 (Nat.card F)) ^ C₀ ∧
        ∃ a ∈ rootSet A hfu ℓ₀, a ≠ 0 ∧ a ≠ 1) :
    ∃ C : ℝ, ∀ (n : ℕ), 2 ≤ n → ∀ (F : Type) [Field F] [Finite F], P F →
      ∀ (A : Set (Matrix.SpecialLinearGroup (Fin n) F)), IsSymmGen A →
      (∃ t ∈ A, t.IsTransvection) →
      (cayleyDiam (Matrix.SpecialLinearGroup (Fin n) F) A : ℝ) ≤
        (n * Real.logb 2 (Nat.card F)) ^ C := by
  obtain ⟨c, hc0, hc⟩ := sl2DiamBound_of_BDH
  obtain ⟨C₂, hC₂⟩ := sl2_cayleyDiam_le
  refine ⟨max (halasiExp c C₀) C₂, fun n hn F _ _ hP A hA ⟨s, hsA, hs⟩ => ?_⟩
  have hL1 := one_le_logb_card (F := F)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hx1 : 1 ≤ (n : ℝ) * Real.logb 2 (Nat.card F) := by nlinarith
  rcases (by omega : n = 2 ∨ 3 ≤ n) with rfl | hn3
  · exact (hC₂ F A hA).trans (Real.rpow_le_rpow_of_exponent_le hx1 (le_max_right _ _))
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hx1 (le_max_left _ _))
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hn3' : 3 ≤ Fintype.card (Fin n) := by rw [hcard]; exact hn3
  obtain ⟨u, f, hu, hf, hfu, hsu⟩ := (isTransvection_iff s).1 hs
  have hs' : s = tvmSL hfu 1 := Subtype.ext (by rw [hsu, tvmSL_coe, one_smul])
  subst hs'
  have hy : 0 < Fintype.card (Fin n) * (Nat.log 2 (Nat.card F) + 1) :=
    Nat.mul_pos (by omega) (by omega)
  have key : ∀ {ℓ ℓ₀ : ℕ}, rootSet A hfu ℓ = Set.univ →
      ℓ ≤ Fintype.card (Fin n) * (Nat.log 2 (Nat.card F) + 1) *
        (ℓ₀ + 68 * (Fintype.card (Fin n) * (Nat.log 2 (Nat.card F) + 1)) ^ 10) *
          (sl2Bound c (Nat.card F) + 1) ^ 2 →
      (ℓ₀ : ℝ) ≤ (n * Real.logb 2 (Nat.card F)) ^ C₀ →
      (cayleyDiam (Matrix.SpecialLinearGroup (Fin n) F) A : ℝ) ≤
        (n * Real.logb 2 (Nat.card F)) ^ halasiExp c C₀ := by
    intro ℓ ℓ₀ hℓ hℓle hℓ₀
    have := cayleyDiam_le_rpow hc0 hC₀ hn3' hA hu hf hfu hℓ hℓle (by rw [hcard]; exact hℓ₀)
    rwa [hcard] at this
  by_cases h2 : (2 : F) = 0
  · by_cases hq2 : Nat.card F = 2
    · refine key (ℓ₀ := 0) (rootSet_eq_univ_of_card_two hq2 hA.one_mem hfu hsA) ?_ ?_
      · have := pow_pos hy 10
        exact Nat.mul_pos (Nat.mul_pos hy (by omega)) (by positivity)
      · rw [Nat.cast_zero]; exact Real.rpow_nonneg (by positivity) _
    · obtain ⟨ℓ₀, hℓ₀, a, ha, ha0, ha1⟩ := hseed n hn3 F hP h2 hq2 A hA u f hfu hu hf hsA
      exact key (rootSet_eq_univ_even h2 hn3' hA hu hf hfu hsA (hc F) ha ha0 ha1)
        (rootLenEven_le _ _ _ _ (by omega)) hℓ₀
  · refine key (ℓ₀ := 0) (rootSet_eq_univ_odd h2 hn3' hA hu hf hfu hsA (hc F))
      (rootLenOdd_le _ _ _ (by omega)) ?_
    rw [Nat.cast_zero]; exact Real.rpow_nonneg (by positivity) _

theorem ringChar_eq_two_of_two_eq_zero {F : Type*} [Field F] (h2 : (2 : F) = 0) :
    ringChar F = 2 := by
  have hd : ringChar F ∣ 2 := (ringChar.spec F 2).1 (by exact_mod_cast h2)
  rcases (Nat.dvd_prime Nat.prime_two).1 hd with h | h
  · exact absurd h (CharP.ringChar_ne_one)
  · exact h

/-- **Halasi's theorem for odd `q` and for `q = 2`** (no hypothesis): there is an absolute `C`
with `diam(SL_n(F), A) ≤ (n log₂ q)^C` for all `n ≥ 2`, all finite fields `F` with
`char F ≠ 2` or `|F| = 2`, and all symmetric generating sets `A` containing a transvection. -/
theorem halasi_odd_or_two : ∃ C : ℝ, ∀ (n : ℕ), 2 ≤ n → ∀ (F : Type) [Field F] [Finite F],
    (ringChar F ≠ 2 ∨ Nat.card F = 2) →
    ∀ (A : Set (Matrix.SpecialLinearGroup (Fin n) F)), IsSymmGen A →
    (∃ t ∈ A, t.IsTransvection) →
    (cayleyDiam (Matrix.SpecialLinearGroup (Fin n) F) A : ℝ) ≤
      (n * Real.logb 2 (Nat.card F)) ^ C :=
  halasi_core (C₀ := 0) le_rfl (fun F _ => ringChar F ≠ 2 ∨ Nat.card F = 2)
    (fun _ _ F _ _ hP h2 hq2 _ _ _ _ _ _ _ _ => by
      rcases hP with hP | hP
      · exact absurd (ringChar_eq_two_of_two_eq_zero h2) hP
      · exact absurd hP hq2)

/-- **The seed in characteristic `2`**: for
`n ≥ 3`, `F` finite of characteristic `2` with `q ≥ 4`, a symmetric generating set `A` of
`SL_n(F)` and a transvection `s = 1 + u φᵀ ∈ A`, some `1 + a N_s` with `a ∉ {0, 1}` has length
`ℓ ≤ (n log₂ q)^C` over `A`. -/
def HalasiSeed : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ), 3 ≤ n → ∀ (F : Type) [Field F] [Finite F], ringChar F = 2 →
    4 ≤ Nat.card F → ∀ (A : Set (Matrix.SpecialLinearGroup (Fin n) F)), IsSymmGen A →
    ∀ (u f : Fin n → F) (hfu : f ⬝ᵥ u = 0), u ≠ 0 → f ≠ 0 → tvmSL hfu 1 ∈ A →
    ∃ ℓ : ℕ, (ℓ : ℝ) ≤ (n * Real.logb 2 (Nat.card F)) ^ C ∧
      ∃ a ∈ rootSet A hfu ℓ, a ≠ 0 ∧ a ≠ 1

theorem four_le_card_of_two_eq_zero {F : Type*} [Field F] [Finite F] (h2 : (2 : F) = 0)
    (hq2 : Nat.card F ≠ 2) : 4 ≤ Nat.card F := by
  cases nonempty_fintype F
  have hch := ringChar_eq_two_of_two_eq_zero h2
  have : CharP F 2 := hch ▸ ringChar.charP F
  obtain ⟨k, -, hk⟩ := FiniteField.card F 2
  rw [Nat.card_eq_fintype_card] at hq2 ⊢
  rw [hk] at hq2 ⊢
  have hk1 : (k : ℕ) ≠ 1 := fun h => hq2 (by rw [h, pow_one])
  have hk2 : 2 ≤ (k : ℕ) := by have := k.pos; omega
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (k : ℕ) := Nat.pow_le_pow_right (by norm_num) hk2

/-- **Halasi's theorem (`HalasiThm`, universe `0`) from the characteristic-`2` seed.** -/
theorem halasiThm_of_seed (h : HalasiSeed) : HalasiThm.{0} := by
  obtain ⟨C₀, hC₀⟩ := h
  obtain ⟨C, hC⟩ := halasi_core (C₀ := max C₀ 0) (le_max_right _ _) (fun _ _ => True)
    (fun n hn F _ _ _ h2 hq2 A hA u f hfu hu hf hsA => by
      obtain ⟨ℓ, hℓ, a, ha, ha0, ha1⟩ := hC₀ n hn F (ringChar_eq_two_of_two_eq_zero h2)
        (four_le_card_of_two_eq_zero h2 hq2) A hA u f hfu hu hf hsA
      have hL1 := one_le_logb_card (F := F)
      have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have hx1 : 1 ≤ (n : ℝ) * Real.logb 2 (Nat.card F) := by nlinarith
      exact ⟨ℓ, hℓ.trans (Real.rpow_le_rpow_of_exponent_le hx1 (le_max_left _ _)), a, ha, ha0,
        ha1⟩)
  exact ⟨C, fun n hn F _ _ A hA ht => hC n hn F trivial A hA ht⟩

/-! ### Universe transfer -/

/-- A ring isomorphism `σ : F ≃+* F'` induces `SL_n(F) ≃* SL_n(F')`. -/
noncomputable def slMapEquiv {n : Type*} [Fintype n] [DecidableEq n] {F F' : Type*} [Field F]
    [Field F'] (σ : F ≃+* F') : SpecialLinearGroup n F ≃* SpecialLinearGroup n F' :=
  MonoidHom.toMulEquiv (Matrix.SpecialLinearGroup.map σ.toRingHom)
    (Matrix.SpecialLinearGroup.map σ.symm.toRingHom)
    (by ext g i j; simp) (by ext g i j; simp)

theorem coe_slMapEquiv {n : Type*} [Fintype n] [DecidableEq n] {F F' : Type*} [Field F]
    [Field F'] (σ : F ≃+* F') (g : SpecialLinearGroup n F) :
    ((slMapEquiv σ g : SpecialLinearGroup n F') : Matrix n n F') = (g : Matrix n n F).map σ := rfl

theorem isTransvection_slMapEquiv {n : Type*} [Fintype n] [DecidableEq n] {F F' : Type*}
    [Field F] [Field F'] (σ : F ≃+* F') {g : SpecialLinearGroup n F} (hg : g.IsTransvection) :
    (slMapEquiv σ g).IsTransvection := by
  obtain ⟨u, f, hu, hf, hfu, h⟩ := (isTransvection_iff g).1 hg
  refine (isTransvection_iff _).2 ⟨fun i => σ (u i), fun i => σ (f i), ?_, ?_, ?_, ?_⟩
  · intro h0; apply hu; funext i; simpa using congrFun h0 i
  · intro h0; apply hf; funext i; simpa using congrFun h0 i
  · simpa [dotProduct, ← map_mul, ← map_sum] using congrArg σ hfu
  · rw [coe_slMapEquiv, h]
    ext i j
    simp [vecMulVec_apply, Matrix.one_apply]

theorem cayleyDiam_le_of_mulEquiv {G H : Type*} [Group G] [Group H] [Finite G] (φ : G ≃* H)
    {A : Set G} (hA : IsSymmGen A) {k : ℕ} (hk : (φ '' A) ^ k = Set.univ) :
    cayleyDiam G A ≤ k := by
  refine cayleyDiam_le hA.one_mem ?_
  refine Set.eq_univ_of_forall fun g => ?_
  have : φ g ∈ φ '' (A ^ k) := by rw [Set.image_pow, hk]; trivial
  obtain ⟨a, ha, hag⟩ := this
  rwa [← φ.injective hag]

/-- **Universe transfer**: `HalasiThm.{0}` implies `HalasiThm.{u}` (every finite field is
isomorphic to one in `Type`, `Shrink`). -/
theorem halasiThm_univ (h : HalasiThm.{0}) : HalasiThm.{u} := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun n hn F _ _ A hA ⟨t, htA, ht⟩ => ?_⟩
  let σ : F ≃+* Shrink.{0} F := (Shrink.ringEquiv.{0} F).symm
  let φ : SpecialLinearGroup (Fin n) F ≃* SpecialLinearGroup (Fin n) (Shrink.{0} F) :=
    slMapEquiv σ
  have hA' : IsSymmGen (φ '' A) := by
    refine ⟨⟨1, hA.one_mem, map_one φ⟩, ?_, ?_⟩
    · ext g
      simp only [Set.mem_inv, Set.mem_image]
      constructor
      · rintro ⟨a, ha, hag⟩
        exact ⟨a⁻¹, hA.inv_mem ha, by rw [map_inv, hag, inv_inv]⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a⁻¹, hA.inv_mem ha, by rw [map_inv]⟩
    · have he : (φ '' A) = (φ.toMonoidHom : _ →* _) '' A := rfl
      rw [he, ← MonoidHom.map_closure, hA.closure_eq]
      exact Subgroup.map_top_of_surjective _ φ.surjective
  have hcard : Nat.card (Shrink.{0} F) = Nat.card F := Nat.card_congr σ.toEquiv.symm
  have h1 := hC n hn (Shrink.{0} F) (φ '' A) hA' ⟨φ t, ⟨t, htA, rfl⟩,
    isTransvection_slMapEquiv σ ht⟩
  rw [hcard] at h1
  refine le_trans ?_ h1
  exact_mod_cast cayleyDiam_le_of_mulEquiv φ hA hA'.pow_cayleyDiam

/-- **Halasi's theorem (`HalasiThm`, every universe) from the characteristic-`2` seed.** -/
theorem halasiThm_of_seed_univ (h : HalasiSeed) : HalasiThm.{u} :=
  halasiThm_univ (halasiThm_of_seed h)

end Cited.Halasi
