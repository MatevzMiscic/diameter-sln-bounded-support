import DiameterSLn.External.BoundedRank.Growth.LargeSets
import DiameterSLn.External.BoundedRank.Growth.EscapeRegSS
import DiameterSLn.External.BoundedRank.Growth.Iteration

/-!
# Section 5 of BDH over a finite group with an injective homomorphism to `SL_n(F)`

`G` is a group and `ρ : G →* SL_n(F)` is injective (for `SL`: `G = SL_n(F)`, `ρ = id`; for `SU`: `G
= SU_n(q)` with its embedding). The inputs specific to the group become hypotheses:

* `hreg`: some `ρ g` is regular semisimple;
* `htori`: `q ^ (N² - N) ≤ κ · #{C(h g h⁻¹)}` for every `g` with `ρ g` regular semisimple;
* `hlarge`: every `B ⊆ G` with `|B| ≥ 3 q ^ (N² - 1 - 1/3)` has `B ³ = G` (see
  `pow_three_eq_univ_of_minDegreeGe`);
* `hcard`: `|G| ≤ q ^ (N²)` (only in the diameter bound);
* the two dimensional estimates, for subsets of `G` (`charpolyFibreG`, `torusNonRegSSG`); they
  follow from the estimates for `ρ '' A ⊆ SL_n(F)` by `dimEstG_of_image`.

`growthG` (Theorem 5.6) and `cayleyDiam_le_largeG` (Lemma M) are the general forms of `growth` and
`cayleyDiam_le_large`.
-/

open scoped Pointwise

namespace BDH

open Matrix

/-- The number of steps in which a symmetric generating set reaches a regular semisimple element
(`exists_mem_pow_isRegSS`). -/
def escSteps (N : ℕ) : ℕ := (N ^ 2 + 1) ^ (N * (2 * N - 1))

/-- The constant of `card_conjTori_ge`. -/
def toriConst (N : ℕ) : ℕ := 2 ^ (N - 1) * N ^ (N + 1)

/-! ### Numerical lemmas -/

/-- From `X ≤ c Y ^ e` with `e ≤ 1 - η` to `X ^ (1 + η) ≤ c² Y`. -/
theorem rpow_le_sq_mul {X Y c e η : ℝ} (hX : 0 ≤ X) (hY : 1 ≤ Y) (hc : 1 ≤ c) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) (he : e ≤ 1 - η) (h : X ≤ c * Y ^ e) : X ^ (1 + η) ≤ c ^ 2 * Y := by
  have hY0 : 0 < Y := by linarith
  calc X ^ (1 + η) ≤ (c * Y ^ e) ^ (1 + η) := Real.rpow_le_rpow hX h (by linarith)
    _ = c ^ (1 + η) * Y ^ (e * (1 + η)) := by
      rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hY0.le]
    _ ≤ c ^ (2 : ℝ) * Y ^ (1 : ℝ) := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact Real.rpow_le_rpow_of_exponent_le hc (by linarith)
      · exact Real.rpow_le_rpow_of_exponent_le hY (by nlinarith)
    _ = c ^ 2 * Y := by rw [Real.rpow_two, Real.rpow_one]

/-- `n / (n + 1) + (n - 2) / (n² - 1) = 1 - 1 / (n² - 1) ≤ 1 - 1 / (4 n²)`. -/
theorem exponent_one_le {N : ℝ} (hN : 2 ≤ N) :
    N / (N + 1) + (N - 2) / (N ^ 2 - 1) ≤ 1 - 1 / (4 * N ^ 2) := by
  have h1 : 0 < N ^ 2 - 1 := by nlinarith
  have h2 : N / (N + 1) + (N - 2) / (N ^ 2 - 1) = 1 - 1 / (N ^ 2 - 1) := by
    have : N + 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [h2]
  have : 1 / (4 * N ^ 2) ≤ 1 / (N ^ 2 - 1) :=
    one_div_le_one_div_of_le h1 (by nlinarith)
  linarith

/-- With `θ = (n² - n) / (n² - 1 - 1/3)`:
`n / (n + 1) + 1 - θ = 1 - n / ((n + 1) (3 n² - 4)) ≤ 1 - 1 / (4 n²)`. -/
theorem exponent_two_le {N : ℝ} (hN : 2 ≤ N) :
    N / (N + 1) + (1 - (N ^ 2 - N) / (N ^ 2 - 1 - 1 / 3)) ≤ 1 - 1 / (4 * N ^ 2) := by
  have h1 : 0 < 3 * N ^ 2 - 4 := by nlinarith
  have h0 : 0 < N + 1 := by linarith
  have h2 : N / (N + 1) + (1 - (N ^ 2 - N) / (N ^ 2 - 1 - 1 / 3)) =
      1 - N / ((N + 1) * (3 * N ^ 2 - 4)) := by
    have e : N ^ 2 - 1 - 1 / 3 = (3 * N ^ 2 - 4) / 3 := by ring
    have h1' : 3 * N ^ 2 - 4 ≠ 0 := h1.ne'
    have h0' : N + 1 ≠ 0 := h0.ne'
    rw [e]
    generalize hD : 3 * N ^ 2 - 4 = D at h1' ⊢
    field_simp
    rw [← hD]
    ring
  rw [h2]
  have : 1 / (4 * N ^ 2) ≤ N / ((N + 1) * (3 * N ^ 2 - 4)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg N) (by linarith : (0 : ℝ) ≤ N - 2), sq_nonneg (N - 2)]
  linarith


/-! ### Definitions over `G` -/

section Generic

variable {G : Type*} [Group G] {n : Type} [Fintype n] [DecidableEq n] {F : Type} [Field F]

variable (ρ : G →* SpecialLinearGroup n F) in
/-- The elements of `G` whose image has characteristic polynomial `χ`. -/
def charpolyFibreG (χ : Polynomial F) : Set G := {y | (ρ y).val.charpoly = χ}

variable (ρ : G →* SpecialLinearGroup n F) in
/-- The elements of `C_G(g)` whose image is not regular semisimple. -/
def torusNonRegSSG (g : G) : Set G :=
  {x | x ∈ Subgroup.centralizer {g} ∧ ¬ IsRegSS (ρ x).val}

/-- The centralisers `C_G(h g h⁻¹)`, `h ∈ G`. -/
def conjToriG (g : G) : Set (Subgroup G) :=
  Set.range fun h : G => Subgroup.centralizer {h * g * h⁻¹}

variable {ρ : G →* SpecialLinearGroup n F}

theorem charpoly_conjG (h g : G) :
    (ρ (h * g * h⁻¹)).val.charpoly = (ρ g).val.charpoly := by
  rw [map_mul, map_mul, map_inv]
  exact charpoly_conj _ _

theorem isRegSS_conjG {g : G} (h : G) (hg : IsRegSS (ρ g).val) :
    IsRegSS (ρ (h * g * h⁻¹)).val := by
  unfold IsRegSS
  rw [charpoly_conjG]
  exact hg

theorem mem_centralizer_conj {g x : G} (h : G) (hx : x ∈ Subgroup.centralizer {g}) :
    h * x * h⁻¹ ∈ Subgroup.centralizer {h * g * h⁻¹} := by
  rw [Subgroup.mem_centralizer_singleton_iff] at hx ⊢
  calc h * x * h⁻¹ * (h * g * h⁻¹) = h * (x * g) * h⁻¹ := by group
    _ = h * (g * x) * h⁻¹ := by rw [hx]
    _ = h * g * h⁻¹ * (h * x * h⁻¹) := by group

theorem mem_centralizer_iff_mem_torus (hρ : Function.Injective ρ) {y z : G} :
    y ∈ Subgroup.centralizer {z} ↔ ρ y ∈ torus (ρ z) := by
  rw [torus, Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff,
    ← map_mul, ← map_mul, hρ.eq_iff]

/-- A regular semisimple element of the centraliser of a regular semisimple `g` has the same
centraliser. -/
theorem torus_eq_of_mem_of_isRegSS_G (hρ : Function.Injective ρ) {g x : G}
    (hg : IsRegSS (ρ g).val) (hx : x ∈ Subgroup.centralizer {g}) (hxr : IsRegSS (ρ x).val) :
    Subgroup.centralizer {x} = Subgroup.centralizer {g} := by
  have h := torus_eq_of_mem_of_isRegSS hg ((mem_centralizer_iff_mem_torus hρ).1 hx) hxr
  ext y
  rw [mem_centralizer_iff_mem_torus hρ, mem_centralizer_iff_mem_torus hρ, h]

/-- The orbit–stabiliser count for `A ^ m` acting on `g ∈ A ^ j` by conjugation. -/
theorem ncard_pow_le_mulG [Finite G] {A : Set G} (hA : IsSymmGen A)
    (m j : ℕ) {g : G} (hg : g ∈ A ^ j) :
    (A ^ m).ncard ≤ (A ^ (2 * m) ∩ (Subgroup.centralizer {g} : Set G)).ncard *
      (A ^ (m + j + m) ∩ charpolyFibreG ρ (ρ g).val.charpoly).ncard := by
  classical
  have := Fintype.ofFinite G
  have hinv : ∀ {k : ℕ} {x}, x ∈ A ^ k → x⁻¹ ∈ A ^ k := by
    intro k x hx
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [pow_zero, Set.mem_one] at hx ⊢
      rw [hx, inv_one]
    · exact (hA.pow hk.ne').inv_mem hx
  let s := (A ^ m).toFinset
  let t := (A ^ (m + j + m) ∩ charpolyFibreG ρ (ρ g).val.charpoly).toFinset
  have key := Finset.card_le_mul_card_image_of_maps_to (s := s) (t := t)
    (f := fun a => a * g * a⁻¹) (fun a ha => by
      rw [Set.mem_toFinset] at ha ⊢
      refine ⟨?_, charpoly_conjG a g⟩
      rw [pow_add, pow_add]
      exact Set.mul_mem_mul (Set.mul_mem_mul ha hg) (hinv ha))
    (A ^ (2 * m) ∩ (Subgroup.centralizer {g} : Set G)).ncard (by
      intro y hy
      rcases (s.filter fun a => a * g * a⁻¹ = y).eq_empty_or_nonempty with h0 | ⟨a₀, ha₀⟩
      · rw [h0]; simp
      rw [Finset.mem_filter, Set.mem_toFinset] at ha₀
      rw [Set.ncard_eq_toFinset_card']
      refine Finset.card_le_card_of_injOn (fun a => a₀⁻¹ * a) ?_ ?_
      · intro a ha
        rw [Finset.mem_coe, Finset.mem_filter, Set.mem_toFinset] at ha
        rw [Finset.mem_coe, Set.mem_toFinset]
        refine ⟨?_, ?_⟩
        · rw [two_mul, pow_add]
          exact Set.mul_mem_mul (hinv ha₀.1) ha.1
        · rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
          change a₀⁻¹ * a * g = g * (a₀⁻¹ * a)
          calc a₀⁻¹ * a * g = a₀⁻¹ * (a * g * a⁻¹) * a := by group
            _ = a₀⁻¹ * (a₀ * g * a₀⁻¹) * a := by rw [ha.2, ha₀.2]
            _ = g * (a₀⁻¹ * a) := by group
      · intro a _ b _ hab
        exact mul_left_cancel hab)
  rwa [Set.ncard_eq_toFinset_card' (A ^ m),
    Set.ncard_eq_toFinset_card' (A ^ (m + j + m) ∩ charpolyFibreG ρ (ρ g).val.charpoly)]

/-- Distinct tori have disjoint sets of regular semisimple elements. -/
theorem sum_ncard_regSS_leG [Finite G] (hρ : Function.Injective ρ) (S : Set G)
    (T : Finset (Subgroup G))
    (hT : ∀ t ∈ T, ∃ g : G, IsRegSS (ρ g).val ∧ t = Subgroup.centralizer {g}) :
    ∑ t ∈ T, (S ∩ {x | x ∈ t ∧ IsRegSS (ρ x).val}).ncard ≤ S.ncard := by
  classical
  have := Fintype.ofFinite G
  simp_rw [Set.ncard_eq_toFinset_card']
  rw [← Finset.card_biUnion]
  · apply Finset.card_le_card
    intro x hx
    obtain ⟨t, -, hx⟩ := Finset.mem_biUnion.1 hx
    rw [Set.mem_toFinset] at hx ⊢
    exact hx.1
  · intro t ht t' ht' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    rw [Set.mem_toFinset] at hx hx'
    obtain ⟨g, hg, rfl⟩ := hT t ht
    obtain ⟨g', hg', rfl⟩ := hT t' ht'
    exact hne ((torus_eq_of_mem_of_isRegSS_G hρ hg hx.2.1 hx.2.2).symm.trans
      (torus_eq_of_mem_of_isRegSS_G hρ hg' hx'.2.1 hx'.2.2))

/-! ### Transport of the dimensional estimates from `ρ '' A ⊆ SL_n(F)` to `A ⊆ G` -/

theorem ncard_image_pow (hρ : Function.Injective ρ) (A : Set G) (m : ℕ) :
    ((ρ '' A) ^ m).ncard = (A ^ m).ncard := by
  rw [← Set.image_pow, Set.ncard_image_of_injective _ hρ]

theorem ncard_inter_charpolyFibreG (hρ : Function.Injective ρ) (S : Set G) (χ : Polynomial F) :
    (S ∩ charpolyFibreG ρ χ).ncard = (ρ '' S ∩ charpolyFibre χ).ncard := by
  rw [← Set.ncard_image_of_injective _ hρ]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨hxS, hx⟩, rfl⟩
    exact ⟨⟨x, hxS, rfl⟩, hx⟩
  · rintro ⟨⟨x, hxS, rfl⟩, hx⟩
    exact ⟨x, ⟨hxS, hx⟩, rfl⟩

theorem ncard_inter_torusNonRegSSG_le [Finite G] (hρ : Function.Injective ρ) (S : Set G)
    (g : G) : (S ∩ torusNonRegSSG ρ g).ncard ≤ (ρ '' S ∩ torusNonRegSS (ρ g)).ncard := by
  rw [← Set.ncard_image_of_injective _ hρ]
  refine Set.ncard_le_ncard ?_ (((Set.toFinite S).image ρ).subset Set.inter_subset_left)
  rintro y ⟨x, ⟨hxS, hxT, hxR⟩, rfl⟩
  exact ⟨⟨x, hxS, rfl⟩, (mem_centralizer_iff_mem_torus hρ).1 hxT, hxR⟩

/-- The two dimensional estimates for `A ⊆ G` follow from those for `ρ '' A ⊆ SL_n(F)` (for
instance from `dimEstimates_of_adIrred` applied to `ρ '' A`). -/
theorem dimEstG_of_image [Finite G] (hρ : Function.Injective ρ) {A : Set G} {m M : ℕ}
    {C C' e e' : ℝ}
    (h : (∀ χ : Polynomial F, χ.Separable →
        (((ρ '' A) ^ m ∩ charpolyFibre χ).ncard : ℝ) ≤ C * (((ρ '' A) ^ M).ncard : ℝ) ^ e) ∧
      (∀ g : SpecialLinearGroup n F, IsRegSS g.val →
        (((ρ '' A) ^ m ∩ torusNonRegSS g).ncard : ℝ) ≤ C' * (((ρ '' A) ^ M).ncard : ℝ) ^ e')) :
    (∀ χ : Polynomial F, χ.Separable →
        ((A ^ m ∩ charpolyFibreG ρ χ).ncard : ℝ) ≤ C * ((A ^ M).ncard : ℝ) ^ e) ∧
      (∀ g : G, IsRegSS (ρ g).val →
        ((A ^ m ∩ torusNonRegSSG ρ g).ncard : ℝ) ≤ C' * ((A ^ M).ncard : ℝ) ^ e') := by
  refine ⟨fun χ hχ => ?_, fun g hg => ?_⟩
  · have := h.1 χ hχ
    rw [ncard_image_pow hρ A M, ← Set.image_pow, ← ncard_inter_charpolyFibreG hρ] at this
    exact this
  · have := h.2 (ρ g) hg
    rw [ncard_image_pow hρ, ← Set.image_pow] at this
    exact le_trans (by exact_mod_cast ncard_inter_torusNonRegSSG_le hρ _ g) this

set_option maxHeartbeats 1600000 in
-- the proof is long (copied from `growth`)
/-- **Theorem 5.6** (BDH, `th:growth`) for a finite group `G` with an injective homomorphism
`ρ : G →* SL_n(F)`, `n ≥ 2`. The inputs specific to the group are the hypotheses `hreg` (a regular
semisimple element), `htori` (many conjugate tori, with constant `κ`) and `hlarge` (large sets
are cube-generating); `hCl` and `hT` are the two dimensional estimates. Then for every `m ≥ 1`,
either `A ^ (6 m) = G` or
`|A ^ (4 a m + a (k + 2) + b)| ≥ |A ^ m| ^ (1 + 1 / (4 n²)) / (6 κ C₁ C₁')²`, where `k = escSteps n`. -/
theorem growthG {G : Type*} [Group G] [Finite G] {n : Type} [Fintype n] [DecidableEq n]
    (hn : 2 ≤ Fintype.card n) {F : Type} [Field F] (ρ : G →* SpecialLinearGroup n F)
    (hρ : Function.Injective ρ) {q κ : ℕ} (hq : 1 ≤ q) (hκ : 1 ≤ κ)
    (hreg : ∃ g : G, IsRegSS (ρ g).val)
    (htori : ∀ g : G, IsRegSS (ρ g).val →
      q ^ (Fintype.card n ^ 2 - Fintype.card n) ≤ κ * (conjToriG g).ncard)
    (hlarge : ∀ B : Set G,
      3 * (q : ℝ) ^ ((Fintype.card n : ℝ) ^ 2 - 1 - 1 / 3) ≤ (B.ncard : ℝ) → B ^ 3 = Set.univ)
    {A : Set G} (hA : IsSymmGen A)
    {C₁ C₁' : ℝ} {a b : ℕ} (hC₁ : 1 ≤ C₁) (hC₁' : 1 ≤ C₁') (ha : 1 ≤ a)
    (hCl : ∀ m : ℕ, 1 ≤ m → ∀ χ : Polynomial F, χ.Separable →
      ((A ^ m ∩ charpolyFibreG ρ χ).ncard : ℝ) ≤
        C₁ * ((A ^ (a * m + b)).ncard : ℝ) ^ ((Fintype.card n : ℝ) / (Fintype.card n + 1)))
    (hT : ∀ m : ℕ, 1 ≤ m → ∀ g : G, IsRegSS (ρ g).val →
      ((A ^ m ∩ torusNonRegSSG ρ g).ncard : ℝ) ≤
        C₁' * ((A ^ (a * m + b)).ncard : ℝ) ^
          (((Fintype.card n : ℝ) - 2) / ((Fintype.card n : ℝ) ^ 2 - 1)))
    {m : ℕ} (hm : 1 ≤ m) :
    A ^ (6 * m) = Set.univ ∨
      ((A ^ m).ncard : ℝ) ^ (1 + 1 / (4 * (Fintype.card n : ℝ) ^ 2)) ≤
        (6 * κ * C₁ * C₁') ^ 2 *
          ((A ^ (4 * a * m + (a * (escSteps (Fintype.card n) + 2) + b))).ncard : ℝ) := by
  classical
  have := Fintype.ofFinite G
  set N := Fintype.card n with hNdef
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
  have mono : ∀ {i j : ℕ}, i ≤ j → A ^ i ⊆ A ^ j := fun h => Set.pow_subset_pow_right hA.one_mem h
  obtain ⟨k, hk, g₀, hg₀, hg₀r⟩ := exists_mem_pow_isRegSS_G ρ hA hreg
  replace hk : k < escSteps N := hk
  set M := 4 * a * m + (a * (escSteps N + 2) + b) with hM
  set X : ℝ := ((A ^ m).ncard : ℝ) with hX
  set Y : ℝ := ((A ^ M).ncard : ℝ) with hY
  have hle : ∀ {i : ℕ}, i ≤ M → ((A ^ i).ncard : ℝ) ≤ Y := fun h => by
    rw [hY]; exact_mod_cast Set.ncard_le_ncard (mono h)
  have hY1 : 1 ≤ Y := by
    have : 0 < (A ^ M).ncard :=
      (Set.ncard_pos (Set.toFinite _)).2 ⟨1, Set.one_mem_pow hA.one_mem⟩
    rw [hY]; exact_mod_cast this
  have hY0 : 0 < Y := by linarith
  have hX0 : 0 ≤ X := Nat.cast_nonneg _
  have hκr : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hκ0 : (0 : ℝ) ≤ κ := by linarith
  have hC0 : 0 ≤ C₁ := by linarith
  have hC0' : 0 ≤ C₁' := by linarith
  have hCC : 1 ≤ C₁ * C₁' := one_le_mul_of_one_le_of_one_le hC₁ hC₁'
  have hκC : C₁ ≤ κ * C₁ := le_mul_of_one_le_left hC0 hκr
  have hc : 1 ≤ 6 * (κ : ℝ) * C₁ * C₁' := by nlinarith
  set α : ℝ := ((N : ℝ) - 2) / ((N : ℝ) ^ 2 - 1) with hα
  set β : ℝ := (N : ℝ) / (N + 1) with hβ
  have hα0 : 0 ≤ α := div_nonneg (by linarith) (by nlinarith)
  have hβ0 : 0 ≤ β := by positivity
  have hη0 : (0 : ℝ) ≤ 1 / (4 * (N : ℝ) ^ 2) := by positivity
  have hη1 : 1 / (4 * (N : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  -- the two dimensional estimates, with `Y` on the right
  have hClY : ∀ j ≤ k + 2 * m + 2, ∀ χ : Polynomial F, χ.Separable →
      ((A ^ (m + j + m) ∩ charpolyFibreG ρ χ).ncard : ℝ) ≤ C₁ * Y ^ β := by
    intro j hj χ hχ
    refine (hCl (m + j + m) (by omega) χ hχ).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    refine Real.rpow_le_rpow (Nat.cast_nonneg _) (hle ?_) hβ0
    have h1 : a * (m + j + m) ≤ a * (4 * m + (escSteps N + 2)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : a * (4 * m + (escSteps N + 2)) = 4 * a * m + a * (escSteps N + 2) := by ring
    omega
  have hTY : ∀ g : G, IsRegSS (ρ g).val →
      ((A ^ (2 * m) ∩ torusNonRegSSG ρ g).ncard : ℝ) ≤ C₁' * Y ^ α := by
    intro g hg
    refine (hT (2 * m) (by omega) g hg).trans (mul_le_mul_of_nonneg_left ?_ hC0')
    refine Real.rpow_le_rpow (Nat.cast_nonneg _) (hle ?_) hα0
    have h1 : a * (2 * m) ≤ 4 * a * m := by nlinarith
    omega
  -- the bound that ends Cases 1 and 2a
  have fin1 : X ≤ 2 * (C₁ * C₁') * Y ^ (β + α) →
      X ^ (1 + 1 / (4 * (N : ℝ) ^ 2)) ≤ (6 * κ * C₁ * C₁') ^ 2 * Y := by
    intro h
    refine rpow_le_sq_mul hX0 hY1 hc hη0 hη1 (exponent_one_le hN2) (h.trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : C₁ * C₁' ≤ κ * C₁ * C₁' := mul_le_mul_of_nonneg_right hκC hC0'
    nlinarith
  by_cases hinv : ∀ h : G,
      ∃ x ∈ A ^ (k + 2 * m), x ∈ Subgroup.centralizer {h * g₀ * h⁻¹} ∧ IsRegSS (ρ x).val
  swap
  · -- Case 1: an involved torus with a conjugate by an element of `A` that is not involved
    right
    apply fin1
    obtain ⟨g, hgK, hgr, h, hhA, hnot⟩ : ∃ g ∈ A ^ (k + 2 * m), IsRegSS (ρ g).val ∧ ∃ h ∈ A,
        ∀ x ∈ A ^ (k + 2 * m), x ∈ Subgroup.centralizer {h * g * h⁻¹} → ¬ IsRegSS (ρ x).val := by
      by_contra hcon
      push Not at hcon
      apply hinv
      have step : ∀ i : ℕ, ∀ h ∈ A ^ i,
          ∃ x ∈ A ^ (k + 2 * m), x ∈ Subgroup.centralizer {h * g₀ * h⁻¹} ∧ IsRegSS (ρ x).val := by
        intro i
        induction i with
        | zero =>
          intro h hh
          rw [pow_zero, Set.mem_one] at hh
          subst hh
          refine ⟨g₀, mono (by omega) hg₀, ?_, hg₀r⟩
          simp [Subgroup.mem_centralizer_singleton_iff]
        | succ i ih =>
          intro h hh
          rw [pow_succ'] at hh
          obtain ⟨u, hu, w, hw, rfl⟩ := Set.mem_mul.1 hh
          obtain ⟨x, hxK, hxT, hxr⟩ := ih w hw
          obtain ⟨y, hyK, hyT, hyr⟩ := hcon x hxK hxr u hu
          refine ⟨y, hyK, ?_, hyr⟩
          have e : u * w * g₀ * (u * w)⁻¹ = u * (w * g₀ * w⁻¹) * u⁻¹ := by group
          rw [e, ← torus_eq_of_mem_of_isRegSS_G hρ (isRegSS_conjG u (isRegSS_conjG w hg₀r))
            (mem_centralizer_conj u hxT) (isRegSS_conjG u hxr)]
          exact hyT
      intro h
      obtain ⟨i, hi⟩ := hA.exists_mem_pow h
      exact step i h hi
    have hg'r : IsRegSS (ρ (h * g * h⁻¹)).val := isRegSS_conjG h hgr
    have hg'K : h * g * h⁻¹ ∈ A ^ (k + 2 * m + 2) := by
      have e : k + 2 * m + 2 = 1 + (k + 2 * m) + 1 := by ring
      rw [e, pow_add, pow_add, pow_one]
      exact Set.mul_mem_mul (Set.mul_mem_mul hhA hgK) (hA.inv_mem hhA)
    have h1 := ncard_pow_le_mulG (ρ := ρ) hA m _ hg'K
    have h2 : A ^ (2 * m) ∩ Subgroup.centralizer {h * g * h⁻¹} ⊆
        A ^ (2 * m) ∩ torusNonRegSSG ρ (h * g * h⁻¹) :=
      fun x hx => ⟨hx.1, hx.2, hnot x (mono (by omega) hx.1) hx.2⟩
    have h3 : ((A ^ (2 * m) ∩ Subgroup.centralizer {h * g * h⁻¹}).ncard : ℝ) ≤ C₁' * Y ^ α :=
      le_trans (by exact_mod_cast Set.ncard_le_ncard h2) (hTY _ hg'r)
    have h4 := hClY _ le_rfl _ hg'r
    calc X ≤ ((A ^ (2 * m) ∩ Subgroup.centralizer {h * g * h⁻¹}).ncard : ℝ) *
          ((A ^ (m + (k + 2 * m + 2) + m) ∩
            charpolyFibreG ρ (ρ (h * g * h⁻¹)).val.charpoly).ncard : ℝ) := by
            rw [hX]; exact_mod_cast h1
      _ ≤ (C₁' * Y ^ α) * (C₁ * Y ^ β) :=
          mul_le_mul h3 h4 (Nat.cast_nonneg _) (by positivity)
      _ = C₁ * C₁' * Y ^ (β + α) := by rw [Real.rpow_add hY0]; ring
      _ ≤ 2 * (C₁ * C₁') * Y ^ (β + α) := by
          have : 0 ≤ C₁ * C₁' * Y ^ (β + α) := by positivity
          linarith
  -- Case 2: every conjugate of the Subgroup.centralizer {of} `g₀` is involved
  by_cases h2a : X ≤ 2 * (C₁ * C₁') * Y ^ (β + α)
  · exact Or.inr (fin1 h2a)
  push Not at h2a
  set Z : ℝ := ((A ^ (2 * m)).ncard : ℝ) with hZ
  have hZY : Z ≤ Y := hle (by nlinarith)
  have hZ1 : 1 ≤ Z := by
    have : 0 < (A ^ (2 * m)).ncard :=
      (Set.ncard_pos (Set.toFinite _)).2 ⟨1, Set.one_mem_pow hA.one_mem⟩
    rw [hZ]; exact_mod_cast this
  have hZ0 : 0 < Z := by linarith
  set T := (conjToriG g₀).toFinset with hTdef
  have hTform : ∀ t ∈ T, ∃ h : G, Subgroup.centralizer {h * g₀ * h⁻¹} = t := by
    intro t ht
    rw [hTdef, Set.mem_toFinset] at ht
    exact ht
  -- each Subgroup.centralizer {contributes} many regular semisimple elements
  have hone : ∀ t ∈ T, X ≤ 2 * (C₁ * Y ^ β) *
      ((A ^ (2 * m) ∩ {x | x ∈ t ∧ IsRegSS (ρ x).val}).ncard : ℝ) := by
    intro t ht
    obtain ⟨h, rfl⟩ := hTform t ht
    obtain ⟨x, hxK, hxT, hxr⟩ := hinv h
    have hxt : Subgroup.centralizer {x} = Subgroup.centralizer {h * g₀ * h⁻¹} :=
      torus_eq_of_mem_of_isRegSS_G hρ (isRegSS_conjG h hg₀r) hxT hxr
    rw [← hxt]
    set s := (A ^ (2 * m) ∩ {y | y ∈ Subgroup.centralizer {x} ∧ IsRegSS (ρ y).val}).ncard
    have h1 := ncard_pow_le_mulG (ρ := ρ) hA m _ hxK
    have h4 := hClY (k + 2 * m) (by omega) _ hxr
    have h5 : (A ^ (2 * m) ∩ Subgroup.centralizer {x}).ncard ≤
        s + (A ^ (2 * m) ∩ torusNonRegSSG ρ x).ncard := by
      refine le_trans (Set.ncard_le_ncard ?_) (Set.ncard_union_le _ _)
      intro y hy
      by_cases hyr : IsRegSS (ρ y).val
      · exact Or.inl ⟨hy.1, hy.2, hyr⟩
      · exact Or.inr ⟨hy.1, hy.2, hyr⟩
    have h6 : ((A ^ (2 * m) ∩ Subgroup.centralizer {x}).ncard : ℝ) ≤ s + C₁' * Y ^ α := by
      have : ((A ^ (2 * m) ∩ Subgroup.centralizer {x}).ncard : ℝ) ≤
          s + ((A ^ (2 * m) ∩ torusNonRegSSG ρ x).ncard : ℝ) := by exact_mod_cast h5
      linarith [hTY x hxr]
    have h7 : X ≤ (s + C₁' * Y ^ α) * (C₁ * Y ^ β) := by
      calc X ≤ ((A ^ (2 * m) ∩ Subgroup.centralizer {x}).ncard : ℝ) *
            ((A ^ (m + (k + 2 * m) + m) ∩ charpolyFibreG ρ (ρ x).val.charpoly).ncard : ℝ) := by
              rw [hX]; exact_mod_cast h1
        _ ≤ _ := mul_le_mul h6 h4 (Nat.cast_nonneg _) (by positivity)
    have h8 : (s + C₁' * Y ^ α) * (C₁ * Y ^ β) =
        s * (C₁ * Y ^ β) + C₁ * C₁' * Y ^ (β + α) := by
      rw [Real.rpow_add hY0]; ring
    rw [h8] at h7
    linarith
  have hsum : (T.card : ℝ) * X ≤ 2 * (C₁ * Y ^ β) * Z := by
    have h1 := sum_ncard_regSS_leG hρ (A ^ (2 * m)) T (fun t ht => by
      obtain ⟨h, rfl⟩ := hTform t ht
      exact ⟨_, isRegSS_conjG h hg₀r, rfl⟩)
    have h1' : ∑ t ∈ T, ((A ^ (2 * m) ∩ {x | x ∈ t ∧ IsRegSS (ρ x).val}).ncard : ℝ) ≤ Z := by
      rw [hZ]; exact_mod_cast h1
    calc (T.card : ℝ) * X = ∑ _t ∈ T, X := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ T, 2 * (C₁ * Y ^ β) *
          ((A ^ (2 * m) ∩ {x | x ∈ t ∧ IsRegSS (ρ x).val}).ncard : ℝ) := Finset.sum_le_sum hone
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left h1' (by positivity)
  set qr : ℝ := (q : ℝ) with hqr
  have hq0 : 0 < qr := by
    have : 0 < q := hq
    rw [hqr]; exact_mod_cast this
  have hD : qr ^ ((N : ℝ) ^ 2 - N) ≤ κ * T.card := by
    have h1 := htori g₀ hg₀r
    rw [Set.ncard_eq_toFinset_card'] at h1
    have h2 : (qr ^ (N ^ 2 - N) : ℝ) ≤ κ * T.card := by
      rw [hqr]
      exact_mod_cast h1
    have h3 : ((N ^ 2 - N : ℕ) : ℝ) = (N : ℝ) ^ 2 - N := by
      rw [Nat.cast_sub (by nlinarith)]; push_cast; rfl
    rwa [← h3, Real.rpow_natCast]
  by_cases hbig : 3 * qr ^ ((N : ℝ) ^ 2 - 1 - 1 / 3) ≤ Z
  · left
    have h := hlarge (A ^ (2 * m)) hbig
    rwa [← pow_mul, show 2 * m * 3 = 6 * m by ring] at h
  right
  push Not at hbig
  set θ : ℝ := ((N : ℝ) ^ 2 - N) / ((N : ℝ) ^ 2 - 1 - 1 / 3) with hθ
  have hd0 : 0 < (N : ℝ) ^ 2 - 1 - 1 / 3 := by nlinarith
  have hθ0 : 0 ≤ θ := div_nonneg (by nlinarith) hd0.le
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hd0]; linarith
  have hZθ : Z ^ θ ≤ 3 * qr ^ ((N : ℝ) ^ 2 - N) := by
    calc Z ^ θ ≤ (3 * qr ^ ((N : ℝ) ^ 2 - 1 - 1 / 3)) ^ θ :=
          Real.rpow_le_rpow hZ0.le hbig.le hθ0
      _ = 3 ^ θ * qr ^ ((N : ℝ) ^ 2 - N) := by
        have hθe : ((N : ℝ) ^ 2 - 1 - 1 / 3) * θ = (N : ℝ) ^ 2 - N := by
          rw [hθ, mul_comm]; exact div_mul_cancel₀ _ hd0.ne'
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hq0.le, hθe]
      _ ≤ 3 ^ (1 : ℝ) * qr ^ ((N : ℝ) ^ 2 - N) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hθ1)
          (by positivity)
      _ = _ := by rw [Real.rpow_one]
  have hZX : Z ^ θ * X ≤ Z ^ θ * (6 * κ * C₁ * (Y ^ β * Z ^ (1 - θ))) := by
    calc Z ^ θ * X ≤ 3 * (κ * T.card) * X := by
          have h3 : Z ^ θ ≤ 3 * (κ * T.card) := by linarith only [hZθ, hD]
          exact mul_le_mul_of_nonneg_right h3 hX0
      _ = 3 * κ * (T.card * X) := by ring
      _ ≤ 3 * κ * (2 * (C₁ * Y ^ β) * Z) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 6 * κ * C₁ * Y ^ β * (Z ^ θ * Z ^ (1 - θ)) := by
          rw [← Real.rpow_add hZ0, add_sub_cancel, Real.rpow_one]; ring
      _ = _ := by ring
  have hXle : X ≤ 6 * κ * C₁ * (Y ^ β * Z ^ (1 - θ)) :=
    le_of_mul_le_mul_left hZX (by positivity)
  refine rpow_le_sq_mul hX0 hY1 hc hη0 hη1 (exponent_two_le hN2) (hXle.trans ?_)
  rw [Real.rpow_add hY0]
  have h1 : Z ^ (1 - θ) ≤ Y ^ (1 - θ) := Real.rpow_le_rpow hZ0.le hZY (by linarith)
  have h2 : 6 * (κ : ℝ) * C₁ ≤ 6 * κ * C₁ * C₁' :=
    le_mul_of_one_le_right (by positivity) hC₁'
  exact mul_le_mul h2 (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
    (by positivity)


/-- **Lemma M** for a finite group `G` with an injective homomorphism `ρ : G →* SL_n(F)`: the
diameter bound from `growthG`, with explicit constants. `q` is any integer `≥ 2` with
`|G| ≤ q ^ (n²)` for which `htori` and `hlarge` hold. -/
theorem cayleyDiam_le_largeG {G : Type*} [Group G] [Finite G] {n : Type} [Fintype n]
    [DecidableEq n] (hn : 2 ≤ Fintype.card n) {F : Type} [Field F]
    (ρ : G →* SpecialLinearGroup n F) (hρ : Function.Injective ρ) {q κ : ℕ} (hq2 : 2 ≤ q)
    (hκ : 1 ≤ κ) (hcardG : Nat.card G ≤ q ^ (Fintype.card n ^ 2))
    (hreg : ∃ g : G, IsRegSS (ρ g).val)
    (htori : ∀ g : G, IsRegSS (ρ g).val →
      q ^ (Fintype.card n ^ 2 - Fintype.card n) ≤ κ * (conjToriG g).ncard)
    (hlarge : ∀ B : Set G,
      3 * (q : ℝ) ^ ((Fintype.card n : ℝ) ^ 2 - 1 - 1 / 3) ≤ (B.ncard : ℝ) → B ^ 3 = Set.univ)
    {S : Set G} (hS : IsSymmGen S)
    {C₁ C₁' : ℝ} {a b : ℕ} (hC₁ : 1 ≤ C₁) (hC₁' : 1 ≤ C₁') (ha : 1 ≤ a)
    (hDE : ∀ A : Set G, IsSymmGen A → ∀ m : ℕ, 1 ≤ m →
      (∀ χ : Polynomial F, χ.Separable →
        ((A ^ m ∩ charpolyFibreG ρ χ).ncard : ℝ) ≤ C₁ *
          ((A ^ (a * m + b)).ncard : ℝ) ^ ((Fintype.card n : ℝ) / (Fintype.card n + 1))) ∧
      (∀ g : G, IsRegSS (ρ g).val →
        ((A ^ m ∩ torusNonRegSSG ρ g).ncard : ℝ) ≤ C₁' *
          ((A ^ (a * m + b)).ncard : ℝ) ^
            (((Fintype.card n : ℝ) - 2) / ((Fintype.card n : ℝ) ^ 2 - 1))))
    {c1 c1' : ℕ} (hc1 : C₁ ≤ c1) (hc1' : C₁' ≤ c1') :
    cayleyDiam G S ≤
      ((6 * κ * c1 * c1') ^ 2) ^ (8 * Fintype.card n ^ 2) *
        (6 * ((1 + (a * (escSteps (Fintype.card n) + 2) + b)) *
          (4 * a) ^ (8 * Fintype.card n ^ 2 *
            (Nat.log 2 (2 * Nat.log 2 q * Fintype.card n ^ 2) + 1)))) := by
  set N := Fintype.card n with hNdef
  set r := Nat.log 2 q
  set j := Nat.log 2 (2 * r * N ^ 2) + 1
  set J := ((6 * κ * c1 * c1') ^ 2) ^ (8 * N ^ 2) with hJdef
  have hN2 : 2 ≤ N := hn
  have hr1 : 1 ≤ r := Nat.log_pos one_lt_two hq2
  have hc1n : 1 ≤ c1 := by exact_mod_cast hC₁.trans hc1
  have hc1n' : 1 ≤ c1' := by exact_mod_cast hC₁'.trans hc1'
  have hX1 : 1 ≤ 6 * κ * c1 * c1' := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 1 ≤ 6 by norm_num) hκ) hc1n) hc1n'
    simpa using this
  have hJ1 : 1 ≤ J := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ hX1)
  have hJ0 : J ≠ 0 := by omega
  have hB : IsSymmGen (S ^ J) := hS.pow hJ0
  set R := 6 * ((1 + (a * (escSteps N + 2) + b)) * (4 * a) ^ (8 * N ^ 2 * j))
  suffices hdB : cayleyDiam _ (S ^ J) ≤ R from
    (cayleyDiam_le_mul hS hJ0).trans (Nat.mul_le_mul_left J hdB)
  by_cases hu : S ^ J = Set.univ
  · have h1 : cayleyDiam _ (S ^ J) ≤ 1 := cayleyDiam_le hB.one_mem (by rw [pow_one]; exact hu)
    have : 0 < (4 * a) ^ (8 * N ^ 2 * j) := pow_pos (by omega) _
    have : 0 < R := Nat.mul_pos (by norm_num) (Nat.mul_pos (by omega) this)
    omega
  have hcard := succ_le_ncard_pow hS J hu
  set θ : ℝ := ((8 * N ^ 2 : ℕ) : ℝ)⁻¹ with hθdef
  have h8 : ((8 * N ^ 2 : ℕ) : ℝ) ≠ 0 := by
    have : 0 < 8 * N ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hθ : 0 < θ := by positivity
  apply cayleyDiam_le_of_growth hB hθ (ℓ₁ := 4 * a) (ℓ₀ := a * (escSteps N + 2) + b) (by omega)
    (by omega)
  · intro m hm
    rcases growthG hn ρ hρ (by omega) hκ hreg htori hlarge hB hC₁ hC₁' ha
      (fun m hm => (hDE _ hB m hm).1) (fun m hm => (hDE _ hB m hm).2) hm with h | h
    · exact Or.inl h
    right
    set x : ℝ := (((S ^ J) ^ m).ncard : ℝ)
    set y : ℝ := (((S ^ J) ^ (4 * a * m + (a * (escSteps N + 2) + b))).ncard : ℝ)
    set K1 : ℝ := 6 * (κ : ℝ) * C₁ * C₁'
    have hK1 : 1 ≤ K1 := by
      have : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
      have h6 : (1 : ℝ) ≤ 6 * (κ : ℝ) := by linarith
      have := one_le_mul_of_one_le_of_one_le h6 hC₁
      exact one_le_mul_of_one_le_of_one_le this hC₁'
    have hKc0 : 0 < K1 ^ 2 := by positivity
    have hxJ : (J : ℝ) < x := by
      have : J + 1 ≤ ((S ^ J) ^ m).ncard :=
        hcard.trans (Set.ncard_le_ncard (Set.subset_pow hB.one_mem (by omega)))
      have h' : (J : ℝ) < (((S ^ J) ^ m).ncard : ℝ) := by
        exact_mod_cast (Nat.lt_of_succ_le this)
      exact h'
    have hx0 : 0 < x := lt_of_le_of_lt (Nat.cast_nonneg _) hxJ
    have hKJ : (K1 ^ 2) ^ (8 * N ^ 2) ≤ (J : ℝ) := by
      rw [hJdef]
      push_cast
      apply pow_le_pow_left₀ (by positivity)
      apply pow_le_pow_left₀ (by linarith)
      have h0 : (0 : ℝ) ≤ 6 * (κ : ℝ) := by positivity
      have hC0 : (0 : ℝ) ≤ C₁ := by linarith
      calc K1 = 6 * (κ : ℝ) * C₁ * C₁' := rfl
        _ ≤ 6 * (κ : ℝ) * c1 * c1' := by gcongr
    have hKθ : K1 ^ 2 ≤ x ^ θ := by
      calc K1 ^ 2 = ((K1 ^ 2) ^ (8 * N ^ 2)) ^ θ := by
            rw [hθdef, Real.pow_rpow_inv_natCast (by positivity) (by positivity)]
        _ ≤ x ^ θ := Real.rpow_le_rpow (by positivity) (hKJ.trans hxJ.le) hθ.le
    have hη : (1 : ℝ) + 1 / (4 * (N : ℝ) ^ 2) = (1 + θ) + θ := by
      rw [hθdef]
      push_cast
      have : (N : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    rw [hη, Real.rpow_add hx0] at h
    have : x ^ (1 + θ) * K1 ^ 2 ≤ y * K1 ^ 2 := by
      calc x ^ (1 + θ) * K1 ^ 2 ≤ x ^ (1 + θ) * x ^ θ :=
            mul_le_mul_of_nonneg_left hKθ (by positivity)
        _ ≤ K1 ^ 2 * y := h
        _ = y * K1 ^ 2 := mul_comm _ _
    exact le_of_mul_le_mul_right this hKc0
  · have hG := hcardG
    have hqr : q < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self one_lt_two q
    have h1 : q ^ (N ^ 2) < 2 ^ ((r + 1) * N ^ 2) := by
      rw [pow_mul]
      exact Nat.pow_lt_pow_left hqr (by positivity)
    have h2 : (r + 1) * N ^ 2 ≤ 2 ^ j := by
      have h := Nat.lt_pow_succ_log_self one_lt_two (2 * r * N ^ 2)
      have : (r + 1) * N ^ 2 ≤ 2 * r * N ^ 2 := Nat.mul_le_mul_right _ (by omega)
      exact this.trans h.le
    have h3 : Nat.card G < 2 ^ 2 ^ j :=
      lt_of_le_of_lt hG (h1.trans_le (Nat.pow_le_pow_right two_pos h2))
    have hpow : (2 : ℝ) ≤ (1 + θ) ^ (8 * N ^ 2) := by
      have := one_add_mul_le_pow (a := θ) (by linarith) (8 * N ^ 2)
      rw [hθdef, mul_inv_cancel₀ h8] at this
      rw [hθdef]
      linarith
    calc (Nat.card G : ℝ) < ((2 ^ 2 ^ j : ℕ) : ℝ) := by exact_mod_cast h3
      _ = (2 : ℝ) ^ (((2 ^ j : ℕ)) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
      _ ≤ (2 : ℝ) ^ ((1 + θ) ^ (8 * N ^ 2 * j)) := by
        apply Real.rpow_le_rpow_of_exponent_le one_le_two
        rw [pow_mul]
        push_cast
        exact pow_le_pow_left₀ (by norm_num) hpow j

end Generic

end BDH
