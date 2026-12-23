import DiameterSLn.External.Halasi.AllTv

/-!
# Halasi §4: Lemmas 4.8, 4.9, 4.10 (short paths, one-way neighbours, bounded graphs)

Everything is over an **arbitrary field `F`** and any finite index type `n`; no `n ≥ 3` and no
finiteness is needed here (they enter only through the hypothesis `Subgroup.closure Y = ⊤` of Lemma
4.8, which `Graph.lean` provides for `Y ⊇ Y_1` over a finite field with `n ≥ 3`,
`closure_Y1_eq_top`). Conventions as in `Graph.lean` (`TvData`, `a.Edge b :⟺ φ_b(v_a) ≠ 0`,
`a.rootGroup = t^K`).

## Lengths

A length bound `ℓ_Z(t^K) ≤ N` is written `a.rootGroup ⊆ Z ^ N` (plain powers; `1 ∈ Z` follows
from any `b.rootGroup ⊆ Z`). Sets like `Y_3, Y_4, Y_5` are best taken as
`rootHull (W ^ N)` = the union of all root groups inside `W ^ N` (K-closed, `⊆ W ^ N`, consists of
`1` and transvections, contains every K-closed `Y ∋ 1` of transvections when `N ≥ 1`:
`kClosed_rootHull`, `rootHull_subset`, `rootHull_isTransvection`, `subset_rootHull_pow`,
`rootGroup_subset_rootHull`, `rootHull_mono`).

## Statements

* **Lemma 4.8** `lemma48`: `Y` K-closed, of transvections and `1`, `⟨Y⟩ = SL_n(F)`; `s, t` proper,
  `s.toSL ≠ t.toSL`, `¬ s.Edge t` ⟹ `∃ r, s.Edge r ∧ r.Edge t ∧ r.rootGroup ⊆ Y ^ (2 * Fintype.card
  n - 1)`. Set forms: `ShortPaths Y` (the conclusion of 4.8: any two distinct proper `s, t` have
  `s.Edge t` or a middle vertex `r` with `r^K ⊆ Y`), `shortPaths_pow` (for `Y ^ (2n-1)`),
  `shortPaths_rootHull` (for `Y_3 := rootHull (Y ^ (2n-1))`), `ShortPaths.mono`, `ShortPaths.dual`.
* **Lemma 4.9** `lemma49`: `ShortPaths Y`, a one-way edge `(a, b)` with `a^K, b^K ⊆ Y` (proper) ⟹
  every proper `r` has a proper `e` with `r.OneWay e`, `e.rootGroup ⊆ Y ^ 10`;
  `lemma49_dual`: a proper `s` with `s.OneWay r`, `s.rootGroup ⊆ Y ^ 10`. The case `k = 1` is
  `exists_oneWay_step`.
* **Lemma 4.10**, for any `Z` containing the root groups of the path vertices: `lemma410_three` (`a
  → b → c`, `a.OneWay b ∨ b.OneWay c`), `lemma410_four` (`a.OneWay b`, `b → c`, `c.OneWay d`),
  `lemma410_five` (`a.OneWay b`, `b → c → d`, `d.OneWay e`): `∃ s, s.v = v_first + v_last ∧ s.φ ≠ 0
  ∧ s.rootGroup ⊆ Z ^ 49`; duals `lemma410_*_dual`: `∃ t, t.φ = φ_first + φ_last ∧ t.v ≠ 0 ∧
  t.rootGroup ⊆ Z ^ 49`. No distinctness of the vertices and no `v_1 + v_k ≠ 0` is assumed (the
  consumer gets a transvection when `v_1 + v_k ≠ 0`). The engine is the strong form (S3)
  `rootGroup_mix_subset`: `x → y → z`, `z ↛ x`, `(x,y)` or `(y,z)` one-way ⟹ the root group of `1 +
  v_z ⊗ φ_x` (`mix z x _`) has length `≤ 4(ℓ_x + ℓ_y + ℓ_z)`; then `s = r_1 · (1 + v_k ⊗ φ_1)`
  (`exists_sum_of_mix`). The strong `k = 4` form is `rootGroup_mix_four`.
* **Step of Lemma 4.12** (4.9 + 4.8 + 4.10): `exists_sum_centre`: `ShortPaths Y`, a one-way edge
  `(a, b)` in `Y`, `rootHull (Y ^ 10) ⊆ Z`, proper `r, r'` with `r^K, r'^K ⊆ Z` ⟹ `∃ s, s.v = r.v +
  r'.v ∧ s.φ ≠ 0 ∧ s.rootGroup ⊆ Z ^ 49`; `exists_sum_axis` (dual: `t.φ = r.φ + r'.φ`, `t.v ≠ 0`).
  With `Y = Y_3`, `Y_4 = rootHull (Y_3 ^ 10)`, `Z = Y_4 ∪ r^K ∪ r'^K` this is exactly the induction
  step of 4.12.

* **Output for the assembly** (`AllTv.lean`'s `PathHyp`): `Y3 Y₂ = rootHull (Y₂ ^ (2n-1))`,
  `Y4 Y₂ = rootHull (Y3 Y₂ ^ 12)`; `pathHyp_Y4`: `Y₂` K-closed, of transvections and `1`,
  `Subgroup.closure Y₂ = ⊤`, with a one-way edge `(a, b)`, `a.toSL, b.toSL ∈ Y₂` (Cor. 4.7)
  ⟹ `PathHyp (Y4 Y₂)`. Lengths: `Y3_subset_pow`, `Y4_subset_pow_Y3`,
  `Y4_subset_pow : Y4 Y₂ ⊆ Y₂ ^ ((2n-1)·12)`, `Y4_subset_pow_of : Y₂ ⊆ X^{≤L} →
  Y4 Y₂ ⊆ X^{≤ L·(2n-1)·12}`. (12 rather than 10: `PathHyp.path` also asks for `a → r → b` when
  `b ∝ a`; there `r = m` or `m e_a m⁻¹` from the closed walk `a → e_a → m → a`.)

## Tools (reusable)

* `TvData.mix z x h = (v_z, φ_x)`; `comm_eq_smul_mix`; `rootGroup_smul`, `rootGroup_eq_of_eq_smul`,
  `rootGroup_eq_of_toSL_eq`; `edge_congr` (edges of proper data depend only on the transvection).
* Length rules: `rootGroup_comm_subset` (`2ℓ_b + 2ℓ_a`), `rootGroup_conj_subset` (`b^c a b^{-c}`,
  `2ℓ_b + ℓ_a`), `rootGroup_conj_toSL_subset`, `rootGroup_addV_subset` (`ℓ_a + ℓ_b`),
  `mul_mem_pow_add`, `subset_pow_of_le`, `rootGroup_subset_pow_one`.
* **Duality** (all "analogous" halves of [H]): `invTr g = (g⁻¹)ᵀ` (a `MonoidHom`, involutive:
  `invTr_invTr`, `image_invTr_image`); `TvData.dual a = (φ, v)`, `invTr_rt`, `rootGroup_dual`,
  `edge_dual_iff : a.dual.Edge b.dual ↔ b.Edge a`, `oneWay_dual_iff`, `Proper.dual`,
  `toSL_dual_ne`, `rootGroup_dual_subset(_image)`, `rootGroup_dual_subset_of` (transport back).
* Paths (Lemma 4.8): `IsPathVia`, `exists_isPathVia_of_reflTransGen`, `isPathVia_shortcut`,
  `conjChain`.
-/

open Matrix Matrix.SpecialLinearGroup Module
open scoped Pointwise

set_option linter.unusedSectionVars false

namespace Cited.Halasi

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

/-! ### Root groups and lengths -/

namespace TvData

variable (a b : TvData n F)

/-- The datum `(v_z, φ_x)`: centre of `z`, axis of `x` (needs `φ_x(v_z) = 0`, i.e. `z ↛ x`).
Its root group is that of the transvection `1 + v_z ⊗ φ_x`. -/
def mix (z x : TvData n F) (h : x.φ ⬝ᵥ z.v = 0) : TvData n F := ⟨z.v, x.φ, h⟩

omit [DecidableEq n] in
@[simp] theorem mix_v (z x : TvData n F) (h : x.φ ⬝ᵥ z.v = 0) : (mix z x h).v = z.v := rfl
omit [DecidableEq n] in
@[simp] theorem mix_φ (z x : TvData n F) (h : x.φ ⬝ᵥ z.v = 0) : (mix z x h).φ = x.φ := rfl

theorem rt_mem_rootGroup (c : F) : a.rt c ∈ a.rootGroup := ⟨c, rfl⟩

theorem toSL_mem_rootGroup : a.toSL ∈ a.rootGroup := ⟨1, rfl⟩

theorem one_mem_rootGroup : (1 : SpecialLinearGroup n F) ∈ a.rootGroup := ⟨0, a.rt_zero⟩

theorem toSL_inv_mem_rootGroup : a.toSL⁻¹ ∈ a.rootGroup := ⟨-1, (a.toSL_inv).symm⟩

/-- Rescaling the centre by `c ≠ 0` does not change the root group. -/
theorem rootGroup_smul {c : F} (hc : c ≠ 0) : (a.smul c).rootGroup = a.rootGroup := by
  ext g
  constructor
  · rintro ⟨d, rfl⟩; exact ⟨d * c, (a.rt_smul c d).symm⟩
  · rintro ⟨d, rfl⟩; exact ⟨d / c, by rw [rt_smul, div_mul_cancel₀ _ hc]⟩

theorem rootGroup_eq_of_eq_smul {a b : TvData n F} {c : F} (hc : c ≠ 0) (hv : b.v = c • a.v)
    (hφ : b.φ = a.φ) : b.rootGroup = a.rootGroup := by
  have : b = a.smul c := TvData.ext hv hφ
  rw [this, rootGroup_smul a hc]

/-- The root group only depends on the transvection. -/
theorem rootGroup_eq_of_toSL_eq {a b : TvData n F} (h : b.toSL = a.toSL) :
    b.rootGroup = a.rootGroup := by
  ext g
  constructor
  · rintro ⟨d, rfl⟩; exact ⟨d, (rt_eq_of_toSL_eq h d).symm⟩
  · rintro ⟨d, rfl⟩; exact ⟨d, rt_eq_of_toSL_eq h d⟩

omit [DecidableEq n] in
theorem comm_eq_smul_mix (z x : TvData n F) (h : x.φ ⬝ᵥ z.v = 0) :
    comm z x h = (mix z x h).smul (z.φ ⬝ᵥ x.v) := rfl

/-- Edges only depend on the transvections: proper data of the same transvection have the same
edges. -/
theorem edge_congr {a b : TvData n F} (ha : a.Proper) (h : b.toSL = a.toSL) (c : TvData n F) :
    (b.Edge c ↔ a.Edge c) ∧ (c.Edge b ↔ c.Edge a) := by
  obtain ⟨μ, hμ, hv, hφ⟩ := exists_smul_of_toSL_eq ha h
  simp [edge_iff, hv, hφ, dotProduct_smul, smul_dotProduct, hμ]

end TvData

open TvData

section Lengths

variable {Z : Set (SpecialLinearGroup n F)}

theorem mul_mem_pow_add {x y : SpecialLinearGroup n F} {k l : ℕ} (hx : x ∈ Z ^ k)
    (hy : y ∈ Z ^ l) : x * y ∈ Z ^ (k + l) := by
  rw [pow_add]; exact Set.mul_mem_mul hx hy

theorem one_mem_of_rootGroup_subset {a : TvData n F} {k : ℕ} (h : a.rootGroup ⊆ Z ^ k) :
    (1 : SpecialLinearGroup n F) ∈ Z ^ k :=
  h a.one_mem_rootGroup

theorem subset_pow_of_le {S : Set (SpecialLinearGroup n F)} (h1 : (1 : SpecialLinearGroup n F) ∈ Z)
    {k l : ℕ} (hkl : k ≤ l) (hS : S ⊆ Z ^ k) : S ⊆ Z ^ l :=
  hS.trans (Set.pow_subset_pow_right h1 hkl)

theorem rootGroup_subset_pow_one {a : TvData n F} (h : a.rootGroup ⊆ Z) : a.rootGroup ⊆ Z ^ 1 := by
  rwa [pow_one]

/-- Lengths of a commutator `[b^c, a]` (Lemma 2.1(b); K-closure carried by `b`). -/
theorem rootGroup_comm_subset {a b : TvData n F} (h : a.φ ⬝ᵥ b.v = 0) {la lb : ℕ}
    (ha : a.rootGroup ⊆ Z ^ la) (hb : b.rootGroup ⊆ Z ^ lb) :
    (comm b a h).rootGroup ⊆ Z ^ (2 * lb + 2 * la) := by
  rintro _ ⟨c, rfl⟩
  have e := rt_comm h c 1
  rw [mul_one, rt_inv, rt_inv] at e
  rw [← e, show 2 * lb + 2 * la = lb + la + lb + la by ring]
  exact mul_mem_pow_add (mul_mem_pow_add (mul_mem_pow_add (hb (b.rt_mem_rootGroup c))
    (ha (a.rt_mem_rootGroup 1))) (hb (b.rt_mem_rootGroup _))) (ha (a.rt_mem_rootGroup _))

/-- Lengths of a conjugate `b^c a b^{-c}` (Lemma 2.1(a)). -/
theorem rootGroup_conj_subset {a b : TvData n F} (c : F) {la lb : ℕ}
    (ha : a.rootGroup ⊆ Z ^ la) (hb : b.rootGroup ⊆ Z ^ lb) :
    (conj (b.smul c) a).rootGroup ⊆ Z ^ (2 * lb + la) := by
  rintro _ ⟨d, rfl⟩
  rw [← rt_conj_rt, rt_inv, show 2 * lb + la = lb + la + lb by ring]
  exact mul_mem_pow_add (mul_mem_pow_add (hb (b.rt_mem_rootGroup c)) (ha (a.rt_mem_rootGroup d)))
    (hb (b.rt_mem_rootGroup _))

/-- Lengths of a product with a common axis (Lemma 2.1(c)). -/
theorem rootGroup_addV_subset {a b : TvData n F} (h : a.φ = b.φ) {la lb : ℕ}
    (ha : a.rootGroup ⊆ Z ^ la) (hb : b.rootGroup ⊆ Z ^ lb) :
    (addV a b h).rootGroup ⊆ Z ^ (la + lb) := by
  rintro _ ⟨c, rfl⟩
  rw [← rt_mul_rt_of_φ_eq]
  exact mul_mem_pow_add (ha (a.rt_mem_rootGroup c)) (hb (b.rt_mem_rootGroup c))

end Lengths

/-! ### The root hull of a set -/

/-- The union of all root groups `t^K` contained in `W` ([H]: "the union of all transvection groups
in `W`"; e.g. `Y_5 = rootHull (Y_4 ^ N)`). It is K-closed, contained in `W`, and consists of `1`
and transvections. -/
def rootHull (W : Set (SpecialLinearGroup n F)) : Set (SpecialLinearGroup n F) :=
  {g | ∃ a : TvData n F, a.rootGroup ⊆ W ∧ g ∈ a.rootGroup}

theorem rootHull_subset (W : Set (SpecialLinearGroup n F)) : rootHull W ⊆ W := by
  rintro g ⟨a, ha, hg⟩; exact ha hg

theorem rootGroup_subset_rootHull {W : Set (SpecialLinearGroup n F)} {a : TvData n F}
    (h : a.rootGroup ⊆ W) : a.rootGroup ⊆ rootHull W :=
  fun _ hg => ⟨a, h, hg⟩

theorem rootHull_mono {W W' : Set (SpecialLinearGroup n F)} (h : W ⊆ W') :
    rootHull W ⊆ rootHull W' := by
  rintro g ⟨a, ha, hg⟩; exact ⟨a, ha.trans h, hg⟩

theorem kClosed_rootHull (W : Set (SpecialLinearGroup n F)) : KClosed (rootHull W) := by
  rintro b ⟨a, ha, d, hd⟩ c
  exact ⟨a, ha, c * d, (rt_of_toSL_eq_rt hd.symm c).symm⟩

theorem TvData.rt_eq_one_or_isTransvection (a : TvData n F) (c : F) :
    a.rt c = 1 ∨ (a.rt c).IsTransvection := by
  by_cases h : c • a.v = 0
  · left
    refine SL_ext ?_
    rw [coe_rt, ← smul_vecMulVec, h, zero_vecMulVec, Matrix.SpecialLinearGroup.coe_one, add_zero]
  · by_cases hφ : a.φ = 0
    · left
      refine SL_ext ?_
      rw [coe_rt, hφ, vecMulVec_zero, smul_zero, Matrix.SpecialLinearGroup.coe_one, add_zero]
    · right
      rw [← toSL_smul]
      exact isTransvection_toSL ⟨h, hφ⟩

theorem rootHull_isTransvection (W : Set (SpecialLinearGroup n F)) :
    ∀ y ∈ rootHull W, y = 1 ∨ y.IsTransvection := by
  rintro _ ⟨a, -, c, rfl⟩
  exact a.rt_eq_one_or_isTransvection c

/-- A K-closed `Y ∋ 1` of transvections lies in `rootHull (Y ^ N)` for `N ≥ 1`. -/
theorem subset_rootHull_pow {Y : Set (SpecialLinearGroup n F)} (hK : KClosed Y)
    (h1 : (1 : SpecialLinearGroup n F) ∈ Y) (hYT : ∀ y ∈ Y, y = 1 ∨ y.IsTransvection) {N : ℕ}
    (hN : 1 ≤ N) : Y ⊆ rootHull (Y ^ N) := by
  intro y hy
  have hYN : Y ⊆ Y ^ N := by
    simpa only [pow_one] using Set.pow_subset_pow_right h1 hN
  rcases hYT y hy with rfl | ht
  · refine ⟨⟨0, 0, by simp⟩, ?_, 0, rt_zero _⟩
    rintro _ ⟨c, rfl⟩
    have : (⟨0, 0, by simp⟩ : TvData n F).rt c = 1 := SL_ext (by rw [coe_rt]; simp)
    rw [this]; exact hYN h1
  · obtain ⟨a, -, rfl⟩ := exists_of_isTransvection ht
    exact ⟨a, fun _ ⟨c, hc⟩ => hc ▸ hYN (hK a hy c), a.toSL_mem_rootGroup⟩

/-! ### Duality: the inverse-transpose automorphism -/

/-- The inverse-transpose automorphism `θ(g) = (g⁻¹)ᵀ` of `SL_n(F)`. It maps the root group of
`(v, φ)` onto that of the dual datum `(φ, v)` and reverses all edges; it turns every statement
about centres into the dual statement about axes ([H]: "can be proved in an analogous way"). -/
def invTr : SpecialLinearGroup n F →* SpecialLinearGroup n F where
  toFun g := (g⁻¹).transpose
  map_one' := SL_ext (by simp)
  map_mul' g h := SL_ext (by simp [Matrix.SpecialLinearGroup.coe_transpose, Matrix.transpose_mul])

theorem coe_invTr (g : SpecialLinearGroup n F) :
    ((invTr g : SpecialLinearGroup n F) : Matrix n n F) =
      ((g⁻¹ : SpecialLinearGroup n F) : Matrix n n F)ᵀ := rfl

theorem invTr_invTr (g : SpecialLinearGroup n F) : invTr (invTr g) = g := by
  refine SL_ext ?_
  rw [coe_invTr, ← map_inv, coe_invTr, inv_inv, Matrix.transpose_transpose]

theorem image_invTr_image (Z : Set (SpecialLinearGroup n F)) :
    (invTr : SpecialLinearGroup n F →* _) '' (invTr '' Z) = Z := by
  rw [Set.image_image]; simp [invTr_invTr]

namespace TvData

/-- The dual datum `(φ, v)` (a transvection of the dual space). -/
def dual (a : TvData n F) : TvData n F := ⟨a.φ, a.v, by rw [dotProduct_comm]; exact a.hφv⟩

omit [DecidableEq n] in
@[simp] theorem dual_v (a : TvData n F) : a.dual.v = a.φ := rfl
omit [DecidableEq n] in
@[simp] theorem dual_φ (a : TvData n F) : a.dual.φ = a.v := rfl
omit [DecidableEq n] in
@[simp] theorem dual_dual (a : TvData n F) : a.dual.dual = a := rfl

theorem invTr_rt (a : TvData n F) (c : F) : invTr (a.rt c) = a.dual.rt (-c) := by
  refine SL_ext ?_
  rw [coe_invTr, rt_inv, coe_rt, coe_rt, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.transpose_smul, transpose_vecMulVec, dual_v, dual_φ]

theorem rootGroup_dual (a : TvData n F) : a.dual.rootGroup = invTr '' a.rootGroup := by
  ext g
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨a.rt (-c), ⟨-c, rfl⟩, by rw [invTr_rt, neg_neg]⟩
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩; exact ⟨-c, (invTr_rt a c).symm⟩

omit [DecidableEq n] in
theorem edge_dual_iff {a b : TvData n F} : a.dual.Edge b.dual ↔ b.Edge a := by
  classical
  rw [edge_iff, edge_iff, dual_φ, dual_v, dotProduct_comm]

omit [DecidableEq n] in
theorem oneWay_dual_iff {a b : TvData n F} : a.dual.OneWay b.dual ↔ b.OneWay a := by
  simp only [OneWay, edge_dual_iff]

omit [DecidableEq n] in
theorem Proper.dual {a : TvData n F} (h : a.Proper) : a.dual.Proper := ⟨h.2, h.1⟩

theorem toSL_dual (a : TvData n F) : a.dual.toSL = invTr a.toSL⁻¹ := by
  rw [toSL_inv, invTr_rt, neg_neg]; rfl

theorem toSL_dual_ne {a b : TvData n F} (h : a.toSL ≠ b.toSL) : a.dual.toSL ≠ b.dual.toSL := by
  intro h'
  rw [toSL_dual, toSL_dual] at h'
  have := congrArg invTr h'
  rw [invTr_invTr, invTr_invTr] at this
  exact h (inv_injective this)

theorem rootGroup_dual_subset {a : TvData n F} {Z : Set (SpecialLinearGroup n F)} {k : ℕ}
    (h : a.rootGroup ⊆ Z ^ k) : a.dual.rootGroup ⊆ (invTr '' Z) ^ k := by
  rw [rootGroup_dual, ← Set.image_pow]
  exact Set.image_mono h

theorem rootGroup_dual_subset_image {a : TvData n F} {Z : Set (SpecialLinearGroup n F)}
    (h : a.rootGroup ⊆ Z) : a.dual.rootGroup ⊆ invTr '' Z := by
  rw [rootGroup_dual]; exact Set.image_mono h

/-- Transport back: a bound over `θ(Z)` for `a` gives a bound over `Z` for the dual datum. -/
theorem rootGroup_dual_subset_of {a : TvData n F} {Z : Set (SpecialLinearGroup n F)} {k : ℕ}
    (h : a.rootGroup ⊆ (invTr '' Z) ^ k) : a.dual.rootGroup ⊆ Z ^ k := by
  have := rootGroup_dual_subset h
  rwa [image_invTr_image] at this

end TvData

/-! ### The strong form (S3) of the case `k = 3` of Lemma 4.10 -/

section Lemma410

variable {Z : Set (SpecialLinearGroup n F)}

/-- **(S3)**, the strong form of the case `k = 3` of [H] Lemma 4.10: if `x → y → z`, `z ↛ x`, and
`(x, y)` or `(y, z)` is one-way, then the root group of `1 + v_z ⊗ φ_x` is a product of `≤
4(ℓ_x + ℓ_y + ℓ_z)` factors, by `[z, [y, x]]` (if `(x, y)` is one-way) or `[[z, y], x]` (if
`(y, z)` is one-way). -/
theorem rootGroup_mix_subset {x y z : TvData n F} (hxy : x.Edge y) (hyz : y.Edge z)
    (hzx : ¬ z.Edge x) (hone : ¬ y.Edge x ∨ ¬ z.Edge y) (h1 : (1 : SpecialLinearGroup n F) ∈ Z)
    {lx ly lz : ℕ} (hx : x.rootGroup ⊆ Z ^ lx) (hy : y.rootGroup ⊆ Z ^ ly)
    (hz : z.rootGroup ⊆ Z ^ lz) :
    (mix z x (not_edge_iff.1 hzx)).rootGroup ⊆ Z ^ (4 * (lx + ly + lz)) := by
  have hxy' : y.φ ⬝ᵥ x.v ≠ 0 := hxy
  have hyz' : z.φ ⬝ᵥ y.v ≠ 0 := hyz
  rcases hone with hyx | hzy
  · -- `[z, [y, x]]`
    have h1' : x.φ ⬝ᵥ y.v = 0 := not_edge_iff.1 hyx
    have hw := rootGroup_comm_subset h1' hx hy
    have h2 : (comm y x h1').φ ⬝ᵥ z.v = 0 := not_edge_iff.1 hzx
    have hu := rootGroup_comm_subset h2 hw hz
    have hc : z.φ ⬝ᵥ (comm y x h1').v ≠ 0 := by
      rw [comm_v, dotProduct_smul, smul_eq_mul]; exact mul_ne_zero hxy' hyz'
    rw [comm_eq_smul_mix, rootGroup_smul _ hc] at hu
    exact subset_pow_of_le h1 (by nlinarith) hu
  · -- `[[z, y], x]`
    have h1' : y.φ ⬝ᵥ z.v = 0 := not_edge_iff.1 hzy
    have hw := rootGroup_comm_subset h1' hy hz
    have h2 : x.φ ⬝ᵥ (comm z y h1').v = 0 := by
      rw [comm_v, dotProduct_smul, not_edge_iff.1 hzx, smul_zero]
    have hu := rootGroup_comm_subset h2 hx hw
    have hc : (comm z y h1').φ ⬝ᵥ x.v * (z.φ ⬝ᵥ y.v) ≠ 0 := mul_ne_zero hxy' hyz'
    rw [rootGroup_eq_of_eq_smul (a := mix z x (not_edge_iff.1 hzx))
      (b := comm (comm z y h1') x h2) hc (by simp [comm_v, smul_smul]) rfl] at hu
    exact subset_pow_of_le h1 (by nlinarith) hu

/-- Case "edge between the endpoints" of [H] Lemma 4.10:
`r_k^{1/φ_k(v_1)} r_1 r_k^{-1/φ_k(v_1)}` or `r_1^{1/φ_1(v_k)} r_k r_1^{-1/φ_1(v_k)}`. -/
theorem exists_sum_of_edge {a e : TvData n F} (ha : a.Proper) (he : e.Proper)
    (h : a.Edge e ∨ e.Edge a) (haZ : a.rootGroup ⊆ Z) (heZ : e.rootGroup ⊆ Z) :
    ∃ s : TvData n F, s.v = a.v + e.v ∧ s.φ ≠ 0 ∧ s.rootGroup ⊆ Z ^ 3 := by
  have ha1 := rootGroup_subset_pow_one haZ
  have he1 := rootGroup_subset_pow_one heZ
  rcases h with h | h
  · have h' : e.φ ⬝ᵥ a.v ≠ 0 := h
    refine ⟨conj (e.smul (e.φ ⬝ᵥ a.v)⁻¹) a, ?_, (ha.conj _).2, rootGroup_conj_subset _ ha1 he1⟩
    rw [conj_v, smul_v, smul_φ, smul_smul, mul_inv_cancel₀ h', one_smul]
  · have h' : a.φ ⬝ᵥ e.v ≠ 0 := h
    refine ⟨conj (a.smul (a.φ ⬝ᵥ e.v)⁻¹) e, ?_, (he.conj _).2, rootGroup_conj_subset _ he1 ha1⟩
    rw [conj_v, smul_v, smul_φ, smul_smul, mul_inv_cancel₀ h', one_smul, add_comm]

/-- The last step of: `r_1 · (1 + v_k ⊗ φ_1) = 1 + (v_1 + v_k) ⊗ φ_1`. -/
theorem exists_sum_of_mix {a e : TvData n F} (ha : a.Proper) (h : a.φ ⬝ᵥ e.v = 0) {k : ℕ}
    (haZ : a.rootGroup ⊆ Z) (hm : (mix e a h).rootGroup ⊆ Z ^ k) :
    ∃ s : TvData n F, s.v = a.v + e.v ∧ s.φ ≠ 0 ∧ s.rootGroup ⊆ Z ^ (1 + k) := by
  have hφ : a.φ = (mix e a h).φ := rfl
  refine ⟨addV a (mix e a h) hφ, ?_, ha.2, ?_⟩
  · rw [addV_v, mix_v]
  · exact rootGroup_addV_subset hφ (rootGroup_subset_pow_one haZ) hm

/-- **Lemma 4.10, `k = 3`** ([H];: for a directed path `a → b → c` of proper transvection data
with `(a, b)` or `(b, c)` one-way, some `s = 1 + (v_a + v_c) ⊗ ψ` (`ψ ≠ 0`) has its whole root
group in `Z ^ 49` for every `Z` containing `a^K, b^K, c^K` (in fact `Z ^ 13`). -/
theorem lemma410_three {a b c : TvData n F} (ha : a.Proper) (hc : c.Proper)
    (hab : a.Edge b) (hbc : b.Edge c) (hone : a.OneWay b ∨ b.OneWay c)
    (haZ : a.rootGroup ⊆ Z) (hbZ : b.rootGroup ⊆ Z) (hcZ : c.rootGroup ⊆ Z) :
    ∃ s : TvData n F, s.v = a.v + c.v ∧ s.φ ≠ 0 ∧ s.rootGroup ⊆ Z ^ 49 := by
  have h1 : (1 : SpecialLinearGroup n F) ∈ Z := haZ a.one_mem_rootGroup
  by_cases hca : c.Edge a
  · obtain ⟨s, hs, hsφ, hsZ⟩ := exists_sum_of_edge ha hc (Or.inr hca) haZ hcZ
    exact ⟨s, hs, hsφ, subset_pow_of_le h1 (by norm_num) hsZ⟩
  have hm := rootGroup_mix_subset hab hbc hca (hone.imp (·.2) (·.2)) h1
    (rootGroup_subset_pow_one haZ) (rootGroup_subset_pow_one hbZ) (rootGroup_subset_pow_one hcZ)
  obtain ⟨s, hs, hsφ, hsZ⟩ := exists_sum_of_mix ha _ haZ hm
  exact ⟨s, hs, hsφ, subset_pow_of_le h1 (by norm_num) hsZ⟩

/-- The strong form of the case `k = 4`: `a → b → c → d` with `(a, b)`, `(c, d)` one-way and `d ↛ a`
gives the root group of `1 + v_d ⊗ φ_a`, as (S3) for `[b, a], c, d`. -/
theorem rootGroup_mix_four {a b c d : TvData n F} (hab : a.OneWay b) (hbc : b.Edge c)
    (hcd : c.OneWay d) (hda : ¬ d.Edge a) (h1 : (1 : SpecialLinearGroup n F) ∈ Z) {la lb lc ld : ℕ}
    (haZ : a.rootGroup ⊆ Z ^ la) (hbZ : b.rootGroup ⊆ Z ^ lb) (hcZ : c.rootGroup ⊆ Z ^ lc)
    (hdZ : d.rootGroup ⊆ Z ^ ld) :
    (mix d a (not_edge_iff.1 hda)).rootGroup ⊆ Z ^ (4 * (2 * lb + 2 * la + lc + ld)) := by
  have hba : a.φ ⬝ᵥ b.v = 0 := not_edge_iff.1 hab.2
  have hab' : b.φ ⬝ᵥ a.v ≠ 0 := hab.1
  have hs1 := rootGroup_comm_subset hba haZ hbZ
  have h1c : (comm b a hba).Edge c := by
    rw [edge_iff, comm_v, dotProduct_smul, smul_eq_mul]; exact mul_ne_zero hab' hbc
  exact rootGroup_mix_subset (z := d) h1c hcd.1 hda (Or.inr hcd.2) h1 hs1 hcZ hdZ

/-- **Lemma 4.10, `k = 4`**: for a directed path `a → b → c → d` of proper data with `(a, b)` and
`(c, d)` one-way, some `1 + (v_a + v_d) ⊗ ψ` (`ψ ≠ 0`) has its root group in `Z ^ 49` (in fact
`Z ^ 25`). -/
theorem lemma410_four {a b c d : TvData n F} (ha : a.Proper) (hd : d.Proper)
    (hab : a.OneWay b) (hbc : b.Edge c) (hcd : c.OneWay d)
    (haZ : a.rootGroup ⊆ Z) (hbZ : b.rootGroup ⊆ Z) (hcZ : c.rootGroup ⊆ Z)
    (hdZ : d.rootGroup ⊆ Z) :
    ∃ s : TvData n F, s.v = a.v + d.v ∧ s.φ ≠ 0 ∧ s.rootGroup ⊆ Z ^ 49 := by
  have h1 : (1 : SpecialLinearGroup n F) ∈ Z := haZ a.one_mem_rootGroup
  by_cases hda : d.Edge a
  · obtain ⟨s, hs, hsφ, hsZ⟩ := exists_sum_of_edge ha hd (Or.inr hda) haZ hdZ
    exact ⟨s, hs, hsφ, subset_pow_of_le h1 (by norm_num) hsZ⟩
  have hm := rootGroup_mix_four hab hbc hcd hda h1 (rootGroup_subset_pow_one haZ)
    (rootGroup_subset_pow_one hbZ) (rootGroup_subset_pow_one hcZ) (rootGroup_subset_pow_one hdZ)
  obtain ⟨s, hs, hsφ, hsZ⟩ := exists_sum_of_mix ha _ haZ hm
  exact ⟨s, hs, hsφ, subset_pow_of_le h1 (by norm_num) hsZ⟩

/-- **Lemma 4.10, `k = 5`**: for a directed path `a → b → c → d → e` of proper data with `(a, b)`
and `(d, e)` one-way, some `1 + (v_a + v_e) ⊗ ψ` (`ψ ≠ 0`) has its root group in `Z ^ 49`. The
branches follow [H]: an edge between `a` and `e` (length 3); `a → d` ((S3) for `a, d, e`; 13);
`(d, a)` one-way (`[a, d] · [e, d]`; 8); `c ↛ a` (strong `k = 4` for `[b, a], c, d, e`; 49);
`e ↛ c` (strong `k = 4` for `a, b, c, [e, d]`; 37); otherwise `s_1 = d^λ c d^{-λ}` and (S3)
for `e, s_1, a` (21). -/
theorem lemma410_five {a b c d e : TvData n F} (ha : a.Proper) (hd : d.Proper) (he : e.Proper)
    (hab : a.OneWay b) (hbc : b.Edge c) (hcd : c.Edge d) (hde : d.OneWay e)
    (haZ : a.rootGroup ⊆ Z) (hbZ : b.rootGroup ⊆ Z) (hcZ : c.rootGroup ⊆ Z)
    (hdZ : d.rootGroup ⊆ Z) (heZ : e.rootGroup ⊆ Z) :
    ∃ s : TvData n F, s.v = a.v + e.v ∧ s.φ ≠ 0 ∧ s.rootGroup ⊆ Z ^ 49 := by
  have h1 : (1 : SpecialLinearGroup n F) ∈ Z := haZ a.one_mem_rootGroup
  have ha1 := rootGroup_subset_pow_one haZ
  have hb1 := rootGroup_subset_pow_one hbZ
  have hc1 := rootGroup_subset_pow_one hcZ
  have hd1 := rootGroup_subset_pow_one hdZ
  have he1 := rootGroup_subset_pow_one heZ
  -- an edge between the endpoints
  by_cases hE : a.Edge e ∨ e.Edge a
  · obtain ⟨s, hs, hsφ, hsZ⟩ := exists_sum_of_edge ha he hE haZ heZ
    exact ⟨s, hs, hsφ, subset_pow_of_le h1 (by norm_num) hsZ⟩
  obtain ⟨hae, hea⟩ := not_or.1 hE
  have hea' : a.φ ⬝ᵥ e.v = 0 := not_edge_iff.1 hea
  have hed' : d.φ ⬝ᵥ e.v = 0 := not_edge_iff.1 hde.2
  have hde' : e.φ ⬝ᵥ d.v ≠ 0 := hde.1
  -- `a → d`: (S3) for `a, d, e`
  by_cases had : a.Edge d
  · have hm := rootGroup_mix_subset had hde.1 hea (Or.inr hde.2) h1 ha1 hd1 he1
    obtain ⟨s, hs, hsφ, hsZ⟩ := exists_sum_of_mix ha _ haZ hm
    exact ⟨s, hs, hsφ, subset_pow_of_le h1 (by norm_num) hsZ⟩
  have had' : d.φ ⬝ᵥ a.v = 0 := not_edge_iff.1 had
  -- `(d, a)` one-way: `[a, d] · [e, d] = 1 + (v_a + v_e) ⊗ φ_d`
  by_cases hda : d.Edge a
  · have hda' : a.φ ⬝ᵥ d.v ≠ 0 := hda
    have hm1 := rootGroup_comm_subset had' hd1 ha1
    have hm2 := rootGroup_comm_subset hed' hd1 he1
    rw [comm_eq_smul_mix, rootGroup_smul _ hda'] at hm1
    rw [comm_eq_smul_mix, rootGroup_smul _ hde'] at hm2
    have hφ : (mix a d had').φ = (mix e d hed').φ := rfl
    refine ⟨addV _ _ hφ, rfl, hd.2, ?_⟩
    exact subset_pow_of_le h1 (by norm_num) (rootGroup_addV_subset hφ hm1 hm2)
  have hda' : a.φ ⬝ᵥ d.v = 0 := not_edge_iff.1 hda
  have hba : a.φ ⬝ᵥ b.v = 0 := not_edge_iff.1 hab.2
  have hab' : b.φ ⬝ᵥ a.v ≠ 0 := hab.1
  have hcd' : d.φ ⬝ᵥ c.v ≠ 0 := hcd
  -- `c ↛ a`: strong `k = 4` for `[b, a], c, d, e`
  by_cases hca : c.Edge a
  swap
  · have hs1 := rootGroup_comm_subset hba ha1 hb1
    have h1c : (comm b a hba).OneWay c := by
      refine ⟨?_, hca⟩
      rw [edge_iff, comm_v, dotProduct_smul, smul_eq_mul]; exact mul_ne_zero hab' hbc
    have hm := rootGroup_mix_four h1c hcd hde hea h1 hs1 hc1 hd1 he1
    obtain ⟨s, hs, hsφ, hsZ⟩ := exists_sum_of_mix ha hea' haZ hm
    exact ⟨s, hs, hsφ, subset_pow_of_le h1 (by norm_num) hsZ⟩
  have hca' : a.φ ⬝ᵥ c.v ≠ 0 := hca
  -- `e ↛ c`: strong `k = 4` for `a, b, c, [e, d]`
  by_cases hec : e.Edge c
  swap
  · have hs1 := rootGroup_comm_subset hed' hd1 he1
    have hc1' : c.OneWay (comm e d hed') := by
      refine ⟨hcd, ?_⟩
      rw [not_edge_iff, comm_v, dotProduct_smul, not_edge_iff.1 hec, smul_zero]
    have hs1a : ¬ (comm e d hed').Edge a := by
      rw [not_edge_iff, comm_v, dotProduct_smul, hea', smul_zero]
    have hm := rootGroup_mix_four hab hbc hc1' hs1a h1 ha1 hb1 hc1 hs1
    rw [rootGroup_eq_of_eq_smul (a := mix e a hea') (b := mix (comm e d hed') a _) hde' rfl rfl]
      at hm
    obtain ⟨s, hs, hsφ, hsZ⟩ := exists_sum_of_mix ha hea' haZ hm
    exact ⟨s, hs, hsφ, subset_pow_of_le h1 (by norm_num) hsZ⟩
  have hec' : c.φ ⬝ᵥ e.v ≠ 0 := hec
  -- otherwise: `s_1 = d^λ c d^{-λ}` with `(e, s_1)` one-way, then (S3) for `e, s_1, a`
  set l : F := -(e.φ ⬝ᵥ c.v) / ((d.φ ⬝ᵥ c.v) * (e.φ ⬝ᵥ d.v)) with hl
  have hs1 := rootGroup_conj_subset (b := d) l hc1 hd1
  set s1 := conj (d.smul l) c with hs1def
  have hes1 : e.Edge s1 := by
    rw [edge_iff, hs1def, conj_φ_dotProduct, smul_v, smul_φ, hed', mul_zero, sub_zero]
    exact hec'
  have hs1e : ¬ s1.Edge e := by
    rw [not_edge_iff, hs1def, dotProduct_conj_v, smul_v, smul_φ, dotProduct_smul, smul_eq_mul, hl]
    field_simp
    ring
  have hs1a : s1.Edge a := by
    rw [edge_iff, hs1def, dotProduct_conj_v, smul_v, smul_φ, dotProduct_smul, smul_eq_mul, hda',
      mul_zero, mul_zero, add_zero]
    exact hca'
  have hae' : e.φ ⬝ᵥ a.v = 0 := not_edge_iff.1 hae
  have hm := rootGroup_mix_subset hes1 hs1a hae (Or.inl hs1e) h1 he1 hs1 ha1
  obtain ⟨s, hs, hsφ, hsZ⟩ := exists_sum_of_mix he hae' heZ hm
  exact ⟨s, by rw [hs, add_comm], hsφ, subset_pow_of_le h1 (by norm_num) hsZ⟩

/-! #### The dual statements (axes `φ_1 + φ_k`), via the inverse transpose -/

/-- **Lemma 4.10, `k = 3`, dual form**: some `1 + w ⊗ (φ_a + φ_c)` (`w ≠ 0`) has its root group in
`Z ^ 49`. -/
theorem lemma410_three_dual {a b c : TvData n F} (ha : a.Proper) (hc : c.Proper)
    (hab : a.Edge b) (hbc : b.Edge c) (hone : a.OneWay b ∨ b.OneWay c)
    (haZ : a.rootGroup ⊆ Z) (hbZ : b.rootGroup ⊆ Z) (hcZ : c.rootGroup ⊆ Z) :
    ∃ t : TvData n F, t.φ = a.φ + c.φ ∧ t.v ≠ 0 ∧ t.rootGroup ⊆ Z ^ 49 := by
  obtain ⟨s, hs, hsφ, hsZ⟩ := lemma410_three (Z := invTr '' Z) hc.dual ha.dual
    (edge_dual_iff.2 hbc) (edge_dual_iff.2 hab)
    (hone.symm.imp oneWay_dual_iff.2 oneWay_dual_iff.2)
    (rootGroup_dual_subset_image hcZ) (rootGroup_dual_subset_image hbZ)
    (rootGroup_dual_subset_image haZ)
  exact ⟨s.dual, by rw [dual_φ, hs, dual_v, dual_v, add_comm], hsφ,
    rootGroup_dual_subset_of hsZ⟩

/-- **Lemma 4.10, `k = 4`, dual form**. -/
theorem lemma410_four_dual {a b c d : TvData n F} (ha : a.Proper) (hd : d.Proper)
    (hab : a.OneWay b) (hbc : b.Edge c) (hcd : c.OneWay d)
    (haZ : a.rootGroup ⊆ Z) (hbZ : b.rootGroup ⊆ Z) (hcZ : c.rootGroup ⊆ Z)
    (hdZ : d.rootGroup ⊆ Z) :
    ∃ t : TvData n F, t.φ = a.φ + d.φ ∧ t.v ≠ 0 ∧ t.rootGroup ⊆ Z ^ 49 := by
  obtain ⟨s, hs, hsφ, hsZ⟩ := lemma410_four (Z := invTr '' Z) hd.dual ha.dual
    (oneWay_dual_iff.2 hcd) (edge_dual_iff.2 hbc) (oneWay_dual_iff.2 hab)
    (rootGroup_dual_subset_image hdZ) (rootGroup_dual_subset_image hcZ)
    (rootGroup_dual_subset_image hbZ) (rootGroup_dual_subset_image haZ)
  exact ⟨s.dual, by rw [dual_φ, hs, dual_v, dual_v, add_comm], hsφ,
    rootGroup_dual_subset_of hsZ⟩

/-- **Lemma 4.10, `k = 5`, dual form**. -/
theorem lemma410_five_dual {a b c d e : TvData n F} (ha : a.Proper) (hb : b.Proper)
    (he : e.Proper)
    (hab : a.OneWay b) (hbc : b.Edge c) (hcd : c.Edge d) (hde : d.OneWay e)
    (haZ : a.rootGroup ⊆ Z) (hbZ : b.rootGroup ⊆ Z) (hcZ : c.rootGroup ⊆ Z)
    (hdZ : d.rootGroup ⊆ Z) (heZ : e.rootGroup ⊆ Z) :
    ∃ t : TvData n F, t.φ = a.φ + e.φ ∧ t.v ≠ 0 ∧ t.rootGroup ⊆ Z ^ 49 := by
  obtain ⟨s, hs, hsφ, hsZ⟩ := lemma410_five (Z := invTr '' Z) he.dual hb.dual ha.dual
    (oneWay_dual_iff.2 hde) (edge_dual_iff.2 hcd) (edge_dual_iff.2 hbc) (oneWay_dual_iff.2 hab)
    (rootGroup_dual_subset_image heZ) (rootGroup_dual_subset_image hdZ)
    (rootGroup_dual_subset_image hcZ) (rootGroup_dual_subset_image hbZ)
    (rootGroup_dual_subset_image haZ)
  exact ⟨s.dual, by rw [dual_φ, hs, dual_v, dual_v, add_comm], hsφ,
    rootGroup_dual_subset_of hsZ⟩

end Lemma410

/-! ### Lemma 4.9: one-way neighbours -/

section Lemma49

/-- The conclusion of [H] Lemma 4.8 for a set `Y`: any two distinct transvections `s, t` are joined
by a directed path of length `≤ 2` whose middle vertex has its root group in `Y`. -/
def ShortPaths (Y : Set (SpecialLinearGroup n F)) : Prop :=
  ∀ s t : TvData n F, s.Proper → t.Proper → s.toSL ≠ t.toSL →
    s.Edge t ∨ ∃ r : TvData n F, s.Edge r ∧ r.Edge t ∧ r.rootGroup ⊆ Y

theorem ShortPaths.mono {Y Y' : Set (SpecialLinearGroup n F)} (hP : ShortPaths Y) (h : Y ⊆ Y') :
    ShortPaths Y' := by
  intro s t hs ht hst
  rcases hP s t hs ht hst with h' | ⟨r, h1, h2, h3⟩
  · exact Or.inl h'
  · exact Or.inr ⟨r, h1, h2, h3.trans h⟩

/-- `ShortPaths` is self-dual. -/
theorem ShortPaths.dual {Y : Set (SpecialLinearGroup n F)} (hP : ShortPaths Y) :
    ShortPaths (invTr '' Y) := by
  intro s t hs ht hst
  rcases hP t.dual s.dual ht.dual hs.dual (toSL_dual_ne (Ne.symm hst)) with h | ⟨m, h1, h2, h3⟩
  · exact Or.inl (edge_dual_iff.1 h)
  · exact Or.inr ⟨m.dual, edge_dual_iff (a := m.dual) (b := s) |>.1 h2,
      edge_dual_iff (a := t) (b := m.dual) |>.1 h1, rootGroup_dual_subset_image h3⟩

variable {Z : Set (SpecialLinearGroup n F)}

/-- The case `k = 1` of [H] Lemma 4.9: if `x → y` and `(y, z)` is one-way, then `(x, [y, z])`
(if `z ↛ x`) or `(x, z^λ y z^{-λ})` (if `z → x`) is a one-way edge. -/
theorem exists_oneWay_step {x y z : TvData n F} (hy : y.Proper) (hz : z.Proper)
    (hxy : x.Edge y) (hyz : y.OneWay z) (h1 : (1 : SpecialLinearGroup n F) ∈ Z) {ly lz : ℕ}
    (hyZ : y.rootGroup ⊆ Z ^ ly) (hzZ : z.rootGroup ⊆ Z ^ lz) :
    ∃ e : TvData n F, e.Proper ∧ x.OneWay e ∧ e.rootGroup ⊆ Z ^ (2 * ly + 2 * lz) := by
  have hzy : y.φ ⬝ᵥ z.v = 0 := not_edge_iff.1 hyz.2
  have hyz' : z.φ ⬝ᵥ y.v ≠ 0 := hyz.1
  have hxy' : y.φ ⬝ᵥ x.v ≠ 0 := hxy
  by_cases hzx : z.Edge x
  · have hzx' : x.φ ⬝ᵥ z.v ≠ 0 := hzx
    set l : F := -(x.φ ⬝ᵥ y.v) / ((z.φ ⬝ᵥ y.v) * (x.φ ⬝ᵥ z.v)) with hl
    refine ⟨conj (z.smul l) y, hy.conj _, ⟨?_, ?_⟩,
      subset_pow_of_le h1 (by omega) (rootGroup_conj_subset l hyZ hzZ)⟩
    · rw [edge_iff, conj_φ_dotProduct, smul_v, dotProduct_smul, hzy, smul_zero, zero_mul,
        sub_zero]
      exact hxy'
    · rw [not_edge_iff, dotProduct_conj_v, smul_v, smul_φ, dotProduct_smul, smul_eq_mul, hl]
      field_simp
      ring
  · refine ⟨comm z y hzy, ⟨?_, hy.2⟩, ⟨hxy', ?_⟩,
      subset_pow_of_le h1 (by omega) (rootGroup_comm_subset hzy hyZ hzZ)⟩
    · rw [comm_v]; exact smul_ne_zero hyz' hz.1
    · rw [not_edge_iff, comm_v, dotProduct_smul, not_edge_iff.1 hzx, smul_zero]

/-- **Lemma 4.9** ([H]): let `Y` satisfy the conclusion of Lemma 4.8 (`ShortPaths Y`) and contain
the root groups of a one-way edge `(a, b)` (Cor. 4.7). Then every transvection `r` has a
one-way out-neighbour `e_r`, `(r, e_r)` one-way, whose root group lies in `Y ^ 10`. -/
theorem lemma49 {Y : Set (SpecialLinearGroup n F)} (hP : ShortPaths Y) {a b : TvData n F}
    (ha : a.Proper) (hb : b.Proper) (hab : a.OneWay b) (haY : a.rootGroup ⊆ Y)
    (hbY : b.rootGroup ⊆ Y) {r : TvData n F} (hr : r.Proper) :
    ∃ e : TvData n F, e.Proper ∧ r.OneWay e ∧ e.rootGroup ⊆ Y ^ 10 := by
  have h1 : (1 : SpecialLinearGroup n F) ∈ Y := haY a.one_mem_rootGroup
  have ha1 := rootGroup_subset_pow_one haY
  have hb1 := rootGroup_subset_pow_one hbY
  by_cases hra : r.toSL = a.toSL
  · -- `k = 0`
    have hc := edge_congr ha hra b
    exact ⟨b, hb, ⟨hc.1.2 hab.1, fun h => hab.2 (hc.2.1 h)⟩,
      subset_pow_of_le h1 (by norm_num) hb1⟩
  rcases hP r a hr ha hra with hra' | ⟨m, hrm, hma, hmY⟩
  · -- `k = 1`
    obtain ⟨e, he, hre, heY⟩ := exists_oneWay_step ha hb hra' hab h1 ha1 hb1
    exact ⟨e, he, hre, subset_pow_of_le h1 (by norm_num) heY⟩
  · -- `k = 2`
    have hm : m.Proper := ⟨hma.v_ne_zero, hrm.φ_ne_zero⟩
    obtain ⟨e₁, he₁, hme₁, he₁Y⟩ := exists_oneWay_step ha hb hma hab h1 ha1 hb1
    obtain ⟨e, he, hre, heY⟩ := exists_oneWay_step hm he₁ hrm hme₁ h1
      (rootGroup_subset_pow_one hmY) he₁Y
    exact ⟨e, he, hre, heY⟩

/-- **Lemma 4.9, dual half**: every transvection `r` has a one-way in-neighbour `s_r`,
`(s_r, r)` one-way, whose root group lies in `Y ^ 10`. -/
theorem lemma49_dual {Y : Set (SpecialLinearGroup n F)} (hP : ShortPaths Y) {a b : TvData n F}
    (ha : a.Proper) (hb : b.Proper) (hab : a.OneWay b) (haY : a.rootGroup ⊆ Y)
    (hbY : b.rootGroup ⊆ Y) {r : TvData n F} (hr : r.Proper) :
    ∃ s : TvData n F, s.Proper ∧ s.OneWay r ∧ s.rootGroup ⊆ Y ^ 10 := by
  obtain ⟨e, he, hre, heY⟩ := lemma49 hP.dual hb.dual ha.dual (oneWay_dual_iff.2 hab)
    (rootGroup_dual_subset_image hbY) (rootGroup_dual_subset_image haY) hr.dual
  exact ⟨e.dual, he.dual, oneWay_dual_iff (a := r) (b := e.dual) |>.1 hre,
    rootGroup_dual_subset_of heY⟩

end Lemma49

/-! ### Lemma 4.8: paths of length two -/

section Lemma48

/-- `p 0 → p 1 → ⋯ → p (k + 1)` is a directed path whose intermediate vertices `p 1, …, p k` are
proper and satisfy `D`. -/
def IsPathVia (D : TvData n F → Prop) (p : ℕ → TvData n F) (k : ℕ) : Prop :=
  (∀ i ≤ k, (p i).Edge (p (i + 1))) ∧ ∀ i, 1 ≤ i → i ≤ k → (p i).Proper ∧ D (p i)

/-- From a path of group elements (`Relation.ReflTransGen`) to a path of data. -/
theorem exists_isPathVia_of_reflTransGen {Y : Set (SpecialLinearGroup n F)}
    (hYT : ∀ y ∈ Y, y = 1 ∨ y.IsTransvection) {t : TvData n F} (ht : t.Proper)
    {x : SpecialLinearGroup n F}
    (hx : Relation.ReflTransGen (fun x y => x ∈ Y ∧ y ∈ Y ∧ Edge x y) x t.toSL) :
    ∀ a : TvData n F, a.Proper → a.toSL = x → x = t.toSL ∨
      ∃ k p, p 0 = a ∧ p (k + 1) = t ∧ IsPathVia (fun b => b.toSL ∈ Y) p k := by
  induction hx using Relation.ReflTransGen.head_induction_on with
  | refl => intro a _ _; exact Or.inl rfl
  | @head x' z hxz _ ih =>
    intro a ha hax
    obtain ⟨-, hzY, hE⟩ := hxz
    right
    by_cases hzt : z = t.toSL
    · subst hzt
      refine ⟨0, fun i => Nat.casesOn i a (fun _ => t), rfl, rfl, ?_, ?_⟩
      · intro i hi
        obtain rfl : i = 0 := by omega
        change a.Edge t
        rw [← edge_toSL_iff_of_proper ha ht, hax]; exact hE
      · intro i h1 h2; omega
    have hzT : z.IsTransvection := by
      rcases hYT z hzY with rfl | h
      · exact absurd hE (not_edge_one_right _)
      · exact h
    obtain ⟨b, hb, rfl⟩ := exists_of_isTransvection hzT
    rcases ih b hb rfl with h | ⟨k, q, hq0, hqk, hqe, hqD⟩
    · exact absurd h hzt
    refine ⟨k + 1, fun i => Nat.casesOn i a q, rfl, hqk, ?_, ?_⟩
    · intro i hi
      rcases i with _ | j
      · change a.Edge (q 0)
        rw [hq0, ← edge_toSL_iff_of_proper ha hb, hax]; exact hE
      · exact hqe j (by omega)
    · intro i h1 h2
      rcases i with _ | j
      · omega
      · rcases j with _ | j
        · change (q 0).Proper ∧ (q 0).toSL ∈ Y
          rw [hq0]; exact ⟨hb, hzY⟩
        · exact hqD (j + 1) (by omega) (by omega)

omit [DecidableEq n] in
/-- Shortcutting a forward chord `p i → p j` (`j ≥ i + 2`) of a path gives a shorter path. -/
theorem isPathVia_shortcut {D : TvData n F → Prop} {p : ℕ → TvData n F} {k : ℕ}
    (hp : IsPathVia D p k) {i j : ℕ} (hij : i + 2 ≤ j) (hjk : j ≤ k + 1)
    (hc : (p i).Edge (p j)) :
    IsPathVia D (fun m => if m ≤ i then p m else p (m + (j - i - 1))) (k - (j - i - 1)) := by
  obtain ⟨he, hD⟩ := hp
  refine ⟨fun m hm => ?_, fun m h1 h2 => ?_⟩
  · dsimp only
    by_cases hmi : m + 1 ≤ i
    · have e1 : m ≤ i := by omega
      simp only [e1, hmi, ↓reduceIte]; exact he m (by omega)
    by_cases hmi' : m = i
    · subst hmi'
      simp only [le_refl, hmi, ↓reduceIte]
      rw [show m + 1 + (j - m - 1) = j by omega]; exact hc
    · have e1 : ¬ m ≤ i := by omega
      have e2 : ¬ m + 1 ≤ i := by omega
      simp only [e1, e2, ↓reduceIte]
      rw [show m + 1 + (j - i - 1) = m + (j - i - 1) + 1 by omega]
      exact he _ (by omega)
  · dsimp only
    by_cases hmi : m ≤ i
    · simp only [hmi, ↓reduceIte]; exact hD m h1 (by omega)
    · simp only [hmi, ↓reduceIte]; exact hD _ (by omega) (by omega)

/-- The conjugates `u_1 = r_1`, `u_{j+1} = r_{j+1} u_j r_{j+1}⁻¹` of the proof of [H] Lemma 4.8
(indexed from `0`: `conjChain p j = u_{j+1}`). -/
def conjChain (p : ℕ → TvData n F) : ℕ → TvData n F
  | 0 => p 1
  | j + 1 => conj (p (j + 2)) (conjChain p j)

theorem rootGroup_conj_toSL_subset {Z : Set (SpecialLinearGroup n F)} {a b : TvData n F}
    {la lb : ℕ} (ha : a.rootGroup ⊆ Z ^ la) (hb : b.rootGroup ⊆ Z ^ lb) :
    (conj b a).rootGroup ⊆ Z ^ (lb + la + lb) := by
  rintro _ ⟨c, rfl⟩
  rw [← rt_conj]
  exact mul_mem_pow_add (mul_mem_pow_add (hb b.toSL_mem_rootGroup) (ha (a.rt_mem_rootGroup c)))
    (hb b.toSL_inv_mem_rootGroup)

/-- **Lemma 4.8** ([H];: let `Y` be a K-closed set of transvections (and `1`) generating `SL_n(F)`
(e.g. `Y ⊇ Y_2 ⊇ Y_1`). If `s, t` are distinct transvections with `(s, t)` not an edge, there
is `r = r_{s,t}` with `s → r → t` and `r^K ⊆ Y ^ (2n - 1)`.

Proof as in [H]: a shortest path `s, r_1, …, r_k, t` through `Y` has no forward chords, so `v_1, …,
v_k` are independent (apply `φ_t`, then `φ_k, φ_{k-1}) and `k ≤ n`; then `r_{s,t} = r_k ⋯ r_2 r_1
r_2⁻¹ ⋯ r_k⁻¹`. -/
theorem lemma48 {Y : Set (SpecialLinearGroup n F)} (hK : KClosed Y)
    (hYT : ∀ y ∈ Y, y = 1 ∨ y.IsTransvection) (hY : Subgroup.closure Y = ⊤)
    {s t : TvData n F} (hs : s.Proper) (ht : t.Proper) (hst : s.toSL ≠ t.toSL)
    (hne : ¬ s.Edge t) :
    ∃ r : TvData n F, s.Edge r ∧ r.Edge t ∧ r.rootGroup ⊆ Y ^ (2 * Fintype.card n - 1) := by
  classical
  -- a path through `Y ∪ {s, t}` (Lemma 4.2(4))
  set Y' := insert s.toSL (insert t.toSL Y) with hY'
  have hYT' : ∀ y ∈ Y', y = 1 ∨ y.IsTransvection := by
    rintro y (rfl | rfl | hy)
    · exact Or.inr (isTransvection_toSL hs)
    · exact Or.inr (isTransvection_toSL ht)
    · exact hYT y hy
  have hY'top : Subgroup.closure Y' = ⊤ :=
    eq_top_iff.2 (hY.symm.le.trans (Subgroup.closure_mono (fun y hy => Or.inr (Or.inr hy))))
  have hR := reflTransGen_edge hYT' hY'top (Set.mem_insert _ _)
    (Or.inr (Set.mem_insert _ _)) (isTransvection_toSL hs) (isTransvection_toSL ht)
  have hex : ∃ k, ∃ p : ℕ → TvData n F, p 0 = s ∧ p (k + 1) = t ∧
      IsPathVia (fun b => b.toSL ∈ Y') p k := by
    rcases exists_isPathVia_of_reflTransGen hYT' ht hR s hs rfl with h | ⟨k, p, h⟩
    · exact absurd h hst
    · exact ⟨k, p, h⟩
  -- a shortest one
  set k := Nat.find hex with hk
  obtain ⟨p, hp0, hpk, hp⟩ := Nat.find_spec hex
  rw [← hk] at hpk hp
  have hchord : ∀ i j, i + 2 ≤ j → j ≤ k + 1 → ¬ (p i).Edge (p j) := by
    intro i j hij hjk hc
    have hlt : k - (j - i - 1) < k := by omega
    refine Nat.find_min hex hlt ⟨_, ?_, ?_, isPathVia_shortcut hp hij hjk hc⟩
    · simp [hp0]
    · have e1 : ¬ k - (j - i - 1) + 1 ≤ i := by omega
      simp only [e1, ↓reduceIte]
      rw [show k - (j - i - 1) + 1 + (j - i - 1) = k + 1 by omega, hpk]
  obtain ⟨hpe, hpD⟩ := hp
  -- `k ≥ 1`
  have hk1 : 1 ≤ k := by
    by_contra h0
    have := hpe 0 (Nat.zero_le _)
    rw [hp0, show (0 : ℕ) + 1 = k + 1 by omega, hpk] at this
    exact hne this
  -- the intermediate vertices lie in `Y`
  have hpY : ∀ i, 1 ≤ i → i ≤ k → (p i).toSL ∈ Y := by
    intro i h1 h2
    obtain ⟨hpi, hmem⟩ := hpD i h1 h2
    rcases hmem with h | h | h
    · exfalso
      have := (edge_congr hs h (p (i + 1))).1.1 (hpe i h2)
      rw [← hp0] at this
      exact hchord 0 (i + 1) (by omega) (by omega) this
    · exfalso
      have := (edge_congr ht h (p (i - 1))).2.1
        (by have := hpe (i - 1) (by omega); rwa [show i - 1 + 1 = i by omega] at this)
      rw [← hpk] at this
      exact hchord (i - 1) (k + 1) (by omega) le_rfl this
    · exact h
  have h1Y : (1 : SpecialLinearGroup n F) ∈ Y := by
    have := hK (p 1) (hpY 1 le_rfl hk1) 0
    rwa [rt_zero] at this
  -- independence of the centres, hence `k ≤ n`
  have hkn : k ≤ Fintype.card n := by
    have hli : LinearIndependent F (fun i : Fin k => (p (i.val + 1)).v) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have key : ∀ m : ℕ, ∀ i : Fin k, k - i.val ≤ m → g i = 0 := by
        intro m
        induction m with
        | zero => intro i hi; omega
        | succ m ih =>
          intro i hi
          have h := congrArg (fun w => (p (i.val + 2)).φ ⬝ᵥ w) hg
          simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct_zero] at h
          rw [Finset.sum_eq_single i] at h
          · have hne' : (p (i.val + 2)).φ ⬝ᵥ (p (i.val + 1)).v ≠ 0 := hpe (i.val + 1) (by omega)
            exact (mul_eq_zero.1 h).resolve_right hne'
          · intro j _ hji
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hlt | hgt
            · rw [not_edge_iff.1 (hchord (j.val + 1) (i.val + 2) (by omega) (by omega)),
                mul_zero]
            · rw [ih j (by omega), zero_mul]
          · intro h; exact absurd (Finset.mem_univ i) h
      exact fun i => key k i (by omega)
    have := hli.fintype_card_le_finrank
    rwa [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at this
  -- the conjugation chain
  have inv : ∀ j, j + 1 ≤ k → s.Edge (conjChain p j) ∧ (conjChain p j).Edge (p (j + 2)) ∧
      (∀ m, j + 3 ≤ m → m ≤ k + 1 → ¬ (conjChain p j).Edge (p m)) ∧
      (conjChain p j).rootGroup ⊆ Y ^ (2 * j + 1) := by
    intro j
    induction j with
    | zero =>
      intro hj
      refine ⟨by rw [← hp0]; exact hpe 0 (by omega), hpe 1 (by omega),
        fun m hm hmk => hchord 1 m (by omega) hmk, ?_⟩
      rw [pow_one]
      rintro _ ⟨c, rfl⟩
      exact hK _ (hpY 1 le_rfl hk1) c
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
      have hsj : ¬ s.Edge (p (j + 2)) := by rw [← hp0]; exact hchord 0 (j + 2) (by omega) (by omega)
      refine ⟨TvData.edge_conj h1 hsj, TvData.edge_conj_left_of_path (hpe (j + 2) (by omega)) h2
          (h3 (j + 3) le_rfl (by omega)), fun m hm hmk =>
          TvData.not_edge_conj_left (h3 m (by omega) hmk) (hchord (j + 2) m (by omega) hmk), ?_⟩
      have hb : (p (j + 2)).rootGroup ⊆ Y ^ 1 := by
        rw [pow_one]; rintro _ ⟨c, rfl⟩; exact hK _ (hpY (j + 2) (by omega) (by omega)) c
      have := rootGroup_conj_toSL_subset h4 hb
      rwa [show 1 + (2 * j + 1) + 1 = 2 * (j + 1) + 1 by ring] at this
  obtain ⟨h1, h2, -, h4⟩ := inv (k - 1) (by omega)
  refine ⟨conjChain p (k - 1), h1, ?_, subset_pow_of_le h1Y (by omega) h4⟩
  rw [show k - 1 + 2 = k + 1 by omega, hpk] at h2
  exact h2

/-- `ShortPaths` for `Y ^ (2n - 1)`: the conclusion of Lemma 4.8 with
`Y_3 ⊆ Y_2 ^ (2n - 1)`. -/
theorem shortPaths_pow {Y : Set (SpecialLinearGroup n F)} (hK : KClosed Y)
    (hYT : ∀ y ∈ Y, y = 1 ∨ y.IsTransvection) (hY : Subgroup.closure Y = ⊤) :
    ShortPaths (Y ^ (2 * Fintype.card n - 1)) := by
  intro s t hs ht hst
  by_cases h : s.Edge t
  · exact Or.inl h
  · exact Or.inr (lemma48 hK hYT hY hs ht hst h)

/-- **Lemma 4.8, set form**: `Y_3 := rootHull (Y_2 ^ (2n - 1))` is K-closed, consists of `1` and
transvections, has `ℓ_{Y_2}(Y_3) ≤ 2n - 1`, contains `Y_2`, and satisfies `ShortPaths`. -/
theorem shortPaths_rootHull {Y : Set (SpecialLinearGroup n F)} (hK : KClosed Y)
    (hYT : ∀ y ∈ Y, y = 1 ∨ y.IsTransvection) (hY : Subgroup.closure Y = ⊤) :
    ShortPaths (rootHull (Y ^ (2 * Fintype.card n - 1))) := by
  intro s t hs ht hst
  rcases shortPaths_pow hK hYT hY s t hs ht hst with h | ⟨r, h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨r, h1, h2, rootGroup_subset_rootHull h3⟩

end Lemma48

/-! ### Lemmas 4.8 + 4.9 + 4.10 together: the step of Lemma 4.12 -/

section Step412

/-- **The inductive step of [H] Lemma 4.12** (Lemmas 4.9, 4.8 and 4.10 combined): let `Y` satisfy
`ShortPaths Y` (Lemma 4.8, e.g. `Y = Y_3`) and contain the root groups of a one-way edge `(a, b)`
(Cor. 4.7), and let `Z ⊇ rootHull (Y ^ 10)` (e.g. `Z = Y_4 ∪ r^K ∪ r'^K`). For proper `r, r'`
with `r^K, r'^K ⊆ Z` there is `s = 1 + (v_r + v_{r'}) ⊗ ψ`, `ψ ≠ 0`, with `s^K ⊆ Z ^ 49`.
(The path is `r → e_r ⇝ s_{r'} → r'` with `e_r`, `s_{r'}` from Lemma 4.9 and the middle part of
length `≤ 2` from `ShortPaths`, so it has `3 ≤ k ≤ 5` vertices.) -/
theorem exists_sum_centre {Y Z : Set (SpecialLinearGroup n F)} (hP : ShortPaths Y)
    {a b : TvData n F} (ha : a.Proper) (hb : b.Proper) (hab : a.OneWay b)
    (haY : a.rootGroup ⊆ Y) (hbY : b.rootGroup ⊆ Y) (hYZ : rootHull (Y ^ 10) ⊆ Z)
    {r r' : TvData n F} (hr : r.Proper) (hr' : r'.Proper) (hrZ : r.rootGroup ⊆ Z)
    (hr'Z : r'.rootGroup ⊆ Z) :
    ∃ s : TvData n F, s.v = r.v + r'.v ∧ s.φ ≠ 0 ∧ s.rootGroup ⊆ Z ^ 49 := by
  have h1 : (1 : SpecialLinearGroup n F) ∈ Y := haY a.one_mem_rootGroup
  have hY10 : ∀ c : TvData n F, c.rootGroup ⊆ Y ^ 10 → c.rootGroup ⊆ Z :=
    fun c hc => (rootGroup_subset_rootHull hc).trans hYZ
  have hY : ∀ c : TvData n F, c.rootGroup ⊆ Y → c.rootGroup ⊆ Z := fun c hc =>
    hY10 c (subset_pow_of_le h1 (by norm_num) (rootGroup_subset_pow_one hc))
  obtain ⟨e, he, hre, heY⟩ := lemma49 hP ha hb hab haY hbY hr
  obtain ⟨f, hf, hfr', hfY⟩ := lemma49_dual hP ha hb hab haY hbY hr'
  by_cases hef : e.toSL = f.toSL
  · have hc := edge_congr hf hef r
    have hrf : r.OneWay f := ⟨hc.2.1 hre.1, fun h => hre.2 ((edge_congr hf hef r).1.2 h)⟩
    exact lemma410_three hr hr' hrf.1 hfr'.1 (Or.inl hrf) hrZ (hY10 f hfY) hr'Z
  rcases hP e f he hf hef with hef' | ⟨m, hem, hmf, hmY⟩
  · exact lemma410_four hr hr' hre hef' hfr' hrZ (hY10 e heY) (hY10 f hfY) hr'Z
  · exact lemma410_five hr hf hr' hre hem hmf hfr' hrZ (hY10 e heY) (hY m hmY) (hY10 f hfY) hr'Z

/-- **The inductive step of [H] Lemma 4.12, dual form**: some `1 + w ⊗ (φ_r + φ_{r'})`, `w ≠ 0`,
has its root group in `Z ^ 49`. -/
theorem exists_sum_axis {Y Z : Set (SpecialLinearGroup n F)} (hP : ShortPaths Y)
    {a b : TvData n F} (ha : a.Proper) (hb : b.Proper) (hab : a.OneWay b)
    (haY : a.rootGroup ⊆ Y) (hbY : b.rootGroup ⊆ Y) (hYZ : rootHull (Y ^ 10) ⊆ Z)
    {r r' : TvData n F} (hr : r.Proper) (hr' : r'.Proper) (hrZ : r.rootGroup ⊆ Z)
    (hr'Z : r'.rootGroup ⊆ Z) :
    ∃ t : TvData n F, t.φ = r.φ + r'.φ ∧ t.v ≠ 0 ∧ t.rootGroup ⊆ Z ^ 49 := by
  have hYZ' : rootHull ((invTr '' Y) ^ 10) ⊆ invTr '' Z := by
    rintro g ⟨c, hc, hg⟩
    have hcZ : c.dual.rootGroup ⊆ Z :=
      (rootGroup_subset_rootHull (rootGroup_dual_subset_of hc)).trans hYZ
    have : c.rootGroup = invTr '' c.dual.rootGroup := rootGroup_dual c.dual
    rw [this] at hg
    exact Set.image_mono hcZ hg
  obtain ⟨s, hs, hsφ, hsZ⟩ := exists_sum_centre hP.dual hb.dual ha.dual (oneWay_dual_iff.2 hab)
    (rootGroup_dual_subset_image hbY) (rootGroup_dual_subset_image haY) hYZ' hr.dual hr'.dual
    (rootGroup_dual_subset_image hrZ) (rootGroup_dual_subset_image hr'Z)
  exact ⟨s.dual, hs, hsφ, rootGroup_dual_subset_of hsZ⟩

end Step412

/-! ### Halasi's `Y_3`, `Y_4` and `PathHyp Y_4` -/

section PathHypY4

/-- **Halasi's `Y_3`** (Lemma 4.8): the union of all root groups in `Y_2 ^ (2n - 1)`. -/
def Y3 (Y₂ : Set (SpecialLinearGroup n F)) : Set (SpecialLinearGroup n F) :=
  rootHull (Y₂ ^ (2 * Fintype.card n - 1))

/-- **Halasi's `Y_4`** (Lemma 4.9): the union of all root groups in `Y_3 ^ 12`. (Lemma 4.9 needs
`10`; the `path` field of `PathHyp` for `a ∝ b`, a closed walk `a → r → a`, needs `12`.) -/
def Y4 (Y₂ : Set (SpecialLinearGroup n F)) : Set (SpecialLinearGroup n F) :=
  rootHull (Y3 Y₂ ^ 12)

theorem Y3_subset_pow (Y₂ : Set (SpecialLinearGroup n F)) :
    Y3 Y₂ ⊆ Y₂ ^ (2 * Fintype.card n - 1) :=
  rootHull_subset _

theorem Y4_subset_pow_Y3 (Y₂ : Set (SpecialLinearGroup n F)) : Y4 Y₂ ⊆ Y3 Y₂ ^ 12 :=
  rootHull_subset _

/-- `ℓ_{Y_2}(Y_4) ≤ 12 (2n - 1)`. -/
theorem Y4_subset_pow (Y₂ : Set (SpecialLinearGroup n F)) :
    Y4 Y₂ ⊆ Y₂ ^ ((2 * Fintype.card n - 1) * 12) :=
  subset_pow_mul (Y3_subset_pow Y₂) (Y4_subset_pow_Y3 Y₂)

/-- Lengths over `X`: if `Y_2 ⊆ X^{≤ L}` then `Y_4 ⊆ X^{≤ L · (2n - 1) · 12}`. -/
theorem Y4_subset_pow_of {Y₂ X : Set (SpecialLinearGroup n F)} {L : ℕ}
    (h : Y₂ ⊆ (insert 1 X) ^ L) :
    Y4 Y₂ ⊆ (insert 1 X) ^ (L * ((2 * Fintype.card n - 1) * 12)) :=
  subset_pow_mul h (Y4_subset_pow Y₂)

/-- **Lemmas 4.8 and 4.9 in the form used by Lemmas 4.12, 4.13** (`AllTv.lean`): let `Y_2` be a
K-closed set of transvections and `1` generating `SL_n(F)` (e.g. `Y_2 ⊇ Y_1`, by
`closure_Y1_eq_top`) and containing a one-way edge `(a, b)` (Cor. 4.7). Then `Y_4 = Y4 Y_2`
satisfies `PathHyp`: it is K-closed, contains `1`, every transvection has a one-way out- and
in-neighbour in `Y_4` (Lemma 4.9), and any `s, t` with `(s, t)` not an edge (including `s ∝ t`)
have a middle vertex `r ∈ Y_4`, `s → r → t` (Lemma 4.8; for `s ∝ t` the closed walk
`s → e_s → m → s` gives `r = m` or `r = m e_s m⁻¹`). -/
theorem pathHyp_Y4 {Y₂ : Set (SpecialLinearGroup n F)} (hK : KClosed Y₂)
    (hYT : ∀ y ∈ Y₂, y = 1 ∨ y.IsTransvection) (hY : Subgroup.closure Y₂ = ⊤)
    {a b : TvData n F} (ha : a.Proper) (hb : b.Proper) (hab : a.OneWay b) (haY : a.toSL ∈ Y₂)
    (hbY : b.toSL ∈ Y₂) : PathHyp (Y4 Y₂) := by
  have h12 : (1 : SpecialLinearGroup n F) ∈ Y₂ := by
    have := hK a haY 0; rwa [rt_zero] at this
  have hn : 1 ≤ 2 * Fintype.card n - 1 := by
    obtain ⟨i, -⟩ := Function.ne_iff.1 ha.1
    have := Fintype.card_pos_iff.2 ⟨i⟩
    omega
  have hY2 : ∀ c : TvData n F, c.toSL ∈ Y₂ → c.rootGroup ⊆ Y3 Y₂ := by
    intro c hc
    refine rootGroup_subset_rootHull ?_
    rintro _ ⟨d, rfl⟩
    have := Set.pow_subset_pow_right h12 hn (by rw [pow_one]; exact hK c hc d)
    exact this
  have haR := hY2 a haY
  have hbR := hY2 b hbY
  have hP : ShortPaths (Y3 Y₂) := shortPaths_rootHull hK hYT hY
  have h13 : (1 : SpecialLinearGroup n F) ∈ Y3 Y₂ := haR a.one_mem_rootGroup
  have lift : ∀ c : TvData n F, ∀ k ≤ 12, c.rootGroup ⊆ Y3 Y₂ ^ k → c.toSL ∈ Y4 Y₂ :=
    fun c k hk hc => rootGroup_subset_rootHull (subset_pow_of_le h13 hk hc) c.toSL_mem_rootGroup
  refine ⟨?_, kClosed_rootHull _, fun r hr => ?_, fun r hr => ?_, fun s t hs ht hst => ?_⟩
  · exact rootGroup_subset_rootHull (subset_pow_of_le h13 (by norm_num)
      (rootGroup_subset_pow_one haR)) a.one_mem_rootGroup
  · obtain ⟨e, he, hre, heY⟩ := lemma49 hP ha hb hab haR hbR hr
    exact ⟨e, he, lift e 10 (by norm_num) heY, hre⟩
  · obtain ⟨e, he, her, heY⟩ := lemma49_dual hP ha hb hab haR hbR hr
    exact ⟨e, he, lift e 10 (by norm_num) heY, her⟩
  by_cases hts : t.toSL = s.toSL
  swap
  · rcases hP s t hs ht (Ne.symm hts) with h | ⟨r, h1, h2, h3⟩
    · exact absurd h hst
    · exact ⟨r, lift r 1 (by norm_num) (rootGroup_subset_pow_one h3), h1, h2⟩
  -- `t ∝ s`: a closed walk `s → e → m → s`
  have hct := edge_congr hs hts
  obtain ⟨e, he, hse, heY⟩ := lemma49 hP ha hb hab haR hbR hs
  have hes : e.toSL ≠ s.toSL := by
    intro h
    exact not_edge_self s ((edge_congr hs h s).2.1 hse.1)
  rcases hP e s he hs hes with h | ⟨m, hem, hms, hmY⟩
  · exact absurd h hse.2
  by_cases hsm : s.Edge m
  · exact ⟨m, lift m 1 (by norm_num) (rootGroup_subset_pow_one hmY), hsm, (hct m).2.2 hms⟩
  · refine ⟨conj m e, lift _ 12 le_rfl ?_, TvData.edge_conj hse.1 hsm,
      (hct _).2.2 (TvData.edge_conj_left_of_path hms hem hse.2)⟩
    exact rootGroup_conj_toSL_subset heY (rootGroup_subset_pow_one hmY)

end PathHypY4

end Cited.Halasi
