import DiameterSLn.External.Halasi.Graph

/-!
# Halasi §4: Lemmas 4.10, 4.12, 4.13 (every transvection is short over `Y_5`)

Over an arbitrary field `F`, any `n` (no `n ≥ 3` is needed here). Built on `Graph.lean` (data
`TvData`, edges, `conj`, `comm`, `addV`, `KClosed`) and `Gauss.lean`.

## Hypotheses as properties of a set

The sets `Y_3 ⊆ Y_4 ⊆ Y_5` of [H] enter only through the properties proved for them:

* `PathHyp Y` ([H]'s `Y_4`; Lemmas 4.8, 4.9): `1 ∈ Y`, `Y` K-closed; every proper datum `a` has a
  one-way out-neighbour and a one-way in-neighbour in `Y` (Lemma 4.9); for proper `a, b` with
  `(a, b) ∉ E` there is `r ∈ Y` with `a → r → b` (Lemma 4.8).
* `Y5Hyp Y` ([H]'s `Y_5`): `PathHyp Y`, and every non-zero `v` is the centre, every non-zero `φ`
  the axis, of a (proper) transvection in `Y` (Lemma 4.12).

Lengths with K-closure: `Fam Y L a :⟺ ∀ c, a.rt c ∈ Y ^ L` (the root group `a^K ⊆ Y^L`). The
three rules of [H] §2 are `Fam.junction` (commutator of a one-way edge `a → b`: the root group of
`1 + v_b ⊗ φ_a`, length `2ℓ(a) + 2ℓ(b)`), `Fam.conj` (`2ℓ(b) + ℓ(a)`), `Fam.addV`/`Fam.lincomb`
(common axis, `ℓ(a) + ℓ(b)`).

## Statements

* **Lemma 4.13** `fam_of_Y5Hyp : Y5Hyp Y → a.Proper → Fam Y 186 a`; group form
  `isTransvection_mem_pow : Y5Hyp Y → t.IsTransvection → t ∈ Y ^ 186`.
  With Lemma 4.1 (`Gauss.lean`): `pow_eq_univ_of_Y5Hyp : Y ^ (186 (n² + n)) = univ` and
  `pow_eq_univ_of_Y5Hyp_linear : Y ^ (186 · 4 (n - 1)) = univ`.
* **Lemma 4.10** (form used in 4.12) `exists_sum_centre_of_pathHyp`: transvections `x, y` with
  root groups in
  `Z^L` (`L ≥ 1`), `v_x + v_y ≠ 0`, give a transvection with centre `v_x + v_y` and root group in
  `Z^{29 L}`.
* **Lemma 4.12** `exists_centre` (recursion, bound `29^{⌈log₂ n⌉}`) and `y5Hyp_Y5`: if `PathHyp Z`
  and `Z` contains transvections whose centres form a basis, and transvections whose axes form a
  basis (Lemma 4.2(1), `Y_1 ⊆ Z`), then `Y5 Z N` (the union of the root groups inside `Z^N`, `N =
  29^{⌈log₂ n⌉}`) satisfies `Y5Hyp`, and `Y5 Z N ⊆ Z^N` (`Y5_subset_pow`). Combined:
  `pow_eq_univ_of_pathHyp : Z ^ (29^{⌈log₂ n⌉} · 186 (n² + n)) = univ`,
  `pow_eq_univ_of_pathHyp_linear` (`· 186 · 4 (n - 1)`).
-/

open Matrix Matrix.SpecialLinearGroup Module
open scoped Pointwise

set_option linter.unusedSectionVars false

namespace Cited.Halasi

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

open TvData

/-! ### Root groups of bounded length -/

/-- `Fam Y L a`: the whole root group `a^K = {1 + c v_a ⊗ φ_a}` lies in `Y ^ L` ([H]'s
`ℓ_Y(a^K) ≤ L`, the form in which K-closure is carried through §4). -/
def Fam (Y : Set (SpecialLinearGroup n F)) (L : ℕ) (a : TvData n F) : Prop :=
  ∀ c : F, a.rt c ∈ Y ^ L

variable {Y : Set (SpecialLinearGroup n F)}

theorem Fam.mono {L L' : ℕ} {a : TvData n F} (h : Fam Y L a) (h1 : (1 : SpecialLinearGroup n F) ∈ Y)
    (hL : L ≤ L') : Fam Y L' a :=
  fun c => Set.pow_subset_pow_right h1 hL (h c)

theorem Fam.of_mem (hY : KClosed Y) {a : TvData n F} (ha : a.toSL ∈ Y) : Fam Y 1 a := by
  intro c; rw [pow_one]; exact hY a ha c

/-- Equal data. -/
theorem Fam.of_eq {L : ℕ} {a b : TvData n F} (h : Fam Y L a) (hv : a.v = b.v) (hφ : a.φ = b.φ) :
    Fam Y L b := by
  have : a = b := TvData.ext hv hφ
  exact this ▸ h

/-- The root group depends only on `v ⊗ φ` up to a non-zero scalar. -/
theorem Fam.congr {L : ℕ} {a b : TvData n F} (h : Fam Y L a) {k : F} (hk : k ≠ 0)
    (hab : vecMulVec a.v a.φ = k • vecMulVec b.v b.φ) : Fam Y L b := by
  intro d
  have : b.rt d = a.rt (d / k) := SL_ext (by
    rw [coe_rt, coe_rt, hab, smul_smul, div_mul_cancel₀ d hk])
  rw [this]; exact h _

/-- **Lemma 2.1(b) with K-closure** ("junction"): for a one-way edge `a → b`
(`φ_b(v_a) ≠ 0`, `φ_a(v_b) = 0`) the root group of `1 + v_b ⊗ φ_a` (centre of `b`, axis of `a`)
has length `≤ 2 ℓ(a) + 2 ℓ(b)`. -/
theorem Fam.junction {La Lb : ℕ} {a b : TvData n F} (ha : Fam Y La a) (hb : Fam Y Lb b)
    (hab : b.φ ⬝ᵥ a.v ≠ 0) (h : a.φ ⬝ᵥ b.v = 0) :
    Fam Y (2 * La + 2 * Lb) ⟨b.v, a.φ, h⟩ := by
  have hc : Fam Y (2 * La + 2 * Lb) (comm b a h) := by
    intro c
    have e := rt_comm h c 1
    rw [mul_one] at e
    rw [← e, rt_inv, rt_inv]
    have : 2 * La + 2 * Lb = Lb + La + Lb + La := by ring
    rw [this, pow_add, pow_add, pow_add]
    exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul (hb c) (ha 1)) (hb (-c))) (ha (-1))
  refine hc.congr hab ?_
  rw [comm_v, comm_φ, smul_vecMulVec]

/-- **Lemma 2.1(a) with K-closure**: `b^l a^K b^{-l}` has length `≤ 2 ℓ(b) + ℓ(a)`. -/
theorem Fam.conj {La Lb : ℕ} {a b : TvData n F} (ha : Fam Y La a) (hb : Fam Y Lb b) (l : F) :
    Fam Y (2 * Lb + La) (conj (b.smul l) a) := by
  intro c
  rw [← rt_conj_rt, rt_inv]
  have : 2 * Lb + La = Lb + La + Lb := by ring
  rw [this, pow_add, pow_add]
  exact Set.mul_mem_mul (Set.mul_mem_mul (hb l) (ha c)) (hb (-l))

/-- **Lemma 2.1(c) with K-closure**: common axis, `(1 + (v_a + v_b) ⊗ φ)^K ⊆ a^K b^K`. -/
theorem Fam.addV {La Lb : ℕ} {a b : TvData n F} (ha : Fam Y La a) (hb : Fam Y Lb b)
    (h : a.φ = b.φ) : Fam Y (La + Lb) (TvData.addV a b h) := by
  intro c
  rw [← rt_mul_rt_of_φ_eq, pow_add]
  exact Set.mul_mem_mul (ha c) (hb c)

/-- Common axis, linear combinations of the centres: `(1 + (p v_a + q v_b) ⊗ φ)^K ⊆ a^K b^K`. -/
theorem Fam.lincomb {La Lb : ℕ} {a b : TvData n F} (ha : Fam Y La a) (hb : Fam Y Lb b)
    (h : a.φ = b.φ) (p q : F) (hpq : a.φ ⬝ᵥ (p • a.v + q • b.v) = 0) :
    Fam Y (La + Lb) ⟨p • a.v + q • b.v, a.φ, hpq⟩ := by
  intro c
  have e : ((⟨p • a.v + q • b.v, a.φ, hpq⟩ : TvData n F).rt c) = a.rt (c * p) * b.rt (c * q) :=
    SL_ext (by
      rw [coe_rt_mul_rt_of_φ_eq a b h, coe_rt]
      change 1 + c • vecMulVec (p • a.v + q • b.v) a.φ = _
      rw [← smul_vecMulVec, smul_add, smul_smul, smul_smul])
  rw [e, pow_add]
  exact Set.mul_mem_mul (ha _) (hb _)

/-! ### Duality `g ↦ (g⁻¹)ᵀ`

It exchanges centres and axes and reverses edges; used for the "similarly" halves of
Lemmas 4.12 and 4.13. -/

/-- The automorphism `g ↦ (g⁻¹)ᵀ` of `SL_n(F)`. -/
def dualHom : SpecialLinearGroup n F →* SpecialLinearGroup n F where
  toFun g := (g⁻¹).transpose
  map_one' := SL_ext (by simp [coe_transpose])
  map_mul' g h := SL_ext (by
    simp only [_root_.mul_inv_rev, coe_transpose, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.transpose_mul])

/-- The dual datum `(φ, v)`. -/
def TvData.swap (a : TvData n F) : TvData n F := ⟨a.φ, a.v, by rw [dotProduct_comm]; exact a.hφv⟩

omit [DecidableEq n] in
@[simp] theorem TvData.swap_v (a : TvData n F) : a.swap.v = a.φ := rfl
omit [DecidableEq n] in
@[simp] theorem TvData.swap_φ (a : TvData n F) : a.swap.φ = a.v := rfl
omit [DecidableEq n] in
@[simp] theorem TvData.swap_swap (a : TvData n F) : a.swap.swap = a := rfl

omit [DecidableEq n] in
theorem TvData.Proper.swap {a : TvData n F} (h : a.Proper) : a.swap.Proper := ⟨h.2, h.1⟩

theorem dualHom_rt (a : TvData n F) (c : F) : dualHom (a.rt c) = a.swap.rt (-c) := by
  refine SL_ext ?_
  change (((a.rt c)⁻¹ : SpecialLinearGroup n F).transpose : Matrix n n F) = _
  rw [rt_inv, coe_transpose, coe_rt, coe_rt, transpose_add, transpose_one, transpose_smul,
    transpose_vecMulVec]
  rfl

theorem edge_swap_iff {a b : TvData n F} : a.Edge b.swap ↔ b.Edge a.swap := by
  simp only [edge_iff, swap_φ, dotProduct_comm]

theorem swap_edge_iff {a b : TvData n F} : a.swap.Edge b ↔ b.swap.Edge a := by
  simp only [edge_iff, swap_v, dotProduct_comm]

/-- The dual of a set: `{g | (g⁻¹)ᵀ ∈ Y}`. -/
def dualSet (Y : Set (SpecialLinearGroup n F)) : Set (SpecialLinearGroup n F) := dualHom ⁻¹' Y

theorem dual_mem_dualSet (hY : KClosed Y) {a : TvData n F} (ha : a.toSL ∈ Y) (c : F) :
    a.swap.rt c ∈ dualSet Y := by
  change dualHom _ ∈ Y
  rw [dualHom_rt, swap_swap]
  exact hY a ha _

theorem kClosed_dualSet (hY : KClosed Y) : KClosed (dualSet Y) := by
  intro a ha c
  change dualHom (a.toSL) ∈ Y at ha
  rw [toSL, dualHom_rt, ← toSL_smul] at ha
  change dualHom _ ∈ Y
  rw [dualHom_rt]
  have := hY _ ha (c)
  rwa [rt_smul, mul_neg_one] at this

/-- Lengths over the dual set give lengths over `Y`. -/
theorem Fam.of_dual {L : ℕ} {a : TvData n F} (h : Fam (dualSet Y) L a.swap) : Fam Y L a := by
  intro c
  have e : a.rt c = dualHom (a.swap.rt (-c)) := by rw [dualHom_rt, swap_swap, neg_neg]
  rw [e]
  have h1 : dualHom (a.swap.rt (-c)) ∈ dualHom '' (dualSet Y ^ L) := ⟨_, h (-c), rfl⟩
  rw [Set.image_pow] at h1
  exact Set.pow_subset_pow_left (Set.image_preimage_subset _ _) h1

/-! ### The hypotheses -/

/-- The properties of [H]'s `Y_3 ⊆ Y_4` used by Lemmas 4.10, 4.12, 4.13: `Y` is K-closed and
contains `1`; every transvection has a one-way out-neighbour and a one-way in-neighbour in `Y`
(Lemma 4.9); any two transvections `s, t` with `(s, t) ∉ E` are joined by a path `s → r → t`
with `r ∈ Y` (Lemma 4.8). -/
structure PathHyp (Y : Set (SpecialLinearGroup n F)) : Prop where
  one_mem : (1 : SpecialLinearGroup n F) ∈ Y
  kClosed : KClosed Y
  out : ∀ a : TvData n F, a.Proper → ∃ b : TvData n F, b.Proper ∧ b.toSL ∈ Y ∧ a.OneWay b
  inn : ∀ a : TvData n F, a.Proper → ∃ b : TvData n F, b.Proper ∧ b.toSL ∈ Y ∧ b.OneWay a
  path : ∀ a b : TvData n F, a.Proper → b.Proper → ¬ a.Edge b →
    ∃ r : TvData n F, r.toSL ∈ Y ∧ a.Edge r ∧ r.Edge b

/-- The hypothesis of **Lemma 4.13** ([H]'s `Y_5`): `PathHyp Y`, and every non-zero vector is the
centre, every non-zero functional the axis, of a transvection of `Y` (Lemma 4.12). -/
structure Y5Hyp (Y : Set (SpecialLinearGroup n F)) : Prop extends PathHyp Y where
  centre : ∀ v : n → F, v ≠ 0 → ∃ a : TvData n F, a.Proper ∧ a.v = v ∧ a.toSL ∈ Y
  axis : ∀ φ : n → F, φ ≠ 0 → ∃ a : TvData n F, a.Proper ∧ a.φ = φ ∧ a.toSL ∈ Y

theorem PathHyp.swap (hY : PathHyp Y) : PathHyp (dualSet Y) where
  one_mem := by change dualHom 1 ∈ Y; rw [map_one]; exact hY.one_mem
  kClosed := kClosed_dualSet hY.kClosed
  out a ha := by
    obtain ⟨b, hb, hbY, h1, h2⟩ := hY.inn a.swap ha.swap
    exact ⟨b.swap, hb.swap, dual_mem_dualSet hY.kClosed hbY 1, edge_swap_iff.2 h1,
      fun h => h2 (swap_edge_iff.1 h)⟩
  inn a ha := by
    obtain ⟨b, hb, hbY, h1, h2⟩ := hY.out a.swap ha.swap
    exact ⟨b.swap, hb.swap, dual_mem_dualSet hY.kClosed hbY 1, swap_edge_iff.2 h1,
      fun h => h2 (edge_swap_iff.1 h)⟩
  path a b ha hb hab := by
    obtain ⟨r, hrY, h1, h2⟩ := hY.path b.swap a.swap hb.swap ha.swap
      (fun h => hab (by simpa using edge_swap_iff.1 h))
    exact ⟨r.swap, dual_mem_dualSet hY.kClosed hrY 1, by simpa using edge_swap_iff.2 h2,
      by simpa using swap_edge_iff.2 h1⟩

theorem Y5Hyp.swap (hY : Y5Hyp Y) : Y5Hyp (dualSet Y) where
  toPathHyp := hY.toPathHyp.swap
  centre v hv := by
    obtain ⟨a, ha, haφ, haY⟩ := hY.axis v hv
    exact ⟨a.swap, ha.swap, haφ, dual_mem_dualSet hY.kClosed haY 1⟩
  axis φ hφ := by
    obtain ⟨a, ha, hav, haY⟩ := hY.centre φ hφ
    exact ⟨a.swap, ha.swap, hav, dual_mem_dualSet hY.kClosed haY 1⟩

/-! ### Pairings after conjugation by a root element -/

theorem conj_smul_φ_dot (z y : TvData n F) (l : F) (w : n → F) :
    (conj (z.smul l) y).φ ⬝ᵥ w = y.φ ⬝ᵥ w - l * (y.φ ⬝ᵥ z.v) * (z.φ ⬝ᵥ w) := by
  rw [conj_φ_dotProduct, smul_v, smul_φ, dotProduct_smul, smul_eq_mul]

theorem dot_conj_smul_v (z y : TvData n F) (l : F) (ψ : n → F) :
    ψ ⬝ᵥ (conj (z.smul l) y).v = ψ ⬝ᵥ y.v + l * (z.φ ⬝ᵥ y.v) * (ψ ⬝ᵥ z.v) := by
  rw [dotProduct_conj_v, smul_v, smul_φ, dotProduct_smul, smul_eq_mul]; ring

/-- A row vector separating `p` from the line `F q`. -/
theorem exists_dot_ne_zero {p q : n → F} (h : p ∉ Submodule.span F {q}) :
    ∃ ψ : n → F, ψ ⬝ᵥ p ≠ 0 ∧ ψ ⬝ᵥ q = 0 := by
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  have key : ∀ w : n → F, (fun i => f (fun j => if i = j then 1 else 0)) ⬝ᵥ w = f w := by
    intro w
    conv_rhs => rw [pi_eq_sum_univ w]
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨_, by rw [key]; exact hf, ?_⟩
  rw [key]
  have : f q ∈ Submodule.map f (Submodule.span F {q}) :=
    Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self q)
  rw [hmap] at this
  simpa using this

/-! ### Lemma 4.13 -/

/-- **The transvection `t` of [H] Lemma 4.13** (with the roles `p = v_1`, `q = v`, `f = φ`): if
`p ∉ F q`, there is a transvection `t = 1 + x ⊗ ψ` with `ℓ_Y(t^K) ≤ 5`, `ψ(p) ≠ 0`, `ψ(q) = 0`
and `f(x) = 0`. Construction of [H]: `1 + u ⊗ ψ ∈ Y` (Lemma 4.12), a one-way out-neighbour
`1 + u' ⊗ ψ'` (Lemma 4.9), the commutator `1 + u' ⊗ ψ`, and `x ∈ ⟨u, u'⟩` with `f(x) = 0`. -/
theorem exists_t (hY : Y5Hyp Y) {p q f : n → F} (hp : p ∉ Submodule.span F {q}) :
    ∃ t : TvData n F, t.Proper ∧ Fam Y 5 t ∧ t.φ ⬝ᵥ p ≠ 0 ∧ t.φ ⬝ᵥ q = 0 ∧ f ⬝ᵥ t.v = 0 := by
  obtain ⟨ψ, hψp, hψq⟩ := exists_dot_ne_zero hp
  have hψ : ψ ≠ 0 := by rintro rfl; simp at hψp
  obtain ⟨u, hu, huψ, huY⟩ := hY.axis ψ hψ
  subst huψ
  obtain ⟨b, hb, hbY, hub, hbu⟩ := hY.out u hu
  have hbu' : u.φ ⬝ᵥ b.v = 0 := not_edge_iff.1 hbu
  have Fu := Fam.of_mem hY.kClosed huY
  have Fb := Fam.of_mem hY.kClosed hbY
  have Fu' := Fu.junction Fb hub hbu'
  by_cases hfu : f ⬝ᵥ u.v = 0
  · exact ⟨u, hu, Fu.mono hY.one_mem (by norm_num), hψp, hψq, hfu⟩
  have hpq : u.φ ⬝ᵥ ((f ⬝ᵥ b.v) • u.v + (-(f ⬝ᵥ u.v)) • b.v) = 0 := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, u.hφv, hbu']; simp
  have Ft := Fu.lincomb Fu' rfl (f ⬝ᵥ b.v) (-(f ⬝ᵥ u.v)) hpq
  refine ⟨⟨(f ⬝ᵥ b.v) • u.v + (-(f ⬝ᵥ u.v)) • b.v, u.φ, hpq⟩, ⟨?_, hu.2⟩,
    Ft.mono hY.one_mem (by norm_num), hψp, hψq, ?_⟩
  · intro hx
    change (f ⬝ᵥ b.v) • u.v + (-(f ⬝ᵥ u.v)) • b.v = 0 at hx
    have h1 := congrArg (b.φ ⬝ᵥ ·) hx
    simp only [dotProduct_add, dotProduct_smul, b.hφv, smul_eq_mul, mul_zero, add_zero,
      dotProduct_zero] at h1
    have hfb : f ⬝ᵥ b.v = 0 := (mul_eq_zero.1 h1).resolve_right hub
    rw [hfb, zero_smul, zero_add, smul_eq_zero] at hx
    exact hx.elim (fun h => hfu (neg_eq_zero.1 h)) hb.1
  · change f ⬝ᵥ ((f ⬝ᵥ b.v) • u.v + (-(f ⬝ᵥ u.v)) • b.v) = 0
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

/-- The dual `t'` of [H] Lemma 4.13: if `p ∉ F q` (functionals), there is `t' = 1 + w ⊗ ξ` with
`ℓ_Y(t'^K) ≤ 5`, `p(w) ≠ 0`, `q(w) = 0`, `ξ(f) = 0`. -/
theorem exists_t' (hY : Y5Hyp Y) {p q f : n → F} (hp : p ∉ Submodule.span F {q}) :
    ∃ t : TvData n F, t.Proper ∧ Fam Y 5 t ∧ p ⬝ᵥ t.v ≠ 0 ∧ q ⬝ᵥ t.v = 0 ∧ t.φ ⬝ᵥ f = 0 := by
  obtain ⟨t, ht, Ft, h1, h2, h3⟩ := exists_t hY.swap (f := f) hp
  refine ⟨t.swap, ht.swap, Fam.of_dual (by simpa using Ft), ?_, ?_, ?_⟩
  · rw [swap_v, dotProduct_comm]; exact h1
  · rw [swap_v, dotProduct_comm]; exact h2
  · rw [swap_φ, dotProduct_comm]; exact h3

/-- **Lemma 4.13 of [H]** (`ℓ_{Y_5}(𝒯) ≤ 186`): if `Y` has the properties of `Y_5` (`Y5Hyp`), the
root group of every transvection lies in `Y ^ 186`. -/
theorem fam_of_Y5Hyp (hY : Y5Hyp Y) (a : TvData n F) (ha : a.Proper) : Fam Y 186 a := by
  have h1 := hY.one_mem
  have hK := hY.kClosed
  obtain ⟨s1, hs1, hs1φ, hs1Y⟩ := hY.axis a.φ ha.2
  obtain ⟨s2, hs2, hs2v, hs2Y⟩ := hY.centre a.v ha.1
  have F1 := Fam.of_mem hK hs1Y
  have F2 := Fam.of_mem hK hs2Y
  have hφv : a.φ ⬝ᵥ a.v = 0 := a.hφv
  have hφv1 : a.φ ⬝ᵥ s1.v = 0 := by rw [← hs1φ]; exact s1.hφv
  have hφ2v : s2.φ ⬝ᵥ a.v = 0 := by rw [← hs2v]; exact s2.hφv
  have h12 : s1.φ ⬝ᵥ s2.v = 0 := by rw [hs1φ, hs2v]; exact hφv
  have fin : ∀ {L : ℕ} (b : TvData n F), Fam Y L b → b.v = s2.v → b.φ = s1.φ → L ≤ 186 →
      Fam Y 186 a := fun b hb hv hφ hL =>
    (hb.of_eq (hv.trans hs2v) (hφ.trans hs1φ)).mono h1 hL
  -- `⟨v_1⟩ = ⟨v⟩` or `⟨φ_2⟩ = ⟨φ⟩`: K-closure
  by_cases hc1 : s1.v ∈ Submodule.span F {a.v}
  · obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 hc1
    have hk0 : k ≠ 0 := by rintro rfl; apply hs1.1; rw [← hk, zero_smul]
    exact (F1.congr hk0 (by rw [← hk, hs1φ, smul_vecMulVec])).mono h1 (by norm_num)
  by_cases hc2 : s2.φ ∈ Submodule.span F {a.φ}
  · obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 hc2
    have hk0 : k ≠ 0 := by rintro rfl; apply hs2.2; rw [← hk, zero_smul]
    exact (F2.congr hk0 (by rw [← hk, hs2v, vecMulVec_smul])).mono h1 (by norm_num)
  -- `(s_1, s_2)` an edge
  by_cases hE : s2.φ ⬝ᵥ s1.v ≠ 0
  · exact fin _ (F1.junction F2 hE h12) rfl rfl (by norm_num)
  push Not at hE
  -- the transvections `t`, `t'`
  obtain ⟨t, ht, Ft, ht1, ht2, ht3⟩ := exists_t hY (f := a.φ) hc1
  obtain ⟨t', ht', Ft', ht'1, ht'2, ht'3⟩ := exists_t' hY (f := a.v) hc2
  have hs1t : s1.φ ⬝ᵥ t.v = 0 := by rw [hs1φ]; exact ht3
  have hs1t' : s1.φ ⬝ᵥ t'.v = 0 := by rw [hs1φ]; exact ht'2
  have ht's2 : t'.φ ⬝ᵥ s2.v = 0 := by rw [hs2v]; exact ht'3
  have Fu := F1.junction Ft ht1 hs1t
  have Fw := Ft'.junction F2 ht'1 ht's2
  -- `(t, s_2)` an edge: the path `s_1, t, s_2`
  by_cases hx2 : s2.φ ⬝ᵥ t.v ≠ 0
  · exact fin _ (Fu.junction F2 hx2 h12) rfl rfl (by norm_num)
  push Not at hx2
  -- `(s_1, t')` an edge: the path `s_1, t', s_2`
  by_cases hξ1 : t'.φ ⬝ᵥ s1.v ≠ 0
  · exact fin _ ((F1.junction Ft' hξ1 hs1t').junction F2 ht'1 h12) rfl rfl (by norm_num)
  push Not at hξ1
  -- `(t, t')` an edge: the path `s_1, t, t', s_2`
  by_cases hξx : t'.φ ⬝ᵥ t.v ≠ 0
  · exact fin _ (Fu.junction Fw hξx h12) rfl rfl (by norm_num)
  push Not at hξx
  -- case (c): `r_3` with `t → r_3 → t'` (Lemma 4.8)
  obtain ⟨r, hrY, hr1, hr2⟩ := hY.path t t' ht ht' (not_edge_iff.2 hξx)
  have Fr := Fam.of_mem hK hrY
  change r.φ ⬝ᵥ t.v ≠ 0 at hr1
  change t'.φ ⬝ᵥ r.v ≠ 0 at hr2
  -- `(r_3, r_1) ∉ E`: forward chain
  by_cases hφ3 : a.φ ⬝ᵥ r.v = 0
  · have hs1r : s1.φ ⬝ᵥ r.v = 0 := by rw [hs1φ]; exact hφ3
    exact fin _ ((Fu.junction Fr hr1 hs1r).junction Fw hr2 h12) rfl rfl (by norm_num)
  -- `(r_5, r_3) ∉ E`: backward chain
  by_cases h3v : r.φ ⬝ᵥ a.v = 0
  · have hrs2 : r.φ ⬝ᵥ s2.v = 0 := by rw [hs2v]; exact h3v
    exact fin _ (Fu.junction (Fr.junction Fw hr2 hrs2) hr1 h12) rfl rfl (by norm_num)
  -- the last sub-case: `t_1 = r_4^μ r_2^λ r_3 r_2^{-λ} r_4^{-μ}`
  have ht1' : t.φ ⬝ᵥ s1.v ≠ 0 := ht1
  set l := (r.φ ⬝ᵥ s1.v) / ((r.φ ⬝ᵥ t.v) * (t.φ ⬝ᵥ s1.v)) with hl
  have F' := Fr.conj Ft l
  have e1 : (conj (t.smul l) r).φ ⬝ᵥ s1.v = 0 := by
    rw [conj_smul_φ_dot, hl]; field_simp; ring
  have e2 : s2.φ ⬝ᵥ (conj (t.smul l) r).v = s2.φ ⬝ᵥ r.v := by
    rw [dot_conj_smul_v, hx2]; ring
  have e3 : t'.φ ⬝ᵥ (conj (t.smul l) r).v = t'.φ ⬝ᵥ r.v := by
    rw [dot_conj_smul_v, hξx]; ring
  have e4 : (conj (t.smul l) r).φ ⬝ᵥ a.v = r.φ ⬝ᵥ a.v := by
    rw [conj_smul_φ_dot, ht2]; ring
  have e5 : a.φ ⬝ᵥ (conj (t.smul l) r).v = a.φ ⬝ᵥ r.v := by
    rw [dot_conj_smul_v, ht3]; ring
  clear_value l
  generalize conj (t.smul l) r = r' at F' e1 e2 e3 e4 e5
  set μ := -(s2.φ ⬝ᵥ r.v) / ((t'.φ ⬝ᵥ r.v) * (s2.φ ⬝ᵥ t'.v)) with hμ
  have F'' := F'.conj Ft' μ
  have f1 : s2.φ ⬝ᵥ (conj (t'.smul μ) r').v = 0 := by
    rw [dot_conj_smul_v, e2, e3, hμ]; field_simp; ring
  have f2 : (conj (t'.smul μ) r').φ ⬝ᵥ a.v ≠ 0 := by
    rw [conj_smul_φ_dot, e4, ht'3]; simpa using h3v
  have f3 : a.φ ⬝ᵥ (conj (t'.smul μ) r').v ≠ 0 := by
    rw [dot_conj_smul_v, e5, ht'2]; simpa using hφ3
  have f4 : (conj (t'.smul μ) r').φ ⬝ᵥ s1.v = 0 := by
    rw [conj_smul_φ_dot, e1, hξ1]; ring
  clear_value μ
  generalize conj (t'.smul μ) r' = t1 at F'' f1 f2 f3 f4
  -- `t_2` with `r_1 → t_2 → r_5` (Lemma 4.8), rotated so that `(t_1, t_2) ∈ E`
  obtain ⟨t2, ht2Y, g1, g2⟩ := hY.path s1 s2 hs1 hs2 (not_edge_iff.2 hE)
  change t2.φ ⬝ᵥ s1.v ≠ 0 at g1
  change s2.φ ⬝ᵥ t2.v ≠ 0 at g2
  have Ft2 := Fam.of_mem hK ht2Y
  obtain ⟨c, Fc, c1, c2, c3⟩ : ∃ c : TvData n F, Fam Y 3 c ∧ c.φ ⬝ᵥ s1.v ≠ 0 ∧
      s2.φ ⬝ᵥ c.v ≠ 0 ∧ c.φ ⬝ᵥ t1.v ≠ 0 := by
    by_cases h : t2.φ ⬝ᵥ t1.v ≠ 0
    · exact ⟨t2, Ft2.mono h1 (by norm_num), g1, g2, h⟩
    push Not at h
    refine ⟨conj (s1.smul 1) t2, Ft2.conj F1 1, ?_, ?_, ?_⟩
    · rw [conj_smul_φ_dot, s1.hφv]; simpa using g1
    · rw [dot_conj_smul_v, hE]; simpa using g2
    · rw [conj_smul_φ_dot, h, hs1φ]
      simpa using And.intro g1 f3
  -- `t_3 = t_1^λ t_2 t_1^{-λ}`
  set l' := (c.φ ⬝ᵥ a.v) / ((c.φ ⬝ᵥ t1.v) * (t1.φ ⬝ᵥ a.v)) with hl'
  have F3 := Fc.conj F'' l'
  have k1 : (conj (t1.smul l') c).φ ⬝ᵥ s2.v = 0 := by
    rw [hs2v, conj_smul_φ_dot, hl']; field_simp; ring
  have k2 : s2.φ ⬝ᵥ (conj (t1.smul l') c).v ≠ 0 := by
    rw [dot_conj_smul_v, f1]; simpa using c2
  have k3 : (conj (t1.smul l') c).φ ⬝ᵥ s1.v ≠ 0 := by
    rw [conj_smul_φ_dot, f4]; simpa using c1
  exact fin _ (F1.junction (F3.junction F2 k2 k1) k3 h12) rfl rfl (by norm_num)

/-- **Lemma 4.13**, group form: every transvection lies in `Y ^ 186`. -/
theorem isTransvection_mem_pow (hY : Y5Hyp Y) {t : SpecialLinearGroup n F}
    (ht : t.IsTransvection) : t ∈ Y ^ 186 := by
  obtain ⟨a, ha, rfl⟩ := exists_of_isTransvection ht
  exact fam_of_Y5Hyp hY a ha 1

/-- **Lemma 4.13 + Lemma 4.1**: every element of `SL_n(F)` is a product of at most
`186 (n² + n)` elements of `Y`. -/
theorem pow_eq_univ_of_Y5Hyp (hY : Y5Hyp Y) :
    Y ^ (186 * (Fintype.card n * Fintype.card n + Fintype.card n)) = Set.univ :=
  pow_eq_univ_of_transvections_mem (by simpa using Set.pow_mem_pow (n := 186) hY.one_mem)
    fun _ ht => isTransvection_mem_pow hY ht

/-- **Lemma 4.13 + the linear Gauss bound**: every element of `SL_n(F)` is a product of at most
`186 · 4 (n - 1)` elements of `Y`. -/
theorem pow_eq_univ_of_Y5Hyp_linear (hY : Y5Hyp Y) :
    Y ^ (186 * (4 * (Fintype.card n - 1))) = Set.univ := by
  refine Set.eq_univ_of_univ_subset ?_
  rw [← transvections_pow_linear, pow_mul Y 186]
  refine Set.pow_subset_pow_left (Set.union_subset (fun t ht => isTransvection_mem_pow hY ht) ?_)
  exact Set.singleton_subset_iff.2 (by simpa using Set.pow_mem_pow (n := 186) hY.one_mem)

/-! ### Lemma 4.10 (strong form) and Lemma 4.12 -/

section Lemma412

variable {Z : Set (SpecialLinearGroup n F)}

/-- **Lemma 4.10 of [H]** in the form used by Lemma 4.12: for transvections `x = 1 + v_x ⊗ φ_x`,
`y = 1
+ v_y ⊗ φ_y` with root groups in `Z ^ L` and `v_x + v_y ≠ 0`, some transvection with centre `v_x +
v_y` has its root group in `Z ^ (29 L)`. The path `x → e → (m) → s → y` of [H] comes from Lemma 4.9
(`e`, `s`) and Lemma 4.8 (`m`); the case analysis is that of [H] (`k = 4`; `k = 5` with an edge
between `r_1, r_4`, `r_3 ↛ r_1`, `r_5 ↛ r_3`, and the last case through `r_4^λ r_3 r_4^{-λ}` and the
reversed path). -/
theorem exists_sum_centre_of_pathHyp (hZ : PathHyp Z) {L : ℕ} (hL : 1 ≤ L) {x y : TvData n F}
    (hx : x.Proper) (hy : y.Proper) (Fx : Fam Z L x) (Fy : Fam Z L y) (hxy : x.v + y.v ≠ 0) :
    ∃ a : TvData n F, a.Proper ∧ a.v = x.v + y.v ∧ Fam Z (29 * L) a := by
  have h1 := hZ.one_mem
  have hK := hZ.kClosed
  have fin : ∀ {K : ℕ} (h : x.φ ⬝ᵥ y.v = 0), Fam Z K ⟨y.v, x.φ, h⟩ → L + K ≤ 29 * L →
      ∃ a : TvData n F, a.Proper ∧ a.v = x.v + y.v ∧ Fam Z (29 * L) a :=
    fun h hg hKL => ⟨TvData.addV x ⟨y.v, x.φ, h⟩ rfl, ⟨hxy, hx.2⟩, rfl,
      (Fx.addV hg rfl).mono h1 hKL⟩
  -- an edge between `x` and `y`: conjugate
  by_cases hE1 : y.φ ⬝ᵥ x.v ≠ 0
  · refine ⟨conj (y.smul (y.φ ⬝ᵥ x.v)⁻¹) x, hx.conj _, ?_, (Fx.conj Fy _).mono h1 (by omega)⟩
    rw [conj_v, smul_v, smul_φ, smul_smul, mul_inv_cancel₀ hE1, one_smul]
  push Not at hE1
  by_cases hE2 : x.φ ⬝ᵥ y.v ≠ 0
  · refine ⟨conj (x.smul (x.φ ⬝ᵥ y.v)⁻¹) y, hy.conj _, ?_, (Fy.conj Fx _).mono h1 (by omega)⟩
    rw [conj_v, smul_v, smul_φ, smul_smul, mul_inv_cancel₀ hE2, one_smul, add_comm]
  push Not at hE2
  -- the one-way neighbours `e` (out of `x`) and `s` (into `y`), Lemma 4.9
  obtain ⟨e, he, heZ, hxe, hex⟩ := hZ.out x hx
  obtain ⟨s, hs, hsZ, hsy, hys⟩ := hZ.inn y hy
  change e.φ ⬝ᵥ x.v ≠ 0 at hxe
  change y.φ ⬝ᵥ s.v ≠ 0 at hsy
  have hex' : x.φ ⬝ᵥ e.v = 0 := not_edge_iff.1 hex
  have hys' : s.φ ⬝ᵥ y.v = 0 := not_edge_iff.1 hys
  have Fe := Fam.of_mem hK heZ
  have Fs := Fam.of_mem hK hsZ
  have Fu := Fx.junction Fe hxe hex'
  have Fw := Fs.junction Fy hsy hys'
  -- `(r_1, r_4) ∈ E`: the path `x, s, y`
  by_cases hxs : s.φ ⬝ᵥ x.v ≠ 0
  · exact fin hE2 (Fx.junction Fw hxs hE2) (by omega)
  push Not at hxs
  -- `(r_4, r_1)` one-way: `[r_1, r_4] [r_5, r_4] = 1 + (v_1 + v_5) ⊗ φ_4`
  by_cases hsx : x.φ ⬝ᵥ s.v ≠ 0
  · refine ⟨TvData.addV (⟨x.v, s.φ, hxs⟩ : TvData n F) ⟨y.v, s.φ, hys'⟩ rfl, ⟨hxy, hs.2⟩,
      rfl, ?_⟩
    exact ((Fs.junction Fx hsx hxs).addV Fw rfl).mono h1 (by omega)
  push Not at hsx
  -- `(e, s) ∈ E`: the case `k = 4`
  by_cases hes : s.φ ⬝ᵥ e.v ≠ 0
  · exact fin hE2 (Fu.junction Fw hes hE2) (by omega)
  push Not at hes
  -- the case `k = 5`: `m` with `e → m → s` (Lemma 4.8)
  obtain ⟨m, hmZ, hm1, hm2⟩ := hZ.path e s he hs (not_edge_iff.2 hes)
  change m.φ ⬝ᵥ e.v ≠ 0 at hm1
  change s.φ ⬝ᵥ m.v ≠ 0 at hm2
  have Fm := Fam.of_mem hK hmZ
  -- `r_3 ↛ r_1`: forward chain
  by_cases hm3 : x.φ ⬝ᵥ m.v = 0
  · exact fin hE2 ((Fu.junction Fm hm1 hm3).junction Fw hm2 hE2) (by omega)
  -- `r_5 ↛ r_3`: backward chain
  by_cases hm4 : m.φ ⬝ᵥ y.v = 0
  · exact fin hE2 (Fu.junction (Fm.junction Fw hm2 hm4) hm1 hE2) (by omega)
  -- the last case: `s_1 = r_4^λ r_3 r_4^{-λ}`, reversed path `y → s_1 → x`
  set l := -(y.φ ⬝ᵥ m.v) / ((s.φ ⬝ᵥ m.v) * (y.φ ⬝ᵥ s.v)) with hl
  have Fm' := Fm.conj Fs l
  have e1 : y.φ ⬝ᵥ (conj (s.smul l) m).v = 0 := by
    rw [dot_conj_smul_v, hl]; field_simp; ring
  have e2 : (conj (s.smul l) m).φ ⬝ᵥ y.v ≠ 0 := by
    rw [conj_smul_φ_dot, hys']; simpa using hm4
  have e3 : x.φ ⬝ᵥ (conj (s.smul l) m).v ≠ 0 := by
    rw [dot_conj_smul_v, hsx]; simpa using hm3
  have G := (Fy.junction Fm' e2 e1).junction Fx e3 hE1
  refine ⟨TvData.addV y ⟨x.v, y.φ, hE1⟩ rfl,
    ⟨by change y.v + x.v ≠ 0; rwa [add_comm], hy.2⟩,
    show y.v + x.v = x.v + y.v from add_comm _ _, ?_⟩
  exact (Fy.addV G rfl).mono h1 (by omega)

theorem clog_half_le {k : ℕ} (hk : 2 ≤ k) :
    Nat.clog 2 (k / 2) + 1 ≤ Nat.clog 2 k ∧ Nat.clog 2 (k - k / 2) + 1 ≤ Nat.clog 2 k := by
  rw [Nat.clog_of_two_le (by norm_num) hk]
  have h : (k + 2 - 1) / 2 = k - k / 2 := by omega
  rw [h]
  exact ⟨by have := Nat.clog_mono_right 2 (show k / 2 ≤ k - k / 2 by omega); omega, le_rfl⟩

/-- The recursion of **Lemma 4.12**: the bound `29^{⌈log₂ k⌉}` in place of `k^6`): every non-zero
vector is the centre of a transvection whose root group lies in `Z ^ (29 ^ ⌈log₂ n⌉)`,
provided `Z` contains transvections whose centres form a basis (Lemma 4.2(1)). -/
theorem exists_centre (hZ : PathHyp Z) {b : n → TvData n F}
    (hb : ∀ i, (b i).Proper ∧ (b i).toSL ∈ Z)
    (hli : LinearIndependent F fun i => (b i).v) {v : n → F} (hv : v ≠ 0) :
    ∃ a : TvData n F, a.Proper ∧ a.v = v ∧ Fam Z (29 ^ Nat.clog 2 (Fintype.card n)) a := by
  classical
  have h1 := hZ.one_mem
  have hK := hZ.kClosed
  have hne : Nonempty n := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hv (funext fun i => isEmptyElim i)
  let B := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hB : ∀ i, B i = (b i).v := fun i => by simp [B]
  set c := B.repr v with hc
  let S := Finset.univ.filter fun i => c i ≠ 0
  have hsum0 : ∀ s ⊆ S, s.Nonempty → ∑ i ∈ s, c i • (b i).v ≠ 0 := by
    intro s hs ⟨i, hi⟩ h0
    have := linearIndependent_iff'.1 hli s c h0 i hi
    exact (Finset.mem_filter.1 (hs hi)).2 this
  have claim : ∀ k, ∀ s ⊆ S, s.card = k → 1 ≤ k → ∃ a : TvData n F, a.Proper ∧
      a.v = ∑ i ∈ s, c i • (b i).v ∧ Fam Z (29 ^ Nat.clog 2 k) a := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro s hs hsk hk
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · obtain rfl : k = 1 := by omega
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hsk
      have hci : c i ≠ 0 := (Finset.mem_filter.1 (hs (Finset.mem_singleton_self i))).2
      refine ⟨(b i).smul (c i), (hb i).1.smul hci, by simp, ?_⟩
      rw [Nat.clog_one_right, pow_zero]
      refine Fam.of_mem hK ?_
      rw [toSL_smul]; exact hK _ (hb i).2 _
    obtain ⟨s1, hs1s, hs1⟩ := Finset.exists_subset_card_eq (show k / 2 ≤ s.card by omega)
    have hs2 : (s \ s1).card = k - k / 2 := by rw [Finset.card_sdiff_of_subset hs1s, hsk, hs1]
    obtain ⟨hc1, hc2⟩ := clog_half_le hk2
    obtain ⟨x, hx, hxv, Fx⟩ := ih (k / 2) (by omega) s1 (hs1s.trans hs) hs1 (by omega)
    obtain ⟨y, hy, hyv, Fy⟩ := ih (k - k / 2) (by omega) (s \ s1)
      (Finset.sdiff_subset.trans hs) hs2 (by omega)
    set L := 29 ^ (Nat.clog 2 k - 1) with hL
    have hL1 : 1 ≤ L := Nat.one_le_pow _ _ (by norm_num)
    have Fx' := Fx.mono h1 (Nat.pow_le_pow_right (by norm_num) (show _ ≤ Nat.clog 2 k - 1 by omega))
    have Fy' := Fy.mono h1 (Nat.pow_le_pow_right (by norm_num) (show _ ≤ Nat.clog 2 k - 1 by omega))
    have hsum : x.v + y.v = ∑ i ∈ s, c i • (b i).v := by
      rw [hxv, hyv, add_comm, Finset.sum_sdiff hs1s]
    have hxy : x.v + y.v ≠ 0 := by
      rw [hsum]; exact hsum0 s hs (Finset.card_pos.1 (by omega))
    obtain ⟨a, ha, hav, Fa⟩ := exists_sum_centre_of_pathHyp hZ hL1 hx hy Fx' Fy' hxy
    refine ⟨a, ha, hav.trans hsum, ?_⟩
    have : 29 * L = 29 ^ Nat.clog 2 k := by
      rw [hL, ← pow_succ']; congr 1; omega
    rwa [← this]
  have hvS : v = ∑ i ∈ S, c i • (b i).v := by
    simp only [S]
    rw [Finset.sum_filter_of_ne (fun i _ h => by rintro h'; apply h; rw [h', zero_smul])]
    conv_lhs => rw [← B.sum_repr v]
    simp [hB, hc]
  have hSne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro h; apply hv; rw [hvS, h, Finset.sum_empty]
  obtain ⟨a, ha, hav, Fa⟩ := claim S.card S le_rfl rfl (Finset.card_pos.2 hSne)
  refine ⟨a, ha, hav.trans hvS.symm, Fa.mono h1 ?_⟩
  exact Nat.pow_le_pow_right (by norm_num) (Nat.clog_mono_right 2 (Finset.card_le_univ S))

/-- [H]'s `Y_5`: the union of all root groups contained in `Z ^ N`. -/
def Y5 (Z : Set (SpecialLinearGroup n F)) (N : ℕ) : Set (SpecialLinearGroup n F) :=
  {g | ∃ a : TvData n F, Fam Z N a ∧ ∃ c : F, a.rt c = g}

theorem Y5_subset_pow (N : ℕ) : Y5 Z N ⊆ Z ^ N := by
  rintro _ ⟨a, ha, c, rfl⟩; exact ha c

theorem toSL_mem_Y5 {N : ℕ} {a : TvData n F} (ha : Fam Z N a) : a.toSL ∈ Y5 Z N :=
  ⟨a, ha, 1, rfl⟩

theorem kClosed_Y5 (N : ℕ) : KClosed (Y5 Z N) := by
  rintro a ⟨b, hb, c, hc⟩ d
  exact ⟨b, hb, d * c, (rt_of_toSL_eq_rt hc.symm d).symm⟩

theorem PathHyp.Y5 (hZ : PathHyp Z) {N : ℕ} (hN : 1 ≤ N) : PathHyp (Y5 Z N) where
  one_mem := by
    refine ⟨⟨0, 0, by simp⟩, fun c => ?_, 0, rt_zero _⟩
    have : (⟨0, 0, by simp⟩ : TvData n F).rt c = 1 := SL_ext (by simp [coe_rt])
    rw [this]; simpa using Set.pow_mem_pow (n := N) hZ.one_mem
  kClosed := kClosed_Y5 N
  out a ha := by
    obtain ⟨b, hb, hbZ, h⟩ := hZ.out a ha
    exact ⟨b, hb, toSL_mem_Y5 ((Fam.of_mem hZ.kClosed hbZ).mono hZ.one_mem hN), h⟩
  inn a ha := by
    obtain ⟨b, hb, hbZ, h⟩ := hZ.inn a ha
    exact ⟨b, hb, toSL_mem_Y5 ((Fam.of_mem hZ.kClosed hbZ).mono hZ.one_mem hN), h⟩
  path a b ha hb hab := by
    obtain ⟨r, hrZ, h⟩ := hZ.path a b ha hb hab
    exact ⟨r, toSL_mem_Y5 ((Fam.of_mem hZ.kClosed hrZ).mono hZ.one_mem hN), h⟩

/-- **Lemma 4.12 of [H]**: if `Z` (= [H]'s `Y_4`) satisfies `PathHyp` and contains transvections
whose centres form a basis and transvections whose axes form a basis (Lemma 4.2(1), `Y_1 ⊆
Z`), then `Y_5 = Y5 Z N` with `N = 29 ^ ⌈log₂ n⌉` satisfies the hypothesis `Y5Hyp` of Lemma
4.13, and `Y_5 ⊆ Z ^ N`. -/
theorem y5Hyp_Y5 (hZ : PathHyp Z)
    (hc : ∃ b : n → TvData n F, (∀ i, (b i).Proper ∧ (b i).toSL ∈ Z) ∧
      LinearIndependent F fun i => (b i).v)
    (ha : ∃ b : n → TvData n F, (∀ i, (b i).Proper ∧ (b i).toSL ∈ Z) ∧
      LinearIndependent F fun i => (b i).φ) :
    Y5Hyp (Y5 Z (29 ^ Nat.clog 2 (Fintype.card n))) where
  toPathHyp := hZ.Y5 (Nat.one_le_pow _ _ (by norm_num))
  centre v hv := by
    obtain ⟨b, hb, hli⟩ := hc
    obtain ⟨a, ha, hav, Fa⟩ := exists_centre hZ hb hli hv
    exact ⟨a, ha, hav, toSL_mem_Y5 Fa⟩
  axis φ hφ := by
    obtain ⟨b, hb, hli⟩ := ha
    obtain ⟨a, ha, hav, Fa⟩ := exists_centre (b := fun i => (b i).swap) hZ.swap
      (fun i => ⟨(hb i).1.swap, dual_mem_dualSet hZ.kClosed (hb i).2 1⟩) hli hφ
    exact ⟨a.swap, ha.swap, hav, toSL_mem_Y5 (Fam.of_dual (by simpa using Fa))⟩

/-- **Lemmas 4.12, 4.13, 4.1 combined**: under the hypotheses of Lemma 4.12 on `Z` (`= Y_4`),
every element of `SL_n(F)` is a product of at most `29^{⌈log₂ n⌉} · 186 · (n² + n)` elements
of `Z`. -/
theorem pow_eq_univ_of_pathHyp (hZ : PathHyp Z)
    (hc : ∃ b : n → TvData n F, (∀ i, (b i).Proper ∧ (b i).toSL ∈ Z) ∧
      LinearIndependent F fun i => (b i).v)
    (ha : ∃ b : n → TvData n F, (∀ i, (b i).Proper ∧ (b i).toSL ∈ Z) ∧
      LinearIndependent F fun i => (b i).φ) :
    Z ^ (29 ^ Nat.clog 2 (Fintype.card n) *
      (186 * (Fintype.card n * Fintype.card n + Fintype.card n))) = Set.univ := by
  refine Set.eq_univ_of_univ_subset ?_
  rw [← pow_eq_univ_of_Y5Hyp (y5Hyp_Y5 hZ hc ha)]
  exact subset_pow_mul (Y5_subset_pow _) subset_rfl

/-- The same with the linear Gauss bound: `29^{⌈log₂ n⌉} · 186 · 4 (n - 1)`. -/
theorem pow_eq_univ_of_pathHyp_linear (hZ : PathHyp Z)
    (hc : ∃ b : n → TvData n F, (∀ i, (b i).Proper ∧ (b i).toSL ∈ Z) ∧
      LinearIndependent F fun i => (b i).v)
    (ha : ∃ b : n → TvData n F, (∀ i, (b i).Proper ∧ (b i).toSL ∈ Z) ∧
      LinearIndependent F fun i => (b i).φ) :
    Z ^ (29 ^ Nat.clog 2 (Fintype.card n) * (186 * (4 * (Fintype.card n - 1)))) = Set.univ := by
  refine Set.eq_univ_of_univ_subset ?_
  rw [← pow_eq_univ_of_Y5Hyp_linear (y5Hyp_Y5 hZ hc ha)]
  exact subset_pow_mul (Y5_subset_pow _) subset_rfl

end Lemma412

end Cited.Halasi
