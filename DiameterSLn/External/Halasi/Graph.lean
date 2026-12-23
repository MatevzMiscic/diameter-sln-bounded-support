import DiameterSLn.External.Halasi.Gauss
import DiameterSLn.External.LandazuriSeitz.SL

/-!
# Halasi §2 and §4 (foundation): transvection data, the transvection graph, cycles

Everything is over an arbitrary field `F` except Lemma 4.2(3) (finite `F`, `n ≥ 3`).

## Conventions

* `n` a finite index type, `V = n → F` (columns), `V* = n → F` (rows), `φ(x) = φ ⬝ᵥ x`.
* `TvData n F`: a pair `(v, φ)` with `φ ⬝ᵥ v = 0`; `a.toSL = 1 + v φᵀ`, root elements
  `a.rt c = 1 + c v φᵀ = t^c` (so `t^K = a.rootGroup = Set.range a.rt`). No `v, φ ≠ 0` is built in;
  `a.Proper := v ≠ 0 ∧ φ ≠ 0` (then `a.toSL` is a transvection, and every transvection arises:
  `TvData.exists_of_isTransvection`).
* **Edges** ([H] §2): `a.Edge b :⟺ b.φ ⬝ᵥ a.v ≠ 0` (edge from `a` into `b`, i.e. `φ_b(v_a) ≠ 0`).
  On group elements `Edge r s :⟺ Nmat s * Nmat r ≠ 0` (`ν_s ν_r ≠ 0`, Halasi's definition; `1` has
  no edges); `TvData.edge_toSL_iff_of_proper` identifies the two. `OneWay`, `TwoWay` on data.
* Commutators are written out: `[x, y] = x * y * x⁻¹ * y⁻¹`.
* Words: `X^{≤ k} = (insert 1 X) ^ k`; `C(S, X, k) = conjByPow S X k = {g s g⁻¹ : g ∈ X^{≤ k}}`;
  Halasi's `Y_1 = C(t^K, X, m) = Y1 a X m`.
* Cycles are maps `r : Fin k → TvData n F` (`[NeZero k]`, indices mod `k` via `i + 1`): `fwdProd r =
  ∏ φ_{i+1}(v_i)`, `bwdProd r = ∏ φ_i(v_{i+1})`, `cdet r = bwdProd r + (-1)^(k-1) * fwdProd r`
  (**Eq. 3**), `pot r = fwdProd r / bwdProd r` (the potential of §12.1), `IsClosedWalk r` (closed
  directed walk `r_i → r_{i+1}`), `IsTwoWayWalk r`, `Chordless r`, `NonSingular r := cdet r ≠ 0`.

## Statements (in the order of [H])

* **Eq. 1** `rt_conjBy`: `(a.conjBy g).rt c = g a^c g⁻¹`, `a.conjBy g = (g v, φ g⁻¹)`.
* **Lemma 2.1(a)** `rt_conj`/`toSL_conj`: `b a^c b⁻¹ = (conj b a)^c`,
  `conj b a = (v_a + φ_b(v_a) v_b, φ_a - φ_a(v_b) φ_b)`; `rt_conj_rt` for `b^c a^d b^{-c}`.
* **Lemma 2.1(b)** `rt_comm`/`toSL_comm`: if `φ_a(v_b) = 0` then
  `[b^c, a^d] = (comm b a h)^{cd}`, `comm b a h = (φ_b(v_a) v_b, φ_a)`.
* **Lemma 2.1(c)** `rt_mul_rt_of_φ_eq`: common axis, `a^c b^c = (addV a b h)^c`, `addV = (v_a + v_b, φ)`.
* **Lemma 2.2(a)–(d)** on data: `not_edge_conj`, `edge_conj`, `edge_conj_of_path`,
  `exists_not_edge_conj` (with `λ ≠ 0`, conjugating by `z^λ = z.smul λ`); duals
  `not_edge_conj_left`, `edge_conj_left`, `edge_conj_left_of_path`, `exists_not_edge_conj_left`.
  On transvections of `SL_n(F)` (root namespace): `not_edge_conj`, `edge_conj`, `edge_conj_of_path`
  and the three `_left` duals.
* **Lemma 2.2(e)**: for a one-way edge `(x, y)` (`h : φ_x(v_y) = 0`), `commutator_eq_of_oneWay : [x,
  y] = (comm y x h)^{-1}` (centre `v_y`, axis `φ_x`), `comm_edge_iff : ((comm y x h), z) ∈ E ⟺ (y,
  z) ∈ E`, `edge_comm_iff : (z, comm y x h) ∈ E ⟺ (z, x) ∈ E`; in `SL_n(F)`:
  `commutator_edge_of_oneWay`.
* **K-closure** ([H] §2 bullets): `KClosed Y`, `kClosure Y`, `kClosed_kClosure`, `kClosed_rootGroup`,
  `KClosed.union/iUnion/conj`; the root-element rules are `rt_conjBy`, `rt_comm`,
  `commutator_rt_eq_of_oneWay`, `rt_mul_rt_of_φ_eq`, `rt_of_toSL_eq_rt`. **Eq. 2**: `subset_pow_mul`.
* **Lemma 4.1** is `transvections_pow_eq_univ` (all transvections ∪ {1}, power `n² + n`) and
  `pow_eq_univ_of_transvections_mem` of `Gauss.lean` (not repeated here).
* **Lemma 4.2(1)**: `span_centres_eq_top`, `span_axes_eq_top` (conjugates by `X^{≤ n-1}`), and the
  basis forms `exists_basis_centres`, `exists_basis_axes`; the general chain argument of [H]
  Thm 3.1 is `span_orbit_eq_top`; irreducibility `eq_bot_or_eq_top_of_mulVec_mem`,
  `eq_bot_or_eq_top_of_vecMul_mem`.
* **Lemma 4.2(2)**: `exists_conjBy_edge` (`(g t g⁻¹, x) ∈ E` for some `g ∈ X^{≤ n-1}` if
  `φ_x ≠ 0`), `exists_edge_conjBy` (`(x, g t g⁻¹) ∈ E` if `v_x ≠ 0`); `toSL_conjBy_mem_Y1` puts these
  conjugates in `Y_1`.
* Inputs: `eq_top_of_normal_of_isTransvection_mem` (from
  `Cited.LS.eq_top_of_normal_of_transvection_mem` and `exists_conj_of_isTransvection` of
  `Gauss.lean`), `card_SL_le : |SL_n(F)| ≤ q^{n²}`.
* **Lemma 4.2(4)**: `reflTransGen_edge` (any `Y` of transvections and `1` generating `SL_n(F)`: any
  two transvections of `Y` are joined by a directed path in `Γ(Y)`),
  `reflTransGen_edge_of_Y1_subset` (`Y ⊇ Y_1`).
* **Remark 4.4(1)**: `cdet_update_smul` (`r_j ↦ r_j^c` multiplies `cdet` by `c`), `cdet_rescale`
  (general rescaling), `cdet_congr` (`cdet` depends only on the transvections),
  `TvData.exists_smul_of_toSL_eq`; also `cdet_conjBy`.
  **Remark 4.4(2)**: `fwdProd_ne_zero_iff`, `bwdProd_ne_zero_iff`, `isClosedWalk_neg_iff`,
  `cdet_eq_zero_of_not`, `cdet_ne_zero_of_isClosedWalk`, `cdet_ne_zero_of_rev`.
  **Remark 4.4(3)**: only `k = 3` (`cdet_three`, the general odd `k` is not used in [H]).
  Potential (§12.1): `cdet_eq_zero_iff_pot` (`cdet = 0 ⟺ Pot = (-1)^k` on a two-way walk).
-/

open Matrix Matrix.SpecialLinearGroup Module
open scoped Pointwise

set_option linter.unusedSectionVars false

namespace Cited.Halasi

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

/-! ### Transvection data -/

theorem SL_ext {A B : SpecialLinearGroup n F} (h : (A : Matrix n n F) = B) : A = B :=
  Subtype.ext h

theorem coe_inv_mul_self (g : SpecialLinearGroup n F) :
    ((g⁻¹ : SpecialLinearGroup n F) : Matrix n n F) * (g : Matrix n n F) = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]

theorem coe_mul_inv_self (g : SpecialLinearGroup n F) :
    (g : Matrix n n F) * ((g⁻¹ : SpecialLinearGroup n F) : Matrix n n F) = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]

/-- **Transvection data** `(v, φ)` with `φ(v) = 0` ([H] §2: `t = 1 + v ⊗ φ`, `t(x) = x + φ(x) v`).
Vectors are columns `v : n → F`, functionals rows `φ : n → F`, `φ(x) = φ ⬝ᵥ x`. No non-vanishing
is required (see `TvData.Proper`), so that all operations below are total. -/
@[ext]
structure TvData (n F : Type*) [Fintype n] [Field F] where
  /-- the centre (a column vector) -/
  v : n → F
  /-- the axis functional (a row vector) -/
  φ : n → F
  hφv : φ ⬝ᵥ v = 0

namespace TvData

variable (a b : TvData n F)

/-- The root element `t^c = 1 + c v ⊗ φ` of the root group `t^K`. -/
def rt (c : F) : SpecialLinearGroup n F := tvmSL a.hφv c

/-- The transvection `t = 1 + v ⊗ φ`. -/
def toSL : SpecialLinearGroup n F := a.rt 1

/-- Proper data: `v ≠ 0`, `φ ≠ 0` (then `toSL` is a transvection, `isTransvection_toSL`). -/
def Proper : Prop := a.v ≠ 0 ∧ a.φ ≠ 0

/-- **The edge relation** of [H] §2: `(a, b) ∈ E` iff `φ_b(v_a) ≠ 0` (i.e. `ν_b ν_a ≠ 0`). -/
def Edge : Prop := b.φ ⬝ᵥ a.v ≠ 0

/-- `(a, b)` is a one-way edge: `(a, b) ∈ E`, `(b, a) ∉ E`. -/
def OneWay : Prop := a.Edge b ∧ ¬ b.Edge a

/-- `(a, b)` is a two-way edge. -/
def TwoWay : Prop := a.Edge b ∧ b.Edge a

variable {a b}

theorem edge_iff : a.Edge b ↔ b.φ ⬝ᵥ a.v ≠ 0 := Iff.rfl

theorem not_edge_iff : ¬ a.Edge b ↔ b.φ ⬝ᵥ a.v = 0 := not_not

theorem not_edge_self (a : TvData n F) : ¬ a.Edge a := not_edge_iff.2 a.hφv

theorem Edge.v_ne_zero (h : a.Edge b) : a.v ≠ 0 := by
  rintro h0; apply h; rw [h0, dotProduct_zero]

theorem Edge.φ_ne_zero (h : a.Edge b) : b.φ ≠ 0 := by
  rintro h0; apply h; rw [h0, zero_dotProduct]

variable (a b)

/-! #### Root elements -/

theorem coe_rt (c : F) : (a.rt c : Matrix n n F) = 1 + c • vecMulVec a.v a.φ := rfl

theorem coe_toSL : (a.toSL : Matrix n n F) = 1 + vecMulVec a.v a.φ := by
  rw [toSL, coe_rt, one_smul]

theorem rt_mul_rt (c d : F) : a.rt c * a.rt d = a.rt (c + d) := tvmSL_mul a.hφv c d

theorem rt_zero : a.rt 0 = 1 := tvmSL_zero a.hφv

theorem rt_inv (c : F) : (a.rt c)⁻¹ = a.rt (-c) :=
  inv_eq_of_mul_eq_one_right (by rw [rt_mul_rt, add_neg_cancel, rt_zero])

theorem toSL_inv : a.toSL⁻¹ = a.rt (-1) := a.rt_inv 1

theorem Nmat_rt (c : F) : Nmat (a.rt c) = c • vecMulVec a.v a.φ := by
  simp [Nmat, coe_rt]

theorem Nmat_toSL : Nmat a.toSL = vecMulVec a.v a.φ := by
  rw [toSL, Nmat_rt, one_smul]

/-- The root element depends only on the transvection, not on the data: `t^c = 1 + c N_t`. -/
theorem coe_rt_eq (c : F) : (a.rt c : Matrix n n F) = 1 + c • Nmat a.toSL := by
  rw [coe_rt, Nmat_toSL]

theorem rt_eq_of_toSL_eq {a b : TvData n F} (h : a.toSL = b.toSL) (c : F) : a.rt c = b.rt c :=
  SL_ext (by rw [coe_rt_eq, coe_rt_eq, h])

/-- Rescaling the centre: `(c v, φ)`. -/
def smul (c : F) : TvData n F := ⟨c • a.v, a.φ, by rw [dotProduct_smul, a.hφv, smul_zero]⟩

@[simp] theorem smul_v (c : F) : (a.smul c).v = c • a.v := rfl
@[simp] theorem smul_φ (c : F) : (a.smul c).φ = a.φ := rfl

theorem rt_smul (c d : F) : (a.smul c).rt d = a.rt (d * c) :=
  SL_ext (by rw [coe_rt, coe_rt, smul_v, smul_φ, smul_vecMulVec, smul_smul])

theorem toSL_smul (c : F) : (a.smul c).toSL = a.rt c := by
  rw [toSL, rt_smul, one_mul]

/-- If `b` represents a root element of `a`, the root groups agree: `b^d = a^{cd}`. -/
theorem rt_of_toSL_eq_rt {a b : TvData n F} {c : F} (h : b.toSL = a.rt c) (d : F) :
    b.rt d = a.rt (d * c) := by
  rw [← toSL_smul] at h
  rw [rt_eq_of_toSL_eq h, rt_smul]

theorem Proper.smul {a : TvData n F} (h : a.Proper) {c : F} (hc : c ≠ 0) : (a.smul c).Proper :=
  ⟨by simpa [smul_v, smul_eq_zero, hc] using h.1, h.2⟩

/-- A proper datum gives a transvection. -/
theorem isTransvection_toSL {a : TvData n F} (h : a.Proper) : a.toSL.IsTransvection :=
  (isTransvection_iff _).2 ⟨a.v, a.φ, h.1, h.2, a.hφv, a.coe_toSL⟩

/-- Every transvection has proper data. -/
theorem exists_of_isTransvection {t : SpecialLinearGroup n F} (ht : t.IsTransvection) :
    ∃ a : TvData n F, a.Proper ∧ a.toSL = t := by
  obtain ⟨u, f, hu, hf, hfu, h⟩ := (isTransvection_iff t).1 ht
  exact ⟨⟨u, f, hfu⟩, ⟨hu, hf⟩, SL_ext (by rw [coe_toSL, h])⟩

/-! #### Conjugation (Eq. 1) -/

/-- **Eq. 1**: the data of `g t g⁻¹` is `(g v, φ g⁻¹)`. -/
def conjBy (g : SpecialLinearGroup n F) : TvData n F :=
  ⟨(g : Matrix n n F) *ᵥ a.v, a.φ ᵥ* ((g⁻¹ : SpecialLinearGroup n F) : Matrix n n F), by
    rw [← dotProduct_mulVec, mulVec_mulVec, coe_inv_mul_self, one_mulVec, a.hφv]⟩

@[simp] theorem conjBy_v (g : SpecialLinearGroup n F) :
    (a.conjBy g).v = (g : Matrix n n F) *ᵥ a.v := rfl
@[simp] theorem conjBy_φ (g : SpecialLinearGroup n F) :
    (a.conjBy g).φ = a.φ ᵥ* ((g⁻¹ : SpecialLinearGroup n F) : Matrix n n F) := rfl

theorem rt_conjBy (g : SpecialLinearGroup n F) (c : F) :
    (a.conjBy g).rt c = g * a.rt c * g⁻¹ := by
  refine SL_ext ?_
  rw [coe_rt, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, coe_rt, conjBy_v,
    conjBy_φ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, coe_mul_inv_self,
    Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul]

theorem toSL_conjBy (g : SpecialLinearGroup n F) : (a.conjBy g).toSL = g * a.toSL * g⁻¹ :=
  a.rt_conjBy g 1

theorem conjBy_one : a.conjBy 1 = a := by
  ext <;> simp

theorem conjBy_mul (g h : SpecialLinearGroup n F) :
    a.conjBy (g * h) = (a.conjBy h).conjBy g := by
  ext <;> simp [mulVec_mulVec, vecMul_vecMul, _root_.mul_inv_rev]

theorem Proper.conjBy {a : TvData n F} (h : a.Proper) (g : SpecialLinearGroup n F) :
    (a.conjBy g).Proper := by
  refine ⟨fun h0 => h.1 ?_, fun h0 => h.2 ?_⟩
  · have := congrArg (fun w => ((g⁻¹ : SpecialLinearGroup n F) : Matrix n n F) *ᵥ w) h0
    simp only [conjBy_v, mulVec_mulVec, coe_inv_mul_self, one_mulVec, mulVec_zero] at this
    exact this
  · have := congrArg (fun w => w ᵥ* (g : Matrix n n F)) h0
    simp only [conjBy_φ, vecMul_vecMul, coe_inv_mul_self, vecMul_one, zero_vecMul] at this
    exact this

/-- `w ᵥ* (1 + c u fᵀ) = w + c (w ⬝ u) f`. -/
theorem vecMul_tvm (c : F) (u f w : n → F) : w ᵥ* tvm c u f = w + (c * (w ⬝ᵥ u)) • f := by
  simp [tvm, vecMul_add, vecMul_smul, vecMul_vecMulVec, smul_smul]

/-- The explicit data of `b a b⁻¹` (**Lemma 2.1(a)**):
`(v_a + φ_b(v_a) v_b, φ_a - φ_a(v_b) φ_b)`. -/
def conj (b a : TvData n F) : TvData n F :=
  ⟨a.v + (b.φ ⬝ᵥ a.v) • b.v, a.φ - (a.φ ⬝ᵥ b.v) • b.φ, by
    simp only [sub_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct, a.hφv,
      b.hφv, smul_eq_mul]
    ring⟩

@[simp] theorem conj_v : (conj b a).v = a.v + (b.φ ⬝ᵥ a.v) • b.v := rfl
@[simp] theorem conj_φ : (conj b a).φ = a.φ - (a.φ ⬝ᵥ b.v) • b.φ := rfl

theorem conjBy_toSL : a.conjBy b.toSL = conj b a := by
  have hinv : ((b.toSL⁻¹ : SpecialLinearGroup n F) : Matrix n n F) = tvm (-1) b.v b.φ := by
    rw [toSL_inv]; rfl
  ext1
  · rw [conjBy_v, conj_v]
    change tvm 1 b.v b.φ *ᵥ a.v = _
    rw [tvm_mulVec, one_mul]
  · rw [conjBy_φ, conj_φ, hinv, vecMul_tvm, neg_one_mul, neg_smul, ← sub_eq_add_neg]

/-- **Lemma 2.1(a)**: `r_2 r_1 r_2⁻¹ = 1 + (v_1 + φ_2(v_1) v_2) ⊗ (φ_1 - φ_1(v_2) φ_2)`, for all
root elements of `r_1`. -/
theorem rt_conj (c : F) : b.toSL * a.rt c * b.toSL⁻¹ = (conj b a).rt c := by
  rw [← conjBy_toSL, rt_conjBy]

theorem toSL_conj : b.toSL * a.toSL * b.toSL⁻¹ = (conj b a).toSL := a.rt_conj b 1

/-- Conjugation by a root element `b^c`: the data is `conj (b.smul c) a`. -/
theorem rt_conj_rt (c d : F) : b.rt c * a.rt d * (b.rt c)⁻¹ = (conj (b.smul c) a).rt d := by
  rw [← toSL_smul, rt_conj]

/-- Two root elements with the same axis: `(1 + c v_a ⊗ φ)(1 + d v_b ⊗ φ) = 1 + (c v_a + d v_b) ⊗ φ`. -/
theorem coe_rt_mul_rt_of_φ_eq (h : a.φ = b.φ) (c d : F) :
    ((a.rt c * b.rt d : SpecialLinearGroup n F) : Matrix n n F) =
      1 + vecMulVec (c • a.v + d • b.v) a.φ := by
  have hab : a.φ ⬝ᵥ b.v = 0 := by rw [h, b.hφv]
  rw [Matrix.SpecialLinearGroup.coe_mul, coe_rt, coe_rt, ← h]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, vecMulVec_mul_vecMulVec, hab, zero_smul, vecMulVec_zero, smul_zero,
    add_zero, add_vecMulVec, smul_vecMulVec]
  abel

/-- The data of a product of two transvections with a common axis (**Lemma 2.1(c)**):
`(v_1 + v_2, φ)`. -/
def addV (h : a.φ = b.φ) : TvData n F :=
  ⟨a.v + b.v, a.φ, by rw [dotProduct_add, a.hφv, h, b.hφv, add_zero]⟩

@[simp] theorem addV_v (h : a.φ = b.φ) : (addV a b h).v = a.v + b.v := rfl
@[simp] theorem addV_φ (h : a.φ = b.φ) : (addV a b h).φ = a.φ := rfl

/-- **Lemma 2.1(c)**: if `φ_1 = φ_2` then `r_1 r_2 = 1 + (v_1 + v_2) ⊗ φ_1`; with K-closure,
`r_1^c r_2^c = (r_1 r_2)^c`. -/
theorem rt_mul_rt_of_φ_eq (h : a.φ = b.φ) (c : F) : a.rt c * b.rt c = (addV a b h).rt c :=
  SL_ext (by rw [coe_rt_mul_rt_of_φ_eq a b h, coe_rt, addV_v, addV_φ, ← smul_vecMulVec,
    smul_add])

theorem toSL_mul_toSL_of_φ_eq (h : a.φ = b.φ) : a.toSL * b.toSL = (addV a b h).toSL :=
  rt_mul_rt_of_φ_eq a b h 1

/-- The data of the commutator `[r_2, r_1]` when `φ_1(v_2) = 0` (**Lemma 2.1(b)**):
`(φ_2(v_1) v_2, φ_1)`. -/
def comm (b a : TvData n F) (h : a.φ ⬝ᵥ b.v = 0) : TvData n F :=
  ⟨(b.φ ⬝ᵥ a.v) • b.v, a.φ, by rw [dotProduct_smul, h, smul_zero]⟩

@[simp] theorem comm_v (h : a.φ ⬝ᵥ b.v = 0) : (comm b a h).v = (b.φ ⬝ᵥ a.v) • b.v := rfl
@[simp] theorem comm_φ (h : a.φ ⬝ᵥ b.v = 0) : (comm b a h).φ = a.φ := rfl

/-- **Lemma 2.1(b)**: if `φ_1(v_2) = 0` then `[r_2, r_1] = 1 + φ_2(v_1) v_2 ⊗ φ_1`; more generally
`[r_2^c, r_1^d] = (comm r_2 r_1)^{cd}`, `[x, y] = x y x⁻¹ y⁻¹` (the K-closure rule `[x, y]^λ = [x^λ, y]`). -/
theorem rt_comm {a b : TvData n F} (h : a.φ ⬝ᵥ b.v = 0) (c d : F) :
    b.rt c * a.rt d * (b.rt c)⁻¹ * (a.rt d)⁻¹ = (comm b a h).rt (c * d) := by
  rw [rt_conj_rt, rt_inv]
  have hφ : (conj (b.smul c) a).φ = a.φ := by
    rw [conj_φ, smul_v, dotProduct_smul, h, smul_zero, zero_smul, sub_zero]
  refine SL_ext ?_
  rw [coe_rt_mul_rt_of_φ_eq _ _ hφ, hφ, coe_rt, comm_v, comm_φ, conj_v, smul_v, smul_φ,
    ← smul_vecMulVec]
  congr 2
  module

theorem toSL_comm {a b : TvData n F} (h : a.φ ⬝ᵥ b.v = 0) :
    b.toSL * a.toSL * b.toSL⁻¹ * a.toSL⁻¹ = (comm b a h).toSL := by
  rw [toSL, toSL, rt_comm h, one_mul]; rfl


/-! #### Lemma 2.2 (the transvection graph under conjugation and commutators) -/

variable {a b} {x y z : TvData n F}

theorem conj_φ_dotProduct (w : n → F) :
    (conj z y).φ ⬝ᵥ w = y.φ ⬝ᵥ w - (y.φ ⬝ᵥ z.v) * (z.φ ⬝ᵥ w) := by
  simp [sub_dotProduct, smul_dotProduct]

theorem dotProduct_conj_v (ψ : n → F) :
    ψ ⬝ᵥ (conj z y).v = ψ ⬝ᵥ y.v + (z.φ ⬝ᵥ y.v) * (ψ ⬝ᵥ z.v) := by
  simp [dotProduct_add, dotProduct_smul]

theorem edge_smul_left_iff {c : F} (hc : c ≠ 0) : (a.smul c).Edge b ↔ a.Edge b := by
  simp only [edge_iff, smul_v, dotProduct_smul, smul_eq_mul, ne_eq, mul_eq_zero, hc, false_or]

theorem edge_smul_right_iff {c : F} : a.Edge (b.smul c) ↔ a.Edge b := Iff.rfl

/-- **Lemma 2.2(a)**: `(x,y), (x,z) ∉ E ⇒ (x, z y z⁻¹) ∉ E`. -/
theorem not_edge_conj (hxy : ¬ x.Edge y) (hxz : ¬ x.Edge z) : ¬ x.Edge (conj z y) := by
  rw [not_edge_iff] at *; rw [conj_φ_dotProduct, hxy, hxz]; ring

/-- **Lemma 2.2(b)**: `(x,y) ∈ E`, `(x,z) ∉ E ⇒ (x, z y z⁻¹) ∈ E`. -/
theorem edge_conj (hxy : x.Edge y) (hxz : ¬ x.Edge z) : x.Edge (conj z y) := by
  rw [not_edge_iff] at hxz; rw [edge_iff, conj_φ_dotProduct, hxz, mul_zero, sub_zero]; exact hxy

/-- **Lemma 2.2(c)**: `(x,y), (y,z) ∈ E`, `(x,z) ∉ E ⇒ (x, y z y⁻¹) ∈ E`. -/
theorem edge_conj_of_path (hxy : x.Edge y) (hyz : y.Edge z) (hxz : ¬ x.Edge z) :
    x.Edge (conj y z) := by
  rw [not_edge_iff] at hxz
  rw [edge_iff, conj_φ_dotProduct, hxz, zero_sub, neg_ne_zero]
  exact mul_ne_zero hyz hxy

/-- **Lemma 2.2(d)**: `(x,y), (x,z), (z,y) ∈ E ⇒ (x, z^λ y z^{-λ}) ∉ E` for some `λ ≠ 0`. -/
theorem exists_not_edge_conj (hxy : x.Edge y) (hxz : x.Edge z) (hzy : z.Edge y) :
    ∃ l : F, l ≠ 0 ∧ ¬ x.Edge (conj (z.smul l) y) := by
  refine ⟨(y.φ ⬝ᵥ x.v) / ((y.φ ⬝ᵥ z.v) * (z.φ ⬝ᵥ x.v)),
    div_ne_zero hxy (mul_ne_zero hzy hxz), ?_⟩
  have h1 : y.φ ⬝ᵥ z.v ≠ 0 := hzy
  have h2 : z.φ ⬝ᵥ x.v ≠ 0 := hxz
  rw [not_edge_iff, conj_φ_dotProduct, smul_v, smul_φ, dotProduct_smul, smul_eq_mul]
  field_simp
  ring

/-- **Lemma 2.2(a), dual**: `(y,x), (z,x) ∉ E ⇒ (z y z⁻¹, x) ∉ E`. -/
theorem not_edge_conj_left (hyx : ¬ y.Edge x) (hzx : ¬ z.Edge x) : ¬ (conj z y).Edge x := by
  rw [not_edge_iff] at *; rw [dotProduct_conj_v, hyx, hzx]; ring

/-- **Lemma 2.2(b), dual**: `(y,x) ∈ E`, `(z,x) ∉ E ⇒ (z y z⁻¹, x) ∈ E`. -/
theorem edge_conj_left (hyx : y.Edge x) (hzx : ¬ z.Edge x) : (conj z y).Edge x := by
  rw [not_edge_iff] at hzx; rw [edge_iff, dotProduct_conj_v, hzx, mul_zero, add_zero]; exact hyx

/-- **Lemma 2.2(c), dual**: `(y,x), (z,y) ∈ E`, `(z,x) ∉ E ⇒ (y z y⁻¹, x) ∈ E`. -/
theorem edge_conj_left_of_path (hyx : y.Edge x) (hzy : z.Edge y) (hzx : ¬ z.Edge x) :
    (conj y z).Edge x := by
  rw [not_edge_iff] at hzx
  rw [edge_iff, dotProduct_conj_v, hzx, zero_add]
  exact mul_ne_zero hzy hyx

/-- **Lemma 2.2(d), dual**: `(y,x), (z,x), (y,z) ∈ E ⇒ (z^λ y z^{-λ}, x) ∉ E` for some `λ ≠ 0`. -/
theorem exists_not_edge_conj_left (hyx : y.Edge x) (hzx : z.Edge x) (hyz : y.Edge z) :
    ∃ l : F, l ≠ 0 ∧ ¬ (conj (z.smul l) y).Edge x := by
  refine ⟨-(x.φ ⬝ᵥ y.v) / ((z.φ ⬝ᵥ y.v) * (x.φ ⬝ᵥ z.v)),
    div_ne_zero (neg_ne_zero.2 hyx) (mul_ne_zero hyz hzx), ?_⟩
  have h1 : z.φ ⬝ᵥ y.v ≠ 0 := hyz
  have h2 : x.φ ⬝ᵥ z.v ≠ 0 := hzx
  rw [not_edge_iff]
  simp only [dotProduct_conj_v, smul_v, smul_φ, dotProduct_smul, smul_eq_mul]
  field_simp
  ring

/-- The commutator `[x, y] = x y x⁻¹ y⁻¹` of a one-way edge `(x, y)` (`φ_x(v_y) = 0`): it is
`(comm y x h)^{-1} = 1 - φ_y(v_x) v_y ⊗ φ_x`, centre `v_y`, axis `φ_x`. -/
theorem commutator_eq_of_oneWay (h : x.φ ⬝ᵥ y.v = 0) :
    x.toSL * y.toSL * x.toSL⁻¹ * y.toSL⁻¹ = (comm y x h).rt (-1) := by
  rw [← rt_inv, ← toSL, ← toSL_comm h]
  group

/-- K-closure of the commutator of a one-way edge: `[x^c, y]` is a root element of `comm y x h`. -/
theorem commutator_rt_eq_of_oneWay (h : x.φ ⬝ᵥ y.v = 0) (c : F) :
    x.rt c * y.toSL * (x.rt c)⁻¹ * y.toSL⁻¹ = (comm y x h).rt (-c) := by
  have h' := rt_comm h 1 c
  rw [one_mul, ← toSL] at h'
  rw [← rt_inv, ← h']
  group

/-- **Lemma 2.2(e)**: for a one-way edge `(x, y)` the commutator `[x, y]` has centre `v_y` and axis
`φ_x`, so `([x,y], z) ∈ E ⟺ (y, z) ∈ E`. -/
theorem comm_edge_iff (hxy : x.Edge y) (h : x.φ ⬝ᵥ y.v = 0) :
    (comm y x h).Edge z ↔ y.Edge z := by
  simp only [edge_iff, comm_v, dotProduct_smul, smul_eq_mul, ne_eq, mul_eq_zero, not_or]
  exact ⟨fun h => h.2, fun h => ⟨hxy, h⟩⟩

/-- **Lemma 2.2(e)**, second half: `(z, [x,y]) ∈ E ⟺ (z, x) ∈ E`. -/
theorem edge_comm_iff (h : x.φ ⬝ᵥ y.v = 0) : z.Edge (comm y x h) ↔ z.Edge x := Iff.rfl

end TvData


/-! ### The transvection graph on group elements -/

/-- **Halasi's edge relation `E`** on `SL_n(F)` ([H] §2): `(r, s) ∈ E` iff `ν_s ν_r ≠ 0`, where
`ν_g = g - 1 = Nmat g`. For transvections with data this is `φ_s(v_r) ≠ 0`
(`TvData.edge_toSL_iff`); `1` has no edges. `Γ(Y)` is the restriction of `Edge` to `Y ∖ {1}`. -/
def Edge (r s : SpecialLinearGroup n F) : Prop := Nmat s * Nmat r ≠ 0

theorem Nmat_one : Nmat (1 : SpecialLinearGroup n F) = 0 := by
  simp [Nmat]

theorem not_edge_one_left (s : SpecialLinearGroup n F) : ¬ Edge 1 s := by
  simp [Edge, Nmat_one]

theorem not_edge_one_right (r : SpecialLinearGroup n F) : ¬ Edge r 1 := by
  simp [Edge, Nmat_one]

namespace TvData

theorem Nmat_rt_eq (a : TvData n F) (c : F) : Nmat (a.rt c) = c • Nmat a.toSL := by
  rw [Nmat_rt, Nmat_toSL]

theorem Nmat_toSL_mul (a b : TvData n F) :
    Nmat b.toSL * Nmat a.toSL = (b.φ ⬝ᵥ a.v) • vecMulVec b.v a.φ := by
  rw [Nmat_toSL, Nmat_toSL, vecMulVec_mul_vecMulVec, vecMulVec_smul]

/-- The two edge relations agree on data with `φ_a ≠ 0`, `v_b ≠ 0`. -/
theorem edge_toSL_iff {a b : TvData n F} (ha : a.φ ≠ 0) (hb : b.v ≠ 0) :
    Halasi.Edge a.toSL b.toSL ↔ a.Edge b := by
  show Nmat b.toSL * Nmat a.toSL ≠ 0 ↔ _
  rw [Nmat_toSL_mul, edge_iff, Ne, smul_eq_zero, not_or]
  exact ⟨fun h => h.1, fun h => ⟨h, vecMulVec_ne_zero hb ha⟩⟩

theorem edge_toSL_iff_of_proper {a b : TvData n F} (ha : a.Proper) (hb : b.Proper) :
    Halasi.Edge a.toSL b.toSL ↔ a.Edge b :=
  edge_toSL_iff ha.2 hb.1

/-- Edges only depend on the root groups: `(r^c, s^d) ∈ E ⟺ (r, s) ∈ E` for `c, d ≠ 0`. -/
theorem edge_rt_iff {a b : TvData n F} {c d : F} (hc : c ≠ 0) (hd : d ≠ 0) :
    Halasi.Edge (a.rt c) (b.rt d) ↔ Halasi.Edge a.toSL b.toSL := by
  simp only [Halasi.Edge, Nmat_rt_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Ne,
    smul_eq_zero, mul_eq_zero, hc, hd, false_or]

theorem edge_rt_left_iff {a : TvData n F} {c : F} (hc : c ≠ 0) (s : SpecialLinearGroup n F) :
    Halasi.Edge (a.rt c) s ↔ Halasi.Edge a.toSL s := by
  simp only [Halasi.Edge, Nmat_rt_eq, Matrix.mul_smul, Ne, smul_eq_zero, hc, false_or]

theorem edge_rt_right_iff {b : TvData n F} {d : F} (hd : d ≠ 0) (r : SpecialLinearGroup n F) :
    Halasi.Edge r (b.rt d) ↔ Halasi.Edge r b.toSL := by
  simp only [Halasi.Edge, Nmat_rt_eq, Matrix.smul_mul, Ne, smul_eq_zero, hd, false_or]

/-- Pairings are invariant under simultaneous conjugation. -/
theorem conjBy_pairing (a b : TvData n F) (g : SpecialLinearGroup n F) :
    (b.conjBy g).φ ⬝ᵥ (a.conjBy g).v = b.φ ⬝ᵥ a.v := by
  rw [conjBy_φ, conjBy_v, ← dotProduct_mulVec, mulVec_mulVec, coe_inv_mul_self, one_mulVec]

/-- Edges are invariant under simultaneous conjugation. -/
theorem edge_conjBy_iff {a b : TvData n F} (g : SpecialLinearGroup n F) :
    (a.conjBy g).Edge (b.conjBy g) ↔ a.Edge b := by
  rw [edge_iff, edge_iff, conjBy_pairing]

theorem Proper.conj {a : TvData n F} (ha : a.Proper) (b : TvData n F) : (conj b a).Proper := by
  have := ha.conjBy b.toSL
  rwa [conjBy_toSL] at this

end TvData

open TvData

/-! #### Lemma 2.2 for transvections in `SL_n(F)` -/

section Lemma22

variable {x y z : SpecialLinearGroup n F}

/-- **Lemma 2.2(a)**: `(x,y), (x,z) ∉ E ⇒ (x, z y z⁻¹) ∉ E`. -/
theorem not_edge_conj (hx : x.IsTransvection) (hy : y.IsTransvection) (hz : z.IsTransvection)
    (hxy : ¬ Edge x y) (hxz : ¬ Edge x z) : ¬ Edge x (z * y * z⁻¹) := by
  obtain ⟨a, ha, rfl⟩ := exists_of_isTransvection hx
  obtain ⟨b, hb, rfl⟩ := exists_of_isTransvection hy
  obtain ⟨c, hc, rfl⟩ := exists_of_isTransvection hz
  rw [toSL_conj, edge_toSL_iff_of_proper ha (hb.conj c)]
  rw [edge_toSL_iff_of_proper ha hb] at hxy
  rw [edge_toSL_iff_of_proper ha hc] at hxz
  exact TvData.not_edge_conj hxy hxz

/-- **Lemma 2.2(b)**: `(x,y) ∈ E`, `(x,z) ∉ E ⇒ (x, z y z⁻¹) ∈ E`. -/
theorem edge_conj (hx : x.IsTransvection) (hy : y.IsTransvection) (hz : z.IsTransvection)
    (hxy : Edge x y) (hxz : ¬ Edge x z) : Edge x (z * y * z⁻¹) := by
  obtain ⟨a, ha, rfl⟩ := exists_of_isTransvection hx
  obtain ⟨b, hb, rfl⟩ := exists_of_isTransvection hy
  obtain ⟨c, hc, rfl⟩ := exists_of_isTransvection hz
  rw [toSL_conj, edge_toSL_iff_of_proper ha (hb.conj c)]
  rw [edge_toSL_iff_of_proper ha hb] at hxy
  rw [edge_toSL_iff_of_proper ha hc] at hxz
  exact TvData.edge_conj hxy hxz

/-- **Lemma 2.2(c)**: `(x,y), (y,z) ∈ E`, `(x,z) ∉ E ⇒ (x, y z y⁻¹) ∈ E`. -/
theorem edge_conj_of_path (hx : x.IsTransvection) (hy : y.IsTransvection)
    (hz : z.IsTransvection) (hxy : Edge x y) (hyz : Edge y z) (hxz : ¬ Edge x z) :
    Edge x (y * z * y⁻¹) := by
  obtain ⟨a, ha, rfl⟩ := exists_of_isTransvection hx
  obtain ⟨b, hb, rfl⟩ := exists_of_isTransvection hy
  obtain ⟨c, hc, rfl⟩ := exists_of_isTransvection hz
  rw [toSL_conj, edge_toSL_iff_of_proper ha (hc.conj b)]
  rw [edge_toSL_iff_of_proper ha hb] at hxy
  rw [edge_toSL_iff_of_proper hb hc] at hyz
  rw [edge_toSL_iff_of_proper ha hc] at hxz
  exact TvData.edge_conj_of_path hxy hyz hxz

/-- **Lemma 2.2(a), dual**: `(y,x), (z,x) ∉ E ⇒ (z y z⁻¹, x) ∉ E`. -/
theorem not_edge_conj_left (hx : x.IsTransvection) (hy : y.IsTransvection)
    (hz : z.IsTransvection) (hyx : ¬ Edge y x) (hzx : ¬ Edge z x) : ¬ Edge (z * y * z⁻¹) x := by
  obtain ⟨a, ha, rfl⟩ := exists_of_isTransvection hx
  obtain ⟨b, hb, rfl⟩ := exists_of_isTransvection hy
  obtain ⟨c, hc, rfl⟩ := exists_of_isTransvection hz
  rw [toSL_conj, edge_toSL_iff_of_proper (hb.conj c) ha]
  rw [edge_toSL_iff_of_proper hb ha] at hyx
  rw [edge_toSL_iff_of_proper hc ha] at hzx
  exact TvData.not_edge_conj_left hyx hzx

/-- **Lemma 2.2(b), dual**: `(y,x) ∈ E`, `(z,x) ∉ E ⇒ (z y z⁻¹, x) ∈ E`. -/
theorem edge_conj_left (hx : x.IsTransvection) (hy : y.IsTransvection) (hz : z.IsTransvection)
    (hyx : Edge y x) (hzx : ¬ Edge z x) : Edge (z * y * z⁻¹) x := by
  obtain ⟨a, ha, rfl⟩ := exists_of_isTransvection hx
  obtain ⟨b, hb, rfl⟩ := exists_of_isTransvection hy
  obtain ⟨c, hc, rfl⟩ := exists_of_isTransvection hz
  rw [toSL_conj, edge_toSL_iff_of_proper (hb.conj c) ha]
  rw [edge_toSL_iff_of_proper hb ha] at hyx
  rw [edge_toSL_iff_of_proper hc ha] at hzx
  exact TvData.edge_conj_left hyx hzx

/-- **Lemma 2.2(c), dual**: `(y,x), (z,y) ∈ E`, `(z,x) ∉ E ⇒ (y z y⁻¹, x) ∈ E`. -/
theorem edge_conj_left_of_path (hx : x.IsTransvection) (hy : y.IsTransvection)
    (hz : z.IsTransvection) (hyx : Edge y x) (hzy : Edge z y) (hzx : ¬ Edge z x) :
    Edge (y * z * y⁻¹) x := by
  obtain ⟨a, ha, rfl⟩ := exists_of_isTransvection hx
  obtain ⟨b, hb, rfl⟩ := exists_of_isTransvection hy
  obtain ⟨c, hc, rfl⟩ := exists_of_isTransvection hz
  rw [toSL_conj, edge_toSL_iff_of_proper (hc.conj b) ha]
  rw [edge_toSL_iff_of_proper hb ha] at hyx
  rw [edge_toSL_iff_of_proper hc hb] at hzy
  rw [edge_toSL_iff_of_proper hc ha] at hzx
  exact TvData.edge_conj_left_of_path hyx hzy hzx

/-- **Lemma 2.2(e)**, in `SL_n(F)`: if `(x, y)` is a one-way edge then `[x, y] = x y x⁻¹ y⁻¹` is a
transvection, `([x,y], z) ∈ E ⟺ (y, z) ∈ E` and `(z, [x,y]) ∈ E ⟺ (z, x) ∈ E` for every transvection
`z`. -/
theorem commutator_edge_of_oneWay (hx : x.IsTransvection) (hy : y.IsTransvection)
    (hxy : Edge x y) (hyx : ¬ Edge y x) :
    (x * y * x⁻¹ * y⁻¹).IsTransvection ∧
      ∀ z : SpecialLinearGroup n F, z.IsTransvection →
        (Edge (x * y * x⁻¹ * y⁻¹) z ↔ Edge y z) ∧ (Edge z (x * y * x⁻¹ * y⁻¹) ↔ Edge z x) := by
  obtain ⟨a, ha, rfl⟩ := exists_of_isTransvection hx
  obtain ⟨b, hb, rfl⟩ := exists_of_isTransvection hy
  rw [edge_toSL_iff_of_proper ha hb] at hxy
  rw [edge_toSL_iff_of_proper hb ha, not_edge_iff] at hyx
  have hp : (comm b a hyx).Proper :=
    ⟨by simpa [comm_v, smul_eq_zero, not_or] using ⟨hxy, hb.1⟩, ha.2⟩
  have hm1 : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
  rw [commutator_eq_of_oneWay hyx]
  refine ⟨?_, fun z hz => ?_⟩
  · rw [← toSL_smul]; exact isTransvection_toSL (hp.smul hm1)
  obtain ⟨c, hc, rfl⟩ := exists_of_isTransvection hz
  rw [← toSL_smul, edge_toSL_iff_of_proper (hp.smul hm1) hc,
    edge_toSL_iff_of_proper hc (hp.smul hm1), edge_toSL_iff_of_proper hb hc,
    edge_toSL_iff_of_proper hc ha, edge_smul_left_iff hm1, edge_smul_right_iff]
  exact ⟨comm_edge_iff hxy hyx, edge_comm_iff hyx⟩

end Lemma22

/-! ### K-closed sets and lengths -/

/-- **K-closed** sets ([H] §2): with every transvection `t ∈ Y`, the whole root group
`t^K = {1 + c ν_t : c ∈ K}` lies in `Y` (quantified over all data representing elements of `Y`,
which is representative-independent by `TvData.rt_eq_of_toSL_eq`). -/
def KClosed (Y : Set (SpecialLinearGroup n F)) : Prop :=
  ∀ a : TvData n F, a.toSL ∈ Y → ∀ c : F, a.rt c ∈ Y

/-- The root group `t^K` of the datum `a`. -/
def TvData.rootGroup (a : TvData n F) : Set (SpecialLinearGroup n F) := Set.range a.rt

/-- The K-closure `Y^K` of a set of transvections. -/
def kClosure (Y : Set (SpecialLinearGroup n F)) : Set (SpecialLinearGroup n F) :=
  {g | ∃ a : TvData n F, a.toSL ∈ Y ∧ ∃ c : F, a.rt c = g}

theorem kClosed_kClosure (Y : Set (SpecialLinearGroup n F)) : KClosed (kClosure Y) := by
  rintro a ⟨b, hb, c, hc⟩ d
  exact ⟨b, hb, d * c, (rt_of_toSL_eq_rt hc.symm d).symm⟩

theorem kClosure_subset {Y Z : Set (SpecialLinearGroup n F)} (hYZ : Y ⊆ Z) (hZ : KClosed Z) :
    kClosure Y ⊆ Z := by
  rintro _ ⟨a, ha, c, rfl⟩
  exact hZ a (hYZ ha) c

theorem subset_kClosure {Y : Set (SpecialLinearGroup n F)}
    (hY : ∀ y ∈ Y, y = 1 ∨ y.IsTransvection) : Y ⊆ kClosure Y := by
  intro y hy
  rcases hY y hy with rfl | ht
  · refine ⟨⟨0, 0, by simp⟩, ?_, 0, ?_⟩
    · convert hy using 1; exact SL_ext (by simp [coe_toSL])
    · exact rt_zero _
  · obtain ⟨a, -, rfl⟩ := exists_of_isTransvection ht
    exact ⟨a, hy, 1, rfl⟩

theorem kClosed_rootGroup (a : TvData n F) : KClosed a.rootGroup := by
  rintro b ⟨c, hc⟩ d
  exact ⟨d * c, (rt_of_toSL_eq_rt hc.symm d).symm⟩

theorem KClosed.union {Y Z : Set (SpecialLinearGroup n F)} (hY : KClosed Y) (hZ : KClosed Z) :
    KClosed (Y ∪ Z) := by
  rintro a (ha | ha) c
  · exact Or.inl (hY a ha c)
  · exact Or.inr (hZ a ha c)

theorem KClosed.iUnion {ι : Sort*} {Y : ι → Set (SpecialLinearGroup n F)}
    (hY : ∀ i, KClosed (Y i)) : KClosed (⋃ i, Y i) := by
  intro a ha c
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ha
  exact Set.mem_iUnion.2 ⟨i, hY i a hi c⟩

/-- Conjugates of a K-closed set are K-closed (first bullet of [H] §2: `(g y g⁻¹)^K = g y^K g⁻¹`). -/
theorem KClosed.conj {Y : Set (SpecialLinearGroup n F)} (hY : KClosed Y)
    (g : SpecialLinearGroup n F) : KClosed {x | ∃ y ∈ Y, x = g * y * g⁻¹} := by
  rintro a ⟨y, hy, hay⟩ c
  have h1 : (a.conjBy g⁻¹).toSL = y := by
    rw [toSL_conjBy, hay, inv_inv]; group
  refine ⟨(a.conjBy g⁻¹).rt c, hY _ (h1 ▸ hy) c, ?_⟩
  rw [rt_conjBy, inv_inv]; group

/-- **Eq. 2** (`ℓ_X(Z) ≤ ℓ_X(Y) ℓ_Y(Z)`): `Y ⊆ X^k`, `Z ⊆ Y^m ⇒ Z ⊆ X^(k m)`. -/
theorem subset_pow_mul {G : Type*} [Monoid G] {X Y Z : Set G} {k m : ℕ} (hY : Y ⊆ X ^ k)
    (hZ : Z ⊆ Y ^ m) : Z ⊆ X ^ (k * m) := by
  rw [pow_mul]
  exact hZ.trans (Set.pow_subset_pow_left hY)

/-! ### Cycles, closed walks and `cdet` ([H] §4, Eq. 3, Remark 4.4) -/

section Cycles

variable {k : ℕ} [NeZero k] (r : Fin k → TvData n F)

/-- `∏_i φ_{i+1}(v_i)`: non-zero iff `(r_1, …, r_k)` is a closed directed walk. -/
def fwdProd : F := ∏ i, (r (i + 1)).φ ⬝ᵥ (r i).v

/-- `∏_i φ_i(v_{i+1})`: non-zero iff the reversed sequence is a closed directed walk. -/
def bwdProd : F := ∏ i, (r i).φ ⬝ᵥ (r (i + 1)).v

/-- **Eq. 3**: `cdet(v_1, φ_1, …, v_k, φ_k) = ∏ φ_i(v_{i+1}) + (-1)^{k-1} ∏ φ_{i+1}(v_i)`
(indices mod `k`). -/
def cdet : F := bwdProd r + (-1) ^ (k - 1) * fwdProd r

/-- The potential `Pot = ∏ φ_{i+1}(v_i) / φ_i(v_{i+1})` of Lemma 4.6. -/
def pot : F := fwdProd r / bwdProd r

/-- A closed directed walk `r_1 → r_2 → ⋯ → r_k → r_1` (no injectivity). -/
def IsClosedWalk : Prop := ∀ i, (r i).Edge (r (i + 1))

/-- A closed walk all of whose steps are two-way edges. -/
def IsTwoWayWalk : Prop := ∀ i, (r i).Edge (r (i + 1)) ∧ (r (i + 1)).Edge (r i)

/-- Chordless ([H] Lemma 4.5): `φ_j(v_i) = 0` unless `i - j ≡ ±1 (mod k)`. -/
def Chordless : Prop := ∀ i j, j ≠ i + 1 → i ≠ j + 1 → ¬ (r i).Edge (r j)

/-- A (two-way) cycle is **non-singular** if `cdet ≠ 0`. -/
def NonSingular : Prop := cdet r ≠ 0

theorem fwdProd_ne_zero_iff : fwdProd r ≠ 0 ↔ IsClosedWalk r := by
  rw [fwdProd, Finset.prod_ne_zero_iff]
  exact ⟨fun h i => h i (Finset.mem_univ _), fun h i _ => h i⟩

theorem bwdProd_ne_zero_iff : bwdProd r ≠ 0 ↔ ∀ i, (r (i + 1)).Edge (r i) := by
  rw [bwdProd, Finset.prod_ne_zero_iff]
  exact ⟨fun h i => h i (Finset.mem_univ _), fun h i _ => h i⟩

/-- The reversed walk `(r_k, …, r_1)` is `i ↦ r (-i)`. -/
theorem isClosedWalk_neg_iff : IsClosedWalk (fun i => r (-i)) ↔ ∀ i, (r (i + 1)).Edge (r i) := by
  constructor
  · intro h i
    have := h (-(i + 1))
    dsimp only at this
    rwa [neg_neg, show -(-(i + 1) + 1) = i by abel] at this
  · intro h i
    have := h (-i - 1)
    dsimp only
    rwa [show -i - 1 + 1 = -i by abel, show -(i + 1) = -i - 1 by abel] at *

theorem bwdProd_ne_zero_iff' : bwdProd r ≠ 0 ↔ IsClosedWalk (fun i => r (-i)) := by
  rw [bwdProd_ne_zero_iff, isClosedWalk_neg_iff]

/-- **Remark 4.4(2)**: `cdet = 0` unless one of the walk and its reverse is a closed walk. -/
theorem cdet_eq_zero_of_not (h1 : ¬ IsClosedWalk r) (h2 : ¬ ∀ i, (r (i + 1)).Edge (r i)) :
    cdet r = 0 := by
  rw [← fwdProd_ne_zero_iff, not_not] at h1
  rw [← bwdProd_ne_zero_iff, not_not] at h2
  rw [cdet, h1, h2]; ring

/-- **Remark 4.4(2)**: `cdet ≠ 0` if exactly one of the walk and its reverse is a closed walk. -/
theorem cdet_ne_zero_of_isClosedWalk (h1 : IsClosedWalk r) (h2 : ¬ ∀ i, (r (i + 1)).Edge (r i)) :
    cdet r ≠ 0 := by
  rw [← fwdProd_ne_zero_iff] at h1
  rw [← bwdProd_ne_zero_iff, not_not] at h2
  rw [cdet, h2, zero_add]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) h1

theorem cdet_ne_zero_of_rev (h1 : ¬ IsClosedWalk r) (h2 : ∀ i, (r (i + 1)).Edge (r i)) :
    cdet r ≠ 0 := by
  rw [← fwdProd_ne_zero_iff, not_not] at h1
  rw [← bwdProd_ne_zero_iff] at h2
  rwa [cdet, h1, mul_zero, add_zero]

/-- Singularity through the potential (§12.1, Lemma 4.6): on a two-way walk,
`cdet = 0 ⟺ Pot = (-1)^k`. -/
theorem cdet_eq_zero_iff_pot (h : IsTwoWayWalk r) : cdet r = 0 ↔ pot r = (-1) ^ k := by
  have hb : bwdProd r ≠ 0 := (bwdProd_ne_zero_iff r).2 fun i => (h i).2
  have hk : ((-1 : F)) ^ k = -(-1) ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (NeZero.one_le : 1 ≤ k)]
    rw [pow_succ]; ring
  have hs : ((-1 : F)) ^ (k - 1) * (-1) ^ (k - 1) - 1 = 0 := by
    rw [← mul_pow]; norm_num
  rw [cdet, pot, hk, div_eq_iff hb]
  constructor <;> intro h'
  · linear_combination (-1 : F) ^ (k - 1) * h' - fwdProd r * hs
  · linear_combination (-1 : F) ^ (k - 1) * h' - bwdProd r * hs

/-- **Remark 4.4(1)**, general form: rescaling `v_i ↦ μ_i v_i`, `φ_i ↦ ν_i φ_i` multiplies `cdet`
by `∏ μ_i ν_i`. -/
theorem cdet_rescale (r' : Fin k → TvData n F) (μ ν : Fin k → F)
    (hv : ∀ i, (r' i).v = μ i • (r i).v) (hφ : ∀ i, (r' i).φ = ν i • (r i).φ) :
    cdet r' = (∏ i, μ i * ν i) * cdet r := by
  have hshift : ∀ f : Fin k → F, ∏ i, f (i + 1) = ∏ i, f i := fun f =>
    Fintype.prod_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)
  have hf : fwdProd r' = (∏ i, μ i * ν i) * fwdProd r := by
    simp only [fwdProd, hv, hφ, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [show (∏ i, μ i * (ν (i + 1) * ((r (i + 1)).φ ⬝ᵥ (r i).v))) =
        (∏ i, μ i) * (∏ i, ν (i + 1)) * ∏ i, (r (i + 1)).φ ⬝ᵥ (r i).v by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ => by ring,
      hshift ν, Finset.prod_mul_distrib]
  have hb : bwdProd r' = (∏ i, μ i * ν i) * bwdProd r := by
    simp only [bwdProd, hv, hφ, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [show (∏ i, μ (i + 1) * (ν i * ((r i).φ ⬝ᵥ (r (i + 1)).v))) =
        (∏ i, μ (i + 1)) * (∏ i, ν i) * ∏ i, (r i).φ ⬝ᵥ (r (i + 1)).v by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ => by ring,
      hshift μ, Finset.prod_mul_distrib]
  rw [cdet, cdet, hf, hb]; ring

/-- **Remark 4.4(1)**: replacing `r_j` by `r_j^c` (`v_j ↦ c v_j`) multiplies `cdet` by `c`. -/
theorem cdet_update_smul (j : Fin k) (c : F) :
    cdet (Function.update r j ((r j).smul c)) = c * cdet r := by
  rw [cdet_rescale r _ (Function.update 1 j c) 1]
  · congr 1
    rw [Finset.prod_congr rfl (fun i _ => by rw [Pi.one_apply, mul_one]),
      Finset.prod_update_of_mem (Finset.mem_univ j)]
    simp
  · intro i
    by_cases hi : i = j
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  · intro i
    by_cases hi : i = j
    · subst hi; simp
    · simp [Function.update_of_ne hi]

/-- Two proper data of the same transvection differ by `v ↦ μ v`, `φ ↦ μ⁻¹ φ`. -/
theorem TvData.exists_smul_of_toSL_eq {a b : TvData n F} (ha : a.Proper)
    (h : b.toSL = a.toSL) : ∃ μ : F, μ ≠ 0 ∧ b.v = μ • a.v ∧ b.φ = μ⁻¹ • a.φ := by
  have hM : vecMulVec b.v b.φ = vecMulVec a.v a.φ := by
    rw [← Nmat_toSL, ← Nmat_toSL, h]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha.1
  obtain ⟨j, hj⟩ := Function.ne_iff.1 ha.2
  have hi : a.v i ≠ 0 := hi
  have hj : a.φ j ≠ 0 := hj
  have hij := congrFun (congrFun hM i) j
  simp only [vecMulVec_apply] at hij
  have hbi : b.v i ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hij; exact mul_ne_zero hi hj hij.symm
  have hbj : b.φ j ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hij; exact mul_ne_zero hi hj hij.symm
  refine ⟨b.v i / a.v i, div_ne_zero hbi hi, ?_, ?_⟩
  · ext l
    have hl := congrFun (congrFun hM l) j
    simp only [vecMulVec_apply] at hl
    have key : b.v l * a.v i = b.v i * a.v l :=
      mul_right_cancel₀ hbj (by linear_combination a.v i * hl - a.v l * hij)
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hi, key]
  · ext l
    have hl := congrFun (congrFun hM i) l
    simp only [vecMulVec_apply] at hl
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [inv_div, div_mul_eq_mul_div, eq_div_iff hbi]
    linear_combination hl

/-- `cdet` (hence non-singularity) depends only on the transvections, not on the data
(**Remark 4.4(1)**). -/
theorem cdet_congr {r' : Fin k → TvData n F} (hr : ∀ i, (r i).Proper)
    (h : ∀ i, (r' i).toSL = (r i).toSL) : cdet r' = cdet r := by
  choose μ hμ hv hφ using fun i => exists_smul_of_toSL_eq (hr i) (h i)
  rw [cdet_rescale r r' μ (fun i => (μ i)⁻¹) hv hφ,
    Finset.prod_congr rfl (fun i _ => mul_inv_cancel₀ (hμ i)), Finset.prod_const_one, one_mul]

/-- `cdet` is invariant under simultaneous conjugation. -/
theorem cdet_conjBy (g : SpecialLinearGroup n F) : cdet (fun i => (r i).conjBy g) = cdet r := by
  simp only [cdet, fwdProd, bwdProd, conjBy_pairing]

/-- **Remark 4.4(3)** for `k = 3`: `cdet` is the determinant of the pairing matrix `(φ_i(v_j))`. -/
theorem cdet_three (r : Fin 3 → TvData n F) :
    cdet r = (Matrix.of fun i j => (r i).φ ⬝ᵥ (r j).v).det := by
  rw [det_fin_three, cdet, fwdProd, bwdProd, Fin.prod_univ_three, Fin.prod_univ_three]
  simp only [of_apply, (r _).hφv, show (0 : Fin 3) + 1 = 1 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl]
  norm_num
  ring

end Cycles


/-! ### Lemma 4.2(1), (2): centres and axes of short conjugates span -/

section Span

/-- `SL_n(F)` acts irreducibly on columns `F^n`. -/
theorem eq_bot_or_eq_top_of_mulVec_mem (W : Submodule F (n → F))
    (hW : ∀ g : SpecialLinearGroup n F, ∀ w ∈ W, (g : Matrix n n F) *ᵥ w ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hb : W = ⊥
  · exact Or.inl hb
  right
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hw0
  have hi : w i ≠ 0 := hi
  set f : n → F := (w i)⁻¹ • Pi.single i 1 with hf
  have hfw : f ⬝ᵥ w = 1 := by
    rw [hf, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul, inv_mul_cancel₀ hi]
  rw [eq_top_iff]
  intro u _
  set u' := u - (f ⬝ᵥ u) • w with hu'
  have hfu' : f ⬝ᵥ u' = 0 := by
    rw [hu', dotProduct_sub, dotProduct_smul, hfw, smul_eq_mul, mul_one, sub_self]
  have h1 := hW (tvmSL hfu' 1) w hwW
  change tvm 1 u' f *ᵥ w ∈ W at h1
  rw [tvm_mulVec, hfw, one_mul, one_smul] at h1
  have h2 : u' ∈ W := (W.add_mem_iff_right hwW).1 h1
  have : u = u' + (f ⬝ᵥ u) • w := by rw [hu']; abel
  rw [this]
  exact W.add_mem h2 (W.smul_mem _ hwW)

/-- `SL_n(F)` acts irreducibly on rows (the dual space). -/
theorem eq_bot_or_eq_top_of_vecMul_mem (W : Submodule F (n → F))
    (hW : ∀ g : SpecialLinearGroup n F, ∀ ψ ∈ W, ψ ᵥ* (g : Matrix n n F) ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hb : W = ⊥
  · exact Or.inl hb
  right
  obtain ⟨ψ, hψW, hψ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hψ0
  have hi : ψ i ≠ 0 := hi
  set u : n → F := (ψ i)⁻¹ • Pi.single i 1 with hu
  have hψu : ψ ⬝ᵥ u = 1 := by
    rw [hu, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul, inv_mul_cancel₀ hi]
  rw [eq_top_iff]
  intro f _
  set f' := f - (f ⬝ᵥ u) • ψ with hf'
  have hf'u : f' ⬝ᵥ u = 0 := by
    rw [hf', sub_dotProduct, smul_dotProduct, hψu, smul_eq_mul, mul_one, sub_self]
  have h1 := hW (tvmSL hf'u 1) ψ hψW
  change ψ ᵥ* tvm 1 u f' ∈ W at h1
  rw [TvData.vecMul_tvm, hψu, one_mul, one_smul] at h1
  have h2 : f' ∈ W := (W.add_mem_iff_right hψW).1 h1
  have : f = f' + (f ⬝ᵥ u) • ψ := by rw [hf']; abel
  rw [this]
  exact W.add_mem h2 (W.smul_mem _ hψW)

/-- **The chain argument of [H] Thm 3.1** (field-free): `G` acts linearly and irreducibly on a
finite-dimensional `E`, `X` generates `G` as a monoid, `w ≠ 0`. Then the vectors `ρ(g) w`,
`g ∈ X^{≤ k}`, span `E` as soon as `dim E ≤ k + 1`. -/
theorem span_orbit_eq_top {G : Type*} [Group G] {K E : Type*} [Field K] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] {X : Set G} (hX : Submonoid.closure X = ⊤)
    (ρ : G →* Module.End K E)
    (hirr : ∀ W : Submodule K E, (∀ g, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤)
    {w : E} (hw : w ≠ 0) {k : ℕ} (hk : finrank K E ≤ k + 1) :
    Submodule.span K ((fun g => ρ g w) '' ((insert 1 X) ^ k)) = ⊤ := by
  set W : ℕ → Submodule K E := fun j => Submodule.span K ((fun g => ρ g w) '' ((insert 1 X) ^ j))
    with hW
  have hmono : ∀ j, W j ≤ W (j + 1) := fun j => Submodule.span_mono (Set.image_mono
    (Set.pow_subset_pow_right (Set.mem_insert 1 X) (Nat.le_succ j)))
  have hw0 : ∀ j, w ∈ W j := fun j =>
    Submodule.subset_span ⟨1, Set.one_mem_pow (Set.mem_insert 1 X), by simp⟩
  have hstep : ∀ j, ∀ x ∈ X, ∀ u ∈ W j, ρ x u ∈ W (j + 1) := by
    intro j x hx u hu
    have : (W j).map (ρ x) ≤ W (j + 1) := by
      rw [hW, Submodule.map_span]
      apply Submodule.span_mono
      rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      refine ⟨x * g, ?_, show ρ (x * g) w = ρ x (ρ g w) by rw [map_mul]; rfl⟩
      rw [pow_succ']; exact Set.mul_mem_mul (Set.mem_insert_of_mem 1 hx) hg
    exact this ⟨u, hu, rfl⟩
  have hstable : ∀ j, W (j + 1) ≤ W j → W j = ⊤ := by
    intro j hj
    have hinv : ∀ g : G, ∀ u ∈ W j, ρ g u ∈ W j := by
      intro g
      have hg : g ∈ Submonoid.closure X := hX ▸ Submonoid.mem_top g
      induction hg using Submonoid.closure_induction with
      | mem x hx => intro u hu; exact hj (hstep j x hx u hu)
      | one => intro u hu; simpa using hu
      | mul g h _ _ ihg ihh =>
        intro u hu
        rw [map_mul]
        exact ihg _ (ihh u hu)
    rcases hirr (W j) hinv with h | h
    · exact absurd ((Submodule.mem_bot K).1 (h ▸ hw0 j)) hw
    · exact h
  have hgrow : ∀ j, W j = ⊤ ∨ j + 1 ≤ finrank K (W j) := by
    intro j
    induction j with
    | zero =>
      right
      rw [zero_add, Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
      intro h
      exact hw ((Submodule.mem_bot K).1 (h ▸ hw0 0))
    | succ j ih =>
      rcases ih with h | h
      · exact Or.inl (eq_top_iff.2 (h ▸ hmono j))
      · by_cases hs : W (j + 1) ≤ W j
        · exact Or.inl (eq_top_iff.2 (hstable j hs ▸ hmono j))
        · right
          have hlt : W j < W (j + 1) := lt_of_le_of_ne (hmono j) (fun he => hs (he ▸ le_rfl))
          have := Submodule.finrank_lt_finrank_of_lt hlt
          omega
  rcases hgrow k with h | h
  · exact h
  · exact Submodule.eq_top_of_finrank_eq (S := W k) (le_antisymm (Submodule.finrank_le _) (by omega))

/-- The natural representation of `SL_n(F)` on columns. -/
def colRep : SpecialLinearGroup n F →* Module.End F (n → F) where
  toFun g := Matrix.mulVecLin (g : Matrix n n F)
  map_one' := by rw [Matrix.SpecialLinearGroup.coe_one, Matrix.mulVecLin_one]; rfl
  map_mul' g h := by rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVecLin_mul]; rfl

/-- The dual representation of `SL_n(F)` on rows, `φ ↦ φ g⁻¹`. -/
def rowRep : SpecialLinearGroup n F →* Module.End F (n → F) where
  toFun g := Matrix.vecMulLinear ((g⁻¹ : SpecialLinearGroup n F) : Matrix n n F)
  map_one' := by
    refine LinearMap.ext fun φ => ?_
    simp only [inv_one, Matrix.SpecialLinearGroup.coe_one, Matrix.vecMulLinear_apply,
      vecMul_one]
    rfl
  map_mul' g h := by
    refine LinearMap.ext fun φ => ?_
    simp only [_root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.vecMulLinear_apply,
      Module.End.mul_apply, vecMul_vecMul]

theorem colRep_apply (g : SpecialLinearGroup n F) (w : n → F) :
    colRep g w = (g : Matrix n n F) *ᵥ w := rfl

theorem rowRep_apply (g : SpecialLinearGroup n F) (φ : n → F) :
    rowRep g φ = φ ᵥ* ((g⁻¹ : SpecialLinearGroup n F) : Matrix n n F) := rfl

variable {X : Set (SpecialLinearGroup n F)}

/-- **Lemma 4.2(1)** (centres; [H] Thm 3.1, field-free): the centres `g v` of the conjugates
`g t g⁻¹`, `g ∈ X^{≤ n-1}`, span `F^n`. -/
theorem span_centres_eq_top (hX : Submonoid.closure X = ⊤) {a : TvData n F} (hv : a.v ≠ 0) :
    Submodule.span F ((fun g => (a.conjBy g).v) '' ((insert 1 X) ^ (Fintype.card n - 1))) =
      ⊤ :=
  span_orbit_eq_top hX colRep (fun W hW => eq_bot_or_eq_top_of_mulVec_mem W hW) hv
    (by rw [Module.finrank_fintype_fun_eq_card]; omega)

/-- **Lemma 4.2(1)** (axes): the axes `φ g⁻¹` of the conjugates `g t g⁻¹`, `g ∈ X^{≤ n-1}`, span
the dual space. -/
theorem span_axes_eq_top (hX : Submonoid.closure X = ⊤) {a : TvData n F} (hφ : a.φ ≠ 0) :
    Submodule.span F ((fun g => (a.conjBy g).φ) '' ((insert 1 X) ^ (Fintype.card n - 1))) =
      ⊤ :=
  span_orbit_eq_top hX rowRep (fun W hW => eq_bot_or_eq_top_of_vecMul_mem W fun g ψ hψ => by
      have := hW g⁻¹ ψ hψ
      rwa [rowRep_apply, inv_inv] at this) hφ
    (by rw [Module.finrank_fintype_fun_eq_card]; omega)

/-- A spanning set of `F^n` contains a basis, indexed by `n`. -/
theorem exists_linearIndependent_of_span_eq_top {S : Set (n → F)}
    (hS : Submodule.span F S = ⊤) : ∃ b : n → n → F, (∀ i, b i ∈ S) ∧ LinearIndependent F b := by
  obtain ⟨T, hTS, hTspan, hTli⟩ := exists_linearIndependent F S
  let bT : Module.Basis T F (n → F) := Module.Basis.mk hTli (by rw [Subtype.range_coe, hTspan, hS])
  let e : T ≃ n := bT.indexEquiv (Pi.basisFun F n)
  exact ⟨fun i => (e.symm i : n → F), fun i => hTS (e.symm i).2,
    hTli.comp e.symm e.symm.injective⟩

/-- **Lemma 4.2(1)** (basis of centres): there are `g_1, …, g_n ∈ X^{≤ n-1}` such that the centres
of `g_i t g_i⁻¹` form a basis of `F^n`. -/
theorem exists_basis_centres (hX : Submonoid.closure X = ⊤) {a : TvData n F} (hv : a.v ≠ 0) :
    ∃ g : n → SpecialLinearGroup n F, (∀ i, g i ∈ (insert 1 X) ^ (Fintype.card n - 1)) ∧
      LinearIndependent F (fun i => (a.conjBy (g i)).v) := by
  obtain ⟨b, hbS, hb⟩ := exists_linearIndependent_of_span_eq_top (span_centres_eq_top hX hv)
  choose g hg hgb using hbS
  exact ⟨g, hg, by simpa only [hgb] using hb⟩

/-- **Lemma 4.2(1)** (basis of axes). -/
theorem exists_basis_axes (hX : Submonoid.closure X = ⊤) {a : TvData n F} (hφ : a.φ ≠ 0) :
    ∃ g : n → SpecialLinearGroup n F, (∀ i, g i ∈ (insert 1 X) ^ (Fintype.card n - 1)) ∧
      LinearIndependent F (fun i => (a.conjBy (g i)).φ) := by
  obtain ⟨b, hbS, hb⟩ := exists_linearIndependent_of_span_eq_top (span_axes_eq_top hX hφ)
  choose g hg hgb using hbS
  exact ⟨g, hg, by simpa only [hgb] using hb⟩

/-- A row vector killing a spanning set is zero. -/
theorem eq_zero_of_dotProduct_eq_zero {S : Set (n → F)} (hS : Submodule.span F S = ⊤)
    {f : n → F} (h : ∀ s ∈ S, f ⬝ᵥ s = 0) : f = 0 := by
  have hall : ∀ w ∈ Submodule.span F S, f ⬝ᵥ w = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => exact dotProduct_zero f
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul c x _ hx => rw [dotProduct_smul, hx, smul_zero]
  ext i
  have := hall (Pi.single i 1) (hS ▸ Submodule.mem_top)
  rwa [dotProduct_single, mul_one] at this

/-- **Lemma 4.2(2)**, edges into `x`: for every `x` with `φ_x ≠ 0` some conjugate `g t g⁻¹`,
`g ∈ X^{≤ n-1}`, has an edge into `x`. -/
theorem exists_conjBy_edge (hX : Submonoid.closure X = ⊤) {a : TvData n F} (hv : a.v ≠ 0)
    {x : TvData n F} (hx : x.φ ≠ 0) :
    ∃ g ∈ (insert 1 X) ^ (Fintype.card n - 1), (a.conjBy g).Edge x := by
  by_contra! h
  refine hx (eq_zero_of_dotProduct_eq_zero (span_centres_eq_top hX hv) ?_)
  rintro _ ⟨g, hg, rfl⟩
  exact not_edge_iff.1 (h g hg)

/-- **Lemma 4.2(2)**, edges out of `x`: for every `x` with `v_x ≠ 0` there is an edge from `x` into
some conjugate `g t g⁻¹`, `g ∈ X^{≤ n-1}`. -/
theorem exists_edge_conjBy (hX : Submonoid.closure X = ⊤) {a : TvData n F} (hφ : a.φ ≠ 0)
    {x : TvData n F} (hx : x.v ≠ 0) :
    ∃ g ∈ (insert 1 X) ^ (Fintype.card n - 1), x.Edge (a.conjBy g) := by
  by_contra! h
  refine hx (eq_zero_of_dotProduct_eq_zero (span_axes_eq_top hX hφ) ?_)
  rintro _ ⟨g, hg, rfl⟩
  rw [dotProduct_comm]
  exact not_edge_iff.1 (h g hg)

end Span

/-! ### Lemma 4.2(3): the subgroup chain -/

section Chain

variable {G : Type*} [Group G]

/-- `C(S, X, k) = {g s g⁻¹ : s ∈ S, g ∈ X^{≤ k}}` ([H] §3, §4), with `X^{≤ k} = (insert 1 X)^k`. -/
def conjByPow (S X : Set G) (k : ℕ) : Set G :=
  {c | ∃ g ∈ (insert 1 X) ^ k, ∃ s ∈ S, c = g * s * g⁻¹}

theorem conjByPow_mono (S X : Set G) {k k' : ℕ} (h : k ≤ k') :
    conjByPow S X k ⊆ conjByPow S X k' := by
  rintro _ ⟨g, hg, s, hs, rfl⟩
  exact ⟨g, Set.pow_subset_pow_right (Set.mem_insert 1 X) h hg, s, hs, rfl⟩

theorem subset_conjByPow (S X : Set G) (k : ℕ) : S ⊆ conjByPow S X k :=
  fun s hs => ⟨1, Set.one_mem_pow (Set.mem_insert 1 X), s, hs, by simp⟩

theorem conj_mem_conjByPow {S X : Set G} {k : ℕ} {x : G} (hx : x ∈ X) {c : G}
    (hc : c ∈ conjByPow S X k) : x * c * x⁻¹ ∈ conjByPow S X (k + 1) := by
  obtain ⟨g, hg, s, hs, rfl⟩ := hc
  refine ⟨x * g, ?_, s, hs, by group⟩
  rw [pow_succ']
  exact Set.mul_mem_mul (Set.mem_insert_of_mem 1 hx) hg

/-- Lengths: `C(S, X, k) ⊆ X^{≤ 2k + ℓ}` if `S ⊆ X^{≤ ℓ}` and `X` is symmetric. -/
theorem conjByPow_subset_pow {S X : Set G} (hX : X⁻¹ = X) {ℓ : ℕ}
    (hS : S ⊆ (insert 1 X) ^ ℓ) (k : ℕ) : conjByPow S X k ⊆ (insert 1 X) ^ (2 * k + ℓ) := by
  rintro _ ⟨g, hg, s, hs, rfl⟩
  have hY : (insert 1 X)⁻¹ = insert 1 X := by rw [Set.inv_insert, inv_one, hX]
  have hg' : g⁻¹ ∈ (insert 1 X) ^ k := by
    rw [← hY, inv_pow]; simpa using hg
  rw [show 2 * k + ℓ = k + ℓ + k by ring, pow_add, pow_add]
  exact Set.mul_mem_mul (Set.mul_mem_mul hg (hS hs)) hg'

/-- **The subgroup chain** ([H] uses it for `K = F_2`). `G` finite, `X` generates `G` as a monoid,
and every normal subgroup containing `S` is `G`. If `|G| ≤ 2^m` then `C(S, X, m)` generates
`G`. (The chain `H_i = ⟨C(S, X, i)⟩` increases strictly until it is normalised by `X`, hence
normal, hence `G`; each strict step doubles.) -/
theorem closure_conjByPow_eq_top [Finite G] {S X : Set G} (hX : Submonoid.closure X = ⊤)
    (hS : ∀ N : Subgroup G, N.Normal → S ⊆ N → N = ⊤) {m : ℕ} (hm : Nat.card G ≤ 2 ^ m) :
    Subgroup.closure (conjByPow S X m) = ⊤ := by
  set H : ℕ → Subgroup G := fun j => Subgroup.closure (conjByPow S X j) with hH
  have hmono : ∀ j, H j ≤ H (j + 1) := fun j =>
    Subgroup.closure_mono (conjByPow_mono S X (Nat.le_succ j))
  have hstable : ∀ j, H (j + 1) ≤ H j → H j = ⊤ := by
    intro j hj
    have hx : ∀ x ∈ X, ∀ h ∈ H j, x * h * x⁻¹ ∈ H j := by
      intro x hx h hh
      induction hh using Subgroup.closure_induction with
      | mem c hc => exact hj (Subgroup.subset_closure (conj_mem_conjByPow hx hc))
      | one => simp
      | mul a b _ _ ha hb =>
        have := (H j).mul_mem ha hb
        convert this using 1; group
      | inv a _ ha =>
        have := (H j).inv_mem ha
        convert this using 1; group
    have hall : ∀ g : G, ∀ h ∈ H j, g * h * g⁻¹ ∈ H j := by
      intro g
      have hg : g ∈ Submonoid.closure X := hX ▸ Submonoid.mem_top g
      induction hg using Submonoid.closure_induction with
      | mem x hx' => exact hx x hx'
      | one => intro h hh; simpa using hh
      | mul a b _ _ ha hb =>
        intro h hh
        have := ha _ (hb h hh)
        convert this using 1; group
    exact hS (H j) (Subgroup.Normal.mk fun h hh g => hall g h hh)
      ((subset_conjByPow S X j).trans Subgroup.subset_closure)
  have hgrow : ∀ j, H j = ⊤ ∨ 2 ^ j ≤ Nat.card (H j) := by
    intro j
    induction j with
    | zero => exact Or.inr (by rw [pow_zero]; exact Nat.card_pos)
    | succ j ih =>
      rcases ih with h | h
      · exact Or.inl (eq_top_iff.2 (h ▸ hmono j))
      · by_cases hs : H (j + 1) ≤ H j
        · exact Or.inl (eq_top_iff.2 (hstable j hs ▸ hmono j))
        · right
          obtain ⟨d, hd⟩ := Subgroup.card_dvd_of_le (hmono j)
          have hpos : 0 < Nat.card (H j) := Nat.card_pos
          have hd1 : d ≠ 1 := by
            rintro rfl
            rw [mul_one] at hd
            exact hs (Subgroup.eq_of_le_of_card_ge (hmono j) hd.le ▸ le_rfl)
          have hd0 : d ≠ 0 := by
            rintro rfl
            rw [mul_zero] at hd
            exact (Nat.card_pos (α := H (j + 1))).ne' hd
          rw [hd, pow_succ]
          have : 2 ≤ d := by omega
          calc 2 ^ j * 2 ≤ Nat.card (H j) * d := Nat.mul_le_mul h this
            _ = _ := rfl
  rcases hgrow m with h | h
  · exact h
  · exact (Subgroup.card_eq_iff_eq_top _).1
      (le_antisymm (Subgroup.card_le_card_group _) (hm.trans h))

end Chain

section ChainSL

/-- `SpecialLinearGroup.transvection` (`1 + b E_ik`) is a transvection for `b ≠ 0`. -/
theorem isTransvection_transvection {i k : n} (hik : i ≠ k) {b : F} (hb : b ≠ 0) :
    (SpecialLinearGroup.transvection hik b).IsTransvection := by
  refine (isTransvection_iff _).2 ⟨b • Pi.single i 1, Pi.single k 1, ?_, ?_, ?_, ?_⟩
  · simp [hb]
  · exact Pi.single_ne_zero_iff.2 one_ne_zero
  · rw [single_dotProduct, one_mul, Pi.smul_apply, Pi.single_eq_of_ne hik.symm, smul_zero]
  · rw [SpecialLinearGroup.transvection_coe]
    congr 1
    ext p q
    simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.single_apply, Pi.single_apply]
    rcases eq_or_ne p i with rfl | hp <;> rcases eq_or_ne q k with rfl | hq <;> simp_all [eq_comm]

/-- `n ≥ 3`: a normal subgroup of `SL_n(F)` containing one transvection is `SL_n(F)`. -/
theorem eq_top_of_normal_of_isTransvection_mem (hn : 3 ≤ Fintype.card n)
    (N : Subgroup (SpecialLinearGroup n F)) [hN : N.Normal] {t : SpecialLinearGroup n F}
    (ht : t.IsTransvection) (htN : t ∈ N) : N = ⊤ := by
  obtain ⟨i, k, hik⟩ := Fintype.exists_pair_of_one_lt_card (α := n) (by omega)
  refine Cited.LS.eq_top_of_normal_of_transvection_mem hn N hik fun b => ?_
  by_cases hb : b = 0
  · subst hb
    rw [SpecialLinearGroup.transvection_coeff_zero]
    exact N.one_mem
  · obtain ⟨g, hg⟩ := exists_conj_of_isTransvection hn ht (isTransvection_transvection hik hb)
    rw [← hg]
    exact hN.conj_mem t htN g

/-- `|SL_n(F)| ≤ q^{n²}`. -/
theorem card_SL_le [Fintype F] :
    Nat.card (SpecialLinearGroup n F) ≤ Fintype.card F ^ (Fintype.card n * Fintype.card n) := by
  have : Nat.card (Matrix n n F) = Fintype.card F ^ (Fintype.card n * Fintype.card n) := by
    change Nat.card (n → n → F) = _
    rw [Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ← pow_mul]
  rw [← this]
  exact Nat.card_le_card_of_injective _ Subtype.val_injective

instance [Finite F] : Finite (SpecialLinearGroup n F) :=
  inferInstanceAs (Finite {A : Matrix n n F // A.det = 1})

/-- **Halasi's `Y_1 = C(t^K, X, m)`** (Lemma 4.2; with the chain, `m = ⌈n² log₂ q⌉`). -/
def Y1 (a : TvData n F) (X : Set (SpecialLinearGroup n F)) (m : ℕ) :
    Set (SpecialLinearGroup n F) :=
  conjByPow a.rootGroup X m

variable {X : Set (SpecialLinearGroup n F)} {a : TvData n F} {m : ℕ}

/-- **Lemma 4.2(3)**: over a finite field with `n ≥ 3`, if `q^{n²} ≤ 2^m` then `Y_1 = C(t^K, X, m)`
generates `SL_n(F)`. Any `m ≥ ⌈n² log₂ q⌉` works, e.g. `m = Nat.clog 2 (q ^ (n * n))`
(`Nat.le_pow_clog`). -/
theorem closure_Y1_eq_top [Fintype F] (hn : 3 ≤ Fintype.card n)
    (hX : Submonoid.closure X = ⊤) (ha : a.Proper)
    (hm : Fintype.card F ^ (Fintype.card n * Fintype.card n) ≤ 2 ^ m) :
    Subgroup.closure (Y1 a X m) = ⊤ :=
  closure_conjByPow_eq_top hX (fun N _hN hS => eq_top_of_normal_of_isTransvection_mem hn N
    (isTransvection_toSL ha) (hS (show a.toSL ∈ a.rootGroup from ⟨1, rfl⟩))) (card_SL_le.trans hm)

/-- `Y_1 ⊆ X^{2m+1}` when `t^K ⊆ X` and `X` is symmetric (and `1` is allowed). -/
theorem Y1_subset_pow (hX : X⁻¹ = X) (ht : a.rootGroup ⊆ X) (m : ℕ) :
    Y1 a X m ⊆ (insert 1 X) ^ (2 * m + 1) :=
  conjByPow_subset_pow hX (by rw [pow_one]; exact ht.trans (Set.subset_insert 1 X)) m

theorem mem_Y1_iff {g : SpecialLinearGroup n F} :
    g ∈ Y1 a X m ↔ ∃ h ∈ (insert 1 X) ^ m, ∃ c : F, g = (a.conjBy h).rt c := by
  constructor
  · rintro ⟨h, hh, _, ⟨c, rfl⟩, rfl⟩
    exact ⟨h, hh, c, (rt_conjBy a h c).symm⟩
  · rintro ⟨h, hh, c, rfl⟩
    exact ⟨h, hh, a.rt c, ⟨c, rfl⟩, rt_conjBy a h c⟩

theorem toSL_conjBy_mem_Y1 {h : SpecialLinearGroup n F} {j : ℕ} (hh : h ∈ (insert 1 X) ^ j)
    (hj : j ≤ m) : (a.conjBy h).toSL ∈ Y1 a X m :=
  mem_Y1_iff.2 ⟨h, Set.pow_subset_pow_right (Set.mem_insert 1 X) hj hh, 1, rfl⟩

/-- `Y_1` is K-closed. -/
theorem kClosed_Y1 : KClosed (Y1 a X m) := by
  intro b hb d
  obtain ⟨h, hh, c, hc⟩ := mem_Y1_iff.1 hb
  exact mem_Y1_iff.2 ⟨h, hh, d * c, rt_of_toSL_eq_rt hc d⟩

/-- `Y_1` consists of transvections and `1`. -/
theorem Y1_isTransvection (ha : a.Proper) : ∀ y ∈ Y1 a X m, y = 1 ∨ y.IsTransvection := by
  intro y hy
  obtain ⟨h, -, c, rfl⟩ := mem_Y1_iff.1 hy
  by_cases hc : c = 0
  · left; rw [hc, rt_zero]
  · right; rw [← toSL_smul]; exact isTransvection_toSL ((ha.conjBy h).smul hc)

end ChainSL

/-! ### Lemma 4.2(4): strong connectivity -/

section Strong

theorem Nmat_mul_Nmat_eq_zero {y : SpecialLinearGroup n F} (hy : y = 1 ∨ y.IsTransvection) :
    Nmat y * Nmat y = 0 := by
  rcases hy with rfl | hy
  · rw [Nmat_one, zero_mul]
  · obtain ⟨b, -, rfl⟩ := exists_of_isTransvection hy
    rw [Nmat_toSL, vecMulVec_mul_vecMulVec, b.hφv, zero_smul, vecMulVec_zero]

theorem coe_inv_eq_one_sub_Nmat {y : SpecialLinearGroup n F}
    (hy : y = 1 ∨ y.IsTransvection) :
    ((y⁻¹ : SpecialLinearGroup n F) : Matrix n n F) = 1 - Nmat y := by
  rcases hy with rfl | hy
  · rw [inv_one, Nmat_one, sub_zero, Matrix.SpecialLinearGroup.coe_one]
  · obtain ⟨b, -, rfl⟩ := exists_of_isTransvection hy
    rw [toSL_inv, coe_rt, Nmat_toSL, neg_one_smul, sub_eq_add_neg]

theorem Nmat_ne_zero {t : SpecialLinearGroup n F} (ht : t.IsTransvection) : Nmat t ≠ 0 := by
  obtain ⟨b, hb, rfl⟩ := exists_of_isTransvection ht
  rw [Nmat_toSL]
  exact vecMulVec_ne_zero hb.1 hb.2

/-- **Lemma 4.2(4)**: if `Y` consists of transvections and `1` and generates `SL_n(F)`, then
`Γ(Y)` is strongly connected: any two transvections of `Y` are joined by a directed path of
edges inside `Y`. (For `Y ⊇ Y_1` this applies by `closure_Y1_eq_top`.) -/
theorem reflTransGen_edge {Y : Set (SpecialLinearGroup n F)}
    (hYT : ∀ y ∈ Y, y = 1 ∨ y.IsTransvection) (hY : Subgroup.closure Y = ⊤)
    {s t : SpecialLinearGroup n F} (hs : s ∈ Y) (ht : t ∈ Y) (hsT : s.IsTransvection)
    (htT : t.IsTransvection) :
    Relation.ReflTransGen (fun x y => x ∈ Y ∧ y ∈ Y ∧ Edge x y) s t := by
  set R : SpecialLinearGroup n F → SpecialLinearGroup n F → Prop :=
    fun x y => x ∈ Y ∧ y ∈ Y ∧ Edge x y with hR
  set Z := {z | Relation.ReflTransGen R s z} with hZ
  have hZY : ∀ z ∈ Z, z ∈ Y := by
    intro z hz
    induction hz with
    | refl => exact hs
    | tail _ h _ => exact h.2.1
  set V : Submodule F (n → F) :=
    Submodule.span F {u | ∃ z ∈ Z, ∃ w, u = Nmat z *ᵥ w} with hV
  -- a vertex outside `Z` kills `V` (no edge from `Z` into it)
  have hout : ∀ y ∈ Y, y ∉ Z → ∀ u ∈ V, Nmat y *ᵥ u = 0 := by
    intro y hy hyZ u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z, hz, w, rfl⟩ := hx
      rw [mulVec_mulVec]
      by_contra hne
      have hE : Edge z y := fun h0 => hne (by rw [h0, zero_mulVec])
      exact hyZ (Relation.ReflTransGen.tail hz ⟨hZY z hz, hy, hE⟩)
    | zero => exact mulVec_zero _
    | add x y _ _ hx hy => rw [mulVec_add, hx, hy, add_zero]
    | smul c x _ hx => rw [mulVec_smul, hx, smul_zero]
  have hN : ∀ y ∈ Y, ∀ u ∈ V, Nmat y *ᵥ u ∈ V := by
    intro y hy u hu
    by_cases hyZ : y ∈ Z
    · exact Submodule.subset_span ⟨y, hyZ, u, rfl⟩
    · rw [hout y hy hyZ u hu]; exact V.zero_mem
  -- `V` is invariant under `⟨Y⟩ = SL_n(F)`
  have hinv : ∀ g : SpecialLinearGroup n F, ∀ u ∈ V, (g : Matrix n n F) *ᵥ u ∈ V := by
    intro g
    have hg : g ∈ Subgroup.closure Y := hY ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction'' with
    | mem y hy =>
      intro u hu
      rw [coe_eq_one_add_Nmat, add_mulVec, one_mulVec]
      exact V.add_mem hu (hN y hy u hu)
    | inv_mem y hy =>
      intro u hu
      rw [coe_inv_eq_one_sub_Nmat (hYT y hy), sub_mulVec, one_mulVec]
      exact V.sub_mem hu (hN y hy u hu)
    | one => intro u hu; rwa [Matrix.SpecialLinearGroup.coe_one, one_mulVec]
    | mul g h _ _ ihg ihh =>
      intro u hu
      rw [Matrix.SpecialLinearGroup.coe_mul, ← mulVec_mulVec]
      exact ihg _ (ihh u hu)
  have hVtop : V = ⊤ := by
    rcases eq_bot_or_eq_top_of_mulVec_mem V hinv with h | h
    · exfalso
      apply Nmat_ne_zero hsT
      refine ext_of_mulVec_single fun i => ?_
      have : Nmat s *ᵥ Pi.single i 1 ∈ V :=
        Submodule.subset_span ⟨s, Relation.ReflTransGen.refl, _, rfl⟩
      rw [h, Submodule.mem_bot] at this
      rw [this, zero_mulVec]
    · exact h
  by_contra htZ
  apply Nmat_ne_zero htT
  refine ext_of_mulVec_single fun i => ?_
  rw [hout t ht htZ _ (hVtop ▸ Submodule.mem_top), zero_mulVec]

/-- **Lemma 4.2(4) for `Y ⊇ Y_1`**: over a finite field with `n ≥ 3` and `q^{n²} ≤ 2^m`, for every
set `Y ⊇ Y_1` of transvections (and `1`) the graph `Γ(Y)` is strongly connected. -/
theorem reflTransGen_edge_of_Y1_subset [Fintype F] (hn : 3 ≤ Fintype.card n)
    {X : Set (SpecialLinearGroup n F)} (hX : Submonoid.closure X = ⊤) {a : TvData n F}
    (ha : a.Proper) {m : ℕ} (hm : Fintype.card F ^ (Fintype.card n * Fintype.card n) ≤ 2 ^ m)
    {Y : Set (SpecialLinearGroup n F)} (hY1 : Y1 a X m ⊆ Y)
    (hYT : ∀ y ∈ Y, y = 1 ∨ y.IsTransvection) {s t : SpecialLinearGroup n F} (hs : s ∈ Y)
    (ht : t ∈ Y) (hsT : s.IsTransvection) (htT : t.IsTransvection) :
    Relation.ReflTransGen (fun x y => x ∈ Y ∧ y ∈ Y ∧ Edge x y) s t :=
  reflTransGen_edge hYT (eq_top_iff.2 ((closure_Y1_eq_top hn hX ha hm).symm.le.trans
    (Subgroup.closure_mono hY1))) hs ht hsT htT

end Strong

end Cited.Halasi
