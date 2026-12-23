import DiameterSLn.Paper.ProjectiveLinear
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# `PGL_N` as encoded in `BajpaiDonaThm`: the basic API

`SteinbergThm` is about `PGL F o = Ad(SL_N(F)) ≤ GL(sl_N(F))` (`Matrix.PGL`), the image of the
adjoint representation, in the standard basis of `sl_N` indexed by `SlIndex o`. Over an
algebraically closed field it is also `Ad(GL_N(F))`, and `Ad x = Ad y ↔ x = c y`. The later files
(Kolchin, Flag, RootGroups, AbstractAut, FrobPower, Main) compute with lifts in `GL_N(F)` and push
them down by the surjection `toPGL o : GL n F →* PGL F o`; subgroups of `PGL` are images `H.map
(toPGL o)`. Nothing is reindexed to `Fin N`.

## Conventions

* `F` is a field; from section `AlgClosed` on, `[IsAlgClosed F]` (the statement uses
  `F = AlgebraicClosure (ZMod p)`, which has `CharP` and `PerfectRing` instances).
* The order: the order-dependent part takes a variable `[LinearOrder n]` next to the given
  `[DecidableEq n]`. To use it, write `letI := chosenLinearOrder n`; this order's decidable
  equality is the given instance (`chosenLinearOrder_decidableEq`), so there is no diamond.
* Inner automorphisms of `PGL` are `MulAut.conj (toPGL o h)` on the group `↥(PGL F o)`
  (`toPGL_conj`).
* `rootElt i j t = 1 + t E_ij` for `i ≠ j`, and `rootElt i i t = 1` (junk value, so that
  `rootHom i j` is a homomorphism for all `i j`).

## Main definitions and results (namespace `Cited.Steinberg`)

* Scalars and the bridge (any field): `scalar_val`, `scalar_mul_val`, `adGL_scalar`,
  `mem_ker_adGL`, `ker_adGL`, `adGL_eq_adGL_iff` (`Ad x = Ad y ↔ ∃ c : Fˣ, x = scalar c * y`),
  `adGL_eq_adGL_iff'` (`↔ ∃ c : F, x.val = c • y.val`), `adSL_eq_adGL`.
* Automorphisms of `GL_N`: `map_val`, `map_scalar`, `adGL_map` (`Ad` commutes with entrywise ring
  maps), `mapGLEquiv f` (`f : F ≃+* F` on entries), `invTranspose` (`x ↦ (x⁻¹)ᵀ`, an involutive
  `MulEquiv`), `invTranspose_scalar`, `invTranspose_map`.
* Root elements and the torus (any field): `rootElt`, `rootHom`, `rootGL i j` (`X_ij`),
  `rootElt_val`, `rootElt_add`, `rootElt_zero`, `rootElt_neg`, `rootElt_det`,
  `rootElt_injective`, `commute_rootElt` (`j ≠ k`, `l ≠ i`), `commutatorElement_rootElt`
  (`⁅x_ij(s), x_jk(t)⁆ = x_ik(st)` for distinct `i, j, k`), `map_rootElt`, `mapGLEquiv_rootElt`,
  `invTranspose_rootElt` (`γ x_ij(t) = x_ji(-t)`); `diagHom : (n → Fˣ) →* GL n F`,
  `diagHom_conj_rootElt` (`d x_ij(t) d⁻¹ = x_ij(d_i t d_j⁻¹)`), `invTranspose_diagHom`,
  `map_diagHom`; `permGL : Equiv.Perm n →* GL n F` (`e_i ↦ e_(π i)`), `permGL_conj_val`,
  `permGL_conj_rootElt`.
* Order (`[LinearOrder n]`): `chosenLinearOrder`, `revPerm` (order reversing involution,
  `revPerm_lt_revPerm`), `w0 = permGL revPerm` (`w0_inv`, `w0_mul_w0`, `w0_conj_val`,
  `w0_conj_rootElt`); `triGL b` (block triangular for `b : n → α`), `unipTriGL b hb`;
  `upperGL` (`B`), `lowerGL` (`B⁻`), `diagGL` (`T`), `unipGL` (`U`), `unipLowerGL` (`U⁻`) with
  `mem_*` lemmas and inclusions; `range_diagHom` (`T = diagHom.range`), `rootElt_mem_unipGL`
  (`i < j`), `rootElt_mem_unipLowerGL` (`j < i`), `rootGL_le_unipGL`, `rootGL_le_unipLowerGL`;
  `w0_conj_mem_unipLowerGL_iff`, `w0_conj_mem_unipGL_iff`, `w0_conj_mem_diagGL_iff`,
  `invTranspose_mem_unipLowerGL_iff`, `invTranspose_mem_unipGL_iff`, `invTranspose_mem_diagGL_iff`.
* `IsAlgClosed F`: `exists_adSL_eq`, `adGL_mem_PGL`, `range_adGL` (`Ad(GL_N) = PGL`), `toPGL`,
  `coe_toPGL` (`↑(toPGL o x) = adGL o x`), `toPGL_toGL`, `toPGL_surjective`,
  `exists_toPGL_toGL_eq` (lifts in `SL_N`), `toPGL_eq_toPGL_iff`, `toPGL_eq_one_iff`, `ker_toPGL`,
  `toPGL_scalar`, `toPGL_scalar_mul`, `toPGL_conj`, `hom_ext`, `mem_map_toPGL`,
  `map_adGL_eq_map_toPGL` (`H.map (adGL o)` as a subgroup of `PGL`), `mem_fixedPGL`,
  `adGL_mem_fixedPGL_iff`.
* Descent: `descend o φ hφ : PGL F o →* PGL F o` for `φ : GL n F →* GL n F` mapping scalars to
  scalars, `descendEquiv o φ hφ hφ'`, `descend_toPGL`, `descendEquiv_toPGL`.
* `f̃` and `γ`: `pglMap o f` (`f : F →+* F`), `pglMapEquiv o f` (`f : F ≃+* F`), `pglMap_toPGL`,
  `pglMapEquiv_toPGL`, `coe_pglMap_val`, `coe_pglMapEquiv_val` (entrywise on the matrix in
  `GL(sl_N)`, as in `IsSteinberg`), `pglMapEquiv_apply`, `pglMapEquiv_symm`, `pglMapEquiv_trans`;
  `gammaPGL o` (`γ`), `gammaPGL_toPGL`, `gammaPGL_gammaPGL`, `gammaPGL_symm`,
  `gammaPGL_pglMapEquiv`.
* Steinberg endomorphisms (`[Fact p.Prime] [CharP F p]`): `steinberg_exists_iterate_eq`
  (`σ^[m] = f̃` with `f = Fr^a`, `m, a ≥ 1`), `steinberg_bijective`, `steinbergEquiv hσ`
  (σ as a `MulEquiv`, `steinbergEquiv_apply`). (Dot notation `hσ.foo` is not available, since
  `IsSteinberg` is a `def` in namespace `Matrix`.)
* Root groups in `PGL`: `xPGL o i j t = toPGL o (rootElt i j t)`, `rootPGL o i j`,
  `mem_rootPGL`, `xPGL_mem_rootPGL`, `xPGL_add`, `xPGL_zero`, `xPGL_neg`, `xPGL_injective`,
  `commute_xPGL`, `commutatorElement_xPGL`, `diagHom_conj_xPGL`, `permGL_conj_xPGL`,
  `pglMap_xPGL`, `pglMapEquiv_xPGL`, `gammaPGL_xPGL`; `eq_of_toPGL_eq_of_diag` (two lifts with a
  common diagonal entry `1` are equal).
* Subgroups of `PGL` (`[LinearOrder n]`): `uPGL`, `uMinusPGL`, `tPGL`, `bPGL`, `bMinusPGL`;
  `toPGL_injOn_unipGL`, `toPGL_injOn_unipLowerGL` (unipotent lifts are unique), `mem_uPGL_iff`,
  `xPGL_mem_uPGL`, `xPGL_mem_uMinusPGL`, `rootPGL_le_uPGL`, `rootPGL_le_uMinusPGL`, inclusions,
  `tPGL_eq_map_diagHom`, `map_gammaPGL_uPGL` (`γ U = U⁻`), `map_gammaPGL_tPGL`,
  `map_conj_w0_uPGL` (`w₀ U w₀⁻¹ = U⁻`).
-/

open Matrix
open scoped commutatorElement

namespace Cited.Steinberg

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

local notation "scalar" => GeneralLinearGroup.scalar n

/-! ### Scalars and the bridge `Ad x = Ad y ↔ x = c y` -/

theorem scalar_val (c : Fˣ) : (scalar c : GL n F).val = Matrix.diagonal fun _ => (c : F) := rfl

theorem scalar_mul_val (c : Fˣ) (y : GL n F) : (scalar c * y).val = (c : F) • y.val := by
  rw [Units.val_mul, scalar_val, Matrix.smul_eq_diagonal_mul]

theorem adGL_scalar (o : n) (c : Fˣ) : adGL o (scalar c) = 1 :=
  (adGL_eq_one_iff o _).2 ⟨c, by rw [Matrix.smul_one_eq_diagonal]; rfl⟩

theorem mem_ker_adGL (o : n) {x : GL n F} : x ∈ (adGL o).ker ↔ ∃ c : Fˣ, x = scalar c := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (adGL_eq_one_iff o x).1 h
    have hc0 : c ≠ 0 := by
      rintro rfl
      have h1 := congrArg (fun M : Matrix n n F => M o o) (Units.mul_inv x)
      simp [hc] at h1
    refine ⟨Units.mk0 c hc0, Units.ext ?_⟩
    rw [hc, scalar_val, Matrix.smul_one_eq_diagonal]
    rfl
  · rintro ⟨c, rfl⟩
    exact adGL_scalar o c

theorem ker_adGL (o : n) : (adGL (F := F) o).ker = (scalar).range := by
  ext x
  rw [mem_ker_adGL, MonoidHom.mem_range]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩

/-- The bridge: `Ad x = Ad y` if and only if `x = c y` for a scalar `c`. -/
theorem adGL_eq_adGL_iff (o : n) {x y : GL n F} :
    adGL o x = adGL o y ↔ ∃ c : Fˣ, x = scalar c * y := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ← MonoidHom.mem_ker, mem_ker_adGL]
  simp only [mul_inv_eq_iff_eq_mul]

theorem adGL_eq_adGL_iff' (o : n) {x y : GL n F} :
    adGL o x = adGL o y ↔ ∃ c : F, x.val = c • y.val := by
  rw [adGL_eq_adGL_iff]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, scalar_mul_val c y⟩
  · rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      have h1 := congrArg (fun M : Matrix n n F => M o o) (Units.mul_inv x)
      simp [hc] at h1
    exact ⟨Units.mk0 c hc0, Units.ext (by rw [scalar_mul_val]; exact hc)⟩

theorem adSL_eq_adGL (o : n) (g : SpecialLinearGroup n F) :
    adSL o g = adGL o (SpecialLinearGroup.toGL g) := rfl

/-! ### Field automorphisms and the inverse transpose on `GL_N` -/

section GLAut

theorem map_val (f : F →+* F) (x : GL n F) :
    (GeneralLinearGroup.map f x).val = x.val.map f := rfl

theorem map_scalar (f : F →+* F) (c : Fˣ) :
    GeneralLinearGroup.map f (scalar c : GL n F) = scalar (Units.map f.toMonoidHom c) := by
  ext i j
  rw [map_val, scalar_val, scalar_val, Matrix.diagonal_map (map_zero f)]
  rfl

/-- `Ad` commutes with applying a ring endomorphism to the entries. -/
theorem adGL_map (o : n) (f : F →+* F) (x : GL n F) :
    adGL o (GeneralLinearGroup.map f x) = GeneralLinearGroup.map f (adGL o x) := by
  refine Units.ext ?_
  rw [coe_adGL, map_val, map_val, coe_adGL, adMat_map, ← map_inv]
  rfl

/-- A ring automorphism of `F`, applied to the entries, as an automorphism of `GL_N(F)`. -/
def mapGLEquiv (f : F ≃+* F) : GL n F ≃* GL n F where
  toFun := GeneralLinearGroup.map f.toRingHom
  invFun := GeneralLinearGroup.map f.symm.toRingHom
  left_inv x := by
    ext i j
    exact f.symm_apply_apply (x.val i j)
  right_inv x := by
    ext i j
    exact f.apply_symm_apply (x.val i j)
  map_mul' := map_mul _

@[simp] theorem mapGLEquiv_val (f : F ≃+* F) (x : GL n F) :
    (mapGLEquiv f x).val = x.val.map f := rfl

theorem mapGLEquiv_symm (f : F ≃+* F) :
    (mapGLEquiv f).symm = (mapGLEquiv f.symm : GL n F ≃* GL n F) := rfl

/-- The inverse transpose `x ↦ (x⁻¹)ᵀ`, an automorphism of `GL_N(F)` (an involution). -/
def invTranspose : GL n F ≃* GL n F where
  toFun x := ⟨(x⁻¹).valᵀ, x.valᵀ, by rw [← Matrix.transpose_mul, Units.mul_inv,
    Matrix.transpose_one], by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩
  invFun x := ⟨(x⁻¹).valᵀ, x.valᵀ, by rw [← Matrix.transpose_mul, Units.mul_inv,
    Matrix.transpose_one], by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩
  left_inv x := Units.ext rfl
  right_inv x := Units.ext rfl
  map_mul' x y := Units.ext (by
    change ((x * y)⁻¹).valᵀ = (x⁻¹).valᵀ * (y⁻¹).valᵀ
    rw [_root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul])

@[simp] theorem invTranspose_val (x : GL n F) : (invTranspose x).val = (x⁻¹).valᵀ := rfl

theorem invTranspose_inv_val (x : GL n F) : ((invTranspose x)⁻¹).val = x.valᵀ := rfl

@[simp] theorem invTranspose_invTranspose (x : GL n F) : invTranspose (invTranspose x) = x :=
  Units.ext rfl

theorem invTranspose_symm : (invTranspose : GL n F ≃* GL n F).symm = invTranspose := rfl

theorem invTranspose_scalar (c : Fˣ) : invTranspose (scalar c : GL n F) = scalar c⁻¹ := by
  ext i j
  rw [invTranspose_val, ← map_inv, scalar_val, Matrix.diagonal_transpose]

theorem invTranspose_map (f : F →+* F) (x : GL n F) :
    invTranspose (GeneralLinearGroup.map f x) = GeneralLinearGroup.map f (invTranspose x) := by
  ext i j
  rw [invTranspose_val, map_val, invTranspose_val, ← map_inv, map_val, Matrix.transpose_map]

end GLAut

/-! ### Root elements, the diagonal torus and permutation matrices in `GL_N` -/

section Root

/-- `(1 + X)(1 + Y)(1 - X)(1 - Y) = 1 + XY` if `X² = Y² = YX = 0`. -/
private theorem comm_aux {R : Type*} [Ring R] {X Y : R} (hX : X * X = 0) (hY : Y * Y = 0)
    (hYX : Y * X = 0) : (1 + X) * (1 + Y) * (1 - X) * (1 - Y) = 1 + X * Y := by
  have h1 : X * Y * X = 0 := by rw [mul_assoc, hYX, mul_zero]
  have h2 : X * Y * Y = 0 := by rw [mul_assoc, hY, mul_zero]
  simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, hX, hY, hYX, h1, h2,
    zero_mul]
  abel

/-- The root element `x_ij(t) = 1 + t E_ij` (and `1` if `i = j`). -/
def rootElt (i j : n) (t : F) : GL n F :=
  if h : i = j then 1 else
    ⟨transvection i j t, transvection i j (-t),
      by rw [transvection_mul_transvection_same i j h, add_neg_cancel, transvection_zero],
      by rw [transvection_mul_transvection_same i j h, neg_add_cancel, transvection_zero]⟩

variable {i j k l : n}

theorem rootElt_val (h : i ≠ j) (t : F) :
    (rootElt i j t).val = 1 + Matrix.single i j t := by
  simp only [rootElt, h, dite_false]
  rfl

@[simp] theorem rootElt_self (i : n) (t : F) : rootElt i i t = 1 := by simp [rootElt]

theorem rootElt_add (i j : n) (s t : F) :
    rootElt i j (s + t) = rootElt i j s * rootElt i j t := by
  by_cases h : i = j
  · subst h; simp
  · refine Units.ext ?_
    rw [Units.val_mul, rootElt_val h, rootElt_val h, rootElt_val h]
    change transvection i j (s + t) = transvection i j s * transvection i j t
    rw [transvection_mul_transvection_same i j h]

@[simp] theorem rootElt_zero (i j : n) : rootElt i j (0 : F) = 1 := by
  have h := rootElt_add i j (0 : F) 0
  rw [add_zero] at h
  exact (mul_eq_left.1 h.symm)

theorem rootElt_neg (i j : n) (t : F) : rootElt i j (-t) = (rootElt i j t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← rootElt_add, neg_add_cancel, rootElt_zero])

theorem rootElt_det (i j : n) (t : F) : (rootElt i j t).val.det = 1 := by
  by_cases h : i = j
  · subst h; simp
  · rw [rootElt_val h]
    exact det_transvection_of_ne i j h t

theorem rootElt_injective (h : i ≠ j) : Function.Injective (rootElt (F := F) i j) := by
  intro s t hst
  have := congrArg (fun x : GL n F => x.val i j) hst
  simpa [rootElt_val h, Matrix.one_apply, h] using this

/-- `t ↦ x_ij(t)` as a homomorphism. -/
def rootHom (i j : n) : Multiplicative F →* GL n F where
  toFun t := rootElt i j t.toAdd
  map_one' := rootElt_zero i j
  map_mul' s t := rootElt_add i j s.toAdd t.toAdd

@[simp] theorem rootHom_apply (i j : n) (t : Multiplicative F) :
    rootHom i j t = rootElt i j t.toAdd := rfl

/-- The root group `X_ij = {x_ij(t)}` in `GL_N`. -/
def rootGL (i j : n) : Subgroup (GL n F) := (rootHom i j).range

theorem mem_rootGL {x : GL n F} : x ∈ rootGL i j ↔ ∃ t : F, rootElt i j t = x :=
  ⟨fun ⟨t, ht⟩ => ⟨t.toAdd, ht⟩, fun ⟨t, ht⟩ => ⟨Multiplicative.ofAdd t, ht⟩⟩

theorem rootElt_mem_rootGL (i j : n) (t : F) : rootElt i j t ∈ rootGL i j :=
  mem_rootGL.2 ⟨t, rfl⟩

/-- Root elements commute unless the end of one is the start of the other. -/
theorem commute_rootElt (hjk : j ≠ k) (hli : l ≠ i) (s t : F) :
    Commute (rootElt i j s) (rootElt k l t) := by
  by_cases hij : i = j
  · subst hij; simp
  by_cases hkl : k = l
  · subst hkl; simp
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, rootElt_val hij, rootElt_val hkl]
  simp only [mul_add, add_mul, mul_one, one_mul, single_mul_single_of_ne s i j k hjk t,
    single_mul_single_of_ne t k l i hli s, add_zero]
  abel

/-- The commutator relation `⁅x_ij(s), x_jk(t)⁆ = x_ik(st)` for distinct `i, j, k`. -/
theorem commutatorElement_rootElt (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (s t : F) :
    ⁅rootElt i j s, rootElt j k t⁆ = rootElt i k (s * t) := by
  refine Units.ext ?_
  rw [commutatorElement_def, Units.val_mul, Units.val_mul, Units.val_mul, ← rootElt_neg,
    ← rootElt_neg, rootElt_val hij, rootElt_val hjk, rootElt_val hij, rootElt_val hjk,
    rootElt_val hik, ← single_neg, ← single_neg, ← sub_eq_add_neg, ← sub_eq_add_neg,
    comm_aux (single_mul_single_of_ne _ _ _ _ (Ne.symm hij) _)
      (single_mul_single_of_ne _ _ _ _ (Ne.symm hjk) _)
      (single_mul_single_of_ne _ _ _ _ (Ne.symm hik) _), single_mul_single_same]

theorem map_rootElt (f : F →+* F) (i j : n) (t : F) :
    GeneralLinearGroup.map f (rootElt i j t) = rootElt i j (f t) := by
  by_cases h : i = j
  · subst h; simp
  · refine Units.ext ?_
    rw [map_val, rootElt_val h, rootElt_val h, Matrix.map_add _ (map_add f), Matrix.map_one _
      (map_zero f) (map_one f), Matrix.map_single]

theorem mapGLEquiv_rootElt (f : F ≃+* F) (i j : n) (t : F) :
    mapGLEquiv f (rootElt i j t) = rootElt i j (f t) :=
  map_rootElt f.toRingHom i j t

/-- `γ x_ij(t) = x_ji(-t)`. -/
theorem invTranspose_rootElt (i j : n) (t : F) :
    invTranspose (rootElt i j t) = rootElt j i (-t) := by
  by_cases h : i = j
  · subst h; simp
  · refine Units.ext ?_
    rw [invTranspose_val, ← rootElt_neg, rootElt_val h, rootElt_val (Ne.symm h),
      Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_single]

/-- The diagonal matrices with entries `d i`, as a homomorphism `(Fˣ)ⁿ → GL_N(F)`. -/
def diagHom : (n → Fˣ) →* GL n F where
  toFun d := ⟨diagonal fun i => (d i : F), diagonal fun i => (((d i)⁻¹ : Fˣ) : F),
    by simp [diagonal_mul_diagonal], by simp [diagonal_mul_diagonal]⟩
  map_one' := Units.ext (by simp)
  map_mul' d e := Units.ext (by simp [diagonal_mul_diagonal])

theorem diagHom_val (d : n → Fˣ) : (diagHom d).val = diagonal fun i => (d i : F) := rfl

theorem diagHom_inv_val (d : n → Fˣ) :
    ((diagHom d)⁻¹).val = diagonal fun i => (((d i)⁻¹ : Fˣ) : F) := by
  rw [← map_inv, diagHom_val]
  rfl

theorem diagHom_injective : Function.Injective (diagHom (n := n) (F := F)) := by
  intro d e h
  funext i
  have := congrArg (fun x : GL n F => x.val i i) h
  simp only [diagHom_val, diagonal_apply_eq] at this
  exact Units.ext this

theorem scalar_eq_diagHom (c : Fˣ) : (scalar c : GL n F) = diagHom fun _ => c := Units.ext rfl

/-- The torus acts on root elements: `d x_ij(t) d⁻¹ = x_ij(d_i t d_j⁻¹)`. -/
theorem diagHom_conj_rootElt (d : n → Fˣ) (i j : n) (t : F) :
    diagHom d * rootElt i j t * (diagHom d)⁻¹ = rootElt i j (d i * t * ((d j)⁻¹ : Fˣ)) := by
  by_cases h : i = j
  · subst h; simp
  · refine Units.ext ?_
    ext a b
    rw [Units.val_mul, Units.val_mul, diagHom_inv_val, diagHom_val, rootElt_val h, rootElt_val h,
      mul_diagonal, diagonal_mul]
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    by_cases hab : a = b
    · subst hab
      have : ¬ (i = a ∧ j = a) := fun h' => h (h'.1.trans h'.2.symm)
      simp [this]
    · by_cases hia : i = a <;> by_cases hjb : j = b <;> simp [hab, hia, hjb]

theorem invTranspose_diagHom (d : n → Fˣ) : invTranspose (diagHom d) = diagHom d⁻¹ := by
  refine Units.ext ?_
  rw [invTranspose_val, diagHom_inv_val, diagonal_transpose, diagHom_val]
  rfl

theorem map_diagHom (f : F →+* F) (d : n → Fˣ) :
    GeneralLinearGroup.map f (diagHom d) = diagHom fun i => Units.map f.toMonoidHom (d i) := by
  refine Units.ext ?_
  rw [map_val, diagHom_val, diagHom_val, diagonal_map (map_zero f)]
  rfl

/-- Permutation matrices: `permGL π` sends `e_i` to `e_(π i)`. -/
def permGL : Equiv.Perm n →* GL n F := (permMatrixHom (n := n) (R := F)).toHomUnits

theorem permGL_val (π : Equiv.Perm n) : (permGL π : GL n F).val = (π⁻¹).permMatrix F := rfl

/-- Conjugation by a permutation matrix permutes the entries. -/
theorem permGL_conj_val (π : Equiv.Perm n) (x : GL n F) (a b : n) :
    (permGL π * x * (permGL π)⁻¹).val a b = x.val (π.symm a) (π.symm b) := by
  rw [← map_inv, Units.val_mul, Units.val_mul, permGL_val, permGL_val, inv_inv,
    PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  rfl

theorem permGL_conj_rootElt (π : Equiv.Perm n) (i j : n) (t : F) :
    permGL π * rootElt i j t * (permGL π)⁻¹ = rootElt (π i) (π j) t := by
  by_cases h : i = j
  · subst h; simp
  · have h' : π i ≠ π j := π.injective.ne h
    ext a b
    rw [permGL_conj_val, rootElt_val h, rootElt_val h']
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, π.symm.injective.eq_iff,
      Equiv.eq_symm_apply]

end Root

/-! ### A linear order on `n`, `w₀`, and the triangular subgroups of `GL_N` -/

variable (n) in
/-- A linear order on `n`, pulled back from `Fintype.equivFin n`, whose decidable equality is the
given instance (so that `letI := chosenLinearOrder n` creates no instance diamond). -/
@[instance_reducible]
noncomputable def chosenLinearOrder : LinearOrder n where
  le a b := Fintype.equivFin n a ≤ Fintype.equivFin n b
  lt a b := Fintype.equivFin n a < Fintype.equivFin n b
  le_refl a := le_refl (Fintype.equivFin n a)
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := (Fintype.equivFin n).injective (le_antisymm h1 h2)
  le_total a b := le_total (Fintype.equivFin n a) (Fintype.equivFin n b)
  toDecidableLE a b := inferInstanceAs (Decidable (Fintype.equivFin n a ≤ Fintype.equivFin n b))
  toDecidableEq := ‹DecidableEq n›
  toDecidableLT a b := inferInstanceAs (Decidable (Fintype.equivFin n a < Fintype.equivFin n b))

theorem chosenLinearOrder_decidableEq :
    @LinearOrder.toDecidableEq n (chosenLinearOrder n) = ‹DecidableEq n› := rfl

section Order

variable [LinearOrder n]

/-- The order reversing involution of `n`. -/
noncomputable def revPerm : Equiv.Perm n :=
  ((Fintype.orderIsoFinOfCardEq n rfl).symm.toEquiv.trans Fin.revPerm).trans
    (Fintype.orderIsoFinOfCardEq n rfl).toEquiv

omit [DecidableEq n] in
theorem revPerm_apply (i : n) : revPerm i = Fintype.orderIsoFinOfCardEq n rfl
    ((Fintype.orderIsoFinOfCardEq n rfl).symm i).rev := rfl

omit [DecidableEq n] in
theorem revPerm_lt_revPerm {i j : n} : revPerm i < revPerm j ↔ j < i := by
  rw [revPerm_apply, revPerm_apply, OrderIso.lt_iff_lt, Fin.rev_lt_rev, OrderIso.lt_iff_lt]

omit [DecidableEq n] in
@[simp] theorem revPerm_revPerm (i : n) : revPerm (revPerm i) = i := by
  simp [revPerm]

omit [DecidableEq n] in
theorem revPerm_inv : (revPerm : Equiv.Perm n)⁻¹ = revPerm :=
  Equiv.ext fun i => by rw [Equiv.Perm.inv_eq_iff_eq, revPerm_revPerm]

/-- `w₀`, the permutation matrix of the order reversing involution. -/
noncomputable def w0 : GL n F := permGL revPerm

theorem w0_inv : (w0 : GL n F)⁻¹ = w0 := by rw [w0, ← map_inv, revPerm_inv]

theorem w0_mul_w0 : (w0 : GL n F) * w0 = 1 := by
  conv_lhs => arg 1; rw [← w0_inv]
  exact inv_mul_cancel _

theorem w0_conj_val (x : GL n F) (a b : n) :
    (w0 * x * w0⁻¹).val a b = x.val (revPerm a) (revPerm b) := by
  rw [w0, permGL_conj_val]
  rfl

theorem w0_conj_rootElt (i j : n) (t : F) :
    w0 * rootElt i j t * w0⁻¹ = rootElt (revPerm i) (revPerm j) t :=
  permGL_conj_rootElt _ i j t

variable {α : Type*} [LinearOrder α]

/-- The block triangular matrices for `b : n → α` (`M i j = 0` if `b j < b i`). -/
def triGL (b : n → α) : Subgroup (GL n F) where
  carrier := {x | x.val.BlockTriangular b}
  one_mem' := blockTriangular_one
  mul_mem' hx hy := BlockTriangular.mul hx hy
  inv_mem' {x} hx := by
    change (x⁻¹).val.BlockTriangular b
    let := x.invertible
    rw [coe_units_inv]
    exact blockTriangular_inv_of_blockTriangular hx

omit [DecidableEq n] [LinearOrder n] in
private theorem tri_mul_diag {b : n → α} (hb : Function.Injective b) {M N : Matrix n n F}
    (hM : M.BlockTriangular b) (hN : N.BlockTriangular b) (i : n) :
    (M * N) i i = M i i * N i i := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single i (fun k _ hk => ?_) (fun h => absurd (Finset.mem_univ i) h)
  rcases lt_or_gt_of_ne (hb.ne hk) with h | h
  · rw [hM h, zero_mul]
  · rw [hN h, mul_zero]

/-- The unitriangular matrices for an injective `b : n → α`. -/
def unipTriGL (b : n → α) (hb : Function.Injective b) : Subgroup (GL n F) where
  carrier := {x | x.val.BlockTriangular b ∧ ∀ i, x.val i i = 1}
  one_mem' := ⟨blockTriangular_one, fun i => Matrix.one_apply_eq i⟩
  mul_mem' {x y} hx hy := ⟨BlockTriangular.mul hx.1 hy.1, fun i => by
    rw [Units.val_mul, tri_mul_diag hb hx.1 hy.1, hx.2, hy.2, one_mul]⟩
  inv_mem' {x} hx := by
    have h1 : (x⁻¹).val.BlockTriangular b := (triGL b).inv_mem (x := x) hx.1
    refine ⟨h1, fun i => ?_⟩
    have h2 := congrArg (fun M : Matrix n n F => M i i) (Units.mul_inv x)
    simp only [tri_mul_diag hb hx.1 h1, hx.2, one_mul, Matrix.one_apply_eq] at h2
    exact h2

omit [LinearOrder n] in
theorem unipTriGL_le_triGL (b : n → α) (hb : Function.Injective b) :
    unipTriGL (F := F) b hb ≤ triGL b := fun _ hx => hx.1

/-- `B`: the upper triangular matrices. -/
def upperGL : Subgroup (GL n F) := triGL id

/-- `B⁻`: the lower triangular matrices. -/
def lowerGL : Subgroup (GL n F) := triGL OrderDual.toDual

/-- `T`: the diagonal matrices. -/
def diagGL : Subgroup (GL n F) := upperGL ⊓ lowerGL

/-- `U`: the upper unitriangular matrices. -/
def unipGL : Subgroup (GL n F) := unipTriGL id Function.injective_id

/-- `U⁻`: the lower unitriangular matrices. -/
def unipLowerGL : Subgroup (GL n F) := unipTriGL OrderDual.toDual OrderDual.toDual.injective

theorem mem_upperGL {x : GL n F} : x ∈ upperGL ↔ ∀ i j, j < i → x.val i j = 0 := Iff.rfl

theorem mem_lowerGL {x : GL n F} : x ∈ lowerGL ↔ ∀ i j, i < j → x.val i j = 0 := Iff.rfl

theorem mem_diagGL {x : GL n F} : x ∈ diagGL ↔ ∀ i j, i ≠ j → x.val i j = 0 := by
  refine ⟨fun h i j hij => ?_, fun h =>
    ⟨fun i j hij => h i j hij.ne', fun i j hij => h i j ?_⟩⟩
  · rcases lt_or_gt_of_ne hij with h' | h'
    · exact mem_lowerGL.1 h.2 i j h'
    · exact mem_upperGL.1 h.1 i j h'
  · exact ne_of_lt (α := n) hij

theorem mem_unipGL {x : GL n F} :
    x ∈ unipGL ↔ (∀ i j, j < i → x.val i j = 0) ∧ ∀ i, x.val i i = 1 := Iff.rfl

theorem mem_unipLowerGL {x : GL n F} :
    x ∈ unipLowerGL ↔ (∀ i j, i < j → x.val i j = 0) ∧ ∀ i, x.val i i = 1 := Iff.rfl

theorem unipGL_le_upperGL : unipGL (n := n) (F := F) ≤ upperGL := fun _ hx => hx.1

theorem unipLowerGL_le_lowerGL : unipLowerGL (n := n) (F := F) ≤ lowerGL := fun _ hx => hx.1

theorem diagGL_le_upperGL : diagGL (n := n) (F := F) ≤ upperGL := inf_le_left

theorem diagGL_le_lowerGL : diagGL (n := n) (F := F) ≤ lowerGL := inf_le_right

theorem diagHom_mem_diagGL (d : n → Fˣ) : diagHom d ∈ diagGL :=
  mem_diagGL.2 fun i j hij => by rw [diagHom_val, diagonal_apply_ne _ hij]

theorem range_diagHom : (diagHom (n := n) (F := F)).range = diagGL := by
  refine le_antisymm (by rintro _ ⟨d, rfl⟩; exact diagHom_mem_diagGL d) fun x hx => ?_
  have hx' := mem_diagGL.1 hx
  have hdiag : x.val = diagonal fun i => x.val i i := by
    ext i j
    by_cases h : i = j
    · subst h; rw [diagonal_apply_eq]
    · rw [hx' i j h, diagonal_apply_ne _ h]
  have hu : ∀ i, x.val i i ≠ 0 := by
    intro i h0
    have := congrArg (fun M : Matrix n n F => M i i) (Units.mul_inv x)
    rw [Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hk => by rw [hx' i k (Ne.symm hk),
      zero_mul]) (fun h => absurd (Finset.mem_univ i) h), h0, zero_mul, Matrix.one_apply_eq] at this
    exact zero_ne_one this
  refine ⟨fun i => Units.mk0 _ (hu i), Units.ext ?_⟩
  ext i j
  rw [diagHom_val]
  by_cases h : i = j
  · subst h; rw [diagonal_apply_eq]; rfl
  · rw [diagonal_apply_ne _ h, hx' i j h]

theorem rootElt_mem_unipGL {i j : n} (h : i < j) (t : F) : rootElt i j t ∈ unipGL := by
  refine mem_unipGL.2 ⟨fun a b hab => ?_, fun a => ?_⟩
  · rw [rootElt_val h.ne, Matrix.add_apply, Matrix.one_apply_ne hab.ne', Matrix.single_apply]
    split_ifs with h'
    · obtain ⟨rfl, rfl⟩ := h'
      exact absurd h (not_lt.2 hab.le)
    · rw [add_zero]
  · rw [rootElt_val h.ne, Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply]
    split_ifs with h'
    · exact absurd (h'.1.trans h'.2.symm) h.ne
    · rw [add_zero]

theorem rootElt_mem_unipLowerGL {i j : n} (h : j < i) (t : F) : rootElt i j t ∈ unipLowerGL := by
  refine mem_unipLowerGL.2 ⟨fun a b hab => ?_, fun a => ?_⟩
  · rw [rootElt_val h.ne', Matrix.add_apply, Matrix.one_apply_ne hab.ne, Matrix.single_apply]
    split_ifs with h'
    · obtain ⟨rfl, rfl⟩ := h'
      exact absurd h (not_lt.2 hab.le)
    · rw [add_zero]
  · rw [rootElt_val h.ne', Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply]
    split_ifs with h'
    · exact absurd (h'.1.trans h'.2.symm) h.ne'
    · rw [add_zero]

theorem rootGL_le_unipGL {i j : n} (h : i < j) : rootGL (F := F) i j ≤ unipGL := by
  rintro _ ⟨t, rfl⟩
  exact rootElt_mem_unipGL h _

theorem rootGL_le_unipLowerGL {i j : n} (h : j < i) : rootGL (F := F) i j ≤ unipLowerGL := by
  rintro _ ⟨t, rfl⟩
  exact rootElt_mem_unipLowerGL h _

/-- `w₀ U w₀⁻¹ = U⁻`. -/
theorem w0_conj_mem_unipLowerGL_iff {x : GL n F} :
    w0 * x * w0⁻¹ ∈ unipLowerGL ↔ x ∈ unipGL := by
  simp only [mem_unipLowerGL, mem_unipGL, w0_conj_val]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · simpa using h1 (revPerm i) (revPerm j) (revPerm_lt_revPerm.2 hij)
    · simpa using h2 (revPerm i)
  · rintro ⟨h1, h2⟩
    exact ⟨fun i j hij => h1 _ _ (revPerm_lt_revPerm.2 hij), fun i => h2 _⟩

/-- `w₀ U⁻ w₀⁻¹ = U`. -/
theorem w0_conj_mem_unipGL_iff {x : GL n F} :
    w0 * x * w0⁻¹ ∈ unipGL ↔ x ∈ unipLowerGL := by
  simp only [mem_unipLowerGL, mem_unipGL, w0_conj_val]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · simpa using h1 (revPerm i) (revPerm j) (revPerm_lt_revPerm.2 hij)
    · simpa using h2 (revPerm i)
  · rintro ⟨h1, h2⟩
    exact ⟨fun i j hij => h1 _ _ (revPerm_lt_revPerm.2 hij), fun i => h2 _⟩

/-- `w₀ T w₀⁻¹ = T`. -/
theorem w0_conj_mem_diagGL_iff {x : GL n F} : w0 * x * w0⁻¹ ∈ diagGL ↔ x ∈ diagGL := by
  simp only [mem_diagGL, w0_conj_val]
  constructor
  · intro h i j hij
    simpa using h (revPerm i) (revPerm j) (revPerm.injective.ne hij)
  · exact fun h i j hij => h _ _ (revPerm.injective.ne hij)

theorem invTranspose_mem_unipLowerGL {x : GL n F} (hx : x ∈ unipGL) :
    invTranspose x ∈ unipLowerGL := by
  obtain ⟨h1, h2⟩ := mem_unipGL.1 (inv_mem hx)
  exact mem_unipLowerGL.2 ⟨fun i j hij => h1 j i hij, fun i => h2 i⟩

theorem invTranspose_mem_unipGL {x : GL n F} (hx : x ∈ unipLowerGL) :
    invTranspose x ∈ unipGL := by
  obtain ⟨h1, h2⟩ := mem_unipLowerGL.1 (inv_mem hx)
  exact mem_unipGL.2 ⟨fun i j hij => h1 j i hij, fun i => h2 i⟩

/-- `γ` maps `U` onto `U⁻`. -/
theorem invTranspose_mem_unipLowerGL_iff {x : GL n F} :
    invTranspose x ∈ unipLowerGL ↔ x ∈ unipGL :=
  ⟨fun h => invTranspose_invTranspose x ▸ invTranspose_mem_unipGL h,
    invTranspose_mem_unipLowerGL⟩

/-- `γ` maps `U⁻` onto `U`. -/
theorem invTranspose_mem_unipGL_iff {x : GL n F} :
    invTranspose x ∈ unipGL ↔ x ∈ unipLowerGL :=
  ⟨fun h => invTranspose_invTranspose x ▸ invTranspose_mem_unipLowerGL h,
    invTranspose_mem_unipGL⟩

/-- `γ` maps `T` onto `T`. -/
theorem invTranspose_mem_diagGL_iff {x : GL n F} : invTranspose x ∈ diagGL ↔ x ∈ diagGL := by
  have key : ∀ y : GL n F, y ∈ diagGL → invTranspose y ∈ diagGL := fun y hy =>
    mem_diagGL.2 fun i j hij => mem_diagGL.1 (inv_mem hy) j i (Ne.symm hij)
  exact ⟨fun h => invTranspose_invTranspose x ▸ key _ h, key x⟩

end Order

/-! ### `PGL = Ad(GL_N)` over an algebraically closed field, and the projection `toPGL` -/

section AlgClosed

variable [IsAlgClosed F]

/-- Every `x ∈ GL_N(F)` is a scalar multiple of an element of `SL_N(F)`. -/
theorem exists_adSL_eq (o : n) (x : GL n F) :
    ∃ g : SpecialLinearGroup n F, ∃ c : Fˣ, SpecialLinearGroup.toGL g = scalar c * x := by
  have hN : 0 < Fintype.card n := Fintype.card_pos_iff.2 ⟨o⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x.val.det) hN
  have hdet : x.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).1 x.isUnit |>.ne_zero
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hN.ne'] at hz
    exact hdet hz.symm
  set c : Fˣ := (Units.mk0 z hz0)⁻¹
  have hg : ((c : F) • x.val).det = 1 := by
    rw [Matrix.det_smul, ← hz, Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero _ hz0)]
  exact ⟨⟨(c : F) • x.val, hg⟩, c, Units.ext (by rw [scalar_mul_val]; rfl)⟩

theorem adGL_mem_PGL (o : n) (x : GL n F) : adGL o x ∈ PGL F o := by
  obtain ⟨g, c, hg⟩ := exists_adSL_eq o x
  exact ⟨g, by rw [adSL_eq_adGL, hg, map_mul, adGL_scalar, one_mul]⟩

/-- `PGL_N(F) = Ad(SL_N(F)) = Ad(GL_N(F))`. -/
theorem range_adGL (o : n) : (adGL (F := F) o).range = PGL F o := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact adGL_mem_PGL o x
  · rintro _ ⟨g, rfl⟩
    exact ⟨_, rfl⟩

/-- The projection `GL_N(F) → PGL_N(F)`, `x ↦ Ad x`. -/
noncomputable def toPGL (o : n) : GL n F →* PGL F o :=
  (adGL o).codRestrict _ (adGL_mem_PGL o)

@[simp] theorem coe_toPGL (o : n) (x : GL n F) : (toPGL o x : GL (SlIndex o) F) = adGL o x := rfl

theorem toPGL_toGL (o : n) (g : SpecialLinearGroup n F) :
    (toPGL o (SpecialLinearGroup.toGL g) : GL (SlIndex o) F) = adSL o g := rfl

theorem toPGL_surjective (o : n) : Function.Surjective (toPGL (F := F) o) := by
  rintro ⟨_, g, rfl⟩
  exact ⟨SpecialLinearGroup.toGL g, rfl⟩

/-- Every element of `PGL` has a lift in `SL_N`. -/
theorem exists_toPGL_toGL_eq (o : n) (A : PGL F o) :
    ∃ g : SpecialLinearGroup n F, toPGL o (SpecialLinearGroup.toGL g) = A := by
  obtain ⟨_, g, rfl⟩ := A
  exact ⟨g, rfl⟩

theorem toPGL_eq_toPGL_iff (o : n) {x y : GL n F} :
    toPGL o x = toPGL o y ↔ ∃ c : Fˣ, x = scalar c * y := by
  rw [← adGL_eq_adGL_iff o, ← coe_toPGL, ← coe_toPGL, Subtype.coe_inj]

theorem toPGL_eq_one_iff (o : n) {x : GL n F} : toPGL o x = 1 ↔ ∃ c : Fˣ, x = scalar c := by
  rw [← mem_ker_adGL o, MonoidHom.mem_ker, ← Subtype.coe_inj, coe_toPGL]
  rfl

theorem ker_toPGL (o : n) : (toPGL (F := F) o).ker = (scalar).range := by
  rw [← ker_adGL o]
  ext x
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← Subtype.coe_inj]
  rfl

theorem toPGL_scalar (o : n) (c : Fˣ) : toPGL o (scalar c : GL n F) = 1 :=
  (toPGL_eq_one_iff o).2 ⟨c, rfl⟩

theorem toPGL_scalar_mul (o : n) (c : Fˣ) (x : GL n F) : toPGL o (scalar c * x) = toPGL o x := by
  rw [map_mul, toPGL_scalar, one_mul]

/-- Inner automorphisms of `PGL` come from conjugation in `GL_N`. -/
theorem toPGL_conj (o : n) (h x : GL n F) :
    toPGL o (h * x * h⁻¹) = MulAut.conj (toPGL o h) (toPGL o x) := by
  rw [MulAut.conj_apply, map_mul, map_mul, map_inv]

/-- Homomorphisms out of `PGL` are determined on the images of `GL_N`. -/
theorem hom_ext {G : Type*} [MulOneClass G] {φ ψ : PGL F o →* G}
    (h : ∀ x : GL n F, φ (toPGL o x) = ψ (toPGL o x)) : φ = ψ := by
  ext A
  obtain ⟨x, rfl⟩ := toPGL_surjective o A
  exact h x

theorem mem_map_toPGL (o : n) {H : Subgroup (GL n F)} {x : GL n F} :
    toPGL o x ∈ H.map (toPGL o) ↔ ∃ c : Fˣ, scalar c * x ∈ H := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨c, hc⟩ := (toPGL_eq_toPGL_iff o).1 hxy
    exact ⟨c, hc ▸ hy⟩
  · rintro ⟨c, hc⟩
    exact ⟨_, hc, toPGL_scalar_mul o c x⟩

/-! #### Subgroups of `GL(sl_N)` versus subgroups of `PGL` -/

/-- `Ad(H)`, as a subgroup of `GL(sl_N)`, is the image of `H.map (toPGL o)`. -/
theorem map_adGL_eq_map_toPGL (o : n) (H : Subgroup (GL n F)) :
    H.map (adGL o) = (H.map (toPGL o)).map (PGL F o).subtype := by
  rw [Subgroup.map_map]
  rfl

omit [IsAlgClosed F] in
theorem mem_fixedPGL (o : n) {σ : PGL F o →* PGL F o} {A : GL (SlIndex o) F} :
    A ∈ fixedPGL o σ ↔ ∃ h : A ∈ PGL F o, σ ⟨A, h⟩ = ⟨A, h⟩ := by
  constructor
  · rintro ⟨B, hB, rfl⟩
    exact ⟨B.2, hB⟩
  · rintro ⟨h, hA⟩
    exact ⟨⟨A, h⟩, hA, rfl⟩

theorem adGL_mem_fixedPGL_iff (o : n) {σ : PGL F o →* PGL F o} {x : GL n F} :
    adGL o x ∈ fixedPGL o σ ↔ σ (toPGL o x) = toPGL o x :=
  (mem_fixedPGL o).trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨adGL_mem_PGL o x, h⟩⟩

/-! #### Descent of endomorphisms of `GL_N` that preserve the scalars -/

/-- An endomorphism `φ` of `GL_N(F)` mapping scalars to scalars induces an endomorphism of
`PGL_N(F)` with `toPGL (φ x) = descend φ (toPGL x)`. -/
noncomputable def descend (o : n) (φ : GL n F →* GL n F)
    (hφ : ∀ c : Fˣ, φ (scalar c) ∈ (scalar).range) : PGL F o →* PGL F o :=
  (toPGL o).liftOfSurjective (toPGL_surjective o) ⟨(toPGL o).comp φ, fun x hx => by
    rw [ker_toPGL] at hx
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨d, hd⟩ := hφ c
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← hd, toPGL_scalar]⟩

@[simp] theorem descend_toPGL (o : n) (φ : GL n F →* GL n F)
    (hφ : ∀ c : Fˣ, φ (scalar c) ∈ (scalar).range) (x : GL n F) :
    descend o φ hφ (toPGL o x) = toPGL o (φ x) :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x

/-- A automorphism `φ` of `GL_N(F)` such that `φ` and `φ⁻¹` map scalars to scalars induces an
automorphism of `PGL_N(F)`. -/
noncomputable def descendEquiv (o : n) (φ : GL n F ≃* GL n F)
    (hφ : ∀ c : Fˣ, φ (scalar c) ∈ (scalar).range)
    (hφ' : ∀ c : Fˣ, φ.symm (scalar c) ∈ (scalar).range) : PGL F o ≃* PGL F o where
  toFun := descend o φ.toMonoidHom fun c => hφ c
  invFun := descend o φ.symm.toMonoidHom fun c => hφ' c
  left_inv A := by
    obtain ⟨x, rfl⟩ := toPGL_surjective o A
    exact (congrArg (descend o _ _) (descend_toPGL o _ _ x)).trans
      ((descend_toPGL o _ _ _).trans (by simp))
  right_inv A := by
    obtain ⟨x, rfl⟩ := toPGL_surjective o A
    exact (congrArg (descend o _ _) (descend_toPGL o _ _ x)).trans
      ((descend_toPGL o _ _ _).trans (by simp))
  map_mul' := map_mul _

@[simp] theorem descendEquiv_toPGL (o : n) (φ : GL n F ≃* GL n F)
    (hφ : ∀ c : Fˣ, φ (scalar c) ∈ (scalar).range)
    (hφ' : ∀ c : Fˣ, φ.symm (scalar c) ∈ (scalar).range) (x : GL n F) :
    descendEquiv o φ hφ hφ' (toPGL o x) = toPGL o (φ x) :=
  descend_toPGL o φ.toMonoidHom (fun c => hφ c) x

/-! #### `f̃` and `γ` on `PGL` -/

/-- A ring endomorphism `f` of `F`, applied to the entries, as an endomorphism of `PGL_N(F)`. -/
noncomputable def pglMap (o : n) (f : F →+* F) : PGL F o →* PGL F o :=
  descend o (GeneralLinearGroup.map f) fun c => ⟨_, (map_scalar f c).symm⟩

@[simp] theorem pglMap_toPGL (o : n) (f : F →+* F) (x : GL n F) :
    pglMap o f (toPGL o x) = toPGL o (GeneralLinearGroup.map f x) :=
  descend_toPGL _ _ _ x

/-- `pglMap f` acts entrywise on the matrix in `GL(sl_N)`, as in `IsSteinberg`. -/
theorem coe_pglMap_val (o : n) (f : F →+* F) (A : PGL F o) :
    ((pglMap o f A : GL (SlIndex o) F)).val = (A : GL (SlIndex o) F).val.map f := by
  obtain ⟨x, rfl⟩ := toPGL_surjective o A
  rw [pglMap_toPGL, coe_toPGL, coe_toPGL, adGL_map]
  rfl

/-- `f̃`: a field automorphism `f` of `F`, applied to the entries, as an automorphism of
`PGL_N(F)`. -/
noncomputable def pglMapEquiv (o : n) (f : F ≃+* F) : PGL F o ≃* PGL F o :=
  descendEquiv o (mapGLEquiv f) (fun c => ⟨_, (map_scalar f.toRingHom c).symm⟩)
    fun c => ⟨_, (map_scalar f.symm.toRingHom c).symm⟩

@[simp] theorem pglMapEquiv_toPGL (o : n) (f : F ≃+* F) (x : GL n F) :
    pglMapEquiv o f (toPGL o x) = toPGL o (mapGLEquiv f x) :=
  descendEquiv_toPGL _ _ _ _ x

theorem pglMapEquiv_apply (o : n) (f : F ≃+* F) (A : PGL F o) :
    pglMapEquiv o f A = pglMap o f.toRingHom A := by
  obtain ⟨x, rfl⟩ := toPGL_surjective o A
  rw [pglMapEquiv_toPGL, pglMap_toPGL]
  rfl

theorem coe_pglMapEquiv_val (o : n) (f : F ≃+* F) (A : PGL F o) :
    ((pglMapEquiv o f A : GL (SlIndex o) F)).val = (A : GL (SlIndex o) F).val.map f := by
  rw [pglMapEquiv_apply, coe_pglMap_val]
  rfl

theorem pglMapEquiv_symm (o : n) (f : F ≃+* F) :
    (pglMapEquiv o f).symm = pglMapEquiv o f.symm := by
  refine MulEquiv.ext fun A => ?_
  obtain ⟨x, rfl⟩ := toPGL_surjective o A
  rw [MulEquiv.symm_apply_eq, pglMapEquiv_toPGL, pglMapEquiv_toPGL]
  congr 1
  ext i j
  exact (f.apply_symm_apply _).symm

theorem pglMapEquiv_trans (o : n) (f g : F ≃+* F) :
    pglMapEquiv o (f.trans g) = (pglMapEquiv o f).trans (pglMapEquiv o g) := by
  refine MulEquiv.ext fun A => ?_
  obtain ⟨x, rfl⟩ := toPGL_surjective o A
  rw [MulEquiv.trans_apply, pglMapEquiv_toPGL, pglMapEquiv_toPGL, pglMapEquiv_toPGL]
  rfl

/-- `γ`: the inverse transpose, as an automorphism of `PGL_N(F)`. -/
noncomputable def gammaPGL (o : n) : PGL F o ≃* PGL F o :=
  descendEquiv o invTranspose (fun c => ⟨c⁻¹, (invTranspose_scalar c).symm⟩)
    fun c => ⟨c⁻¹, (invTranspose_scalar c).symm⟩

@[simp] theorem gammaPGL_toPGL (o : n) (x : GL n F) :
    gammaPGL o (toPGL o x) = toPGL o (invTranspose x) :=
  descendEquiv_toPGL _ _ _ _ x

@[simp] theorem gammaPGL_gammaPGL (o : n) (A : PGL F o) : gammaPGL o (gammaPGL o A) = A := by
  obtain ⟨x, rfl⟩ := toPGL_surjective o A
  rw [gammaPGL_toPGL, gammaPGL_toPGL, invTranspose_invTranspose]

theorem gammaPGL_symm (o : n) : (gammaPGL (F := F) o).symm = gammaPGL o :=
  MulEquiv.ext fun A => by rw [MulEquiv.symm_apply_eq, gammaPGL_gammaPGL]

theorem gammaPGL_pglMapEquiv (o : n) (f : F ≃+* F) (A : PGL F o) :
    gammaPGL o (pglMapEquiv o f A) = pglMapEquiv o f (gammaPGL o A) := by
  obtain ⟨x, rfl⟩ := toPGL_surjective o A
  rw [pglMapEquiv_toPGL, gammaPGL_toPGL, gammaPGL_toPGL, pglMapEquiv_toPGL]
  exact congrArg (toPGL o) (invTranspose_map f.toRingHom x)


section Steinberg

variable {p : ℕ} [Fact p.Prime] [CharP F p]

/-- For a Steinberg endomorphism `σ`, `σ^[m] = f̃` with `f = Fr^a`. -/
theorem steinberg_exists_iterate_eq {o : n} {σ : PGL F o →* PGL F o} (hσ : IsSteinberg p o σ) :
    ∃ m a : ℕ, 1 ≤ m ∧ 1 ≤ a ∧
      ∀ A : PGL F o, σ^[m] A = pglMapEquiv o (iterateFrobeniusEquiv F p a) A := by
  obtain ⟨m, a, hm, ha, h⟩ := hσ.2
  refine ⟨m, a, hm, ha, fun A => Subtype.ext (Units.ext ?_)⟩
  rw [coe_pglMapEquiv_val]
  ext i j
  rw [h, Matrix.map_apply, iterateFrobeniusEquiv_def]

/-- Step 0: a Steinberg endomorphism of `PGL_N(F)` is bijective. -/
theorem steinberg_bijective {o : n} {σ : PGL F o →* PGL F o} (hσ : IsSteinberg p o σ) :
    Function.Bijective σ := by
  obtain ⟨m, a, hm, -, h⟩ := steinberg_exists_iterate_eq hσ
  have hb : Function.Bijective σ^[m] := by
    rw [show σ^[m] = pglMapEquiv o (iterateFrobeniusEquiv F p a) from funext h]
    exact MulEquiv.bijective _
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  refine ⟨?_, ?_⟩
  · rw [Function.iterate_succ] at hb
    exact hb.1.of_comp
  · rw [Function.iterate_succ'] at hb
    exact hb.2.of_comp

/-- A Steinberg endomorphism as an automorphism of `PGL_N(F)`. -/
noncomputable def steinbergEquiv {o : n} {σ : PGL F o →* PGL F o}
    (hσ : IsSteinberg p o σ) : PGL F o ≃* PGL F o :=
  MulEquiv.ofBijective σ (steinberg_bijective hσ)

@[simp] theorem steinbergEquiv_apply {o : n} {σ : PGL F o →* PGL F o}
    (hσ : IsSteinberg p o σ) (A : PGL F o) : steinbergEquiv hσ A = σ A := rfl

end Steinberg

/-! #### Root elements and root groups in `PGL` -/

section RootPGL

/-- Two elements with a common diagonal entry `1` and the same image in `PGL` are equal. -/
theorem eq_of_toPGL_eq_of_diag (o : n) {x y : GL n F} (h : toPGL o x = toPGL o y) (k : n)
    (hx : x.val k k = 1) (hy : y.val k k = 1) : x = y := by
  obtain ⟨c, hc⟩ := (adGL_eq_adGL_iff' o).1 (Subtype.ext_iff.1 h)
  have h1 : c = 1 := by
    have := congrArg (fun M : Matrix n n F => M k k) hc
    simpa [hx, hy] using this.symm
  rw [h1, one_smul] at hc
  exact Units.ext hc

/-- `x_ij(t) = Ad(1 + t E_ij)` in `PGL`. -/
noncomputable def xPGL (o : n) (i j : n) (t : F) : PGL F o := toPGL o (rootElt i j t)

/-- The root group `X_ij` in `PGL`. -/
noncomputable def rootPGL (o : n) (i j : n) : Subgroup (PGL F o) := (rootGL i j).map (toPGL o)

variable (o : n) {i j k l : n}

theorem mem_rootPGL {A : PGL F o} : A ∈ rootPGL o i j ↔ ∃ t : F, xPGL o i j t = A := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨t, rfl⟩ := mem_rootGL.1 hx
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, rootElt_mem_rootGL i j t, rfl⟩

theorem xPGL_mem_rootPGL (i j : n) (t : F) : xPGL o i j t ∈ rootPGL o i j :=
  (mem_rootPGL o).2 ⟨t, rfl⟩

theorem xPGL_add (i j : n) (s t : F) : xPGL o i j (s + t) = xPGL o i j s * xPGL o i j t := by
  rw [xPGL, rootElt_add, map_mul]
  rfl

@[simp] theorem xPGL_zero (i j : n) : xPGL o i j (0 : F) = 1 := by
  rw [xPGL, rootElt_zero, map_one]

theorem xPGL_neg (i j : n) (t : F) : xPGL o i j (-t) = (xPGL o i j t)⁻¹ := by
  rw [xPGL, rootElt_neg, map_inv]
  rfl

theorem xPGL_injective (h : i ≠ j) : Function.Injective (xPGL (F := F) o i j) := by
  intro s t hst
  refine rootElt_injective h (eq_of_toPGL_eq_of_diag o hst i ?_ ?_) <;>
  · rw [rootElt_val h, Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply]
    split_ifs with h'
    · exact absurd (h'.1.trans h'.2.symm) h
    · rw [add_zero]

theorem commute_xPGL (hjk : j ≠ k) (hli : l ≠ i) (s t : F) :
    Commute (xPGL o i j s) (xPGL o k l t) :=
  (commute_rootElt hjk hli s t).map (toPGL o)

theorem commutatorElement_xPGL (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (s t : F) :
    ⁅xPGL o i j s, xPGL o j k t⁆ = xPGL o i k (s * t) := by
  rw [xPGL, xPGL, xPGL, ← map_commutatorElement, commutatorElement_rootElt hij hjk hik]

theorem diagHom_conj_xPGL (d : n → Fˣ) (i j : n) (t : F) :
    MulAut.conj (toPGL o (diagHom d)) (xPGL o i j t) =
      xPGL o i j (d i * t * ((d j)⁻¹ : Fˣ)) := by
  rw [xPGL, xPGL, ← toPGL_conj, diagHom_conj_rootElt]

theorem permGL_conj_xPGL (π : Equiv.Perm n) (i j : n) (t : F) :
    MulAut.conj (toPGL o (permGL π)) (xPGL o i j t) = xPGL o (π i) (π j) t := by
  rw [xPGL, xPGL, ← toPGL_conj, permGL_conj_rootElt]

theorem pglMap_xPGL (f : F →+* F) (i j : n) (t : F) :
    pglMap o f (xPGL o i j t) = xPGL o i j (f t) := by
  rw [xPGL, xPGL, pglMap_toPGL, map_rootElt]

theorem pglMapEquiv_xPGL (f : F ≃+* F) (i j : n) (t : F) :
    pglMapEquiv o f (xPGL o i j t) = xPGL o i j (f t) := by
  rw [xPGL, xPGL, pglMapEquiv_toPGL, mapGLEquiv_rootElt]

/-- `γ x_ij(t) = x_ji(-t)` in `PGL`. -/
theorem gammaPGL_xPGL (i j : n) (t : F) : gammaPGL o (xPGL o i j t) = xPGL o j i (-t) := by
  rw [xPGL, xPGL, gammaPGL_toPGL, invTranspose_rootElt]

end RootPGL

/-! #### `U`, `U⁻`, `T`, `B`, `B⁻` in `PGL` -/

section SubgroupsPGL

variable [LinearOrder n] (o : n)

/-- `U` in `PGL`. -/
noncomputable def uPGL : Subgroup (PGL F o) := unipGL.map (toPGL o)

/-- `U⁻` in `PGL`. -/
noncomputable def uMinusPGL : Subgroup (PGL F o) := unipLowerGL.map (toPGL o)

/-- `T` in `PGL`. -/
noncomputable def tPGL : Subgroup (PGL F o) := diagGL.map (toPGL o)

/-- `B` in `PGL`. -/
noncomputable def bPGL : Subgroup (PGL F o) := upperGL.map (toPGL o)

/-- `B⁻` in `PGL`. -/
noncomputable def bMinusPGL : Subgroup (PGL F o) := lowerGL.map (toPGL o)

/-- `toPGL` is injective on `U`: unipotent lifts are unique. -/
theorem toPGL_injOn_unipGL : Set.InjOn (toPGL (F := F) o) (unipGL : Subgroup (GL n F)) :=
  fun _ hx _ hy h => eq_of_toPGL_eq_of_diag o h o ((mem_unipGL.1 hx).2 o) ((mem_unipGL.1 hy).2 o)

/-- `toPGL` is injective on `U⁻`. -/
theorem toPGL_injOn_unipLowerGL :
    Set.InjOn (toPGL (F := F) o) (unipLowerGL : Subgroup (GL n F)) :=
  fun _ hx _ hy h =>
    eq_of_toPGL_eq_of_diag o h o ((mem_unipLowerGL.1 hx).2 o) ((mem_unipLowerGL.1 hy).2 o)

theorem mem_uPGL_iff {y : GL n F} :
    toPGL o y ∈ uPGL o ↔ ∃ c : Fˣ, scalar c * y ∈ unipGL := mem_map_toPGL o

theorem xPGL_mem_uPGL {i j : n} (h : i < j) (t : F) : xPGL o i j t ∈ uPGL o :=
  ⟨_, rootElt_mem_unipGL h t, rfl⟩

theorem xPGL_mem_uMinusPGL {i j : n} (h : j < i) (t : F) : xPGL o i j t ∈ uMinusPGL o :=
  ⟨_, rootElt_mem_unipLowerGL h t, rfl⟩

theorem rootPGL_le_uPGL {i j : n} (h : i < j) : rootPGL (F := F) o i j ≤ uPGL o :=
  Subgroup.map_mono (rootGL_le_unipGL h)

theorem rootPGL_le_uMinusPGL {i j : n} (h : j < i) : rootPGL (F := F) o i j ≤ uMinusPGL o :=
  Subgroup.map_mono (rootGL_le_unipLowerGL h)

theorem uPGL_le_bPGL : uPGL (F := F) o ≤ bPGL o := Subgroup.map_mono unipGL_le_upperGL

theorem uMinusPGL_le_bMinusPGL : uMinusPGL (F := F) o ≤ bMinusPGL o :=
  Subgroup.map_mono unipLowerGL_le_lowerGL

theorem tPGL_le_bPGL : tPGL (F := F) o ≤ bPGL o := Subgroup.map_mono diagGL_le_upperGL

theorem tPGL_le_bMinusPGL : tPGL (F := F) o ≤ bMinusPGL o := Subgroup.map_mono diagGL_le_lowerGL

theorem tPGL_eq_map_diagHom : tPGL (F := F) o = (diagHom.range).map (toPGL o) := by
  rw [tPGL, range_diagHom]

/-- `γ U = U⁻` in `PGL`. -/
theorem map_gammaPGL_uPGL : (uPGL (F := F) o).map (gammaPGL o).toMonoidHom = uMinusPGL o := by
  rw [uPGL, uMinusPGL, Subgroup.map_map]
  ext A
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, invTranspose_mem_unipLowerGL hx, (gammaPGL_toPGL o x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨_, invTranspose_mem_unipGL hx, ?_⟩
    change gammaPGL o (toPGL o (invTranspose x)) = _
    rw [gammaPGL_toPGL, invTranspose_invTranspose]

/-- `γ T = T` in `PGL`. -/
theorem map_gammaPGL_tPGL : (tPGL (F := F) o).map (gammaPGL o).toMonoidHom = tPGL o := by
  rw [tPGL, Subgroup.map_map]
  ext A
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, invTranspose_mem_diagGL_iff.2 hx, (gammaPGL_toPGL o x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨_, invTranspose_mem_diagGL_iff.2 hx, ?_⟩
    change gammaPGL o (toPGL o (invTranspose x)) = _
    rw [gammaPGL_toPGL, invTranspose_invTranspose]

/-- `w₀ U w₀⁻¹ = U⁻` in `PGL`. -/
theorem map_conj_w0_uPGL :
    (uPGL (F := F) o).map (MulAut.conj (toPGL o w0)).toMonoidHom = uMinusPGL o := by
  rw [uPGL, uMinusPGL, Subgroup.map_map]
  ext A
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, w0_conj_mem_unipLowerGL_iff.2 hx, (toPGL_conj o w0 x)⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨_, w0_conj_mem_unipGL_iff.2 hx, ?_⟩
    change MulAut.conj (toPGL o w0) (toPGL o (w0 * x * w0⁻¹)) = _
    rw [← toPGL_conj, w0_inv, ← mul_assoc, ← mul_assoc, w0_mul_w0, one_mul, mul_assoc,
      w0_mul_w0, mul_one]

end SubgroupsPGL

end AlgClosed

end Cited.Steinberg
