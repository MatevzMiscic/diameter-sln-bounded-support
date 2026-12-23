import DiameterSLn.Paper.Certificate
import DiameterSLn.Paper.Perfect
import DiameterSLn.Paper.Variety
import Mathlib.Algebra.Lie.Classical
import Mathlib.RepresentationTheory.Basic

/-!
# `PGL_N` and its Steinberg endomorphisms (§6.1)

As in the paper, `PGL_N` is the image of the adjoint representation `Ad : SL_N → GL(sl_N)`, and
endomorphisms of `sl_N` are matrices in the standard basis of `sl_N`.

## Main definitions

* `Matrix.adGL o : GL_N(F) → GL(sl_N(F))`, conjugation, in the standard basis.
* `Matrix.PGL o F = Ad(SL_N(F))`.
* `Matrix.IsAlgebraicSubgroupPGL`, `Matrix.entrySet`: closed subgroups, as subsets of `End(sl_N)`.
* `Matrix.IsSteinberg`: Steinberg endomorphisms, and `Matrix.fixedPGL`, the group of fixed points.
* `Matrix.glFixed`, `Matrix.slFixed`, `Matrix.guFixed`: the groups `GL_N(q')`, `SL_N(q')`,
  `GU_N(q')` inside `GL_N(F)`, `SL_N(F)`. (`SU_N(q')` is `SpecialLinearGroup.unitary`.)
-/

open Module MvPolynomial LieAlgebra.SpecialLinear

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

/-- `Ad(g)` in the standard basis of `sl_N`, as a homomorphism from `GL_N`. -/
noncomputable def adMatHom (o : n) : GL n F →* Matrix (SlIndex o) (SlIndex o) F where
  toFun g := adMat o g.val (g⁻¹).val
  map_one' := by
    rw [← toMatrix_adRep, map_one, LinearMap.toMatrix_one]
  map_mul' a b := by
    rw [← toMatrix_adRep, ← toMatrix_adRep, ← toMatrix_adRep, map_mul, LinearMap.toMatrix_mul]

/-- `Ad : GL_N(F) → GL(sl_N(F))`, in the standard basis of `sl_N`. -/
noncomputable def adGL (o : n) : GL n F →* GL (SlIndex o) F := (adMatHom o).toHomUnits

theorem coe_adGL (o : n) (g : GL n F) : (adGL o g).val = adMat o g.val (g⁻¹).val := rfl

/-- `Ad : SL_N(F) → GL(sl_N(F))`. -/
noncomputable def adSL (o : n) : SpecialLinearGroup n F →* GL (SlIndex o) F :=
  (adGL o).comp SpecialLinearGroup.toGL

theorem coe_adSL (o : n) (g : SpecialLinearGroup n F) :
    (adSL o g).val = adMat o g.val (g⁻¹).val := by
  change adMat o (SpecialLinearGroup.toGL g).val ((SpecialLinearGroup.toGL g)⁻¹).val = _
  rw [← map_inv]
  rfl

/-- `Ad(x) = 1` if and only if `x` is a scalar matrix. -/
theorem adGL_eq_one_iff (o : n) (x : GL n F) :
    adGL o x = 1 ↔ ∃ c : F, x.val = c • (1 : Matrix n n F) := by
  have hrep : adGL o x = 1 ↔ adRep n F x = 1 := by
    rw [← Units.val_inj, coe_adGL, ← toMatrix_adRep, Units.val_one,
      ← LinearMap.toMatrix_one (slBasis (F := F) o)]
    exact (LinearMap.toMatrix (slBasis (F := F) o) (slBasis o)).injective.eq_iff
  rw [hrep]
  constructor
  · intro h
    have hcomm : ∀ i j : n, i ≠ j → Commute (Matrix.single i j (1 : F)) x.val := by
      intro i j hij
      have h1 := congrArg (fun T : sl n F →ₗ[F] sl n F => (T ⟨Matrix.single i j 1,
        mem_sl_iff.2 (Matrix.trace_single_eq_of_ne _ _ _ hij)⟩).val) h
      simp only [coe_adRep_apply] at h1
      have h2 : x.val * Matrix.single i j 1 * (x⁻¹).val = Matrix.single i j 1 := h1
      have h3 : (x⁻¹).val * x.val = 1 := Units.inv_mul x
      calc Matrix.single i j 1 * x.val = x.val * Matrix.single i j 1 * (x⁻¹).val * x.val := by
            rw [h2]
        _ = x.val * Matrix.single i j 1 := by rw [Matrix.mul_assoc, h3, Matrix.mul_one]
    obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_single fun i j hij => hcomm i j hij
    exact ⟨c, by rw [← hc, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]⟩
  · rintro ⟨c, hc⟩
    refine LinearMap.ext fun Z => Subtype.ext ?_
    rw [coe_adRep_apply]
    have h3 : x.val * (x⁻¹).val = 1 := Units.mul_inv x
    change x.val * Z.val * (x⁻¹).val = Z.val
    rw [hc, Matrix.smul_mul, Matrix.one_mul]
    rw [hc, Matrix.smul_mul, Matrix.one_mul] at h3
    rw [Matrix.smul_mul, ← Matrix.mul_smul, h3, Matrix.mul_one]

variable (F) in
/-- `PGL_N(F) = Ad(SL_N(F))`, for an algebraically closed field `F`. -/
noncomputable def PGL (o : n) : Subgroup (GL (SlIndex o) F) := (adSL o).range

/-- The set of points of `End(sl_N)`, an affine space, given by a group of matrices. -/
def entrySet {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Subgroup (GL ι F)) : Set (ι × ι → F) :=
  (fun x : GL ι F => fun p => x.val p.1 p.2) '' H

/-- Algebraic subgroups of `PGL_N(F)`: the subgroups which are closed in `End(sl_N)`. -/
def IsAlgebraicSubgroupPGL (o : n) (H : Subgroup (GL (SlIndex o) F)) : Prop :=
  H ≤ PGL F o ∧ IsZariskiClosed (entrySet H)

/-- A *Steinberg endomorphism* of `PGL_N(F)`: an endomorphism given by polynomials in the matrix
entries, some power of which is a power `Fr^a`, `a ≥ 1`, of the Frobenius map. -/
def IsSteinberg (p : ℕ) (o : n) (σ : PGL F o →* PGL F o) : Prop :=
  (∃ f : SlIndex o × SlIndex o → MvPolynomial (SlIndex o × SlIndex o) F, ∀ (g : PGL F o) (a b),
    (σ g).1.val a b = eval (fun c => g.1.val c.1 c.2) (f (a, b))) ∧
  ∃ m a : ℕ, 1 ≤ m ∧ 1 ≤ a ∧ ∀ (g : PGL F o) (i j), (σ^[m] g).1.val i j = g.1.val i j ^ p ^ a

/-- The group of fixed points of an endomorphism of `PGL_N(F)`. -/
noncomputable def fixedPGL (o : n) (σ : PGL F o →* PGL F o) : Subgroup (GL (SlIndex o) F) :=
  (σ.eqLocus (MonoidHom.id _)).map (PGL F o).subtype

section Fixed

variable (τ : F →+* F)

/-- The matrices `x ∈ GL_N(F)` with `τ(x) = x`; `GL_N(q')` for `τ = Fr^e`, `q' = p ^ e`. -/
def glFixed : Subgroup (GL n F) where
  carrier := {x | x.val.map τ = x.val}
  one_mem' := Matrix.map_one _ (map_zero _) (map_one _)
  mul_mem' {x y} hx hy := by
    change (x.val * y.val).map τ = x.val * y.val
    rw [Matrix.map_mul, show x.val.map τ = x.val from hx, show y.val.map τ = y.val from hy]
  inv_mem' {x} hx := by
    change (x⁻¹).val.map τ = (x⁻¹).val
    have h1 : (x⁻¹).val.map τ * x.val = 1 := by
      conv_lhs => rw [← show x.val.map τ = x.val from hx]
      rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact (Units.inv_eq_of_mul_eq_one_left h1).symm

/-- The matrices `x ∈ GL_N(F)` with `τ(x) xᵀ = 1`; `GU_N(q')` for `τ = Fr^e`, `q' = p ^ e`. -/
def guFixed : Subgroup (GL n F) where
  carrier := {x | x.val.map τ * x.valᵀ = 1}
  one_mem' := by
    change (1 : Matrix n n F).map τ * (1 : Matrix n n F)ᵀ = 1
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_one, Matrix.mul_one]
  mul_mem' {x y} hx hy := by
    change (x.val * y.val).map τ * (x.val * y.val)ᵀ = 1
    change x.val.map τ * x.valᵀ = 1 at hx
    change y.val.map τ * y.valᵀ = 1 at hy
    rw [Matrix.map_mul, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (y.val.map τ),
      hy, Matrix.one_mul, hx]
  inv_mem' {x} hx := by
    change (x⁻¹).val.map τ * (x⁻¹).valᵀ = 1
    change x.val.map τ * x.valᵀ = 1 at hx
    have h2 : (x⁻¹).val.map τ * x.val.map τ = 1 := by
      rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    have h3 : x.valᵀ * (x⁻¹).valᵀ = 1 := by
      rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
    calc (x⁻¹).val.map τ * (x⁻¹).valᵀ
        = (x⁻¹).val.map τ * (x.val.map τ * x.valᵀ) * (x⁻¹).valᵀ := by rw [hx, Matrix.mul_one]
      _ = ((x⁻¹).val.map τ * x.val.map τ) * (x.valᵀ * (x⁻¹).valᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h2, h3, Matrix.one_mul]

/-- The matrices `g ∈ SL_N(F)` with `τ(g) = g`; `SL_N(q')` for `τ = Fr^e`, `q' = p ^ e`. -/
def slFixed : Subgroup (SpecialLinearGroup n F) := (glFixed τ).comap SpecialLinearGroup.toGL

variable {τ}

theorem mem_glFixed {x : GL n F} : x ∈ glFixed τ ↔ x.val.map τ = x.val := Iff.rfl

theorem mem_guFixed {x : GL n F} : x ∈ guFixed τ ↔ x.val.map τ * x.valᵀ = 1 := Iff.rfl

theorem mem_slFixed {g : SpecialLinearGroup n F} : g ∈ slFixed τ ↔ g.val.map τ = g.val := Iff.rfl

theorem unitary_eq_comap :
    SpecialLinearGroup.unitary τ = (guFixed (n := n) τ).comap SpecialLinearGroup.toGL := rfl

end Fixed

end Matrix
