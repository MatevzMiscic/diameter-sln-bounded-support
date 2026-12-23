import DiameterSLn.Paper.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.CompletePartialOrder
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Conjugates of an element of bounded support (§3)

Here `F` is an arbitrary field, `V` a finite-dimensional vector space, `h ∈ GL(V)` with
`h - 1 = ι π` factored through `F ^ s`, and `x i ∈ GL(V)` for `i` in a finite set `κ`
(the paper takes `κ = {1, …, k}`).

## Main definitions

* `RankFactorization θ s`: a factorization `θ = ι π` with `ι` injective and `π` surjective.
* `gramMatrix a b`: the matrix with blocks `b i ∘ a j`; for `a i = x i ι` and `b i = π (x i)⁻¹`
  it is the Gram matrix of the tuple `x`.

## Main results

* `gram_mul`, `gram_rank`: Lemma 3.1 (`lem:gram`).
* `gram_rank_add`, `gram_isUnit_iff`: Lemma 3.2 (`lem:gramrank`).
* `conj_apply_sumInc`, `gramUnit`: Lemma 3.3 (`lem:gramaction`).
* `gram_group`: Lemma 3.4 (`lem:gramgroup`).
-/

open Module

variable {F V κ : Type*} [Field F] [AddCommGroup V] [Module F V] {s : ℕ}

/-- A factorization `θ = ι π` of an endomorphism through `F ^ s`, with `ι` injective and `π`
surjective (§3.1). It exists if and only if `θ` has rank `s`. -/
structure RankFactorization (θ : End F V) (s : ℕ) where
  /-- The map `ι`. -/
  inc : (Fin s → F) →ₗ[F] V
  /-- The map `π`. -/
  proj : V →ₗ[F] (Fin s → F)
  inc_injective : Function.Injective inc
  proj_surjective : Function.Surjective proj
  inc_comp_proj : inc ∘ₗ proj = θ

theorem RankFactorization.nonempty_of_finrank [FiniteDimensional F V] (θ : End F V)
    (h : finrank F (LinearMap.range θ) = s) : Nonempty (RankFactorization θ s) := by
  let α : LinearMap.range θ ≃ₗ[F] (Fin s → F) := LinearEquiv.ofFinrankEq _ _ (by simp [h])
  exact ⟨⟨(LinearMap.range θ).subtype ∘ₗ α.symm, α ∘ₗ θ.rangeRestrict,
    (Submodule.subtype_injective _).comp α.symm.injective,
    α.surjective.comp θ.surjective_rangeRestrict, by ext; simp⟩⟩

section General

/-- The block matrix with blocks `b i ∘ a j`. -/
def gramMatrix (a : κ → (Fin s → F) →ₗ[F] V) (b : κ → V →ₗ[F] (Fin s → F)) :
    Matrix (κ × Fin s) (κ × Fin s) F :=
  Matrix.of fun p q => LinearMap.toMatrix' (b p.1 ∘ₗ a q.1) p.2 q.2

/-- The map `𝛑 : w ↦ (b i w)_i`. -/
def prodProj (b : κ → V →ₗ[F] (Fin s → F)) : V →ₗ[F] (κ × Fin s → F) :=
  LinearMap.pi fun p => LinearMap.proj p.2 ∘ₗ b p.1

@[simp]
theorem prodProj_apply (b : κ → V →ₗ[F] (Fin s → F)) (w : V) (p : κ × Fin s) :
    prodProj b w p = b p.1 w p.2 := rfl

theorem ker_prodProj (b : κ → V →ₗ[F] (Fin s → F)) :
    LinearMap.ker (prodProj b) = ⨅ i, LinearMap.ker (b i) := by
  ext w
  simp [prodProj, funext_iff, Prod.forall]

variable [Fintype κ]

/-- The map `𝛊 : (u i)_i ↦ ∑ i, a i (u i)`. -/
def sumInc (a : κ → (Fin s → F) →ₗ[F] V) : (κ × Fin s → F) →ₗ[F] V :=
  ∑ i, a i ∘ₗ LinearMap.funLeft F F (Prod.mk i)

theorem sumInc_apply (a : κ → (Fin s → F) →ₗ[F] V) (u : κ × Fin s → F) :
    sumInc a u = ∑ i, a i fun j => u (i, j) := by
  simp [sumInc, LinearMap.funLeft, Function.comp_def]

/-- `𝛊` on a vector supported in one block. -/
theorem sumInc_ite [DecidableEq κ] (a : κ → (Fin s → F) →ₗ[F] V) (i : κ) (w : Fin s → F) :
    (sumInc a fun p => if p.1 = i then w p.2 else 0) = a i w := by
  rw [sumInc_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have : (fun l => if j = i then w l else 0) = (0 : Fin s → F) := by ext; simp [hj]
    simpa [hj] using congrArg (a j) this
  · simp

theorem range_sumInc (a : κ → (Fin s → F) →ₗ[F] V) :
    LinearMap.range (sumInc a) = ⨆ i, LinearMap.range (a i) := by
  classical
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    rw [sumInc_apply]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.mem_iSup_of_mem i (LinearMap.mem_range_self _ _)
  · refine iSup_le fun i => ?_
    rintro _ ⟨w, rfl⟩
    exact ⟨_, sumInc_ite a i w⟩

theorem toLin'_gramMatrix [DecidableEq κ] (a : κ → (Fin s → F) →ₗ[F] V)
    (b : κ → V →ₗ[F] (Fin s → F)) :
    Matrix.toLin' (gramMatrix a b) = prodProj b ∘ₗ sumInc a := by
  refine LinearMap.pi_ext' fun ⟨j, l⟩ => LinearMap.ext_ring <| funext fun p => ?_
  have h : (Pi.single (j, l) (1 : F) : κ × Fin s → F) =
      fun p => if p.1 = j then (Pi.single l 1 : Fin s → F) p.2 else 0 := by
    ext ⟨i, l'⟩
    by_cases hi : i = j <;> simp [Pi.single_apply, hi]
  simp only [LinearMap.comp_apply, LinearMap.single_apply, Matrix.toLin'_apply,
    Matrix.mulVec_single_one]
  rw [h, sumInc_ite]
  simp [gramMatrix, LinearMap.toMatrix'_apply]

theorem rank_gramMatrix_add [FiniteDimensional F V] (a : κ → (Fin s → F) →ₗ[F] V)
    (b : κ → V →ₗ[F] (Fin s → F)) :
    (gramMatrix a b).rank + finrank F ((⨆ i, LinearMap.range (a i)) ⊓
      (⨅ i, LinearMap.ker (b i)) : Submodule F V) =
      finrank F (⨆ i, LinearMap.range (a i) : Submodule F V) := by
  classical
  rw [Matrix.rank, ← Matrix.toLin'_apply', toLin'_gramMatrix, LinearMap.range_comp, range_sumInc,
    ← ker_prodProj]
  generalize (⨆ i, LinearMap.range (a i) : Submodule F V) = U
  have h1 := LinearMap.finrank_range_add_finrank_ker ((prodProj b).domRestrict U)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h1
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  exact h1

theorem isUnit_gramMatrix_iff [DecidableEq κ] [FiniteDimensional F V]
    (a : κ → (Fin s → F) →ₗ[F] V) (b : κ → V →ₗ[F] (Fin s → F)) :
    IsUnit (gramMatrix a b) ↔
      IsCompl (⨆ i, LinearMap.range (a i)) (⨅ i, LinearMap.ker (b i)) ∧
        finrank F (⨆ i, LinearMap.range (a i) : Submodule F V) = Fintype.card κ * s := by
  have hrank := rank_gramMatrix_add a b
  have hcard : Fintype.card (κ × Fin s) = Fintype.card κ * s := by simp
  have hU : finrank F (⨆ i, LinearMap.range (a i) : Submodule F V) ≤ Fintype.card κ * s := by
    rw [← range_sumInc, ← hcard]
    simpa using LinearMap.finrank_range_le (sumInc a)
  have hiff : IsUnit (gramMatrix a b) ↔ (gramMatrix a b).rank = Fintype.card κ * s := by
    rw [← hcard]
    refine ⟨Matrix.rank_of_isUnit _, fun h => ?_⟩
    rw [← Matrix.isUnit_toLin'_iff, LinearMap.isUnit_iff_range_eq_top]
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [Matrix.toLin'_apply', ← Matrix.rank, h]
    simp
  rw [hiff]
  constructor
  · intro h
    have h0 : finrank F ((⨆ i, LinearMap.range (a i)) ⊓ (⨅ i, LinearMap.ker (b i)) :
        Submodule F V) = 0 := by omega
    have hd : finrank F (⨆ i, LinearMap.range (a i) : Submodule F V) = Fintype.card κ * s := by
      omega
    refine ⟨⟨disjoint_iff.2 (Submodule.finrank_eq_zero.1 h0), codisjoint_iff.2 ?_⟩, hd⟩
    refine Submodule.eq_top_of_finrank_eq ?_
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (⨆ i, LinearMap.range (a i))
      (⨅ i, LinearMap.ker (b i))
    have h2 := LinearMap.finrank_range_add_finrank_ker (prodProj b)
    have h4 : finrank F (LinearMap.range (prodProj b)) ≤ Fintype.card κ * s := by
      rw [← hcard]
      simpa using Submodule.finrank_le (LinearMap.range (prodProj b))
    have h5 := Submodule.finrank_le ((⨆ i, LinearMap.range (a i)) ⊔ (⨅ i, LinearMap.ker (b i)))
    rw [ker_prodProj] at h2
    omega
  · rintro ⟨hc, hd⟩
    rw [hc.inf_eq_bot, finrank_bot] at hrank
    omega

theorem rank_toMatrix'_comp [FiniteDimensional F V] {a a' : (Fin s → F) →ₗ[F] V}
    {b b' : V →ₗ[F] (Fin s → F)} (ha : Function.Injective a) (hb' : Function.Surjective b')
    (ha' : Function.Injective a') :
    (LinearMap.toMatrix' (b ∘ₗ a')).rank =
      finrank F (LinearMap.range ((a ∘ₗ b) ∘ₗ (a' ∘ₗ b'))) ∧
    (LinearMap.toMatrix' (b ∘ₗ a')).rank +
      finrank F (LinearMap.range (a' ∘ₗ b') ⊓ LinearMap.ker (a ∘ₗ b) : Submodule F V) = s := by
  have hr : (LinearMap.toMatrix' (b ∘ₗ a')).rank = finrank F (LinearMap.range (b ∘ₗ a')) := by
    rw [Matrix.rank, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  have hk : LinearMap.ker (a ∘ₗ b) = LinearMap.ker b :=
    LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 ha)
  have hrg : LinearMap.range (a' ∘ₗ b') = LinearMap.range a' :=
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hb')
  refine ⟨?_, ?_⟩
  · have h1 : LinearMap.range ((a ∘ₗ b) ∘ₗ (a' ∘ₗ b')) =
        (LinearMap.range (b ∘ₗ a')).map a := by
      rw [LinearMap.range_comp, hrg, LinearMap.range_comp, Submodule.map_comp]
    rw [hr, h1]
    exact (Submodule.equivMapOfInjective a ha _).finrank_eq
  · rw [hr, hk, hrg, LinearMap.range_comp]
    have h1 := LinearMap.finrank_range_add_finrank_ker (b.domRestrict (LinearMap.range a'))
    have h2 : finrank F (LinearMap.range a') = s := by
      rw [LinearMap.finrank_range_of_inj ha']; simp
    rw [LinearMap.range_domRestrict, h2, LinearMap.ker_domRestrict] at h1
    rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
    exact h1

end General

section Block

variable [DecidableEq κ]

/-- The block matrix with `m` in the diagonal block `(j, j)` and zero elsewhere. The matrices
`E_j` and `E_j'` of §3.6 are `blockSingle j 1` and `blockSingle j (1 + πι)⁻¹`. -/
def blockSingle {R : Type*} [Zero R] (j : κ) (m : Matrix (Fin s) (Fin s) R) :
    Matrix (κ × Fin s) (κ × Fin s) R :=
  Matrix.of fun p q => if p.1 = j ∧ q.1 = j then m p.2 q.2 else 0

theorem blockSingle_apply {R : Type*} [Zero R] (j : κ) (m : Matrix (Fin s) (Fin s) R)
    (p q : κ × Fin s) :
    blockSingle j m p q = if p.1 = j ∧ q.1 = j then m p.2 q.2 else 0 := rfl

theorem blockSingle_sub (j : κ) (m m' : Matrix (Fin s) (Fin s) F) :
    blockSingle j m - blockSingle j m' = blockSingle j (m - m') := by
  ext p q
  simp only [Matrix.sub_apply, blockSingle_apply]
  split_ifs <;> simp

variable [Fintype κ]

theorem blockSingle_mulVec (j : κ) (m : Matrix (Fin s) (Fin s) F) (w : κ × Fin s → F) :
    (blockSingle j m).mulVec w =
      fun p => if p.1 = j then m.mulVec (fun l => w (j, l)) p.2 else 0 := by
  ext p
  simp only [Matrix.mulVec, dotProduct, blockSingle_apply, Fintype.sum_prod_type]
  by_cases h : p.1 = j
  · rw [Finset.sum_eq_single j] <;> simp +contextual [h]
  · simp [h]

theorem blockSingle_mul_mul (j : κ) (m m' : Matrix (Fin s) (Fin s) F)
    (Γ : Matrix (κ × Fin s) (κ × Fin s) F) :
    blockSingle j m * Γ * blockSingle j m' =
      blockSingle j (m * Γ.submatrix (Prod.mk j) (Prod.mk j) * m') := by
  ext p q
  simp only [Matrix.mul_apply, blockSingle_apply, Fintype.sum_prod_type, Matrix.submatrix_apply]
  by_cases hp : p.1 = j <;> by_cases hq : q.1 = j <;>
    simp [hp, hq, Finset.sum_ite_irrel, Finset.sum_mul]

/-- **Lemma 3.3** (`lem:gramaction`), the inverse: if the `(j, j)` block of `Γ` is `c` and
`1 + c` is invertible, then `(1 + E_j Γ) (1 - E_j' Γ) = 1`. -/
theorem one_add_blockSingle_mul (j : κ) {c : Matrix (Fin s) (Fin s) F}
    {Γ : Matrix (κ × Fin s) (κ × Fin s) F} (hΓ : Γ.submatrix (Prod.mk j) (Prod.mk j) = c)
    (hc : IsUnit (1 + c)) :
    (1 + blockSingle j 1 * Γ) * (1 - blockSingle j (1 + c)⁻¹ * Γ) = 1 := by
  have hdet : IsUnit (1 + c).det := (Matrix.isUnit_iff_isUnit_det _).1 hc
  have h1 : c * (1 + c)⁻¹ = 1 - (1 + c)⁻¹ := by
    rw [eq_sub_iff_add_eq, ← add_one_mul, add_comm c, Matrix.mul_nonsing_inv _ hdet]
  have h2 : blockSingle j 1 * Γ * blockSingle j (1 + c)⁻¹ =
      blockSingle j 1 - blockSingle j (1 + c)⁻¹ := by
    rw [blockSingle_mul_mul, hΓ, one_mul, h1, blockSingle_sub]
  calc (1 + blockSingle j 1 * Γ) * (1 - blockSingle j (1 + c)⁻¹ * Γ)
      = 1 + blockSingle j 1 * Γ - blockSingle j (1 + c)⁻¹ * Γ
        - blockSingle j 1 * Γ * blockSingle j (1 + c)⁻¹ * Γ := by noncomm_ring
    _ = 1 := by rw [h2]; noncomm_ring

/-- The matrix `1 + E_j Γ` as an invertible matrix, with inverse `1 - E_j' Γ`. -/
noncomputable def blockUnit (j : κ) {c : Matrix (Fin s) (Fin s) F}
    {Γ : Matrix (κ × Fin s) (κ × Fin s) F}
    (hΓ : Γ.submatrix (Prod.mk j) (Prod.mk j) = c) (hc : IsUnit (1 + c)) :
    GL (κ × Fin s) F where
  val := 1 + blockSingle j 1 * Γ
  inv := 1 - blockSingle j (1 + c)⁻¹ * Γ
  val_inv := one_add_blockSingle_mul j hΓ hc
  inv_val := mul_eq_one_comm.1 (one_add_blockSingle_mul j hΓ hc)

theorem one_add_comp_sumInc (a : κ → (Fin s → F) →ₗ[F] V) (b : κ → V →ₗ[F] (Fin s → F))
    (j : κ) :
    (1 + a j ∘ₗ b j : End F V) ∘ₗ sumInc a =
      sumInc a ∘ₗ Matrix.toLin' (1 + blockSingle j 1 * gramMatrix a b) := by
  refine LinearMap.ext fun u => ?_
  have h : (gramMatrix a b).mulVec u = prodProj b (sumInc a u) := by
    rw [← Matrix.toLin'_apply, toLin'_gramMatrix]; rfl
  simp only [LinearMap.comp_apply, Matrix.toLin'_apply, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec, h, blockSingle_mulVec, map_add, LinearMap.add_apply, End.one_apply,
    prodProj_apply]
  rw [sumInc_ite]

end Block

section Conjugates

variable {h : LinearMap.GeneralLinearGroup F V} (φ : RankFactorization ((h : End F V) - 1) s)
  (x : κ → LinearMap.GeneralLinearGroup F V)

/-- `1 + πι` is invertible, since `1 + ιπ = h` is. -/
theorem RankFactorization.isUnit_one_add :
    IsUnit (1 + LinearMap.toMatrix' (φ.proj ∘ₗ φ.inc)) := by
  have hh : (1 : End F V) + φ.inc ∘ₗ φ.proj = h := by rw [φ.inc_comp_proj]; abel
  rw [← Matrix.isUnit_toLin'_iff, LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  have h1 : (h : End F V) (φ.inc u) = 0 := by
    have h3 := congrArg φ.inc hu
    exact (LinearMap.congr_fun hh (φ.inc u)).symm.trans (by simpa using h3)
  have h2 : φ.inc u = 0 := by
    have := congrArg ((h⁻¹ : LinearMap.GeneralLinearGroup F V) : End F V) h1
    rwa [← End.mul_apply, Units.inv_mul, End.one_apply, map_zero] at this
  exact φ.inc_injective (by rw [h2, map_zero])

/-- `ι_i = x_i ι`, the first component of `x_i · v`. -/
def conjInc (i : κ) : (Fin s → F) →ₗ[F] V := (x i : End F V) ∘ₗ φ.inc

/-- `π_i = π x_i⁻¹`, the second component of `x_i · v`. -/
def conjProj (i : κ) : V →ₗ[F] (Fin s → F) :=
  φ.proj ∘ₗ (((x i)⁻¹ : LinearMap.GeneralLinearGroup F V) : End F V)

/-- The Gram matrix of the tuple `x` (§3.3), with blocks `Γ_ij = π_i ι_j`. -/
def gram : Matrix (κ × Fin s) (κ × Fin s) F := gramMatrix (conjInc φ x) (conjProj φ x)

theorem conjInc_injective (i : κ) : Function.Injective (conjInc φ x i) :=
  ((End.isUnit_iff _).1 (x i).isUnit).1.comp φ.inc_injective

theorem conjProj_surjective (i : κ) : Function.Surjective (conjProj φ x i) :=
  φ.proj_surjective.comp ((End.isUnit_iff _).1 ((x i)⁻¹).isUnit).2

/-- `θ_i = x_i θ x_i⁻¹ = ι_i π_i`. -/
theorem conjInc_comp_conjProj (i : κ) :
    conjInc φ x i ∘ₗ conjProj φ x i = ((x i * h * (x i)⁻¹ : LinearMap.GeneralLinearGroup F V) :
      End F V) - 1 := by
  have : conjInc φ x i ∘ₗ conjProj φ x i = (x i : End F V) * (φ.inc ∘ₗ φ.proj) *
      (((x i)⁻¹ : LinearMap.GeneralLinearGroup F V) : End F V) := rfl
  rw [this, φ.inc_comp_proj, mul_sub, sub_mul, mul_one, Units.mul_inv]
  simp

/-- The diagonal blocks of the Gram matrix are `πι`. -/
theorem gram_submatrix_diag (j : κ) :
    (gram φ x).submatrix (Prod.mk j) (Prod.mk j) = LinearMap.toMatrix' (φ.proj ∘ₗ φ.inc) := by
  have : conjProj φ x j ∘ₗ conjInc φ x j = φ.proj ∘ₗ φ.inc := by
    refine LinearMap.ext fun u => ?_
    change φ.proj ((((x j)⁻¹ : LinearMap.GeneralLinearGroup F V) : End F V)
      ((x j : End F V) (φ.inc u))) = _
    rw [← End.mul_apply, Units.inv_mul]
    rfl
  change LinearMap.toMatrix' (conjProj φ x j ∘ₗ conjInc φ x j) = _
  rw [this]

/-- **Lemma 3.1** (`lem:gram`), first part: `θ_i θ_j = ι_i Γ_ij π_j`. -/
theorem gram_mul (i j : κ) :
    (((x i * h * (x i)⁻¹ : LinearMap.GeneralLinearGroup F V) : End F V) - 1) *
      (((x j * h * (x j)⁻¹ : LinearMap.GeneralLinearGroup F V) : End F V) - 1) =
    conjInc φ x i ∘ₗ Matrix.toLin' ((gram φ x).submatrix (Prod.mk i) (Prod.mk j)) ∘ₗ
      conjProj φ x j := by
  have : (gram φ x).submatrix (Prod.mk i) (Prod.mk j) =
      LinearMap.toMatrix' (conjProj φ x i ∘ₗ conjInc φ x j) := rfl
  rw [this, Matrix.toLin'_toMatrix', ← conjInc_comp_conjProj φ x i,
    ← conjInc_comp_conjProj φ x j]
  rfl

/-- **Lemma 3.1** (`lem:gram`), second part:
`rank Γ_ij = rank (θ_i θ_j) = s - dim (im θ_j ∩ ker θ_i)`. -/
theorem gram_rank [FiniteDimensional F V] (i j : κ) :
    ((gram φ x).submatrix (Prod.mk i) (Prod.mk j)).rank =
      finrank F (LinearMap.range
        ((((x i * h * (x i)⁻¹ : LinearMap.GeneralLinearGroup F V) : End F V) - 1) *
          (((x j * h * (x j)⁻¹ : LinearMap.GeneralLinearGroup F V) : End F V) - 1))) ∧
    ((gram φ x).submatrix (Prod.mk i) (Prod.mk j)).rank +
      finrank F (LinearMap.range
          (((x j * h * (x j)⁻¹ : LinearMap.GeneralLinearGroup F V) : End F V) - 1) ⊓
        LinearMap.ker (((x i * h * (x i)⁻¹ : LinearMap.GeneralLinearGroup F V) : End F V) - 1) :
          Submodule F V) = s := by
  have key := rank_toMatrix'_comp (b := conjProj φ x i) (conjInc_injective φ x i)
    (conjProj_surjective φ x j) (conjInc_injective φ x j)
  rw [conjInc_comp_conjProj φ x i, conjInc_comp_conjProj φ x j, ← End.mul_eq_comp] at key
  exact key

/-- **Lemma 3.1** (`lem:gram`), last part: `Γ_ij = 0` if and only if `im θ_j ≤ ker θ_i`. -/
theorem gram_eq_zero_iff (i j : κ) :
    (gram φ x).submatrix (Prod.mk i) (Prod.mk j) = 0 ↔
      LinearMap.range (((x j * h * (x j)⁻¹ : LinearMap.GeneralLinearGroup F V) : End F V) - 1) ≤
        LinearMap.ker (((x i * h * (x i)⁻¹ : LinearMap.GeneralLinearGroup F V) : End F V) - 1) := by
  have h0 : (gram φ x).submatrix (Prod.mk i) (Prod.mk j) =
      LinearMap.toMatrix' (conjProj φ x i ∘ₗ conjInc φ x j) := rfl
  rw [h0, LinearEquiv.map_eq_zero_iff, ← conjInc_comp_conjProj φ x i,
    ← conjInc_comp_conjProj φ x j,
    LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 (conjInc_injective φ x i)),
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (conjProj_surjective φ x j)),
    LinearMap.range_le_ker_iff]

/-- The span `U = im θ_1 + ⋯ + im θ_k` of the images of the conjugates (§3.5), the *block* of the
tuple in block position. -/
def gramBlock (h : LinearMap.GeneralLinearGroup F V)
    (x : κ → LinearMap.GeneralLinearGroup F V) : Submodule F V :=
  ⨆ i, LinearMap.range (((x i * h * (x i)⁻¹ : LinearMap.GeneralLinearGroup F V) : End F V) - 1)

/-- The common kernel `W = ker θ_1 ∩ ⋯ ∩ ker θ_k` of the conjugates (§3.5), the *co-block* of the
tuple in block position. -/
def gramCoblock (h : LinearMap.GeneralLinearGroup F V)
    (x : κ → LinearMap.GeneralLinearGroup F V) : Submodule F V :=
  ⨅ i, LinearMap.ker (((x i * h * (x i)⁻¹ : LinearMap.GeneralLinearGroup F V) : End F V) - 1)

/-- The tuple of conjugates `x i * h * (x i)⁻¹` is in *block position* (§3.5): `V = U ⊕ W`. -/
def IsBlockPosition (h : LinearMap.GeneralLinearGroup F V)
    (x : κ → LinearMap.GeneralLinearGroup F V) : Prop :=
  IsCompl (gramBlock h x) (gramCoblock h x)

theorem gramBlock_eq : gramBlock h x = ⨆ i, LinearMap.range (conjInc φ x i) := by
  simp only [gramBlock, ← conjInc_comp_conjProj φ]
  exact iSup_congr fun i =>
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (conjProj_surjective φ x i))

theorem gramCoblock_eq : gramCoblock h x = ⨅ i, LinearMap.ker (conjProj φ x i) := by
  simp only [gramCoblock, ← conjInc_comp_conjProj φ]
  exact iInf_congr fun i =>
    LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 (conjInc_injective φ x i))

variable [Fintype κ]

/-- **Lemma 3.2** (`lem:gramrank`), first part: `rank Γ = dim U - dim (U ∩ W)`. -/
theorem gram_rank_add [FiniteDimensional F V] :
    (gram φ x).rank + finrank F (gramBlock h x ⊓ gramCoblock h x : Submodule F V) =
      finrank F (gramBlock h x) := by
  rw [gramBlock_eq φ, gramCoblock_eq φ]
  exact rank_gramMatrix_add _ _

/-- **Lemma 3.2** (`lem:gramrank`), second part: `Γ` is invertible if and only if the tuple is in
block position with a block of dimension `k s`. -/
theorem gram_isUnit_iff [DecidableEq κ] [FiniteDimensional F V] :
    IsUnit (gram φ x) ↔
      IsBlockPosition h x ∧ finrank F (gramBlock h x) = Fintype.card κ * s := by
  rw [IsBlockPosition, gramBlock_eq φ, gramCoblock_eq φ]
  exact isUnit_gramMatrix_iff _ _

variable [DecidableEq κ]

/-- The matrix `1 + E_j Γ` as an element of `GL`; its inverse is `1 - E_j' Γ`
(**Lemma 3.3**, `lem:gramaction`). -/
noncomputable def gramUnit (j : κ) : GL (κ × Fin s) F :=
  blockUnit j (gram_submatrix_diag φ x j) φ.isUnit_one_add

/-- The matrix of `gramUnit`: `1 + E_j Γ`. -/
theorem coe_gramUnit (j : κ) :
    (gramUnit φ x j : Matrix (κ × Fin s) (κ × Fin s) F) = 1 + blockSingle j 1 * gram φ x := rfl

/-- The inverse of `gramUnit`: `1 - E_j (1 + π ι)⁻¹ Γ`. -/
theorem coe_gramUnit_inv (j : κ) :
    ((gramUnit φ x j)⁻¹ : GL (κ × Fin s) F).val =
      1 - blockSingle j (1 + LinearMap.toMatrix' (φ.proj ∘ₗ φ.inc))⁻¹ * gram φ x := rfl

/-- **Lemma 3.3** (`lem:gramaction`): `h_j 𝛊 = 𝛊 (1 + E_j Γ)`. -/
theorem conj_comp_sumInc (j : κ) :
    ((x j * h * (x j)⁻¹ : LinearMap.GeneralLinearGroup F V) : End F V) ∘ₗ
        sumInc (conjInc φ x) =
      sumInc (conjInc φ x) ∘ₗ Matrix.toLin' (gramUnit φ x j).val := by
  have h1 : ((x j * h * (x j)⁻¹ : LinearMap.GeneralLinearGroup F V) : End F V) =
      1 + conjInc φ x j ∘ₗ conjProj φ x j := by
    rw [conjInc_comp_conjProj]; abel
  rw [h1, coe_gramUnit]
  exact one_add_comp_sumInc _ _ j

theorem conj_apply_sumInc (j : κ) (u : κ × Fin s → F) :
    ((x j * h * (x j)⁻¹ : LinearMap.GeneralLinearGroup F V) : End F V)
        (sumInc (conjInc φ x) u) =
      sumInc (conjInc φ x) ((gramUnit φ x j).val.mulVec u) :=
  LinearMap.congr_fun (conj_comp_sumInc φ x j) u

end Conjugates

section Group

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The pairs `(g, M)` such that `g` acts on the image of `f` by the matrix `M` and fixes `W`
pointwise. -/
def actingPairs (f : (n → F) →ₗ[F] V) (W : Submodule F V) :
    Subgroup (LinearMap.GeneralLinearGroup F V × GL n F) where
  carrier := {p | (∀ u, (p.1 : End F V) (f u) = f (p.2.val.mulVec u)) ∧
    ∀ w ∈ W, (p.1 : End F V) w = w}
  mul_mem' {p q} hp hq := by
    refine ⟨fun u => ?_, fun w hw => ?_⟩
    · simp [End.mul_apply, hq.1 u, hp.1, Matrix.mulVec_mulVec]
    · simp [End.mul_apply, hq.2 w hw, hp.2 w hw]
  one_mem' := by simp
  inv_mem' {p} hp := by
    have hinv : ∀ w, ((p.1⁻¹ : LinearMap.GeneralLinearGroup F V) : End F V)
        ((p.1 : End F V) w) = w := fun w => by
      rw [← End.mul_apply, Units.inv_mul, End.one_apply]
    refine ⟨fun u => ?_, fun w hw => ?_⟩
    · have := hp.1 ((p.2⁻¹ : GL n F).val.mulVec u)
      rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] at this
      rw [← this]
      exact hinv _
    · have := hinv w
      rwa [hp.2 w hw] at this

/-- If each `g j` acts on the image of the injective map `f` by the matrix `M j` and fixes a
complement `W` pointwise, then the groups generated by the `g j` and by the `M j` are
isomorphic, compatibly with the actions. -/
theorem exists_mulEquiv_closure {J : Type*} {f : (n → F) →ₗ[F] V} (hf : Function.Injective f)
    {W : Submodule F V} (hW : LinearMap.range f ⊔ W = ⊤)
    (g : J → LinearMap.GeneralLinearGroup F V) (M : J → GL n F)
    (hg : ∀ j, (g j, M j) ∈ actingPairs f W) :
    ∃ e : Subgroup.closure (Set.range g) ≃* Subgroup.closure (Set.range M),
      (∀ j, (e ⟨g j, Subgroup.subset_closure ⟨j, rfl⟩⟩ : GL n F) = M j) ∧
      ∀ k : Subgroup.closure (Set.range g), (k.1, (e k).1) ∈ actingPairs f W := by
  set P : Subgroup (LinearMap.GeneralLinearGroup F V × GL n F) :=
    Subgroup.closure (Set.range fun j => (g j, M j)) with hP
  have hPT : P ≤ actingPairs f W := (Subgroup.closure_le _).2 (by rintro _ ⟨j, rfl⟩; exact hg j)
  have h1 : P.map (MonoidHom.fst _ _) = Subgroup.closure (Set.range g) := by
    rw [hP, MonoidHom.map_closure, ← Set.range_comp]; rfl
  have h2 : P.map (MonoidHom.snd _ _) = Subgroup.closure (Set.range M) := by
    rw [hP, MonoidHom.map_closure, ← Set.range_comp]; rfl
  have inj1 : Function.Injective ((MonoidHom.fst _ _).subgroupMap P) := by
    rw [injective_iff_map_eq_one]
    rintro ⟨⟨a, b⟩, hab⟩ h
    obtain rfl : a = 1 := congrArg Subtype.val h
    have hb : b = 1 := by
      refine Units.ext (Matrix.toLin'.injective (LinearMap.ext fun u => hf ?_))
      simpa using ((hPT hab).1 u).symm
    subst hb
    rfl
  have inj2 : Function.Injective ((MonoidHom.snd _ _).subgroupMap P) := by
    rw [injective_iff_map_eq_one]
    rintro ⟨⟨a, b⟩, hab⟩ h
    obtain rfl : b = 1 := congrArg Subtype.val h
    have ha : a = 1 := by
      refine Units.ext (LinearMap.ext fun w => ?_)
      obtain ⟨_, ⟨u, rfl⟩, w', hw', rfl⟩ := Submodule.mem_sup.1 (hW ▸ Submodule.mem_top (x := w))
      rw [map_add, (hPT hab).2 w' hw']
      simpa using (hPT hab).1 u
    subst ha
    rfl
  let e1 : P ≃* Subgroup.closure (Set.range g) :=
    (MulEquiv.ofBijective _ ⟨inj1, (MonoidHom.fst _ _).subgroupMap_surjective P⟩).trans
      (MulEquiv.subgroupCongr h1)
  let e2 : P ≃* Subgroup.closure (Set.range M) :=
    (MulEquiv.ofBijective _ ⟨inj2, (MonoidHom.snd _ _).subgroupMap_surjective P⟩).trans
      (MulEquiv.subgroupCongr h2)
  have he1 : ∀ p : P, (e1 p : LinearMap.GeneralLinearGroup F V) = p.1.1 := fun _ => rfl
  have he2 : ∀ p : P, (e2 p : GL n F) = p.1.2 := fun _ => rfl
  refine ⟨e1.symm.trans e2, fun j => ?_, fun k => ?_⟩
  · have : e1.symm ⟨g j, Subgroup.subset_closure ⟨j, rfl⟩⟩ =
        ⟨(g j, M j), Subgroup.subset_closure ⟨j, rfl⟩⟩ := by
      rw [MulEquiv.symm_apply_eq]
      exact Subtype.ext (he1 ⟨(g j, M j), Subgroup.subset_closure ⟨j, rfl⟩⟩).symm
    rw [MulEquiv.trans_apply, this, he2]
  · have hk : (e1 (e1.symm k) : LinearMap.GeneralLinearGroup F V) = k := by
      rw [MulEquiv.apply_symm_apply]
    rw [he1] at hk
    rw [MulEquiv.trans_apply, he2, ← hk]
    exact hPT (e1.symm k).2

variable [Fintype κ] [DecidableEq κ] [FiniteDimensional F V]
  {h : LinearMap.GeneralLinearGroup F V} (φ : RankFactorization ((h : End F V) - 1) s)
  (x : κ → LinearMap.GeneralLinearGroup F V)

/-- **Lemma 3.4** (`lem:gramgroup`). Suppose that the Gram matrix `Γ` of `x` is invertible. Then
`𝛊` is an isomorphism of `F ^ (k s)` onto the block `U`; each conjugate `h_j` acts on `U` by the
matrix `1 + E_j Γ` (in particular it preserves `U`) and fixes the co-block `W` pointwise; and the
group generated by the `h_j` is isomorphic to the group generated by the matrices `1 + E_j Γ`,
by an isomorphism taking each element to the matrix of its restriction to `U`. -/
theorem gram_group (hΓ : IsUnit (gram φ x)) :
    Function.Injective (sumInc (conjInc φ x)) ∧
    LinearMap.range (sumInc (conjInc φ x)) = gramBlock h x ∧
    (∀ j, (x j * h * (x j)⁻¹, gramUnit φ x j) ∈
      actingPairs (sumInc (conjInc φ x)) (gramCoblock h x)) ∧
    ∃ e : Subgroup.closure (Set.range fun j => x j * h * (x j)⁻¹) ≃*
        Subgroup.closure (Set.range (gramUnit φ x)),
      (∀ j, (e ⟨x j * h * (x j)⁻¹, Subgroup.subset_closure ⟨j, rfl⟩⟩ : GL (κ × Fin s) F) =
        gramUnit φ x j) ∧
      ∀ k, (k.1, (e k).1) ∈ actingPairs (sumInc (conjInc φ x)) (gramCoblock h x) := by
  have hinj : Function.Injective (sumInc (conjInc φ x)) := by
    have hu := (Matrix.isUnit_toLin'_iff (M := gram φ x)).2 hΓ
    rw [gram, toLin'_gramMatrix] at hu
    exact Function.Injective.of_comp (f := prodProj (conjProj φ x)) ((End.isUnit_iff _).1 hu).1
  have hrange : LinearMap.range (sumInc (conjInc φ x)) = gramBlock h x := by
    rw [range_sumInc, gramBlock_eq φ]
  have hmem : ∀ j, (x j * h * (x j)⁻¹, gramUnit φ x j) ∈
      actingPairs (sumInc (conjInc φ x)) (gramCoblock h x) := fun j => by
    refine ⟨conj_apply_sumInc φ x j, fun w hw => ?_⟩
    have := (Submodule.mem_iInf _).1 hw j
    rwa [LinearMap.mem_ker, LinearMap.sub_apply, End.one_apply, sub_eq_zero] at this
  refine ⟨hinj, hrange, hmem, exists_mulEquiv_closure hinj ?_ _ _ hmem⟩
  rw [hrange]
  exact ((gram_isUnit_iff φ x).1 hΓ).1.sup_eq_top

end Group

section Module

variable (F V s) in
/-- The `GL(V)`-module `M = Hom(F ^ s, V) × Hom(V, F ^ s)` with `x • (a, b) = (x a, b x⁻¹)`
(§3.2). -/
def conjRep : Representation F (LinearMap.GeneralLinearGroup F V)
    (((Fin s → F) →ₗ[F] V) × (V →ₗ[F] (Fin s → F))) where
  toFun x :=
    { toFun p := ((x : End F V) ∘ₗ p.1,
        p.2 ∘ₗ ((x⁻¹ : LinearMap.GeneralLinearGroup F V) : End F V))
      map_add' p p' := by simp [LinearMap.comp_add, LinearMap.add_comp]
      map_smul' c p := by simp [LinearMap.comp_smul, LinearMap.smul_comp] }
  map_one' := by
    ext <;> simp
  map_mul' x y := by
    ext <;> simp

theorem conjRep_apply (x : LinearMap.GeneralLinearGroup F V)
    (p : ((Fin s → F) →ₗ[F] V) × (V →ₗ[F] (Fin s → F))) :
    conjRep F V s x p = ((x : End F V) ∘ₗ p.1,
      p.2 ∘ₗ ((x⁻¹ : LinearMap.GeneralLinearGroup F V) : End F V)) := rfl

variable (n : Type*) [Fintype n] [DecidableEq n]

variable (F s) in
/-- The basis of `M` for `V = F ^ n` given by the matrix entries of the two components. -/
noncomputable def conjBasis : Basis ((n × Fin s) ⊕ (Fin s × n)) F
    (((Fin s → F) →ₗ[F] (n → F)) × ((n → F) →ₗ[F] (Fin s → F))) :=
  ((Matrix.stdBasis F n (Fin s)).map LinearMap.toMatrix'.symm).prod
    ((Matrix.stdBasis F (Fin s) n).map LinearMap.toMatrix'.symm)

variable {n}

theorem conjBasis_repr_inl (p : ((Fin s → F) →ₗ[F] (n → F)) × ((n → F) →ₗ[F] (Fin s → F)))
    (i : n × Fin s) :
    (conjBasis F s n).repr p (Sum.inl i) = LinearMap.toMatrix' p.1 i.1 i.2 := by
  simp [conjBasis, Matrix.stdBasis]

theorem conjBasis_repr_inr (p : ((Fin s → F) →ₗ[F] (n → F)) × ((n → F) →ₗ[F] (Fin s → F)))
    (i : Fin s × n) :
    (conjBasis F s n).repr p (Sum.inr i) = LinearMap.toMatrix' p.2 i.1 i.2 := by
  simp [conjBasis, Matrix.stdBasis]

/-- `dim M = 2 n s`. -/
theorem finrank_conjModule [FiniteDimensional F V] :
    finrank F (((Fin s → F) →ₗ[F] V) × (V →ₗ[F] (Fin s → F))) = 2 * finrank F V * s := by
  simp only [Module.finrank_prod, Module.finrank_linearMap, Module.finrank_fin_fun]
  ring

/-- The map `SL_n(F) → GL(F ^ n)`. -/
def toGLin : Matrix.SpecialLinearGroup n F →* LinearMap.GeneralLinearGroup F (n → F) :=
  Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp Matrix.SpecialLinearGroup.toGL

theorem coe_toGLin (x : Matrix.SpecialLinearGroup n F) :
    (toGLin x : End F (n → F)) = Matrix.toLin' x.val := rfl

end Module
