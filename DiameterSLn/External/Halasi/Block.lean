import DiameterSLn.Paper.Eigenspace
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Halasi: root sets, the block lemma and the span lemma

Throughout `F` is a field, `n` a finite index type, and a transvection is written `tvm c u φ = 1 + c
• u φᵀ` with `φ ⬝ᵥ u = 0` (`tvm`, `tvmSL` of `Paper/Eigenspace.lean`); so for `s = tvmSL h 1` we
have `N_s = s - 1 = u φᵀ` and `1 + c N_s = tvmSL h c`.

## Statements

**(1) Root sets.**
* `tvmSL_mul : tvmSL h a * tvmSL h b = tvmSL h (a + b)`.
* `rootSet A h ℓ = {c | tvmSL h c ∈ A ^ ℓ}`.
* `rootSet_add_subset : rootSet A h ℓ + rootSet A h ℓ' ⊆ rootSet A h (ℓ + ℓ')`, and
  `sum_mem_rootSet` (finite sums, lengths add), `rootSet_mono` (for `1 ∈ A`), `zero_mem_rootSet`.
* `isTransvection_iff`: `g ∈ SL_n(F)` is a transvection (support `1`) iff
  `g = 1 + u φᵀ` with `u ≠ 0`, `φ ≠ 0`, `φ ⬝ᵥ u = 0`.

**(2) Lemma 10.2 (block lemma).** Let `s = 1 + u_s φ_sᵀ`, `b = 1 + u_b φ_bᵀ` be transvections with
`φ_s(u_b) ≠ 0 ≠ φ_b(u_s)`, i.e. `β = tr(N_b N_s) = φ_s(u_b) φ_b(u_s) ≠ 0` (`trace_N_mul_N`).
Put `e₁ = u_s`, `e₂ = u_b / φ_s(u_b)` (the columns of `blockE`) and `e₁* = φ_b / φ_b(u_s)`,
`e₂* = φ_s` (the rows of `blockP`); then `blockP * blockE = 1`.
* `blockHom E P hPE : SL_2(F) →* SL_n(F)`, `M ↦ 1 + E (M - 1) P`, for any `E : n × 2`,
  `P : 2 × n` with `P E = 1`; it is injective (`blockHom_injective`), satisfies
  `blockHom M * E = E * M` (the plane `range E` is preserved, with matrix `M` in the basis `E`),
  fixes every `w` with `P w = 0` (the complement), and `v = E (P v) + (v - E (P v))` with
  `P (v - E (P v)) = 0` (`V = plane ⊕ complement`).
* For the block of `(s, b)` (`sbHom`):
  `sbHom (E12 c) = tvmSL h_s c` for **every** `c` (so `1 + c N_s` is `E_12(c)`, for every partner
  `b`), `sbHom (E21 β) = tvmSL h_b 1 = b`; the complement `ker φ_s ∩ ker φ_b` is fixed pointwise.
* `exists_blockHom` (the packaged form, for the Dickson file): for transvections `s, b ∈ SL_n(F)`
  with `β = tr(N_b N_s) ≠ 0` (`N_g = Nmat g = g - 1`) there is an injective
  `ι : SL_2(F) →* SL_n(F)` with `ι (E21 β) = b`, `ι (E12 c) = 1 + c • N_s` for all `c`, and
  `ι M w = w` whenever `N_s w = N_b w = 0`.
* `image_pow_subset`: if `f '' B ⊆ A ^ ℓ` then `f '' (B ^ m) ⊆ A ^ (ℓ * m)` (word lengths transfer
  along `sbHom`).

**(3) Lemma 10.1 (span lemma) and its instances.** `G` a group, `X ⊆ G` with
`Submonoid.closure X = ⊤` (e.g. `X⁻¹ = X` and `X` generates: `submonoid_closure_eq_top`).
`conjSet X k = C_k = {g x g⁻¹ : x ∈ X, g ∈ (insert 1 X) ^ k}`; `conjSet_subset_pow`:
`C_k ⊆ (insert 1 X) ^ (2k+1)` if `X⁻¹ = X`.
* `span_conjSet_eq` (Lemma 10.1): `E` a finite-dimensional `k₀`-space, `ρ : G → (E →ₗ[k₀] E)` any
  map and `θ : G → E` with `θ (g c g⁻¹) = ρ g (θ c)` for all `g, c`. Then for `k ≥ dim E`,
  `span (θ '' C_k) = span (θ '' {g x g⁻¹ : g ∈ G, x ∈ X})`.
  (`ρ` need not be a homomorphism.) `exists_conjSet_ne_zero`: if a `k₀`-linear `λ` has
  `λ (θ (g x g⁻¹)) ≠ 0` for some `g ∈ G`, `x ∈ X`, then `λ (θ c) ≠ 0` for some `c ∈ C_{dim E}`.
* Instance (L) (`exists_basis_weights`): `n ≥ 3`, `k₀ ⊆ F` (`[Algebra k₀ F]`, `F` finite over
  `k₀`), `s = 1 + u φᵀ ∈ X` a transvection. There is a set `S ⊆ F` which is a `k₀`-basis of `F`
  (linearly independent, spanning), each element of which is `tr(N_b N_s)` for some
  `b ∈ C_D`, `D = |n|² · [F : k₀]`. Realisability (`exists_conj_trace_eq`): every `c ∈ F` is
  `tr(N_{g s g⁻¹} N_s)` for some `g ∈ SL_n(F)`.
* Instance (V) (`exists_conjSet_poly_ne_zero`): for a polynomial `P` with `natDegree P ≤ d` and an
  `F`-linear form `β` on matrices, if `P(β(N_{g x g⁻¹})) ≠ 0` for some `g ∈ SL_n(F)`, `x ∈ X`, then
  `P(β(N_c)) ≠ 0` for some `c ∈ C_D`, `D = (|n|² + 1) ^ d`. (d)`; both are polynomial in `n` for
  fixed `d`. More generally `exists_conjSet_prod_ne_zero` handles any product of `d` affine forms in
  the entries of `N`.)
-/

open Matrix Matrix.SpecialLinearGroup Module
open scoped Pointwise

namespace Cited.Halasi

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

/-! ### (1) Root elements and root sets -/

section Root

theorem tvmSL_mul {u f : n → F} (hfu : f ⬝ᵥ u = 0) (a b : F) :
    tvmSL hfu a * tvmSL hfu b = tvmSL hfu (a + b) :=
  Subtype.ext (tvm_mul_tvm hfu a b)

theorem tvmSL_zero {u f : n → F} (hfu : f ⬝ᵥ u = 0) : tvmSL hfu 0 = 1 :=
  Subtype.ext (by simp [tvmSL, tvm])

theorem tvmSL_coe {u f : n → F} (hfu : f ⬝ᵥ u = 0) (c : F) :
    ((tvmSL hfu c : SpecialLinearGroup n F) : Matrix n n F) = 1 + c • vecMulVec u f := rfl

/-- `R_s(ℓ)`: the coefficients `c` with `1 + c N_s ∈ A ^ ℓ`, where `N_s = u φᵀ`. -/
def rootSet (A : Set (SpecialLinearGroup n F)) {u f : n → F} (hfu : f ⬝ᵥ u = 0) (ℓ : ℕ) :
    Set F :=
  {c | tvmSL hfu c ∈ A ^ ℓ}

variable {A : Set (SpecialLinearGroup n F)} {u f : n → F} {hfu : f ⬝ᵥ u = 0}

theorem zero_mem_rootSet : (0 : F) ∈ rootSet A hfu 0 := by
  simp [rootSet, tvmSL_zero]

/-- `R_s(ℓ) + R_s(ℓ') ⊆ R_s(ℓ + ℓ')`. -/
theorem rootSet_add_subset (ℓ ℓ' : ℕ) :
    rootSet A hfu ℓ + rootSet A hfu ℓ' ⊆ rootSet A hfu (ℓ + ℓ') := by
  rintro _ ⟨a, ha, b, hb, rfl⟩
  change tvmSL hfu (a + b) ∈ A ^ (ℓ + ℓ')
  rw [← tvmSL_mul, pow_add]
  exact Set.mul_mem_mul ha hb

theorem add_mem_rootSet {a b : F} {ℓ ℓ' : ℕ} (ha : a ∈ rootSet A hfu ℓ)
    (hb : b ∈ rootSet A hfu ℓ') : a + b ∈ rootSet A hfu (ℓ + ℓ') :=
  rootSet_add_subset ℓ ℓ' ⟨a, ha, b, hb, rfl⟩

/-- Finite sums: lengths add (step (C) of Prop 10.4). -/
theorem sum_mem_rootSet {ι : Type*} (s : Finset ι) (c : ι → F) (ℓ : ι → ℕ)
    (h : ∀ i ∈ s, c i ∈ rootSet A hfu (ℓ i)) :
    ∑ i ∈ s, c i ∈ rootSet A hfu (∑ i ∈ s, ℓ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_rootSet
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact add_mem_rootSet (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem rootSet_mono (h1 : (1 : SpecialLinearGroup n F) ∈ A) {ℓ ℓ' : ℕ} (hℓ : ℓ ≤ ℓ') :
    rootSet A hfu ℓ ⊆ rootSet A hfu ℓ' :=
  fun _ hc => Set.pow_subset_pow_right h1 hℓ hc

/-- `det (1 + u φᵀ) = 1 + φ ⬝ᵥ u`. -/
theorem det_one_add_vecMulVec (u f : n → F) : (1 + vecMulVec u f).det = 1 + f ⬝ᵥ u := by
  rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]

/-- A transvection of `SL_n(F)` (support `1`) is `1 + u φᵀ` with `u ≠ 0`, `φ ≠ 0`, `φ ⬝ᵥ u = 0`,
and conversely. -/
theorem isTransvection_iff (g : SpecialLinearGroup n F) :
    g.IsTransvection ↔ ∃ u f : n → F, u ≠ 0 ∧ f ≠ 0 ∧ f ⬝ᵥ u = 0 ∧
      (g : Matrix n n F) = 1 + vecMulVec u f := by
  constructor
  · intro hg
    have hr : finrank F (LinearMap.range ((g : Matrix n n F) - 1).mulVecLin) = 1 := hg
    obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.1 hr
    have hcol : ∀ j, ∃ c : F, c • (v : n → F) = ((g : Matrix n n F) - 1) *ᵥ Pi.single j 1 := by
      intro j
      obtain ⟨c, hc⟩ := hv ⟨_, LinearMap.mem_range_self _ (Pi.single j 1)⟩
      exact ⟨c, congrArg Subtype.val hc⟩
    choose f hf using hcol
    have hM : (g : Matrix n n F) - 1 = vecMulVec (v : n → F) f := by
      ext i j
      have := congrFun (hf j) i
      rw [mulVec_single_one] at this
      simp only [Pi.smul_apply, smul_eq_mul, col_apply] at this
      rw [vecMulVec_apply, mul_comm, this]
    have hg' : (g : Matrix n n F) = 1 + vecMulVec (v : n → F) f := by
      rw [← hM]; abel
    refine ⟨v, f, fun h => hv0 (Subtype.ext h), ?_, ?_, hg'⟩
    · rintro rfl
      have : (g : Matrix n n F).supp = 0 := by
        rw [Matrix.supp_eq_zero, hg']; simp
      rw [Matrix.SpecialLinearGroup.IsTransvection] at hg
      omega
    · have := g.det_coe
      rw [hg', det_one_add_vecMulVec] at this
      simpa using this
  · rintro ⟨u, f, hu, hf, -, hg⟩
    have h1 : (g : Matrix n n F).supp ≤ 1 := by
      rw [Matrix.supp, hg, add_sub_cancel_left]; exact rank_vecMulVec_le u f
    have h0 : (g : Matrix n n F).supp ≠ 0 := by
      rw [Ne, Matrix.supp_eq_zero, hg, add_eq_left]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hf
      intro h
      have := congrFun (congrFun h i) j
      simp [vecMulVec_apply] at this
      tauto
    change (g : Matrix n n F).supp = 1
    omega

end Root

/-! ### (2) The block lemma (Lemma 10.2) -/

section Block

/-- `E_12(c)` in `SL_2(F)`. -/
def E12 (c : F) : SpecialLinearGroup (Fin 2) F := SpecialLinearGroup.transvection (by decide) c
  (i := 0) (j := 1)

/-- `E_21(c)` in `SL_2(F)`. -/
def E21 (c : F) : SpecialLinearGroup (Fin 2) F := SpecialLinearGroup.transvection (by decide) c
  (i := 1) (j := 0)

variable (E : Matrix n (Fin 2) F) (P : Matrix (Fin 2) n F)

/-- `M ↦ 1 + E (M - 1) P`. -/
def blockMat (M : Matrix (Fin 2) (Fin 2) F) : Matrix n n F := 1 + E * (M - 1) * P

variable {E P}

theorem blockMat_mul (hPE : P * E = 1) (M M' : Matrix (Fin 2) (Fin 2) F) :
    blockMat E P (M * M') = blockMat E P M * blockMat E P M' := by
  have key : M * M' - 1 = (M - 1) + (M' - 1) + (M - 1) * (M' - 1) := by noncomm_ring
  have hmid : E * (M - 1) * P * (E * (M' - 1) * P) = E * ((M - 1) * (M' - 1)) * P := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P E, hPE, Matrix.one_mul]
  simp only [blockMat, key, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one, hmid]
  abel

omit [Fintype n] in
theorem blockMat_one : blockMat E P 1 = 1 := by simp [blockMat]

theorem det_blockMat (hPE : P * E = 1) (M : Matrix (Fin 2) (Fin 2) F) :
    (blockMat E P M).det = M.det := by
  rw [blockMat, det_one_add_mul_comm, ← Matrix.mul_assoc, hPE, Matrix.one_mul,
    add_sub_cancel]

theorem blockMat_mul_E (hPE : P * E = 1) (M : Matrix (Fin 2) (Fin 2) F) :
    blockMat E P M * E = E * M := by
  rw [blockMat, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc _ P, hPE, Matrix.mul_one,
    Matrix.mul_sub, Matrix.mul_one]
  abel

theorem P_mul_blockMat_mul_E (hPE : P * E = 1) (M : Matrix (Fin 2) (Fin 2) F) :
    P * blockMat E P M * E = M := by
  rw [Matrix.mul_assoc, blockMat_mul_E hPE, ← Matrix.mul_assoc, hPE, Matrix.one_mul]

theorem blockMat_mulVec_of_P (M : Matrix (Fin 2) (Fin 2) F) {w : n → F} (hw : P *ᵥ w = 0) :
    blockMat E P M *ᵥ w = w := by
  rw [blockMat, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hw,
    Matrix.mulVec_zero, add_zero]

/-- The block embedding `SL_2(F) → SL_n(F)`, `M ↦ 1 + E (M - 1) P`, for `P E = 1`. -/
def blockHom (hPE : P * E = 1) : SpecialLinearGroup (Fin 2) F →* SpecialLinearGroup n F where
  toFun M := ⟨blockMat E P M, by rw [det_blockMat hPE]; exact M.2⟩
  map_one' := Subtype.ext blockMat_one
  map_mul' M M' := Subtype.ext (blockMat_mul hPE M M')

theorem blockHom_coe (hPE : P * E = 1) (M : SpecialLinearGroup (Fin 2) F) :
    ((blockHom hPE M : SpecialLinearGroup n F) : Matrix n n F) = blockMat E P M := rfl

theorem blockHom_injective (hPE : P * E = 1) : Function.Injective (blockHom hPE) := by
  intro M M' h
  apply Subtype.ext
  rw [← P_mul_blockMat_mul_E hPE M, ← P_mul_blockMat_mul_E hPE M', ← blockHom_coe hPE,
    ← blockHom_coe hPE, h]

/-- The plane `range E` is preserved, and `blockHom M` acts on it by `M` in the basis `E`. -/
theorem blockHom_mul_E (hPE : P * E = 1) (M : SpecialLinearGroup (Fin 2) F) :
    (blockHom hPE M : Matrix n n F) * E = E * (M : Matrix (Fin 2) (Fin 2) F) :=
  blockMat_mul_E hPE M

/-- The complement `ker P` is fixed pointwise. -/
theorem blockHom_mulVec_of_P (hPE : P * E = 1) (M : SpecialLinearGroup (Fin 2) F) {w : n → F}
    (hw : P *ᵥ w = 0) : (blockHom hPE M : Matrix n n F) *ᵥ w = w := by
  rw [blockHom_coe]
  exact blockMat_mulVec_of_P (E := E) _ hw

omit [DecidableEq n] in
/-- `V = range E ⊕ ker P`. -/
theorem decomp (hPE : P * E = 1) (v : n → F) :
    v = E *ᵥ (P *ᵥ v) + (v - E *ᵥ (P *ᵥ v)) ∧ P *ᵥ (v - E *ᵥ (P *ᵥ v)) = 0 := by
  refine ⟨by abel, ?_⟩
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hPE, Matrix.one_mulVec, sub_self]

omit [Fintype n] [DecidableEq n] in
theorem E_mul_single_mul_P (i j : Fin 2) (c : F) :
    E * single i j c * P = c • vecMulVec (fun k => E k i) (P j) := by
  ext a b
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, single, vecMulVec_apply, Fin.sum_univ_two] <;> ring

theorem blockHom_E12 (hPE : P * E = 1) (c : F) :
    (blockHom hPE (E12 c) : Matrix n n F) = 1 + c • vecMulVec (fun k => E k 0) (P 1) := by
  rw [blockHom_coe, blockMat, E12, transvection_coe, add_sub_cancel_left, E_mul_single_mul_P]

theorem blockHom_E21 (hPE : P * E = 1) (c : F) :
    (blockHom hPE (E21 c) : Matrix n n F) = 1 + c • vecMulVec (fun k => E k 1) (P 0) := by
  rw [blockHom_coe, blockMat, E21, transvection_coe, add_sub_cancel_left, E_mul_single_mul_P]

/-- Word lengths transfer along a monoid hom. -/
theorem image_pow_subset {G H : Type*} [Monoid G] [Monoid H] (f : G →* H) {B : Set G}
    {A : Set H} {ℓ : ℕ} (hB : f '' B ⊆ A ^ ℓ) (m : ℕ) : f '' (B ^ m) ⊆ A ^ (ℓ * m) := by
  induction m with
  | zero => simp [Set.image_one, map_one]
  | succ m ih =>
    rw [pow_succ, Set.image_mul, Nat.mul_succ, pow_add]
    exact Set.mul_subset_mul ih hB

/-! #### The block of a pair of transvections -/

omit [DecidableEq n] in
@[simp] theorem fun_mul_dotProduct (a : F) (f w : n → F) :
    (fun j => a * f j) ⬝ᵥ w = a * (f ⬝ᵥ w) := by
  simp [dotProduct, Finset.mul_sum, mul_assoc]

omit [DecidableEq n] in
@[simp] theorem dotProduct_fun_mul (a : F) (f w : n → F) :
    w ⬝ᵥ (fun j => a * f j) = a * (w ⬝ᵥ f) := by
  simp [dotProduct, Finset.mul_sum, mul_left_comm]

variable (us fs ub fb : n → F)

/-- The basis `e₁ = u_s`, `e₂ = u_b / φ_s(u_b)` of the plane, as columns. -/
def blockE : Matrix n (Fin 2) F := (Matrix.of ![us, (fs ⬝ᵥ ub)⁻¹ • ub])ᵀ

/-- The dual functionals `e₁* = φ_b / φ_b(u_s)`, `e₂* = φ_s`, as rows. -/
def blockP : Matrix (Fin 2) n F := Matrix.of ![(fb ⬝ᵥ us)⁻¹ • fb, fs]

variable {us fs ub fb}

omit [DecidableEq n] in
theorem blockP_mul_blockE (hs : fs ⬝ᵥ us = 0) (hb : fb ⬝ᵥ ub = 0) (hsb : fs ⬝ᵥ ub ≠ 0)
    (hbs : fb ⬝ᵥ us ≠ 0) : blockP us fs fb * blockE us fs ub = 1 := by
  ext i j
  rw [blockP, blockE, Matrix.mul_apply]
  have h : ∀ a b : n → F, ∑ k, a k * b k = a ⬝ᵥ b := fun _ _ => rfl
  fin_cases i <;> fin_cases j <;>
    simp [h, hs, hb, hsb, hbs]

omit [DecidableEq n] in
/-- `P w = 0` iff `w ∈ ker φ_s ∩ ker φ_b`. -/
theorem blockP_mulVec_eq_zero_iff (hbs : fb ⬝ᵥ us ≠ 0) (w : n → F) :
    blockP us fs fb *ᵥ w = 0 ↔ fs ⬝ᵥ w = 0 ∧ fb ⬝ᵥ w = 0 := by
  have e : ∀ i, (blockP us fs fb *ᵥ w) i = ![(fb ⬝ᵥ us)⁻¹ * (fb ⬝ᵥ w), fs ⬝ᵥ w] i := by
    intro i
    fin_cases i <;> simp [blockP, mulVec]
  constructor
  · intro h
    have h0 := e 0
    have h1 := e 1
    rw [h] at h0 h1
    simp at h0 h1
    exact ⟨h1.symm, by simpa [hbs] using h0.symm⟩
  · rintro ⟨h1, h2⟩
    ext i
    rw [e]
    fin_cases i <;> simp [h1, h2]

/-- **Lemma 10.2.** The block embedding `SL_2(F) → SL_n(F)` attached to two transvections
`s = 1 + u_s φ_sᵀ`, `b = 1 + u_b φ_bᵀ` with `φ_s(u_b) ≠ 0 ≠ φ_b(u_s)`. -/
def sbHom (hs : fs ⬝ᵥ us = 0) (hb : fb ⬝ᵥ ub = 0) (hsb : fs ⬝ᵥ ub ≠ 0) (hbs : fb ⬝ᵥ us ≠ 0) :
    SpecialLinearGroup (Fin 2) F →* SpecialLinearGroup n F :=
  blockHom (blockP_mul_blockE hs hb hsb hbs)

section
variable (hs : fs ⬝ᵥ us = 0) (hb : fb ⬝ᵥ ub = 0) (hsb : fs ⬝ᵥ ub ≠ 0) (hbs : fb ⬝ᵥ us ≠ 0)
include hs hb hsb hbs

theorem sbHom_injective : Function.Injective (sbHom hs hb hsb hbs) := blockHom_injective _

/-- `1 + c N_s = E_12(c)` in the block, for every `c` (and every partner `b`). -/
theorem sbHom_E12 (c : F) : sbHom hs hb hsb hbs (E12 c) = tvmSL hs c := by
  apply Subtype.ext
  rw [sbHom, blockHom_E12, tvmSL_coe]
  congr 3

/-- `b = E_21(β)` in the block, `β = φ_s(u_b) φ_b(u_s)`. -/
theorem sbHom_E21 : sbHom hs hb hsb hbs (E21 ((fs ⬝ᵥ ub) * (fb ⬝ᵥ us))) = tvmSL hb 1 := by
  apply Subtype.ext
  rw [sbHom, blockHom_E21, tvmSL_coe]
  congr 1
  ext i j
  simp [blockE, blockP, vecMulVec_apply]
  field_simp

/-- The complement `ker φ_s ∩ ker φ_b` is fixed pointwise by the image. -/
theorem sbHom_mulVec_of_ker (M : SpecialLinearGroup (Fin 2) F) {w : n → F} (h1 : fs ⬝ᵥ w = 0)
    (h2 : fb ⬝ᵥ w = 0) : (sbHom hs hb hsb hbs M : Matrix n n F) *ᵥ w = w :=
  blockHom_mulVec_of_P _ M ((blockP_mulVec_eq_zero_iff hbs w).2 ⟨h1, h2⟩)

/-- The plane `⟨u_s, u_b⟩` is preserved, with matrix `M` in the basis `blockE`. -/
theorem sbHom_mul_blockE (M : SpecialLinearGroup (Fin 2) F) :
    (sbHom hs hb hsb hbs M : Matrix n n F) * blockE us fs ub =
      blockE us fs ub * (M : Matrix (Fin 2) (Fin 2) F) :=
  blockHom_mul_E _ M

end

omit [DecidableEq n] in
/-- `β = tr(N_b N_s) = φ_s(u_b) φ_b(u_s)`. -/
theorem trace_N_mul_N (us fs ub fb : n → F) :
    trace (vecMulVec ub fb * vecMulVec us fs) = (fs ⬝ᵥ ub) * (fb ⬝ᵥ us) := by
  rw [vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_comm ub fs, dotProduct_comm fb us]
  ring

/-- `N_g = g - 1`. -/
def Nmat (g : SpecialLinearGroup n F) : Matrix n n F := (g : Matrix n n F) - 1

theorem coe_eq_one_add_Nmat (g : SpecialLinearGroup n F) :
    (g : Matrix n n F) = 1 + Nmat g := by simp [Nmat]

theorem Nmat_tvmSL {u f : n → F} (hfu : f ⬝ᵥ u = 0) : Nmat (tvmSL hfu 1) = vecMulVec u f := by
  simp [Nmat, tvmSL_coe]

omit [DecidableEq n] in
theorem vecMulVec_mulVec_eq_zero {u f w : n → F} (hu : u ≠ 0)
    (h : vecMulVec u f *ᵥ w = 0) : f ⬝ᵥ w = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
  have := congrFun h i
  simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.zero_apply, mul_assoc,
    ← Finset.mul_sum] at this
  simp only [mul_eq_zero] at this
  exact this.resolve_left hi

/-- **Lemma 10.2, packaged.** Two transvections `s, b ∈ SL_n(F)` with
`β = tr(N_b N_s) ≠ 0` lie in the image of an injective hom `ι : SL_2(F) → SL_n(F)` with
`ι(E_21(β)) = b` and `ι(E_12(c)) = 1 + c N_s` for every `c ∈ F`; the image fixes every `w` with
`N_s w = N_b w = 0`. -/
theorem exists_blockHom {s b : SpecialLinearGroup n F} (hs : s.IsTransvection)
    (hb : b.IsTransvection) (hβ : trace (Nmat b * Nmat s) ≠ 0) :
    ∃ ι : SpecialLinearGroup (Fin 2) F →* SpecialLinearGroup n F, Function.Injective ι ∧
      ι (E21 (trace (Nmat b * Nmat s))) = b ∧
      (∀ c : F, (ι (E12 c) : Matrix n n F) = 1 + c • Nmat s) ∧
      ∀ (M : SpecialLinearGroup (Fin 2) F) (w : n → F), Nmat s *ᵥ w = 0 → Nmat b *ᵥ w = 0 →
        (ι M : Matrix n n F) *ᵥ w = w := by
  obtain ⟨us, fs, hus, -, hfus, hs'⟩ := (isTransvection_iff s).1 hs
  obtain ⟨ub, fb, hub, -, hfub, hb'⟩ := (isTransvection_iff b).1 hb
  have hNs : Nmat s = vecMulVec us fs := by simp [Nmat, hs']
  have hNb : Nmat b = vecMulVec ub fb := by simp [Nmat, hb']
  rw [hNs, hNb, trace_N_mul_N] at hβ ⊢
  have hsb : fs ⬝ᵥ ub ≠ 0 := left_ne_zero_of_mul hβ
  have hbs : fb ⬝ᵥ us ≠ 0 := right_ne_zero_of_mul hβ
  refine ⟨sbHom hfus hfub hsb hbs, sbHom_injective hfus hfub hsb hbs, ?_, ?_, ?_⟩
  · rw [sbHom_E21]
    exact Subtype.ext (by rw [tvmSL_coe, hb', one_smul])
  · intro c
    rw [sbHom_E12, tvmSL_coe]
  · intro M w h1 h2
    exact sbHom_mulVec_of_ker hfus hfub hsb hbs M (vecMulVec_mulVec_eq_zero hus h1)
      (vecMulVec_mulVec_eq_zero hub h2)

end Block

/-! ### (3) The span lemma (Lemma 10.1) -/

section Span

variable {G : Type*} [Group G]

/-- `C_k = {g x g⁻¹ : x ∈ X, g ∈ X^{≤k}}`, with `X^{≤k} = (insert 1 X) ^ k`. -/
def conjSet (X : Set G) (k : ℕ) : Set G :=
  {c | ∃ g ∈ (insert 1 X) ^ k, ∃ x ∈ X, c = g * x * g⁻¹}

/-- All conjugates of elements of `X`. -/
def conjAll (X : Set G) : Set G := {c | ∃ g : G, ∃ x ∈ X, c = g * x * g⁻¹}

theorem conjSet_subset_conjAll (X : Set G) (k : ℕ) : conjSet X k ⊆ conjAll X := by
  rintro _ ⟨g, -, x, hx, rfl⟩
  exact ⟨g, x, hx, rfl⟩

theorem conjSet_mono (X : Set G) {k k' : ℕ} (h : k ≤ k') : conjSet X k ⊆ conjSet X k' := by
  rintro _ ⟨g, hg, x, hx, rfl⟩
  exact ⟨g, Set.pow_subset_pow_right (Set.mem_insert 1 X) h hg, x, hx, rfl⟩

theorem self_subset_conjSet (X : Set G) (k : ℕ) : X ⊆ conjSet X k :=
  fun x hx => ⟨1, Set.one_mem_pow (Set.mem_insert 1 X), x, hx, by simp⟩

/-- Length: `C_k ⊆ (insert 1 X) ^ (2k + 1)` for symmetric `X`. -/
theorem conjSet_subset_pow {X : Set G} (hX : X⁻¹ = X) (k : ℕ) :
    conjSet X k ⊆ (insert 1 X) ^ (2 * k + 1) := by
  rintro _ ⟨g, hg, x, hx, rfl⟩
  have hY : (insert 1 X)⁻¹ = insert 1 X := by rw [Set.inv_insert, inv_one, hX]
  have hg' : g⁻¹ ∈ (insert 1 X) ^ k := by
    rw [← hY, inv_pow]; simpa using hg
  rw [show 2 * k + 1 = k + 1 + k by ring, pow_add, pow_succ]
  exact Set.mul_mem_mul (Set.mul_mem_mul hg (Set.mem_insert_of_mem 1 hx)) hg'

/-- A symmetric generating set generates as a monoid. -/
theorem submonoid_closure_eq_top {X : Set G} (hX : X⁻¹ = X) (hgen : Subgroup.closure X = ⊤) :
    Submonoid.closure X = ⊤ := by
  have := congrArg Subgroup.toSubmonoid hgen
  rwa [Subgroup.closure_toSubmonoid, hX, Set.union_self] at this

variable {k₀ E : Type*} [Field k₀] [AddCommGroup E] [Module k₀ E]

/-- **Lemma 10.1 (span lemma).** If `θ (g c g⁻¹) = ρ g (θ c)` with `ρ g` linear, then for
`k ≥ dim E` the span of `θ (C_k)` is the span of `θ` of all conjugates of elements of `X`. -/
theorem span_conjSet_eq [FiniteDimensional k₀ E] {X : Set G} (hX : Submonoid.closure X = ⊤)
    (ρ : G → (E →ₗ[k₀] E)) (θ : G → E) (hθ : ∀ g c, θ (g * c * g⁻¹) = ρ g (θ c)) {k : ℕ}
    (hk : finrank k₀ E ≤ k) :
    Submodule.span k₀ (θ '' conjSet X k) = Submodule.span k₀ (θ '' conjAll X) := by
  set W : ℕ → Submodule k₀ E := fun k => Submodule.span k₀ (θ '' conjSet X k) with hW
  set Wf := Submodule.span k₀ (θ '' conjAll X)
  have hle : ∀ k, W k ≤ Wf := fun k =>
    Submodule.span_mono (Set.image_mono (conjSet_subset_conjAll X k))
  have hmono : ∀ k, W k ≤ W (k + 1) := fun k =>
    Submodule.span_mono (Set.image_mono (conjSet_mono X (Nat.le_succ k)))
  -- `ρ x` maps `W k` into `W (k + 1)`
  have hstep : ∀ k, ∀ x ∈ X, ∀ v ∈ W k, ρ x v ∈ W (k + 1) := by
    intro k x hx v hv
    have : (W k).map (ρ x) ≤ W (k + 1) := by
      rw [hW, Submodule.map_span]
      apply Submodule.span_mono
      rintro _ ⟨_, ⟨c, ⟨g, hg, y, hy, rfl⟩, rfl⟩, rfl⟩
      refine ⟨(x * g) * y * (x * g)⁻¹, ⟨x * g, ?_, y, hy, rfl⟩, ?_⟩
      · rw [pow_succ']; exact Set.mul_mem_mul (Set.mem_insert_of_mem 1 hx) hg
      · rw [← hθ]; congr 1; group
    exact this ⟨v, hv, rfl⟩
  -- if the chain is stable at `k`, then `W k = Wf`
  have hstable : ∀ k, W (k + 1) ≤ W k → W k = Wf := by
    intro k hk
    refine le_antisymm (hle k) ?_
    have hinv : ∀ g : G, ∀ c ∈ conjAll X, θ c ∈ W k → θ (g * c * g⁻¹) ∈ W k := by
      intro g
      have hg : g ∈ Submonoid.closure X := hX ▸ Submonoid.mem_top g
      induction hg using Submonoid.closure_induction with
      | mem x hx =>
        intro c _ hc
        rw [hθ]; exact hk (hstep k x hx _ hc)
      | one => intro c _ hc; simpa using hc
      | mul g h _ _ ihg ihh =>
        intro c hcX hc
        have hc' := ihh c hcX hc
        have hhc : h * c * h⁻¹ ∈ conjAll X := by
          obtain ⟨g', y, hy, rfl⟩ := hcX
          exact ⟨h * g', y, hy, by group⟩
        have := ihg _ hhc hc'
        convert this using 2; group
    rw [Submodule.span_le]
    rintro _ ⟨_, ⟨g, x, hx, rfl⟩, rfl⟩
    have hx' : θ x ∈ W k := Submodule.subset_span ⟨x, self_subset_conjSet X k hx, rfl⟩
    exact hinv g x ⟨1, x, hx, by simp⟩ hx'
  -- the dimension grows until the chain is stable
  have hgrow : ∀ k, W k = Wf ∨ k + 1 ≤ finrank k₀ (W k) := by
    intro k
    induction k with
    | zero =>
      by_cases h0 : W 0 = ⊥
      · left
        refine le_antisymm (hle 0) ?_
        rw [h0, Submodule.span_le]
        rintro _ ⟨_, ⟨g, x, hx, rfl⟩, rfl⟩
        have : θ x ∈ W 0 := Submodule.subset_span ⟨x, self_subset_conjSet X 0 hx, rfl⟩
        rw [h0, Submodule.mem_bot] at this
        simp [hθ, this]
      · right
        rw [zero_add, Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
        exact h0
    | succ k ih =>
      rcases ih with h | h
      · left
        exact le_antisymm (hle _) (h ▸ hmono k)
      · by_cases hs : W (k + 1) ≤ W k
        · left
          exact le_antisymm (hle _) (hstable k hs ▸ hmono k)
        · right
          have hlt : W k < W (k + 1) := lt_of_le_of_ne (hmono k) (fun he => hs (he ▸ le_rfl))
          have := Submodule.finrank_lt_finrank_of_lt hlt
          omega
  rcases hgrow k with h | h
  · exact h
  · have := Submodule.finrank_le (W k)
    omega

/-- Consequence of Lemma 10.1: a linear condition that holds at some conjugate of an element of
`X` already holds at some element of `C_{dim E}`. -/
theorem exists_conjSet_ne_zero [FiniteDimensional k₀ E] {X : Set G}
    (hX : Submonoid.closure X = ⊤) (ρ : G → (E →ₗ[k₀] E)) (θ : G → E)
    (hθ : ∀ g c, θ (g * c * g⁻¹) = ρ g (θ c)) {M : Type*} [AddCommGroup M] [Module k₀ M]
    (lam : E →ₗ[k₀] M) {g x : G} (hx : x ∈ X) (h : lam (θ (g * x * g⁻¹)) ≠ 0) :
    ∃ c ∈ conjSet X (finrank k₀ E), lam (θ c) ≠ 0 := by
  by_contra hc
  push Not at hc
  have hsub : Submodule.span k₀ (θ '' conjSet X (finrank k₀ E)) ≤ LinearMap.ker lam := by
    rw [Submodule.span_le]
    rintro _ ⟨c, hc', rfl⟩
    exact hc c hc'
  rw [span_conjSet_eq hX ρ θ hθ le_rfl] at hsub
  exact h (hsub (Submodule.subset_span ⟨_, ⟨g, x, hx, rfl⟩, rfl⟩))

/-- Lemma 10.1 after a linear map `λ`. -/
theorem span_map_conjSet_eq [FiniteDimensional k₀ E] {X : Set G}
    (hX : Submonoid.closure X = ⊤) (ρ : G → (E →ₗ[k₀] E)) (θ : G → E)
    (hθ : ∀ g c, θ (g * c * g⁻¹) = ρ g (θ c)) {M : Type*} [AddCommGroup M] [Module k₀ M]
    (lam : E →ₗ[k₀] M) {k : ℕ} (hk : finrank k₀ E ≤ k) :
    Submodule.span k₀ ((fun c => lam (θ c)) '' conjSet X k) =
      Submodule.span k₀ ((fun c => lam (θ c)) '' conjAll X) := by
  have h := congrArg (Submodule.map lam) (span_conjSet_eq hX ρ θ hθ hk)
  rw [Submodule.map_span, Submodule.map_span, ← Set.image_comp, ← Set.image_comp] at h
  exact h

end Span

/-! #### Instance (L): weights forming a basis -/

section InstanceL

/-- A linear functional on `n → F` is a dot product. -/
theorem dual_eq_dotProduct (ℓ : (n → F) →ₗ[F] F) (x : n → F) :
    ℓ x = (fun j => ℓ (Pi.single j 1)) ⬝ᵥ x := by
  conv_lhs => rw [pi_eq_sum_univ x]
  simp only [map_sum, map_smul, smul_eq_mul, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  congr 2
  ext k
  simp [Pi.single_apply, eq_comm]

omit [DecidableEq n] in
theorem trace_conj_formula (A B : Matrix n n F) (u f : n → F) :
    trace (A * vecMulVec u f * B * vecMulVec u f) = (f ⬝ᵥ (A *ᵥ u)) * (f ⬝ᵥ (B *ᵥ u)) := by
  rw [show A * vecMulVec u f * B = vecMulVec (A *ᵥ u) (f ᵥ* B) by
      rw [mul_vecMulVec, vecMulVec_mul], vecMulVec_mul_vecMulVec, trace_vecMulVec,
    dotProduct_smul, smul_eq_mul, ← dotProduct_mulVec, dotProduct_comm (A *ᵥ u)]
  ring

/-- **Realisability** (§10.1, §11.1): for `n ≥ 3`, every `c ∈ F` is `tr(N_{g s g⁻¹} N_s)` for some
`g ∈ SL_n(F)`, where `N_s = u φᵀ`. -/
theorem exists_conj_trace_eq (hn : 3 ≤ Fintype.card n) {u f : n → F} (hfu : f ⬝ᵥ u = 0)
    (hu : u ≠ 0) (hf : f ≠ 0) (c : F) :
    ∃ g : SpecialLinearGroup n F, trace ((g : Matrix n n F) * vecMulVec u f *
      ((g⁻¹ : SpecialLinearGroup n F) : Matrix n n F) * vecMulVec u f) = c := by
  classical
  -- `v` with `f ⬝ v = 1`
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hf
  set v : n → F := (f i)⁻¹ • Pi.single i 1 with hv
  have hfv : f ⬝ᵥ v = 1 := by
    simp [hv, dotProduct_smul, dotProduct_single, inv_mul_cancel₀ hi]
  -- `w ∉ span {u, v}`
  have hspan : Submodule.span F ({u, v} : Set (n → F)) ≠ ⊤ := by
    intro htop
    have h1 := finrank_span_le_card (R := F) ({u, v} : Set (n → F))
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card] at h1
    have h2 : ({u, v} : Set (n → F)).toFinset.card ≤ 2 := by
      rw [Set.toFinset_insert, Set.toFinset_singleton]
      exact (Finset.card_insert_le _ _).trans (by simp)
    omega
  obtain ⟨w, -, hw⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 hspan)
  set w' := w - (f ⬝ᵥ w) • v with hw'
  have hfw' : f ⬝ᵥ w' = 0 := by simp [hw', dotProduct_sub, dotProduct_smul, hfv]
  have hw'span : w' ∉ Submodule.span F ({u, v} : Set (n → F)) := by
    intro h
    apply hw
    have hv' : v ∈ Submodule.span F ({u, v} : Set (n → F)) :=
      Submodule.subset_span (by simp)
    have : w = w' + (f ⬝ᵥ w) • v := by simp [hw']
    rw [this]
    exact Submodule.add_mem _ h (Submodule.smul_mem _ _ hv')
  set z := v + w' with hz
  have hfz : f ⬝ᵥ z = 1 := by simp [hz, dotProduct_add, hfv, hfw']
  have huz : u ∉ Submodule.span F ({z} : Set (n → F)) := by
    intro h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
    have : f ⬝ᵥ u = a := by rw [← ha, dotProduct_smul, hfz, smul_eq_mul, mul_one]
    rw [hfu] at this
    rw [← this, zero_smul] at ha
    exact hu ha.symm
  obtain ⟨χ0, hχ0w, hχ0p⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hw'span inferInstance
  obtain ⟨ξ0, hξ0u, hξ0p⟩ := Submodule.exists_dual_map_eq_bot_of_notMem huz inferInstance
  have hχ0 : ∀ y ∈ Submodule.span F ({u, v} : Set (n → F)), χ0 y = 0 := by
    intro y hy
    have : χ0 y ∈ (Submodule.span F ({u, v} : Set (n → F))).map χ0 := ⟨y, hy, rfl⟩
    rw [hχ0p] at this
    exact this
  have hξ0z : ξ0 z = 0 := by
    have : ξ0 z ∈ (Submodule.span F ({z} : Set (n → F))).map ξ0 :=
      ⟨z, Submodule.mem_span_singleton_self z, rfl⟩
    rw [hξ0p] at this
    exact this
  have hχ0u : χ0 u = 0 := hχ0 u (Submodule.subset_span (by simp))
  have hχ0v : χ0 v = 0 := hχ0 v (Submodule.subset_span (by simp))
  set t : F := -1 - c
  set χ : n → F := (t / χ0 w') • (fun j => χ0 (Pi.single j 1)) with hχ
  set ξ : n → F := (ξ0 u)⁻¹ • (fun j => ξ0 (Pi.single j 1)) with hξ
  have eχ : ∀ y, χ ⬝ᵥ y = t / χ0 w' * χ0 y := fun y => by
    rw [hχ, smul_dotProduct, ← dual_eq_dotProduct, smul_eq_mul]
  have eξ : ∀ y, ξ ⬝ᵥ y = (ξ0 u)⁻¹ * ξ0 y := fun y => by
    rw [hξ, smul_dotProduct, ← dual_eq_dotProduct, smul_eq_mul]
  have hχu : χ ⬝ᵥ u = 0 := by rw [eχ, hχ0u, mul_zero]
  have hχv : χ ⬝ᵥ v = 0 := by rw [eχ, hχ0v, mul_zero]
  have hχz : χ ⬝ᵥ z = t := by
    rw [eχ, hz, map_add, hχ0v, zero_add]; field_simp
  have hξu : ξ ⬝ᵥ u = 1 := by rw [eξ]; field_simp
  have hξz : ξ ⬝ᵥ z = 0 := by rw [eξ, hξ0z, mul_zero]
  refine ⟨tvmSL hχv 1 * tvmSL hξz 1, ?_⟩
  rw [_root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    tvmSL_inv_val, tvmSL_inv_val, tvmSL_coe, tvmSL_coe, trace_conj_formula, ← mulVec_mulVec,
    ← mulVec_mulVec]
  rw [show (1 : Matrix n n F) + (1 : F) • vecMulVec v χ = tvm 1 v χ from rfl,
    show (1 : Matrix n n F) + (1 : F) • vecMulVec z ξ = tvm 1 z ξ from rfl,
    tvm_mulVec, tvm_mulVec, tvm_mulVec, tvm_mulVec]
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hξu, hχu, hχz, hfz, hfu, hfv]
  simp only [t]
  ring


theorem Nmat_conj (g c : SpecialLinearGroup n F) :
    Nmat (g * c * g⁻¹) = (g : Matrix n n F) * (Nmat c * ((g⁻¹ : SpecialLinearGroup n F) :
      Matrix n n F)) := by
  have h : (g : Matrix n n F) * ((g⁻¹ : SpecialLinearGroup n F) : Matrix n n F) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  simp only [Nmat, Matrix.SpecialLinearGroup.coe_mul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_assoc, h]

variable (k₀ : Type*) [Field k₀] [Algebra k₀ F]

/-- Conjugation `N ↦ g N g⁻¹`, as a `k₀`-linear map. -/
def conjLin (g : SpecialLinearGroup n F) : Matrix n n F →ₗ[k₀] Matrix n n F :=
  LinearMap.mulLeft k₀ (g : Matrix n n F) ∘ₗ
    LinearMap.mulRight k₀ ((g⁻¹ : SpecialLinearGroup n F) : Matrix n n F)

theorem Nmat_conj_eq_conjLin (g c : SpecialLinearGroup n F) :
    Nmat (g * c * g⁻¹) = conjLin k₀ g (Nmat c) := by
  rw [Nmat_conj]; rfl

/-- `N ↦ tr(N M)`, as a `k₀`-linear map. -/
def traceMulLin (M : Matrix n n F) : Matrix n n F →ₗ[k₀] F where
  toFun N := trace (N * M)
  map_add' N N' := by simp [Matrix.add_mul, trace_add]
  map_smul' r N := by simp [trace_smul]

/-- **Instance (L) of Lemma 10.1** (§10.1, §11.1(c)). Let `n ≥ 3`, `k₀ ⊆ F` with `F` finite over
`k₀` (in §10, `k₀ = F_p`), `X ⊆ SL_n(F)` generating as a monoid, and `s = 1 + u φᵀ ∈ X` a
transvection. Then some `k₀`-basis `S` of `F` consists of weights `tr(N_b N_s)` with
`b ∈ C_D`, `D = |n|² [F : k₀]`. -/
theorem exists_basis_weights [FiniteDimensional k₀ F] (hn : 3 ≤ Fintype.card n)
    {X : Set (SpecialLinearGroup n F)} (hX : Submonoid.closure X = ⊤) {u f : n → F}
    (hfu : f ⬝ᵥ u = 0) (hu : u ≠ 0) (hf : f ≠ 0) (hsX : tvmSL hfu 1 ∈ X) :
    ∃ S : Set F, S ⊆ (fun b => trace (Nmat b * vecMulVec u f)) ''
        conjSet X (Fintype.card n * Fintype.card n * finrank k₀ F) ∧
      LinearIndependent k₀ (Subtype.val : S → F) ∧ Submodule.span k₀ S = ⊤ := by
  have hD : finrank k₀ (Matrix n n F) = Fintype.card n * Fintype.card n * finrank k₀ F :=
    Module.finrank_matrix _ _ _ _
  have hspan := span_map_conjSet_eq hX (conjLin k₀) Nmat (Nmat_conj_eq_conjLin k₀)
    (traceMulLin k₀ (vecMulVec u f)) hD.le
  have htop : Submodule.span k₀ ((fun c => traceMulLin k₀ (vecMulVec u f) (Nmat c)) ''
      conjAll X) = ⊤ := by
    rw [eq_top_iff]
    intro c _
    obtain ⟨g, hg⟩ := exists_conj_trace_eq hn hfu hu hf c
    refine Submodule.subset_span ⟨g * tvmSL hfu 1 * g⁻¹, ⟨g, _, hsX, rfl⟩, ?_⟩
    simp only [traceMulLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Nmat_conj, Nmat_tvmSL, ← hg]
    simp only [Matrix.mul_assoc]
  obtain ⟨S, hST, hSspan, hSli⟩ := exists_linearIndependent k₀
    ((fun c => traceMulLin k₀ (vecMulVec u f) (Nmat c)) ''
      conjSet X (Fintype.card n * Fintype.card n * finrank k₀ F))
  exact ⟨S, hST, hSli, by rw [hSspan, hspan, htop]⟩

end InstanceL

/-! #### Instance (V): polynomial conditions -/

section InstanceV

/-- The entries of `N` together with the constant `1`. -/
def ext1 (N : Matrix n n F) : Option (n × n) → F
  | none => 1
  | some p => N p.1 p.2

/-- Veronese-type coordinates: all products of `d` entries of `N` or `1`. -/
def veronese (d : ℕ) (N : Matrix n n F) : (Fin d → Option (n × n)) → F :=
  fun α => ∏ i, ext1 N (α i)

/-- The coefficients of `ext1 (g N g⁻¹)` in terms of `ext1 N`. -/
def conjCoeff (g h : Matrix n n F) : Option (n × n) → Option (n × n) → F
  | none, none => 1
  | none, some _ => 0
  | some _, none => 0
  | some p, some q => g p.1 q.1 * h q.2 p.2

omit [DecidableEq n] in
theorem ext1_conj (g h N : Matrix n n F) (o : Option (n × n)) :
    ext1 (g * N * h) o = ∑ o', conjCoeff g h o o' * ext1 N o' := by
  cases o with
  | none => simp [ext1, conjCoeff, Fintype.sum_option]
  | some p =>
    simp only [ext1, conjCoeff, Fintype.sum_option, zero_mul, zero_add, Fintype.sum_prod_type,
      Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    ring

/-- The linear map induced on Veronese coordinates by `N ↦ g N h`. -/
def veroneseLin (d : ℕ) (g h : Matrix n n F) :
    ((Fin d → Option (n × n)) → F) →ₗ[F] ((Fin d → Option (n × n)) → F) :=
  Matrix.mulVecLin (Matrix.of fun α β => ∏ i, conjCoeff g h (α i) (β i))

omit [DecidableEq n] in
theorem veronese_conj (d : ℕ) (g h N : Matrix n n F) :
    veronese d (g * N * h) = veroneseLin d g h (veronese d N) := by
  ext α
  simp only [veronese, ext1_conj, veroneseLin, Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.prod_mul_distrib]

omit [DecidableEq n] in
theorem finrank_veronese (d : ℕ) :
    finrank F ((Fin d → Option (n × n)) → F) = (Fintype.card n * Fintype.card n + 1) ^ d := by
  simp [Module.finrank_fintype_fun_eq_card, Fintype.card_option,
    Fintype.card_prod]

/-- The functional on Veronese coordinates giving a product of `d` affine forms. -/
def prodFunctional {d : ℕ} (ℓ : Fin d → Option (n × n) → F) :
    ((Fin d → Option (n × n)) → F) →ₗ[F] F where
  toFun v := ∑ α, (∏ i, ℓ i (α i)) * v α
  map_add' v w := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r v := by simp [Finset.mul_sum, mul_left_comm]

/-- The affine form `N ↦ ℓ(none) + Σ ℓ(a, b) N_ab`. -/
def affForm (ℓ : Option (n × n) → F) (N : Matrix n n F) : F := ∑ o, ℓ o * ext1 N o

omit [DecidableEq n] in
theorem prodFunctional_veronese {d : ℕ} (ℓ : Fin d → Option (n × n) → F) (N : Matrix n n F) :
    prodFunctional ℓ (veronese d N) = ∏ i, affForm (ℓ i) N := by
  simp only [prodFunctional, LinearMap.coe_mk, AddHom.coe_mk, veronese, affForm]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.prod_mul_distrib]

/-- **Instance (V), general form.** A product of `d` affine forms in the entries of `N` that is
non-zero at `N_{g x g⁻¹}` for some `g`, `x ∈ X` is non-zero at `N_c` for some
`c ∈ C_D`, `D = (|n|² + 1) ^ d`. (Linear combinations: `exists_conjSet_ne_zero` with
`veronese`.) -/
theorem exists_conjSet_prod_ne_zero {X : Set (SpecialLinearGroup n F)}
    (hX : Submonoid.closure X = ⊤) {d : ℕ} (lam : ((Fin d → Option (n × n)) → F) →ₗ[F] F)
    {g x : SpecialLinearGroup n F} (hx : x ∈ X)
    (h : lam (veronese d (Nmat (g * x * g⁻¹))) ≠ 0) :
    ∃ c ∈ conjSet X ((Fintype.card n * Fintype.card n + 1) ^ d), lam (veronese d (Nmat c)) ≠ 0 := by
  have hθ : ∀ g c : SpecialLinearGroup n F, veronese d (Nmat (g * c * g⁻¹)) =
      veroneseLin d (g : Matrix n n F) ((g⁻¹ : SpecialLinearGroup n F) : Matrix n n F)
        (veronese d (Nmat c)) := by
    intro g c
    rw [Nmat_conj, ← Matrix.mul_assoc, veronese_conj]
  have := exists_conjSet_ne_zero (k₀ := F) hX
    (fun g : SpecialLinearGroup n F => veroneseLin d (g : Matrix n n F)
      ((g⁻¹ : SpecialLinearGroup n F) : Matrix n n F))
    (fun c => veronese d (Nmat c)) hθ lam hx h
  rwa [finrank_veronese] at this

/-- The linear form `β_w(N) = Σ_{a,b} w_ab N_ab`. -/
def linForm (w : Matrix n n F) (N : Matrix n n F) : F := ∑ a, ∑ b, w a b * N a b

omit [DecidableEq n] in
theorem trace_mul_eq_linForm (N M : Matrix n n F) : trace (N * M) = linForm Mᵀ N := by
  simp only [trace, diag, Matrix.mul_apply, linForm, transpose_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem prod_fin_ite_lt {d j : ℕ} (hj : j ≤ d) (x : F) :
    ∏ i : Fin d, (if (i : ℕ) < j then x else 1) = x ^ j := by
  rw [Fin.prod_univ_eq_prod_range (fun i => if i < j then x else 1) d, Finset.prod_ite,
    Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  have : (Finset.range d).filter (· < j) = Finset.range j := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.card_range]

/-- **Instance (V)** (§10.1, used in step (A) of Prop 10.4 with `P = X(X⁴ - 1)` and
`β(N) = tr(N N_s)`): if `P` has degree `≤ d` and `P(β_w(N_{g x g⁻¹})) ≠ 0` for some `g` and
`x ∈ X`, then `P(β_w(N_c)) ≠ 0` for some `c ∈ C_D`, `D = (|n|² + 1) ^ d`. -/
theorem exists_conjSet_poly_ne_zero {X : Set (SpecialLinearGroup n F)}
    (hX : Submonoid.closure X = ⊤) {d : ℕ} (P : Polynomial F) (hP : P.natDegree ≤ d)
    (w : Matrix n n F) {g x : SpecialLinearGroup n F} (hx : x ∈ X)
    (h : P.eval (linForm w (Nmat (g * x * g⁻¹))) ≠ 0) :
    ∃ c ∈ conjSet X ((Fintype.card n * Fintype.card n + 1) ^ d),
      P.eval (linForm w (Nmat c)) ≠ 0 := by
  classical
  -- the affine forms `β_w` and `1`
  let ℓβ : Option (n × n) → F := fun o => Option.elim o 0 fun p => w p.1 p.2
  let ℓ1 : Option (n × n) → F := fun o => Option.elim o 1 fun _ => 0
  have hβ : ∀ N, affForm ℓβ N = linForm w N := by
    intro N
    simp [affForm, ℓβ, Fintype.sum_option, Fintype.sum_prod_type, ext1, linForm]
  have h1 : ∀ N, affForm ℓ1 N = 1 := by
    intro N
    simp [affForm, ℓ1, Fintype.sum_option, ext1]
  let ℓ : ℕ → Fin d → Option (n × n) → F := fun j i => if (i : ℕ) < j then ℓβ else ℓ1
  let lam : ((Fin d → Option (n × n)) → F) →ₗ[F] F :=
    ∑ j ∈ Finset.range (d + 1), P.coeff j • prodFunctional (ℓ j)
  have hlam : ∀ N, lam (veronese d N) = P.eval (linForm w N) := by
    intro N
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
    simp only [lam, LinearMap.sum_apply, LinearMap.smul_apply,
      prodFunctional_veronese, smul_eq_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    congr 1
    have : ∀ i : Fin d, affForm (ℓ j i) N = if (i : ℕ) < j then linForm w N else 1 := by
      intro i
      simp only [ℓ]
      split_ifs
      · exact hβ N
      · exact h1 N
    simp only [this]
    exact prod_fin_ite_lt (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) _
  obtain ⟨c, hc, hne⟩ := exists_conjSet_prod_ne_zero hX lam hx (by rwa [hlam])
  exact ⟨c, hc, by rwa [hlam] at hne⟩

end InstanceV

end Cited.Halasi
