import DiameterSLn.External.Gerhardt.OrbitLemma
import DiameterSLn.External.Gerhardt.TorusCurve
import DiameterSLn.External.Gerhardt.Grading
import DiameterSLn.External.Gerhardt.ZclSub

/-!
# The witness frame of Theorem 8.5

Coordinates `Fin 3 × r` (`(j, k)`: the `k`-th coordinate of the `j`-th summand of `V = U⁺ ⊕ U⁻ ⊕ Z`,
`j = 0, 1, 2` for `+, −, 0`). `A ∈ M_r(F)` plays the role of `π ι`, `M = 1 + A`. For `τ ∈ F^×` with
`τ² ≠ 1` put `ζ = τ + τ⁻¹ − 2`, `β₊ = τ − 1 − ζ`, `β₋ = τ⁻¹ − 1 − ζ`, `S = [[1, 1], [β₊, β₋]] ⊗ 1 ⊕
1`, and

    c₁ = S⁻¹ [[M, 1], [0, 1]] S ⊕ 1,    c₂ = S⁻¹ [[1, 0], [ζM, M]] S ⊕ 1,    c₃ = 1 + 𝟙R,

`𝟙 = (1, 1, 1)ᵀ ⊗ 1`, `R = (R₊, R₋, A − R₊ − R₋)` (`frameC`).

## Main results

* `frame_mul`: `c₁ c₂ = diag(τM, τ⁻¹M, 1)`;
  `frame_pow_eq`: `(c₁ c₂)^e = diag(τ^e M^e, τ^{-e} M^e, 1)`.
* `frame_pow`: if `M^e = 1`, then `(c₁ c₂)^e = d(τ^e)`, `d(t) = diag(t, t⁻¹, 1) ⊗ 1`
  (`torusD 1 1 t` of `Grading.lean`).
* `exists_frame_isConj`: if `h ∈ SL(Fin 3 × Fin s)` has a rank factorization `h − 1 = ι π`,
  `A = π ι`, `τ ≠ 0`, `τ² ≠ 1` and `R₋` invertible, then `c₁, c₂, c₃ ∈ SL` and all three are
  conjugate to `h` (orbit lemma K1, with the factorizations of §8.1:
  `c₁ − 1 = (S⁻¹(e₁ ⊗ 1))((A, 1)S)`, `c₂ − 1 = (S⁻¹(e₂ ⊗ 1))((ζM, A)S)`, `c₃ − 1 = 𝟙R`;
  `M` is invertible because `det M = det h = 1`).
* `FrameAux.torusD_mem_zcl_of_eq_bdiag`: T5 (`conjDiag_mem_zcl_sgSet`) for the frame: if `H`
  contains `diag(xN, x⁻¹N, 1)` with `N = P diag(ν) P⁻¹` and no positive power of `x` is a Laurent
  monomial in the `ν_k`, then `d(t) ∈ H̄` for every `t ≠ 0`.
* `FrameAux.exists_diag_pow_char`: in characteristic `p`, `M^{p^k}` is diagonalisable once `p^k ≥
  s`.
* `exists_frame_charP`: **no finite-order hypothesis**, `F` algebraically closed, uncountable, of
  characteristic `p`: there is `τ` such that `c₁, c₂, c₃` are conjugates of `h` and
  `d(t) ∈ H̄` for all `t ≠ 0` and all `H ∋ c₁, c₂`. This is the `hd` input of `hD_mem_lieSub` and
  `wtProj_mem_lieSub` (`Grading.lean`, `S = S' = 1`, `A = {t | t ≠ 0}`).
* `frame_torusD_mem_zcl_of_pow_eq_one`: the same torus conclusion if `M^e = 1` and `τ ≠ 0` is not
  of finite order (alternatively: `frame_pow` + `grading_of_not_isOfFinOrder`).
-/

open Matrix BDH BDH.StarAux Module

namespace Cited.Gerhardt

section Defs

variable {F : Type*} [Field F] {r : Type*} [Fintype r] [DecidableEq r]

/-- The `3 × 3` block matrix with blocks `X i j ∈ M_r(F)` on the coordinates `Fin 3 × r`. -/
def frameBlk (X : Fin 3 → Fin 3 → Matrix r r F) : Matrix (Fin 3 × r) (Fin 3 × r) F :=
  Matrix.of fun p q => X p.1 q.1 p.2 q.2

/-- `ζ = τ + τ⁻¹ − 2`. -/
def frameZeta (τ : F) : F := τ + τ⁻¹ - 2

/-- `β₊ = τ − 1 − ζ`. -/
def frameBetaP (τ : F) : F := τ - 1 - frameZeta τ

/-- `β₋ = τ⁻¹ − 1 − ζ`. -/
def frameBetaM (τ : F) : F := τ⁻¹ - 1 - frameZeta τ

/-- `det S₀ = β₋ − β₊`. -/
def frameDelta (τ : F) : F := frameBetaM τ - frameBetaP τ

/-- The change of frame `S = S₀ ⊗ 1 ⊕ 1`, `S₀ = [[1, 1], [β₊, β₋]]`. -/
def frameS (τ : F) : Matrix (Fin 3 × r) (Fin 3 × r) F :=
  frameBlk ![![1, 1, 0], ![frameBetaP τ • 1, frameBetaM τ • 1, 0], ![0, 0, 1]]

/-- `S⁻¹ = S₀⁻¹ ⊗ 1 ⊕ 1`, `S₀⁻¹ = δ⁻¹ [[β₋, −1], [−β₊, 1]]`. -/
def frameSinv (τ : F) : Matrix (Fin 3 × r) (Fin 3 × r) F :=
  frameBlk ![![(frameBetaM τ / frameDelta τ) • 1, (-1 / frameDelta τ) • 1, 0],
    ![(-frameBetaP τ / frameDelta τ) • 1, (1 / frameDelta τ) • 1, 0], ![0, 0, 1]]

/-- `[[M, 1], [0, 1]] ⊕ 1`. -/
def frameX₁ (M : Matrix r r F) : Matrix (Fin 3 × r) (Fin 3 × r) F :=
  frameBlk ![![M, 1, 0], ![0, 1, 0], ![0, 0, 1]]

/-- `[[1, 0], [ζM, M]] ⊕ 1`. -/
def frameX₂ (τ : F) (M : Matrix r r F) : Matrix (Fin 3 × r) (Fin 3 × r) F :=
  frameBlk ![![1, 0, 0], ![frameZeta τ • M, M, 0], ![0, 0, 1]]

/-- The block row `R = (R₊, R₋, R₀)`, `R₀ = A − R₊ − R₋`. -/
def frameR (A Rp Rm : Matrix r r F) : Fin 3 → Matrix r r F := ![Rp, Rm, A - Rp - Rm]

/-- The three matrices of the witness, `M = 1 + A`: `c₁ = S⁻¹ [[M, 1], [0, 1]] S ⊕ 1`, `c₂ = S⁻¹
[[1, 0], [ζM, M]] S ⊕ 1`, `c₃ = 1 + 𝟙R`. -/
def frameC (A Rp Rm : Matrix r r F) (τ : F) : Fin 3 → Matrix (Fin 3 × r) (Fin 3 × r) F :=
  ![frameSinv τ * frameX₁ (1 + A) * frameS τ, frameSinv τ * frameX₂ τ (1 + A) * frameS τ,
    1 + frameBlk fun _ j => frameR A Rp Rm j]

end Defs

set_option linter.unusedSectionVars false

/-- Rectangular matrix product with the `Matrix` instance (not the `CStarMatrix` one, which
instance search may otherwise pick for rectangular products). -/
local macro:70 a:term:70 " ⬝ " b:term:71 : term =>
  `(@HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid $a $b)

namespace FrameAux

variable {F : Type*} [Field F] {r : Type*} [Fintype r] [DecidableEq r]

theorem blk_mul (X Y : Fin 3 → Fin 3 → Matrix r r F) :
    frameBlk X * frameBlk Y = frameBlk fun i j => ∑ k, X i k * Y k j := by
  ext p q
  simp only [frameBlk, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.sum_apply]

theorem blk_one :
    (1 : Matrix (Fin 3 × r) (Fin 3 × r) F) = frameBlk fun i j => if i = j then 1 else 0 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h : i = j
  · subst h; simp [frameBlk, one_apply]
  · simp [frameBlk, one_apply, h]

theorem blk_add (X Y : Fin 3 → Fin 3 → Matrix r r F) :
    frameBlk X + frameBlk Y = frameBlk fun i j => X i j + Y i j := by
  ext p q; rfl

/-- The block column `(B₀, B₁, B₂)ᵀ : F^r → V`. -/
def col (B : Fin 3 → Matrix r r F) : Matrix (Fin 3 × r) r F := Matrix.of fun p k => B p.1 p.2 k

/-- The block row `(B₀, B₁, B₂) : V → F^r`. -/
def row (B : Fin 3 → Matrix r r F) : Matrix r (Fin 3 × r) F := Matrix.of fun k p => B p.1 k p.2

theorem col_mul_row (B C : Fin 3 → Matrix r r F) :
    (col B ⬝ row C : Matrix (Fin 3 × r) (Fin 3 × r) F) = frameBlk fun i j => B i * C j := by
  ext p q
  simp [col, row, frameBlk, Matrix.mul_apply]

theorem row_mul_col (B C : Fin 3 → Matrix r r F) :
    (row B ⬝ col C : Matrix r r F) = ∑ i, B i * C i := by
  ext k l
  simp [col, row, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

theorem row_mul_blk (B : Fin 3 → Matrix r r F) (X : Fin 3 → Fin 3 → Matrix r r F) :
    (row B ⬝ frameBlk X : Matrix r (Fin 3 × r) F) = row fun j => ∑ i, B i * X i j := by
  ext k q
  simp [row, frameBlk, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

theorem blk_mul_col (X : Fin 3 → Fin 3 → Matrix r r F) (C : Fin 3 → Matrix r r F) :
    (frameBlk X ⬝ col C : Matrix (Fin 3 × r) r F) = col fun i => ∑ j, X i j * C j := by
  ext p l
  simp [col, frameBlk, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

/-- The block diagonal matrix `diag(a, b, c)`. -/
def bdiag (a b c : Matrix r r F) : Matrix (Fin 3 × r) (Fin 3 × r) F :=
  frameBlk ![![a, 0, 0], ![0, b, 0], ![0, 0, c]]

theorem bdiag_mul (a b c a' b' c' : Matrix r r F) :
    bdiag a b c * bdiag a' b' c' = bdiag (a * a') (b * b') (c * c') := by
  rw [bdiag, bdiag, bdiag, blk_mul]
  congr 1; funext i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three]

theorem bdiag_one : bdiag (1 : Matrix r r F) 1 1 = 1 := by
  rw [bdiag, blk_one]
  congr 1; funext i j; fin_cases i <;> fin_cases j <;> simp

theorem bdiag_pow (a b c : Matrix r r F) (e : ℕ) :
    bdiag a b c ^ e = bdiag (a ^ e) (b ^ e) (c ^ e) := by
  induction e with
  | zero => simp [bdiag_one]
  | succ e ih => rw [pow_succ, ih, bdiag_mul, pow_succ, pow_succ, pow_succ]

theorem bdiag_apply (a b c : Matrix r r F) (i j : Fin 3) (k l : r) :
    bdiag a b c (i, k) (j, l) = if i = j then (![a, b, c] i) k l else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

theorem diagonal_eq_bdiag (b : Fin 3 × r → F) :
    diagonal b = bdiag (diagonal fun k => b (0, k)) (diagonal fun k => b (1, k))
      (diagonal fun k => b (2, k)) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  rw [bdiag_apply, diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [Prod.mk.injEq, true_and, ↓reduceIte]
    fin_cases i <;> rfl
  · simp only [hij, Prod.mk.injEq, false_and, ↓reduceIte]

theorem torusD_eq (t : F) :
    (torusD 1 1 t : Matrix (Fin 3 × r) (Fin 3 × r) F) = bdiag (t • 1) (t⁻¹ • 1) 1 := by
  rw [torusD, Matrix.one_mul, Matrix.mul_one, diagonal_eq_bdiag]
  simp only [wtZ, ← diagonal_one, ← diagonal_smul]
  congr 1 <;> congr 1 <;> funext k <;> simp

theorem zeta_ne_zero {τ : F} (hτ : τ ≠ 0) (hτ2 : τ ^ 2 ≠ 1) : frameZeta τ ≠ 0 := by
  intro h
  apply hτ2
  have : τ * frameZeta τ = (τ - 1) ^ 2 := by
    rw [frameZeta]; field_simp; ring
  rw [h, mul_zero] at this
  have h1 : τ = 1 := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this.symm
    exact sub_eq_zero.1 this
  rw [h1, one_pow]

theorem delta_ne_zero {τ : F} (hτ : τ ≠ 0) (hτ2 : τ ^ 2 ≠ 1) : frameDelta τ ≠ 0 := by
  intro h
  apply hτ2
  have : τ * frameDelta τ = 1 - τ ^ 2 := by
    rw [frameDelta, frameBetaM, frameBetaP]; field_simp; ring
  rw [h, mul_zero] at this
  exact (sub_eq_zero.1 this.symm).symm

/-- Blocks that are scalar multiples of `1`. -/
def sblk (a : Matrix (Fin 3) (Fin 3) F) : Matrix (Fin 3 × r) (Fin 3 × r) F :=
  frameBlk fun i j => a i j • 1

theorem sblk_mul (a b : Matrix (Fin 3) (Fin 3) F) :
    (sblk a : Matrix (Fin 3 × r) (Fin 3 × r) F) * sblk b = sblk (a * b) := by
  rw [sblk, sblk, sblk, blk_mul]
  congr 1; funext i j
  simp [Matrix.mul_apply, smul_smul, Finset.sum_smul, mul_comm]

theorem sblk_one : (sblk 1 : Matrix (Fin 3 × r) (Fin 3 × r) F) = 1 := by
  rw [sblk, blk_one]
  congr 1; funext i j
  by_cases h : i = j <;> simp [h, one_apply]

theorem frameS_eq (τ : F) : (frameS τ : Matrix (Fin 3 × r) (Fin 3 × r) F) =
    sblk !![1, 1, 0; frameBetaP τ, frameBetaM τ, 0; 0, 0, 1] := by
  rw [frameS, sblk]
  congr 1; funext i j; fin_cases i <;> fin_cases j <;> simp

theorem frameSinv_eq (τ : F) : (frameSinv τ : Matrix (Fin 3 × r) (Fin 3 × r) F) =
    sblk !![frameBetaM τ / frameDelta τ, -1 / frameDelta τ, 0;
      -frameBetaP τ / frameDelta τ, 1 / frameDelta τ, 0; 0, 0, 1] := by
  rw [frameSinv, sblk]
  congr 1; funext i j; fin_cases i <;> fin_cases j <;> simp

theorem Sinv_mul_S {τ : F} (hτ : τ ≠ 0) (hτ2 : τ ^ 2 ≠ 1) :
    (frameSinv τ : Matrix (Fin 3 × r) (Fin 3 × r) F) * frameS τ = 1 := by
  have hδ := delta_ne_zero hτ hτ2
  rw [frameSinv_eq, frameS_eq, sblk_mul, ← sblk_one]
  congr 1
  ext i j
  rw [frameDelta] at hδ
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, frameDelta] <;>
    field_simp <;> ring

theorem S_mul_Sinv {τ : F} (hτ : τ ≠ 0) (hτ2 : τ ^ 2 ≠ 1) :
    (frameS τ : Matrix (Fin 3 × r) (Fin 3 × r) F) * frameSinv τ = 1 := by
  have hδ := delta_ne_zero hτ hτ2
  rw [frameSinv_eq, frameS_eq, sblk_mul, ← sblk_one]
  congr 1
  ext i j
  rw [frameDelta] at hδ
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, frameDelta] <;>
    field_simp <;> ring

theorem X₁_mul_X₂_mul_S (τ : F) (hτ : τ ≠ 0) (M : Matrix r r F) :
    frameX₁ M * frameX₂ τ M * frameS τ = frameS τ * bdiag (τ • M) (τ⁻¹ • M) 1 := by
  rw [frameX₁, frameX₂, frameS, bdiag, blk_mul, blk_mul, blk_mul]
  congr 1; funext i j
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, frameBetaP, frameBetaM] <;>
    match_scalars <;> simp [frameZeta] <;> field_simp <;> ring

theorem X₁_eq (M : Matrix r r F) :
    frameX₁ M = 1 + (col ![1, 0, 0] ⬝ row ![M - 1, 1, 0] : Matrix (Fin 3 × r) (Fin 3 × r) F) := by
  rw [frameX₁, col_mul_row, blk_one, blk_add]
  congr 1; funext i j; fin_cases i <;> fin_cases j <;> simp

theorem X₂_eq (τ : F) (M : Matrix r r F) :
    frameX₂ τ M =
      1 + (col ![0, 1, 0] ⬝ row ![frameZeta τ • M, M - 1, 0] :
        Matrix (Fin 3 × r) (Fin 3 × r) F) := by
  rw [frameX₂, col_mul_row, blk_one, blk_add]
  congr 1; funext i j; fin_cases i <;> fin_cases j <;> simp

theorem c₃_eq (A Rp Rm : Matrix r r F) :
    (1 + frameBlk fun _ j => frameR A Rp Rm j : Matrix (Fin 3 × r) (Fin 3 × r) F) =
      1 + (col ![1, 1, 1] ⬝ row (frameR A Rp Rm) : Matrix (Fin 3 × r) (Fin 3 × r) F) := by
  rw [col_mul_row]
  congr 2; funext i j; fin_cases i <;> simp

theorem conj_eq {τ : F} (hτ : τ ≠ 0) (hτ2 : τ ^ 2 ≠ 1) (C : Fin 3 → Matrix r r F)
    (B : Fin 3 → Matrix r r F) :
    frameSinv τ * (1 + (col C ⬝ row B : Matrix (Fin 3 × r) (Fin 3 × r) F)) * frameS τ =
      1 + ((frameSinv τ ⬝ col C : Matrix (Fin 3 × r) r F) ⬝
        (row B ⬝ frameS τ : Matrix r (Fin 3 × r) F) : Matrix (Fin 3 × r) (Fin 3 × r) F) := by
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Sinv_mul_S hτ hτ2]
  simp only [Matrix.mul_assoc]

theorem row_S_Sinv_col {τ : F} (hτ : τ ≠ 0) (hτ2 : τ ^ 2 ≠ 1) (B C : Fin 3 → Matrix r r F) :
    ((row B ⬝ frameS τ : Matrix r (Fin 3 × r) F) ⬝ (frameSinv τ ⬝ col C : Matrix (Fin 3 × r) r F) :
      Matrix r r F) = (row B ⬝ col C : Matrix r r F) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (frameS τ), S_mul_Sinv hτ hτ2, Matrix.one_mul]

theorem injective_of_mul_eq_one {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n]
    {ι : Matrix m n F} {ι' : Matrix n m F} (h : (ι' * ι : Matrix n n F) = 1) :
    Function.Injective (toLin' ι) := by
  intro v w hvw
  simp only [Matrix.toLin'_apply] at hvw
  have := congrArg (fun x => ι' *ᵥ x) hvw
  simpa [mulVec_mulVec, h] using this

theorem surjective_of_mul_eq_one {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n]
    {π : Matrix m n F} {π' : Matrix n m F} (h : (π * π' : Matrix m m F) = 1) :
    Function.Surjective (toLin' π) :=
  fun w => ⟨π' *ᵥ w, by simp [Matrix.toLin'_apply, mulVec_mulVec, h]⟩

/-- `det (1 + π ι) = det h = 1`. -/
theorem det_one_add {n : Type*} [Fintype n] [DecidableEq n] {s : ℕ}
    {h : SpecialLinearGroup n F} (φ : RankFactorization ((toGLin h : End F (n → F)) - 1) s) :
    (1 + LinearMap.toMatrix' (φ.proj ∘ₗ φ.inc)).det = 1 := by
  rw [LinearMap.toMatrix'_comp, Matrix.det_one_add_mul_comm, ← LinearMap.toMatrix'_comp,
    φ.inc_comp_proj, map_sub, coe_toGLin, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_one,
    add_sub_cancel]
  exact h.prop

/-- A matrix `c = 1 + ι π` with `ι` left invertible, `π` right invertible and `π ι = A` is in `SL`
and conjugate to `h` (orbit lemma K1). -/
theorem conj_of_factor [IsAlgClosed F] {s : ℕ} {h : SpecialLinearGroup (Fin 3 × Fin s) F}
    (φ : RankFactorization ((toGLin h : End F (Fin 3 × Fin s → F)) - 1) s)
    {c : Matrix (Fin 3 × Fin s) (Fin 3 × Fin s) F} {ι : Matrix (Fin 3 × Fin s) (Fin s) F}
    {π : Matrix (Fin s) (Fin 3 × Fin s) F} {ι' : Matrix (Fin s) (Fin 3 × Fin s) F}
    {π' : Matrix (Fin 3 × Fin s) (Fin s) F}
    (hc : c = 1 + (ι * π : Matrix (Fin 3 × Fin s) (Fin 3 × Fin s) F))
    (hι : (ι' * ι : Matrix (Fin s) (Fin s) F) = 1) (hπ : (π * π' : Matrix (Fin s) (Fin s) F) = 1)
    (hA : (π * ι : Matrix (Fin s) (Fin s) F) = LinearMap.toMatrix' (φ.proj ∘ₗ φ.inc)) :
    ∃ hdet : c.det = 1, IsConj h ⟨c, hdet⟩ := by
  have hM : φ.proj ∘ₗ φ.inc = toLin' π ∘ₗ toLin' ι := by
    rw [← Matrix.toLin'_mul, hA, Matrix.toLin'_toMatrix']
  have hh : toLin' h.val = 1 + φ.inc ∘ₗ φ.proj := by
    rw [φ.inc_comp_proj, coe_toGLin, add_sub_cancel]
  have hc' : toLin' c = 1 + toLin' ι ∘ₗ toLin' π := by
    rw [hc, map_add, Matrix.toLin'_one, Matrix.toLin'_mul, Module.End.one_eq_id]
  have hdet : c.det = 1 := by
    rw [← LinearMap.det_toLin', hc', ← det_one_add_comp_eq hM, ← hh, LinearMap.det_toLin']
    exact h.prop
  exact ⟨hdet, isConj_of_toLin'_eq φ.inc_injective (injective_of_mul_eq_one hι)
    φ.proj_surjective (surjective_of_mul_eq_one hπ) hM hh hc'⟩

/-- `Π_p b_p^{m_p}` for `b_p = x^{wt p} ν'_p`. -/
theorem prod_pow_eq {x : F} (hx : x ≠ 0) (ν' : Fin 3 × r → F) (m : Fin 3 × r → ℕ) :
    ∏ p, (x ^ wtZ p.1 * ν' p) ^ m p = x ^ (∑ p, wtZ p.1 * (m p : ℤ)) * ∏ p, ν' p ^ m p := by
  rw [← TorusCurveAux.prod_zpow_eq _ hx, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [mul_pow, _root_.zpow_mul, zpow_natCast]

/-- The `ν'`-part of a quotient of two monomials, as a monomial in `ν`. -/
theorem prod_div_eq (ν : r → F) (hν : ∀ k, ν k ≠ 0) (m m' : Fin 3 × r → ℕ) :
    (∏ p : Fin 3 × r, (if p.1 = 2 then 1 else ν p.2) ^ m' p) /
        ∏ p : Fin 3 × r, (if p.1 = 2 then 1 else ν p.2) ^ m p =
      ∏ k, ν k ^ ((m' (0, k) : ℤ) + m' (1, k) - m (0, k) - m (1, k)) := by
  simp only [Fintype.prod_prod_type, Fin.prod_univ_three]
  simp only [Fin.isValue, Fin.reduceEq, ite_false, ite_true, one_pow, Finset.prod_const_one,
    mul_one]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [zpow_sub₀ (hν k), zpow_sub₀ (hν k), zpow_add₀ (hν k), zpow_natCast, zpow_natCast,
    zpow_natCast, zpow_natCast, div_div]

/-- **T5 for the frame.** If `g ∈ H` equals `diag(x N, x⁻¹ N, 1)` with `N = P diag(ν) Q`
(`Q P = 1`, `ν_k ≠ 0`) and no positive power of `x` is a Laurent monomial in the `ν_k`, then
`d(t) ∈ \bar H` for every `t ≠ 0`. -/
theorem torusD_mem_zcl_of_eq_bdiag (H : Subgroup (SpecialLinearGroup (Fin 3 × r) F))
    {g : SpecialLinearGroup (Fin 3 × r) F} (hg : g ∈ H) {x : F} (hx0 : x ≠ 0)
    {P Q : Matrix r r F} (hQP : Q * P = 1) {ν : r → F} (hν : ∀ k, ν k ≠ 0)
    (hgx : (g : Matrix (Fin 3 × r) (Fin 3 × r) F) =
      bdiag (x • (P * diagonal ν * Q)) (x⁻¹ • (P * diagonal ν * Q)) 1)
    (hx : ∀ j : ℕ, 0 < j → ∀ n : r → ℤ, x ^ j ≠ ∏ k, ν k ^ n k) {t : F} (ht : t ≠ 0) :
    matPt (torusD 1 1 t : Matrix (Fin 3 × r) (Fin 3 × r) F) ∈ zcl (sgSet H) := by
  have hPQ : P * Q = 1 := mul_eq_one_comm.1 hQP
  set ν' : Fin 3 × r → F := fun p => if p.1 = 2 then 1 else ν p.2
  set b : Fin 3 × r → F := fun p => x ^ wtZ p.1 * ν' p
  have hQP' : bdiag Q Q 1 * bdiag P P (1 : Matrix r r F) = 1 := by
    rw [bdiag_mul, hQP, Matrix.one_mul, bdiag_one]
  have hgb : (g : Matrix (Fin 3 × r) (Fin 3 × r) F) = bdiag P P 1 * diagonal b * bdiag Q Q 1 := by
    rw [hgx, diagonal_eq_bdiag, bdiag_mul, bdiag_mul]
    have h0 : (diagonal fun k => b (0, k)) = x • diagonal ν := by
      rw [← diagonal_smul]; congr 1; funext k; simp [b, ν', wtZ]
    have h1 : (diagonal fun k => b (1, k)) = x⁻¹ • diagonal ν := by
      rw [← diagonal_smul]; congr 1; funext k; simp [b, ν', wtZ]
    have h2 : (diagonal fun k => b (2, k)) = 1 := by
      simp [b, ν', wtZ]
    rw [h0, h1, h2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul]
  have hsep : ∀ m m' : Fin 3 × r → ℕ, ∏ i, b i ^ m i = ∏ i, b i ^ m' i →
      ∑ i, wtZ i.1 * (m i : ℤ) = ∑ i, wtZ i.1 * (m' i : ℤ) := by
    intro m m' heq
    simp only [b] at heq
    rw [prod_pow_eq hx0, prod_pow_eq hx0] at heq
    set J := ∑ i, wtZ i.1 * (m i : ℤ)
    set J' := ∑ i, wtZ i.1 * (m' i : ℤ)
    have hN : ∀ m : Fin 3 × r → ℕ, ∏ p, ν' p ^ m p ≠ 0 := fun m =>
      Finset.prod_ne_zero_iff.2 fun p _ =>
        pow_ne_zero _ (by simp only [ν']; split_ifs <;> simp [hν])
    have key : x ^ (J - J') = ∏ k, ν k ^ ((m' (0, k) : ℤ) + m' (1, k) - m (0, k) - m (1, k)) := by
      rw [← prod_div_eq ν hν m m', zpow_sub₀ hx0, div_eq_div_iff (zpow_ne_zero _ hx0) (hN m)]
      linear_combination heq
    by_contra hne
    rcases lt_or_gt_of_ne (sub_ne_zero.2 hne) with hlt | hgt
    · refine hx (J' - J).toNat (by omega)
        (fun k => -((m' (0, k) : ℤ) + m' (1, k) - m (0, k) - m (1, k))) ?_
      have : x ^ ((J' - J).toNat : ℤ) = (x ^ (J - J'))⁻¹ := by
        rw [Int.toNat_of_nonneg (by omega), ← _root_.zpow_neg, neg_sub]
      rw [← zpow_natCast, this, key, ← Finset.prod_inv_distrib]
      simp only [_root_.zpow_neg]
    · refine hx (J - J').toNat (by omega)
        (fun k => (m' (0, k) : ℤ) + m' (1, k) - m (0, k) - m (1, k)) ?_
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), key]
  have := conjDiag_mem_zcl_sgSet H hg (bdiag P P 1) (bdiag Q Q 1) hQP' b hgb
    (fun p => wtZ p.1) hsep ht
  have heq : bdiag P P 1 * diagonal (fun p : Fin 3 × r => t ^ wtZ p.1) * bdiag Q Q 1 =
      torusD 1 1 t := by
    rw [torusD_eq, diagonal_eq_bdiag, bdiag_mul, bdiag_mul]
    have h0 : (diagonal fun k : r => t ^ wtZ (0 : Fin 3)) = t • 1 := by
      rw [← diagonal_one, ← diagonal_smul]; congr 1; funext k; simp [wtZ]
    have h1 : (diagonal fun k : r => t ^ wtZ (1 : Fin 3)) = t⁻¹ • 1 := by
      rw [← diagonal_one, ← diagonal_smul]; congr 1; funext k; simp [wtZ]
    have h2 : (diagonal fun k : r => t ^ wtZ (2 : Fin 3)) = 1 := by
      rw [← diagonal_one]; congr 1; funext k; simp [wtZ]
    rw [h0, h1, h2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.mul_one, hPQ, Matrix.mul_one]
  rwa [heq] at this

theorem exists_pow_notMem [Uncountable F] (S : Set F) (hS : S.Countable) :
    ∃ τ : F, τ ≠ 0 ∧ ∀ j : ℕ, 0 < j → τ ^ j ∉ S := by
  classical
  set B : Set F := {0} ∪ ⋃ j : ℕ, ⋃ c ∈ S, {τ | τ ^ (j + 1) = c}
  have hB : B.Countable := by
    refine (Set.countable_singleton 0).union
      (Set.countable_iUnion fun j => hS.biUnion fun c _ => ?_)
    refine Set.Finite.countable ((Polynomial.nthRoots (j + 1) c).toFinset.finite_toSet.subset ?_)
    intro τ hτ
    simpa [Polynomial.mem_nthRoots (Nat.succ_pos j)] using hτ
  obtain ⟨τ, hτ⟩ : ∃ τ, τ ∉ B := by
    by_contra hall
    push Not at hall
    have : (Set.univ : Set F).Countable := hB.mono fun τ _ => hall τ
    exact not_countable (Set.countable_univ_iff.1 this)
  refine ⟨τ, fun h => hτ (Or.inl h), fun j hj hS' => hτ (Or.inr ?_)⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  exact Set.mem_iUnion.2 ⟨j', Set.mem_biUnion hS' rfl⟩

/-- **Frobenius power of a matrix is diagonalisable**: in characteristic `p`, if `s ≤ p^k` then
`M^{p^k} = P diag(ν) Q` with `Q P = 1`. (Jordan–Chevalley: `M = n + σ`, `M^{p^k} = n^{p^k} +
σ^{p^k} = σ^{p^k}`, semisimple.) -/
theorem exists_diag_pow_char {p : ℕ} [Fact p.Prime] [CharP F p] [IsAlgClosed F] {s : ℕ}
    (M : Matrix (Fin s) (Fin s) F) {k : ℕ} (hk : s ≤ p ^ k) :
    ∃ P Q : Matrix (Fin s) (Fin s) F, ∃ ν : Fin s → F,
      Q * P = 1 ∧ M ^ p ^ k = P * diagonal ν * Q := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨1, 1, 0, Matrix.one_mul 1, Subsingleton.elim _ _⟩
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  set f : Module.End F (Fin s → F) := Matrix.toLinAlgEquiv' M
  obtain ⟨n, hn, σ, hσ, hnil, hss, hf⟩ := f.exists_isNilpotent_isSemisimple
  have hcomm : Commute n σ :=
    (Algebra.commute_of_mem_adjoin_singleton_of_commute hn
      (Algebra.commute_of_mem_adjoin_self hσ).symm).symm
  have hn0 : n ^ p ^ k = 0 := by
    have h1 : n ^ Module.finrank F (Fin s → F) = 0 := by
      have := hnil.charpoly_eq_X_pow_finrank
      simpa [this] using n.aeval_self_charpoly
    rw [Module.finrank_fin_fun] at h1
    exact pow_eq_zero_of_le hk h1
  have : CharP (Module.End F (Fin s → F)) p := charP_of_injective_algebraMap' F p
  set g := σ ^ p ^ k
  have hfg : f ^ p ^ k = g := by
    rw [hf, add_pow_char_pow_of_commute (p := p) (h := hcomm), hn0, zero_add]
  have hgss : g.IsSemisimple := hss.pow _
  have htop := hgss.iSup_eigenspace_eq_top
  have hint : DirectSum.IsInternal fun μ => g.eigenspace μ :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top g.eigenspaces_iSupIndep htop
  set b := hint.collectedBasis fun μ => Module.finBasis F (g.eigenspace μ)
  set e := b.indexEquiv (Pi.basisFun F (Fin s))
  set b' := b.reindex e
  set ν : Fin s → F := fun i => (e.symm i).1
  have hb' : ∀ i, g (b' i) = ν i • b' i := fun i => by
    have : b' i ∈ g.eigenspace (ν i) := by
      rw [Basis.reindex_apply]
      exact hint.collectedBasis_mem _ _
    exact Module.End.mem_eigenspace_iff.1 this
  refine ⟨(Pi.basisFun F (Fin s)).toMatrix b', b'.toMatrix (Pi.basisFun F (Fin s)), ν,
    Basis.toMatrix_mul_toMatrix_flip _ _, ?_⟩
  have hPQ : (Pi.basisFun F (Fin s)).toMatrix b' * b'.toMatrix (Pi.basisFun F (Fin s)) = 1 :=
    Basis.toMatrix_mul_toMatrix_flip _ _
  suffices hMP : M ^ p ^ k * (Pi.basisFun F (Fin s)).toMatrix b' =
      (Pi.basisFun F (Fin s)).toMatrix b' * diagonal ν by
    rw [← hMP, Matrix.mul_assoc, hPQ, Matrix.mul_one]
  ext i j
  have h1 := congrFun (hb' j) i
  rw [← hfg, ← map_pow] at h1
  simp only [Matrix.toLinAlgEquiv'_apply] at h1
  rw [Matrix.mul_diagonal, Basis.toMatrix_apply, Pi.basisFun_repr, Matrix.mul_apply]
  simp only [Basis.toMatrix_apply, Pi.basisFun_repr]
  rw [mul_comm]
  simpa [mulVec, dotProduct] using h1

end FrameAux

open FrameAux

variable {F : Type*} [Field F]

/-- `c₁ c₂ = diag(τM, τ⁻¹M, 1)`, `M = 1 + A`. -/
theorem frame_mul {r : Type*} [Fintype r] [DecidableEq r] (A Rp Rm : Matrix r r F) {τ : F}
    (hτ : τ ≠ 0) (hτ2 : τ ^ 2 ≠ 1) :
    frameC A Rp Rm τ 0 * frameC A Rp Rm τ 1 = bdiag (τ • (1 + A)) (τ⁻¹ • (1 + A)) 1 := by
  change frameSinv τ * frameX₁ (1 + A) * frameS τ * (frameSinv τ * frameX₂ τ (1 + A) * frameS τ) = _
  calc _ = frameSinv τ * (frameX₁ (1 + A) * (frameS τ * frameSinv τ) * frameX₂ τ (1 + A) *
        frameS τ) := by simp only [Matrix.mul_assoc]
    _ = frameSinv τ * (frameS τ * bdiag (τ • (1 + A)) (τ⁻¹ • (1 + A)) 1) := by
        rw [S_mul_Sinv hτ hτ2, Matrix.mul_one, X₁_mul_X₂_mul_S τ hτ]
    _ = _ := by rw [← Matrix.mul_assoc, Sinv_mul_S hτ hτ2, Matrix.one_mul]

/-- `(c₁ c₂)^e = diag(τ^e M^e, τ^{-e} M^e, 1)`. -/
theorem frame_pow_eq {r : Type*} [Fintype r] [DecidableEq r] (A Rp Rm : Matrix r r F) {τ : F}
    (hτ : τ ≠ 0) (hτ2 : τ ^ 2 ≠ 1) (e : ℕ) :
    (frameC A Rp Rm τ 0 * frameC A Rp Rm τ 1) ^ e =
      bdiag (τ ^ e • (1 + A) ^ e) ((τ ^ e)⁻¹ • (1 + A) ^ e) 1 := by
  rw [frame_mul A Rp Rm hτ hτ2, bdiag_pow, smul_pow, smul_pow, inv_pow, one_pow]

/-- **(c₁c₂)^e = d(τ^e)** when `M^e = 1`. -/
theorem frame_pow {r : Type*} [Fintype r] [DecidableEq r] (A Rp Rm : Matrix r r F) {τ : F}
    (hτ : τ ≠ 0) (hτ2 : τ ^ 2 ≠ 1) {e : ℕ} (he : (1 + A) ^ e = 1) :
    (frameC A Rp Rm τ 0 * frameC A Rp Rm τ 1) ^ e = torusD 1 1 (τ ^ e) := by
  rw [frame_pow_eq A Rp Rm hτ hτ2, he, torusD_eq]

/-- **The witness frame is a triple of conjugates of `h`**. Let `h − 1 = ι π` with `A = π ι`, `τ ≠
0`, `τ² ≠ 1`, `R₋` invertible. Then `c₁, c₂, c₃` lie in `SL` and are conjugate to `h`. -/
theorem exists_frame_isConj [IsAlgClosed F] {s : ℕ} {h : SpecialLinearGroup (Fin 3 × Fin s) F}
    (φ : RankFactorization ((toGLin h : End F (Fin 3 × Fin s → F)) - 1) s) {τ : F} (hτ : τ ≠ 0)
    (hτ2 : τ ^ 2 ≠ 1) (Rp Rm : Matrix (Fin s) (Fin s) F) (hRm : IsUnit Rm) :
    ∃ c : Fin 3 → SpecialLinearGroup (Fin 3 × Fin s) F, (∀ k, IsConj h (c k)) ∧
      ∀ k, (c k : Matrix (Fin 3 × Fin s) (Fin 3 × Fin s) F) =
        frameC (LinearMap.toMatrix' (φ.proj ∘ₗ φ.inc)) Rp Rm τ k := by
  set A := LinearMap.toMatrix' (φ.proj ∘ₗ φ.inc)
  have hM : IsUnit (1 + A).det := by rw [det_one_add φ]; exact isUnit_one
  have hRm' : IsUnit Rm.det := (Matrix.isUnit_iff_isUnit_det Rm).1 hRm
  have hζ := zeta_ne_zero hτ hτ2
  have key : ∀ k, ∃ hdet : (frameC A Rp Rm τ k).det = 1, IsConj h ⟨_, hdet⟩ := by
    intro k
    fin_cases k
    · refine conj_of_factor φ (ι := frameSinv τ ⬝ col ![1, 0, 0])
        (π := row ![A, 1, 0] ⬝ frameS τ) (ι' := row ![1, 0, 0] ⬝ frameS τ)
        (π' := frameSinv τ ⬝ col ![0, 1, 0]) ?_ ?_ ?_ ?_
      · change frameSinv τ * frameX₁ (1 + A) * frameS τ = _
        rw [X₁_eq, add_sub_cancel_left, conj_eq hτ hτ2]
      all_goals rw [row_S_Sinv_col hτ hτ2, row_mul_col]; simp [Fin.sum_univ_three]
      rfl
    · refine conj_of_factor φ (ι := frameSinv τ ⬝ col ![0, 1, 0])
        (π := row ![frameZeta τ • (1 + A), A, 0] ⬝ frameS τ) (ι' := row ![0, 1, 0] ⬝ frameS τ)
        (π' := frameSinv τ ⬝ col ![(frameZeta τ)⁻¹ • (1 + A)⁻¹, 0, 0]) ?_ ?_ ?_ ?_
      · change frameSinv τ * frameX₂ τ (1 + A) * frameS τ = _
        rw [X₂_eq, add_sub_cancel_left, conj_eq hτ hτ2]
      · rw [row_S_Sinv_col hτ hτ2, row_mul_col]; simp [Fin.sum_univ_three]
      · rw [row_S_Sinv_col hτ hτ2, row_mul_col]
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.mul_zero, add_zero,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_nonsing_inv _ hM,
          inv_mul_cancel₀ hζ, one_smul]
      · rw [row_S_Sinv_col hτ hτ2, row_mul_col]; simp [Fin.sum_univ_three]; rfl
    · refine conj_of_factor φ (ι := col ![1, 1, 1]) (π := row (frameR A Rp Rm))
        (ι' := row ![1, 0, 0]) (π' := col ![0, Rm⁻¹, 0]) ?_ ?_ ?_ ?_
      · exact c₃_eq A Rp Rm
      all_goals rw [row_mul_col]
      all_goals simp [Fin.sum_univ_three, frameR, Matrix.mul_nonsing_inv _ hRm']
      rfl
  choose hdet hconj using key
  exact ⟨fun k => ⟨_, hdet k⟩, hconj, fun k => rfl⟩

/-- **The witness frame and its torus, characteristic `p`, no finite-order hypothesis**. Let `F` be
algebraically closed, uncountable, of characteristic `p`, `h ∈ SL(Fin 3 × Fin s)` with `h − 1 = ι
π`, `A = π ι`, and `R₊, R₋` with `R₋` invertible. There is `τ ≠ 0`, `τ² ≠ 1`, such that the three
matrices `c₁, c₂, c₃` of the frame (`frameC`) lie in `SL`, are conjugate to `h`, and every subgroup
`H ∋ c₁, c₂` has the whole torus `d(t) = diag(t, t⁻¹, 1) ⊗ 1` (`torusD 1 1 t`, `t ≠ 0`) in its
Zariski closure.

*Proof.* `q = p^s ≥ s`; `M^q = P diag(ν) P⁻¹` (`exists_diag_pow_char`); `τ` avoids the countably
many roots of the Laurent monomials in `ν`; `(c₁c₂)^q = diag(τ^q M^q, τ^{-q} M^q, 1)`, and T5. -/
theorem exists_frame_charP [IsAlgClosed F] [Uncountable F] (p : ℕ) [Fact p.Prime] [CharP F p]
    {s : ℕ} {h : SpecialLinearGroup (Fin 3 × Fin s) F}
    (φ : RankFactorization ((toGLin h : End F (Fin 3 × Fin s → F)) - 1) s)
    (Rp Rm : Matrix (Fin s) (Fin s) F) (hRm : IsUnit Rm) :
    ∃ τ : F, τ ≠ 0 ∧ τ ^ 2 ≠ 1 ∧ ∃ c : Fin 3 → SpecialLinearGroup (Fin 3 × Fin s) F,
      (∀ k, IsConj h (c k)) ∧
      (∀ k, (c k : Matrix (Fin 3 × Fin s) (Fin 3 × Fin s) F) =
        frameC (LinearMap.toMatrix' (φ.proj ∘ₗ φ.inc)) Rp Rm τ k) ∧
      ∀ H : Subgroup (SpecialLinearGroup (Fin 3 × Fin s) F), c 0 ∈ H → c 1 ∈ H →
        ∀ t : F, t ≠ 0 →
          matPt (torusD 1 1 t : Matrix (Fin 3 × Fin s) (Fin 3 × Fin s) F) ∈ zcl (sgSet H) := by
  set A := LinearMap.toMatrix' (φ.proj ∘ₗ φ.inc)
  have hp : p.Prime := Fact.out
  set q := p ^ s
  have hq : s ≤ q := (Nat.lt_pow_self hp.one_lt).le
  obtain ⟨P, Q, ν, hQP, hMq⟩ := exists_diag_pow_char (p := p) (1 + A) hq
  have hν : ∀ k, ν k ≠ 0 := by
    have hdet : ((1 + A) ^ q).det = 1 := by rw [det_pow, det_one_add φ, one_pow]
    rw [hMq, det_mul, det_mul, det_diagonal, mul_comm, ← mul_assoc, ← det_mul, hQP, det_one,
      one_mul] at hdet
    intro k hk
    rw [Finset.prod_eq_zero (Finset.mem_univ k) hk] at hdet
    exact zero_ne_one hdet
  set S : Set F := Set.range fun n : Fin s → ℤ => ∏ k, ν k ^ n k
  obtain ⟨τ, hτ0, hτS⟩ := exists_pow_notMem S (Set.countable_range _)
  have hτ2 : τ ^ 2 ≠ 1 := fun h2 => hτS 2 two_pos ⟨0, by simp [h2]⟩
  obtain ⟨c, hconj, hc⟩ := exists_frame_isConj φ hτ0 hτ2 Rp Rm hRm
  refine ⟨τ, hτ0, hτ2, c, hconj, hc, fun H h0 h1 t ht => ?_⟩
  have hg : (c 0 * c 1) ^ q ∈ H := pow_mem (mul_mem h0 h1) q
  refine torusD_mem_zcl_of_eq_bdiag H hg (pow_ne_zero q hτ0) hQP hν ?_ ?_ ht
  · rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_mul, hc, hc,
      frame_pow_eq A Rp Rm hτ0 hτ2, hMq]
  · intro j hj n hn
    exact hτS (q * j) (Nat.mul_pos (pow_pos hp.pos s) hj) ⟨n, by rw [pow_mul, hn]⟩

/-- Finite-order variant of the torus statement: if `M^e = 1` (`e > 0`) and `τ ≠ 0` is not of
finite order, then `d(t) ∈ \bar H` for every `H ∋ c₁, c₂` and `t ≠ 0`. -/
theorem frame_torusD_mem_zcl_of_pow_eq_one {r : Type*} [Fintype r] [DecidableEq r]
    (A Rp Rm : Matrix r r F) {τ : F} (hτ : τ ≠ 0) (hτf : ¬ IsOfFinOrder τ) {e : ℕ} (he : 0 < e)
    (hMe : (1 + A) ^ e = 1) (H : Subgroup (SpecialLinearGroup (Fin 3 × r) F))
    {c₁ c₂ : SpecialLinearGroup (Fin 3 × r) F} (hc₁ : (c₁ : Matrix _ _ F) = frameC A Rp Rm τ 0)
    (hc₂ : (c₂ : Matrix _ _ F) = frameC A Rp Rm τ 1) (h₁ : c₁ ∈ H) (h₂ : c₂ ∈ H) {t : F}
    (ht : t ≠ 0) : matPt (torusD 1 1 t : Matrix (Fin 3 × r) (Fin 3 × r) F) ∈ zcl (sgSet H) := by
  have hτ2 : τ ^ 2 ≠ 1 := fun h2 => hτf ((isOfFinOrder_iff_pow_eq_one).2 ⟨2, two_pos, h2⟩)
  refine torusD_mem_zcl_of_eq_bdiag H (pow_mem (mul_mem h₁ h₂) e) (pow_ne_zero e hτ)
    (P := 1) (Q := 1) (Matrix.one_mul 1) (ν := fun _ => 1) (fun _ => one_ne_zero) ?_ ?_ ht
  · rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_mul, hc₁, hc₂,
      frame_pow_eq A Rp Rm hτ hτ2, hMe, diagonal_one, Matrix.mul_one, Matrix.mul_one]
  · intro j hj n hn
    simp only [_root_.one_zpow, Finset.prod_const_one, ← pow_mul] at hn
    exact hτf ((isOfFinOrder_iff_pow_eq_one).2 ⟨e * j, Nat.mul_pos he hj, hn⟩)

end Cited.Gerhardt
