import DiameterSLn.External.Gerhardt.Grading
import DiameterSLn.External.Gerhardt.LieBracket
import DiameterSLn.External.Gerhardt.Growth

/-!
# Block calculus for `c₃` and Lemma K

Coordinates `Fin 3 × r` (blocks `+, −, 0`, weights `wtZ = (1, −1, 0)`), standard frame
`S = S' = 1`. For `R : Fin 3 → M_r(F)` put `c₃ = 1 + 𝟙R` (`lkC`): its `(x, u)` block is
`δ_{xu} + R_u`. (`lkC (frameR A Rp Rm)` is, by definition, the `c₃` of `Frame.lean`.)
For `M⁻¹` given, `R''_i = −M⁻¹R_i` (`lkDpr`); `lkC R''` is `c₃⁻¹` when `∑ R_i = M − 1`
(`lkC_mul_lkC_dpr`).

## `Blocks` (§8.3)

For `X` in the single block `(u, v)`, `(c₃ X c₃⁻¹)_{xy} = (δ_{xu} + R_u) X_{uv} (δ_{vy} + R''_y)`
(`lkC_mul_lkBlk_mul`). Hence, with `ã` = `a` placed in block `(+, −)` (`lkBlk 0 1 a`):

* `π₂ Ad(c₃) ã = (𝒳a)~`, `𝒳 a = (1 + R₊) a (1 + R''₋)` (`lkOpX`);
* `π₂ Ad(c₃) π₋₂ Ad(c₃) ã = (𝒴a)~`, `𝒴 a = R₋R₊ a R''₊R''₋` (`lkOpY`);
* `π₂ Ad(c₃) h_D = ã₀`, `a₀ = (1 + R₊)R''₋ − R₋(1 + R''₋)` (`lkA0`);

and symmetrically on the block `(−, +)` with `R₊ ↔ R₋` (`π₋₂ Ad(c₃) h_D = −(a₀(R₋, R₊))~`).
`blocks`: for a subspace `L` stable under `Ad(c₃)` (with `c₃⁻¹ = lkC R''`) and the weight
projections and containing `h_D`, `{a : ã ∈ L}` contains `a₀` and is stable under `𝒳, 𝒴`, and the
same for the block `(−, +)` and the swapped data.

## `LemmaK` (§8.4)

`lemmaK`: for `F` infinite and `M` invertible there is a nonzero polynomial `P` in the entries of
`(R₊, R₋)` such that `P(R₊, R₋) ≠ 0` implies that every subspace of `M_r(F)` containing `a₀` and
stable under `𝒳, 𝒴` is all of `M_r(F)` (`IsKrylovFull`); `lemmaK_both` does both blocks at once.

*Proof.* (i) Certificate point (`isKrylovFull_cert`, `exists_isKrylovFull`):
`R₊ = Q diag(ρ) Q⁻¹`, `R₋ = M diag(q)`, with `Q = 1 + tJ` (`J` the all-ones matrix; `t` chosen so
that `Q` and `Q⁻¹` have no zero entry, `exists_Q`). Then `M⁻¹R₋ = diag(q)`, the `b_ij = Q e_i e_jᵀ`
are an eigenbasis of `𝒳` with eigenvalues `(1 + ρ_i)(1 − q_j)`, and the `b`-coordinates of
`𝒴 b_ij` are `ρ_i A'_{i'i} B'_{jj'}` with `A' = Q⁻¹M diag(q) Q`, `B' = M⁻¹Q diag(ρ) Q⁻¹ diag(q)`.
Under (a) distinct eigenvalues, (b) `ρ_i ≠ 0`, (c), (d) no zero entry in `A'`, `B'`, (e) `a₀ ≠ 0`,
the Lagrange projections (`mem_of_sum_mem_of_eigen`) give one `b_ij ∈ W`, then all
(`isKrylovFull_of_eigen`). Each of (a)–(e) is a nonzero polynomial in `(ρ, q)` (witnessed by an
explicit point), so (`F` infinite) they hold simultaneously. This is the certificate of §8.4 with
the generic conjugation put on `R₊` instead of `R₋`, which makes (c), (d) linear forms.
(ii) Polynomiality: the Krylov space at the certificate point is spanned by words `w(𝒳, 𝒴) a₀`;
choose `r²` linearly independent ones (`exists_det_ne_zero`); `P` is their determinant over the
polynomial ring (`lkKrylovPoly`), and `P ≠ 0` at a point gives fullness there
(`isKrylovFull_of_det_ne_zero`). No stabilisation-length argument is needed.

## The Levi algebra

`leviAlg_frame_subset`: if `L` is closed under brackets and contains every `ã` and every `b`
placed in `(−, +)`, then `L ⊇ 𝔩(U, Z) = sl(U) ⊕ 0` (`U` = blocks `+, −`, `Z` = block `0`).
`leviAlg_le_lieSub`: all of it for `L = lieSub H`, in the form `isZariskiDense_of_twoLevi`
consumes.
-/

open Matrix BDH BDH.StarAux

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace Cited.Gerhardt

section Defs

variable {S : Type*} [CommRing S] {r : Type*} [Fintype r] [DecidableEq r]

/-- `R'' = −M⁻¹R`, the blocks of `c₃⁻¹ − 1 = 𝟙R''`. -/
def lkDpr (Minv R : Matrix r r S) : Matrix r r S := -(Minv * R)

/-- `𝒳 a = (1 + R₊) a (1 + R''₋)`, the compression `π₂ Ad(c₃) π₂` on `M_r`. -/
def lkOpX (Minv Rp Rm a : Matrix r r S) : Matrix r r S :=
  (1 + Rp) * a * (1 + lkDpr Minv Rm)

/-- `𝒴 a = R₋R₊ a R''₊R''₋`, the compression `π₂ Ad(c₃) π₋₂ Ad(c₃) π₂` on `M_r`. -/
def lkOpY (Minv Rp Rm a : Matrix r r S) : Matrix r r S :=
  Rm * Rp * a * (lkDpr Minv Rp * lkDpr Minv Rm)

/-- `a₀ = (1 + R₊)R''₋ − R₋(1 + R''₋)`, the weight-2 block of `Ad(c₃) h_D`. -/
def lkA0 (Minv Rp Rm : Matrix r r S) : Matrix r r S :=
  (1 + Rp) * lkDpr Minv Rm - Rm * (1 + lkDpr Minv Rm)

end Defs

section Defs2

variable {F : Type} [Field F] {r : Type} [Fintype r] [DecidableEq r]

/-- The `3 × 3` block matrix with blocks `X i j` (same as `frameBlk` of `Frame.lean`). -/
def lkBlk3 (X : Fin 3 → Fin 3 → Matrix r r F) : Matrix (Fin 3 × r) (Fin 3 × r) F :=
  Matrix.of fun p q => X p.1 q.1 p.2 q.2

/-- `a` placed in the block `(u, v)`. -/
def lkBlk (u v : Fin 3) (a : Matrix r r F) : Matrix (Fin 3 × r) (Fin 3 × r) F :=
  lkBlk3 fun i j => if i = u ∧ j = v then a else 0

/-- `c₃ = 1 + 𝟙R`, `𝟙 = (1, 1, 1)ᵀ ⊗ 1`, `R = (R₀, R₁, R₂)`. -/
def lkC (R : Fin 3 → Matrix r r F) : Matrix (Fin 3 × r) (Fin 3 × r) F :=
  1 + Matrix.of fun p q => R q.1 p.2 q.2

/-- The **Krylov fullness** of `a₀` under `T₁, T₂`: every subspace containing `a₀` and stable under
`T₁` and `T₂` is everything. -/
def IsKrylovFull (T₁ T₂ : Matrix r r F → Matrix r r F) (a₀ : Matrix r r F) : Prop :=
  ∀ W : Submodule F (Matrix r r F), a₀ ∈ W → (∀ a ∈ W, T₁ a ∈ W) → (∀ a ∈ W, T₂ a ∈ W) → W = ⊤

/-- `U = U⁺ ⊕ U⁻`: the vectors vanishing on the block `0` (index `2`). -/
def frameU : Submodule F (Fin 3 × r → F) where
  carrier := {v | ∀ k, v (2, k) = 0}
  add_mem' := by intro a b ha hb k; simp [ha k, hb k]
  zero_mem' := by intro k; rfl
  smul_mem' := by intro c a ha k; simp [ha k]

/-- `Z`: the vectors supported on the block `0` (index `2`). -/
def frameZ : Submodule F (Fin 3 × r → F) where
  carrier := {v | ∀ p : Fin 3 × r, p.1 ≠ 2 → v p = 0}
  add_mem' := by intro a b ha hb p hp; simp [ha p hp, hb p hp]
  zero_mem' := by intro p _; rfl
  smul_mem' := by intro c a ha p hp; simp [ha p hp]

end Defs2

namespace LemmaKAux

variable {F : Type} [Field F] {r : Type} [Fintype r] [DecidableEq r]

theorem blk3_mul (X Y : Fin 3 → Fin 3 → Matrix r r F) :
    lkBlk3 X * lkBlk3 Y = lkBlk3 fun i j => ∑ k, X i k * Y k j := by
  ext p q
  simp only [lkBlk3, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.sum_apply]

theorem blk3_one :
    (1 : Matrix (Fin 3 × r) (Fin 3 × r) F) = lkBlk3 fun i j => if i = j then 1 else 0 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h : i = j
  · subst h; simp [lkBlk3, one_apply]
  · simp [lkBlk3, one_apply, h]

theorem blk3_add (X Y : Fin 3 → Fin 3 → Matrix r r F) :
    lkBlk3 X + lkBlk3 Y = lkBlk3 fun i j => X i j + Y i j := by
  ext p q; rfl

theorem blk3_sub (X Y : Fin 3 → Fin 3 → Matrix r r F) :
    lkBlk3 X - lkBlk3 Y = lkBlk3 fun i j => X i j - Y i j := by
  ext p q; rfl

theorem blk3_smul (c : F) (X : Fin 3 → Fin 3 → Matrix r r F) :
    c • lkBlk3 X = lkBlk3 fun i j => c • X i j := by
  ext p q; rfl

theorem blk3_inj {X Y : Fin 3 → Fin 3 → Matrix r r F} (h : lkBlk3 X = lkBlk3 Y) : X = Y := by
  funext i j; ext k l
  exact congrFun (congrFun h (i, k)) (j, l)

theorem lkC_eq (R : Fin 3 → Matrix r r F) :
    lkC R = lkBlk3 fun i j => (if i = j then 1 else 0) + R j := by
  rw [lkC, blk3_one, ← blk3_add]; rfl

/-- **(8.3)** `c₃ X c₃'' = ((δ_{xu} + R_u) a (δ_{vy} + R''_y))_{x,y}` for `X = a` in block
`(u, v)`. -/
theorem lkC_mul_lkBlk_mul (R R'' : Fin 3 → Matrix r r F) (u v : Fin 3) (a : Matrix r r F) :
    lkC R * lkBlk u v a * lkC R'' = lkBlk3 fun x y =>
      ((if x = u then 1 else 0) + R u) * a * ((if v = y then 1 else 0) + R'' y) := by
  rw [lkC_eq, lkC_eq, lkBlk, blk3_mul, blk3_mul]
  congr 1
  funext x y
  rw [Finset.sum_eq_single v]
  · rw [Finset.sum_eq_single u]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · intro b _ hb
    rw [Finset.sum_eq_zero]
    · simp
    · intro c _; simp [hb]
  · simp

/-- `c₃⁻¹ = 1 + 𝟙R''` (§8.3): if `MM⁻¹ = 1` and `R𝟙 = ∑ R_i = M − 1`, then
`lkC R * lkC R'' = 1` with `R'' = −M⁻¹R`. -/
theorem lkC_mul_lkC_dpr {M Minv : Matrix r r F} (hM : M * Minv = 1) (R : Fin 3 → Matrix r r F)
    (hR : ∑ i, R i = M - 1) : lkC R * lkC (fun i => lkDpr Minv (R i)) = 1 := by
  rw [lkC_eq, lkC_eq, blk3_mul, blk3_one]
  congr 1; funext x y
  simp only [add_mul, mul_add, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← Finset.sum_mul, hR]
  simp only [lkDpr, Matrix.sub_mul, Matrix.mul_neg, ← Matrix.mul_assoc, hM, Matrix.one_mul]
  abel

theorem wtProj_two (X : Fin 3 → Fin 3 → Matrix r r F) :
    wtProj 1 1 2 (lkBlk3 X) = lkBlk 0 1 (X 0 1) := by
  rw [wtProj_one]
  ext ⟨i, k⟩ ⟨j, l⟩
  fin_cases i <;> fin_cases j <;> simp [lkBlk, lkBlk3, wtZ]

theorem wtProj_neg_two (X : Fin 3 → Fin 3 → Matrix r r F) :
    wtProj 1 1 (-2) (lkBlk3 X) = lkBlk 1 0 (X 1 0) := by
  rw [wtProj_one]
  ext ⟨i, k⟩ ⟨j, l⟩
  fin_cases i <;> fin_cases j <;> simp [lkBlk, lkBlk3, wtZ]

theorem hD_one_eq : (hD 1 1 : Matrix (Fin 3 × r) (Fin 3 × r) F) = lkBlk 0 0 1 - lkBlk 1 1 1 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  fin_cases i <;> fin_cases j <;> simp [hD, lkBlk, lkBlk3, wtZ, one_apply]
  split_ifs <;> simp

theorem lkBlk_sub (u v : Fin 3) (a b : Matrix r r F) :
    lkBlk u v a - lkBlk u v b = lkBlk u v (a - b) := by
  rw [lkBlk, lkBlk, lkBlk, blk3_sub]
  congr 1; funext i j; split_ifs <;> simp

theorem lkBlk_neg (u v : Fin 3) (a : Matrix r r F) : -lkBlk u v a = lkBlk u v (-a) := by
  ext p q; simp only [lkBlk, lkBlk3, Matrix.neg_apply, Matrix.of_apply]; split_ifs <;> simp

end LemmaKAux

open LemmaKAux

section Blocks

variable {F : Type} [Field F] {r : Type} [Fintype r] [DecidableEq r]

/-- `π₂ Ad(c₃) ã = (𝒳a)~`. -/
theorem wtProj_two_conj_blk01 (Minv : Matrix r r F) (R : Fin 3 → Matrix r r F) (a : Matrix r r F) :
    wtProj 1 1 2 (lkC R * lkBlk 0 1 a * lkC (fun i => lkDpr Minv (R i))) =
      lkBlk 0 1 (lkOpX Minv (R 0) (R 1) a) := by
  rw [lkC_mul_lkBlk_mul, wtProj_two]; simp [lkOpX]

/-- `π₋₂ Ad(c₃) ã = (R₊ a R''₊)~` in block `(−, +)`. -/
theorem wtProj_neg_two_conj_blk01 (Minv : Matrix r r F) (R : Fin 3 → Matrix r r F)
    (a : Matrix r r F) :
    wtProj 1 1 (-2) (lkC R * lkBlk 0 1 a * lkC (fun i => lkDpr Minv (R i))) =
      lkBlk 1 0 (R 0 * a * lkDpr Minv (R 0)) := by
  rw [lkC_mul_lkBlk_mul, wtProj_neg_two]; simp

/-- `π₂ Ad(c₃) b̃ = (R₋ b R''₋)~` for `b` in block `(−, +)`. -/
theorem wtProj_two_conj_blk10 (Minv : Matrix r r F) (R : Fin 3 → Matrix r r F) (b : Matrix r r F) :
    wtProj 1 1 2 (lkC R * lkBlk 1 0 b * lkC (fun i => lkDpr Minv (R i))) =
      lkBlk 0 1 (R 1 * b * lkDpr Minv (R 1)) := by
  rw [lkC_mul_lkBlk_mul, wtProj_two]; simp

/-- `π₋₂ Ad(c₃) b̃ = ((1 + R₋) b (1 + R''₊))~` for `b` in block `(−, +)`. -/
theorem wtProj_neg_two_conj_blk10 (Minv : Matrix r r F) (R : Fin 3 → Matrix r r F)
    (b : Matrix r r F) :
    wtProj 1 1 (-2) (lkC R * lkBlk 1 0 b * lkC (fun i => lkDpr Minv (R i))) =
      lkBlk 1 0 (lkOpX Minv (R 1) (R 0) b) := by
  rw [lkC_mul_lkBlk_mul, wtProj_neg_two]; simp [lkOpX]

/-- `π₂ Ad(c₃) h_D = ã₀`. -/
theorem wtProj_two_conj_hD (Minv : Matrix r r F) (R : Fin 3 → Matrix r r F) :
    wtProj 1 1 2 (lkC R * hD 1 1 * lkC (fun i => lkDpr Minv (R i))) =
      lkBlk 0 1 (lkA0 Minv (R 0) (R 1)) := by
  rw [hD_one_eq, Matrix.mul_sub, Matrix.sub_mul, lkC_mul_lkBlk_mul, lkC_mul_lkBlk_mul, blk3_sub,
    wtProj_two]
  simp [lkA0]

/-- `π₋₂ Ad(c₃) h_D = −(a₀(R₋, R₊))~` in block `(−, +)`. -/
theorem wtProj_neg_two_conj_hD (Minv : Matrix r r F) (R : Fin 3 → Matrix r r F) :
    wtProj 1 1 (-2) (lkC R * hD 1 1 * lkC (fun i => lkDpr Minv (R i))) =
      -lkBlk 1 0 (lkA0 Minv (R 1) (R 0)) := by
  rw [hD_one_eq, Matrix.mul_sub, Matrix.sub_mul, lkC_mul_lkBlk_mul, lkC_mul_lkBlk_mul, blk3_sub,
    wtProj_neg_two, lkBlk_neg]
  simp [lkA0]

/-- **Block calculus.** Let `L` be a subspace of `gl(V)` stable under `Ad(c₃)`
(`c₃ = lkC R`, `c₃⁻¹ = lkC R''`, `R'' = −M⁻¹R`) and under the weight projections `π_k` (frame
`S = S' = 1`), with `h_D ∈ L`. Then `𝔄 = {a : ã ∈ L}` contains `a₀(R₊, R₋)` and is stable under
`𝒳(R₊, R₋)` and `𝒴(R₊, R₋)`; and `𝔅 = {b : b placed in (−, +) lies in L}` contains
`a₀(R₋, R₊)` and is stable under `𝒳(R₋, R₊)` and `𝒴(R₋, R₊)`. -/
theorem blocks (L : Submodule F (Matrix (Fin 3 × r) (Fin 3 × r) F)) (Minv : Matrix r r F)
    (R : Fin 3 → Matrix r r F)
    (hc : ∀ X ∈ L, lkC R * X * lkC (fun i => lkDpr Minv (R i)) ∈ L)
    (hπ : ∀ X ∈ L, ∀ k : ℤ, wtProj 1 1 k X ∈ L) (hD : (hD 1 1 : Matrix (Fin 3 × r) _ F) ∈ L) :
    (lkBlk 0 1 (lkA0 Minv (R 0) (R 1)) ∈ L ∧
      ∀ a, lkBlk 0 1 a ∈ L → lkBlk 0 1 (lkOpX Minv (R 0) (R 1) a) ∈ L ∧
        lkBlk 0 1 (lkOpY Minv (R 0) (R 1) a) ∈ L) ∧
    (lkBlk 1 0 (lkA0 Minv (R 1) (R 0)) ∈ L ∧
      ∀ b, lkBlk 1 0 b ∈ L → lkBlk 1 0 (lkOpX Minv (R 1) (R 0) b) ∈ L ∧
        lkBlk 1 0 (lkOpY Minv (R 1) (R 0) b) ∈ L) := by
  refine ⟨⟨?_, fun a ha => ⟨?_, ?_⟩⟩, ⟨?_, fun b hb => ⟨?_, ?_⟩⟩⟩
  · rw [← wtProj_two_conj_hD]; exact hπ _ (hc _ hD) 2
  · rw [← wtProj_two_conj_blk01]; exact hπ _ (hc _ ha) 2
  · have h1 := hπ _ (hc _ ha) (-2)
    rw [wtProj_neg_two_conj_blk01] at h1
    have h2 := hπ _ (hc _ h1) 2
    rw [wtProj_two_conj_blk10] at h2
    convert h2 using 2
    simp only [lkOpY, Matrix.mul_assoc]
  · have := L.neg_mem (hπ _ (hc _ hD) (-2))
    rwa [wtProj_neg_two_conj_hD, neg_neg] at this
  · rw [← wtProj_neg_two_conj_blk10]; exact hπ _ (hc _ hb) (-2)
  · have h1 := hπ _ (hc _ hb) 2
    rw [wtProj_two_conj_blk10] at h1
    have h2 := hπ _ (hc _ h1) (-2)
    rw [wtProj_neg_two_conj_blk01] at h2
    convert h2 using 2
    simp only [lkOpY, Matrix.mul_assoc]

end Blocks

section Krylov

/-! ### Words in `𝒳, 𝒴` and the Krylov determinant -/

variable {S : Type*} [CommRing S] {T : Type*} [CommRing T] {r : Type*} [Fintype r] [DecidableEq r]

/-- `w(𝒳, 𝒴) a` for a word `w` (`true` = `𝒴`, `false` = `𝒳`, applied right to left). -/
def lkWord (Minv Rp Rm : Matrix r r S) : List Bool → Matrix r r S → Matrix r r S
  | [], a => a
  | b :: w, a => if b then lkOpY Minv Rp Rm (lkWord Minv Rp Rm w a)
      else lkOpX Minv Rp Rm (lkWord Minv Rp Rm w a)

/-- The matrix whose column `κ` is the word `e κ` applied to `a₀`, flattened. -/
def lkKrylovMat (Minv Rp Rm : Matrix r r S) (e : r × r → List Bool) : Matrix (r × r) (r × r) S :=
  Matrix.of fun κ' κ => lkWord Minv Rp Rm (e κ) (lkA0 Minv Rp Rm) κ'.1 κ'.2

namespace LemmaKAux

theorem map_lkDpr (f : S →+* T) (Minv R : Matrix r r S) :
    (lkDpr Minv R).map f = lkDpr (Minv.map f) (R.map f) := by
  simp only [lkDpr, ← RingHom.mapMatrix_apply, map_neg, map_mul]

theorem map_lkOpX (f : S →+* T) (Minv Rp Rm a : Matrix r r S) :
    (lkOpX Minv Rp Rm a).map f = lkOpX (Minv.map f) (Rp.map f) (Rm.map f) (a.map f) := by
  simp only [lkOpX, lkDpr, ← RingHom.mapMatrix_apply, map_neg, map_mul, map_add, map_one]

theorem map_lkOpY (f : S →+* T) (Minv Rp Rm a : Matrix r r S) :
    (lkOpY Minv Rp Rm a).map f = lkOpY (Minv.map f) (Rp.map f) (Rm.map f) (a.map f) := by
  simp only [lkOpY, lkDpr, ← RingHom.mapMatrix_apply, map_neg, map_mul]

theorem map_lkA0 (f : S →+* T) (Minv Rp Rm : Matrix r r S) :
    (lkA0 Minv Rp Rm).map f = lkA0 (Minv.map f) (Rp.map f) (Rm.map f) := by
  simp only [lkA0, lkDpr, ← RingHom.mapMatrix_apply, map_neg, map_mul, map_add, map_one, map_sub]

theorem map_lkWord (f : S →+* T) (Minv Rp Rm : Matrix r r S) (w : List Bool) (a : Matrix r r S) :
    (lkWord Minv Rp Rm w a).map f = lkWord (Minv.map f) (Rp.map f) (Rm.map f) w (a.map f) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · simp only [lkWord, Bool.false_eq_true, ite_false, map_lkOpX, ih]
    · simp only [lkWord, ite_true, map_lkOpY, ih]

theorem map_lkKrylovMat (f : S →+* T) (Minv Rp Rm : Matrix r r S) (e : r × r → List Bool) :
    f.mapMatrix (lkKrylovMat Minv Rp Rm e) = lkKrylovMat (Minv.map f) (Rp.map f) (Rm.map f) e := by
  ext κ' κ
  simp only [RingHom.mapMatrix_apply, lkKrylovMat, Matrix.map_apply, Matrix.of_apply]
  rw [← map_lkA0, ← map_lkWord]; rfl

end LemmaKAux

open MvPolynomial in
/-- The generic matrices `R₊ = (X_{(false, a, b)})`, `R₋ = (X_{(true, a, b)})`. -/
noncomputable def lkGen {F : Type*} [Field F] (β : Bool) :
    Matrix r r (MvPolynomial (Bool × r × r) F) :=
  Matrix.of fun a b => X (β, a, b)

/-- The point `(R₊, R₋)` of the parameter space `F^{Bool × r × r}`. -/
def lkPt {F : Type*} [Field F] (Rp Rm : Matrix r r F) : Bool × r × r → F :=
  fun x => if x.1 then Rm x.2.1 x.2.2 else Rp x.2.1 x.2.2

open MvPolynomial in
/-- The **Krylov polynomial** of a family of words `e`: the determinant of `lkKrylovMat` at the
generic point, a polynomial in the entries of `(R₊, R₋)` (`M⁻¹` is a constant). -/
noncomputable def lkKrylovPoly {F : Type*} [Field F] (Minv : Matrix r r F) (e : r × r → List Bool) :
    MvPolynomial (Bool × r × r) F :=
  (lkKrylovMat (Minv.map C) (lkGen false) (lkGen true) e).det

end Krylov

section KrylovF

variable {F : Type} [Field F] {r : Type} [Fintype r] [DecidableEq r]

namespace LemmaKAux

open MvPolynomial

theorem eval_lkKrylovPoly (Minv : Matrix r r F) (e : r × r → List Bool) (Rp Rm : Matrix r r F) :
    eval (lkPt Rp Rm) (lkKrylovPoly Minv e) = (lkKrylovMat Minv Rp Rm e).det := by
  rw [lkKrylovPoly, RingHom.map_det, map_lkKrylovMat]
  congr 2
  · ext a b; simp
  · ext a b; simp [lkGen, lkPt]
  · ext a b; simp [lkGen, lkPt]

theorem lkWord_mem {Minv Rp Rm : Matrix r r F} {W : Submodule F (Matrix r r F)} {a : Matrix r r F}
    (ha : a ∈ W) (h1 : ∀ a ∈ W, lkOpX Minv Rp Rm a ∈ W) (h2 : ∀ a ∈ W, lkOpY Minv Rp Rm a ∈ W)
    (w : List Bool) : lkWord Minv Rp Rm w a ∈ W := by
  induction w with
  | nil => exact ha
  | cons b w ih => cases b
                   · exact h1 _ ih
                   · exact h2 _ ih

/-- A nonzero Krylov determinant gives Krylov fullness. -/
theorem isKrylovFull_of_det_ne_zero {Minv Rp Rm : Matrix r r F} {e : r × r → List Bool}
    (h : (lkKrylovMat Minv Rp Rm e).det ≠ 0) :
    IsKrylovFull (lkOpX Minv Rp Rm) (lkOpY Minv Rp Rm) (lkA0 Minv Rp Rm) := by
  intro W ha h1 h2
  rw [eq_top_iff]
  intro m _
  have hu : IsUnit (lkKrylovMat Minv Rp Rm e) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
  obtain ⟨y, hy⟩ := (Matrix.mulVec_surjective_iff_isUnit.2 hu) (fun κ => m κ.1 κ.2)
  have hm : m = ∑ κ, y κ • lkWord Minv Rp Rm (e κ) (lkA0 Minv Rp Rm) := by
    ext i j
    have := congrFun hy (i, j)
    simp only [Matrix.mulVec, dotProduct, lkKrylovMat, Matrix.of_apply] at this
    rw [← this, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun κ _ => ?_
    simp [mul_comm]
  rw [hm]
  exact W.sum_mem fun κ _ => W.smul_mem _ (lkWord_mem ha h1 h2 _)

/-- The flattening `M_r(F) → F^{r × r}`. -/
def flatL : Matrix r r F →ₗ[F] (r × r → F) where
  toFun m κ := m κ.1 κ.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem flatL_injective : Function.Injective (flatL (F := F) (r := r)) := by
  intro m m' h; ext i j; exact congrFun h (i, j)

/-- `𝒳` as a linear map. -/
def opXL (Minv Rp Rm : Matrix r r F) : Matrix r r F →ₗ[F] Matrix r r F where
  toFun := lkOpX Minv Rp Rm
  map_add' a b := by
    change (1 + Rp) * (a + b) * _ = (1 + Rp) * a * _ + (1 + Rp) * b * _
    rw [Matrix.mul_add (1 + Rp) a b, Matrix.add_mul]
  map_smul' c a := by simp [lkOpX]

/-- `𝒴` as a linear map. -/
def opYL (Minv Rp Rm : Matrix r r F) : Matrix r r F →ₗ[F] Matrix r r F where
  toFun := lkOpY Minv Rp Rm
  map_add' a b := by
    change Rm * Rp * (a + b) * _ = Rm * Rp * a * _ + Rm * Rp * b * _
    rw [Matrix.mul_add (Rm * Rp) a b, Matrix.add_mul]
  map_smul' c a := by simp [lkOpY]

/-- Krylov fullness gives a family of words with nonzero Krylov determinant. -/
theorem exists_det_ne_zero {Minv Rp Rm : Matrix r r F}
    (h : IsKrylovFull (lkOpX Minv Rp Rm) (lkOpY Minv Rp Rm) (lkA0 Minv Rp Rm)) :
    ∃ e : r × r → List Bool, (lkKrylovMat Minv Rp Rm e).det ≠ 0 := by
  set v : List Bool → Matrix r r F := fun w => lkWord Minv Rp Rm w (lkA0 Minv Rp Rm)
  set K := Submodule.span F (Set.range v)
  have hK : K = ⊤ := by
    refine h K (Submodule.subset_span ⟨[], rfl⟩) (fun a ha => ?_) (fun a ha => ?_)
    · change opXL Minv Rp Rm a ∈ K
      refine Submodule.span_induction (p := fun a _ => opXL Minv Rp Rm a ∈ K) ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨w, rfl⟩; exact Submodule.subset_span ⟨false :: w, rfl⟩
      · simp
      · intro x y _ _ hx hy; rw [map_add]; exact K.add_mem hx hy
      · intro c x _ hx; rw [map_smul]; exact K.smul_mem c hx
    · change opYL Minv Rp Rm a ∈ K
      refine Submodule.span_induction (p := fun a _ => opYL Minv Rp Rm a ∈ K) ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨w, rfl⟩; exact Submodule.subset_span ⟨true :: w, rfl⟩
      · simp
      · intro x y _ _ hx hy; rw [map_add]; exact K.add_mem hx hy
      · intro c x _ hx; rw [map_smul]; exact K.smul_mem c hx
  obtain ⟨κ, a, -, hsp, hli⟩ := exists_linearIndependent' F v
  have hsp' : ⊤ ≤ Submodule.span F (Set.range (v ∘ a)) := by rw [hsp]; exact hK.ge
  let b := Module.Basis.mk hli hsp'
  let e₀ := b.indexEquiv (Matrix.stdBasis F r r)
  refine ⟨a ∘ e₀.symm, ?_⟩
  have hli' : LinearIndependent F (flatL ∘ (v ∘ a) ∘ e₀.symm) :=
    (hli.comp _ e₀.symm.injective).map' flatL (LinearMap.ker_eq_bot.2 flatL_injective)
  have : (lkKrylovMat Minv Rp Rm (a ∘ e₀.symm)).col = flatL ∘ (v ∘ a) ∘ e₀.symm := by
    funext κ κ'; rfl
  rw [← this, Matrix.linearIndependent_cols_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at hli'
  exact hli'.ne_zero

end LemmaKAux

end KrylovF

section Cert

variable {F : Type} [Field F] {r : Type} [Fintype r] [DecidableEq r]

namespace LemmaKAux

/-- **Lagrange step.** If `T b_i = λ_i b_i` with the `λ_i` distinct and `W` is `T`-stable, then
`∑_{i ∈ s} c_i b_i ∈ W` implies `c_i b_i ∈ W` for every `i ∈ s`. -/
theorem mem_of_sum_mem_of_eigen {V : Type*} [AddCommGroup V] [Module F V] (W : Submodule F V)
    (T : V →ₗ[F] V) (hT : ∀ w ∈ W, T w ∈ W) {ι : Type*} [DecidableEq ι] (b : ι → V) (lam : ι → F)
    (hb : ∀ i, T (b i) = lam i • b i) (hlam : Function.Injective lam) (s : Finset ι) :
    ∀ c : ι → F, ∑ i ∈ s, c i • b i ∈ W → ∀ i ∈ s, c i • b i ∈ W := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    intro c hc
    rw [Finset.sum_insert hk] at hc
    have h1 : ∑ i ∈ s, (c i * (lam i - lam k)) • b i ∈ W := by
      have heq : T (c k • b k + ∑ i ∈ s, c i • b i) - lam k • (c k • b k + ∑ i ∈ s, c i • b i) =
          ∑ i ∈ s, (c i * (lam i - lam k)) • b i := by
        simp only [map_add, map_sum, map_smul, hb, smul_smul, smul_add, Finset.smul_sum]
        rw [add_sub_add_comm, ← Finset.sum_sub_distrib, mul_comm (c k), sub_self, zero_add]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← sub_smul]; congr 1; ring
      rw [← heq]
      exact W.sub_mem (hT _ hc) (W.smul_mem _ hc)
    have hs : ∀ i ∈ s, c i • b i ∈ W := by
      intro i hi
      have hne : lam i - lam k ≠ 0 :=
        sub_ne_zero.2 fun h => hk (hlam h ▸ hi)
      have := W.smul_mem (lam i - lam k)⁻¹ (ih (fun i => c i * (lam i - lam k)) h1 i hi)
      rwa [smul_smul, mul_comm (c i), ← mul_assoc, inv_mul_cancel₀ hne, one_mul] at this
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · have := W.sub_mem hc (W.sum_mem hs)
      rwa [add_sub_cancel_right] at this
    · exact hs i hi

theorem mul_single_mul_apply (A B : Matrix r r F) (i j i' j' : r) :
    (A * (Matrix.single i j (1 : F) : Matrix r r F) * B) i' j' = A i' i * B j j' := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp
  · intro k _ hk; rw [Matrix.mul_single_apply_of_ne (1 : F) i j i' k hk A, zero_mul]
  · simp

theorem diagonal_mul_single (d : r → F) (i j : r) (c : F) :
    diagonal d * Matrix.single i j c = d i • Matrix.single i j c := by
  ext a b
  rw [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  by_cases ha : i = a
  · subst ha; rfl
  · simp [Matrix.single, ha]

theorem single_mul_diagonal (d : r → F) (i j : r) (c : F) :
    Matrix.single i j c * diagonal d = d j • Matrix.single i j c := by
  ext a b
  rw [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases hb : j = b
  · subst hb; exact mul_comm _ _
  · simp [Matrix.single, hb]

/-- Expansion in the basis `b_ij = Q e_i e_jᵀ`. -/
theorem eq_sum_basis {Q Qinv : Matrix r r F} (hQ : Q * Qinv = 1) (a : Matrix r r F) :
    a = ∑ κ : r × r, (Qinv * a) κ.1 κ.2 • (Q * Matrix.single κ.1 κ.2 1) := by
  conv_lhs =>
    rw [← Matrix.one_mul a, ← hQ, Matrix.mul_assoc, Matrix.matrix_eq_sum_single (Qinv * a)]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [← Matrix.mul_smul, Matrix.smul_single, smul_eq_mul, mul_one]

/-- **Certificate step (abstract).** Let `b_ij = Q e_i e_jᵀ` be an eigenbasis of `T₁` with distinct
eigenvalues, and let the `b`-coordinates of `T₂ b_ij` be `ρ_i A'_{i'i} B'_{jj'}` with all
`ρ_i, A'_{i'i}, B'_{jj'}` nonzero. Then every nonzero `a₀` is Krylov full. -/
theorem isKrylovFull_of_eigen (T₁ T₂ : Matrix r r F →ₗ[F] Matrix r r F) {Q Qinv : Matrix r r F}
    (hQ : Q * Qinv = 1) (lam : r × r → F) (hlam : Function.Injective lam)
    (h1 : ∀ i j, T₁ (Q * Matrix.single i j 1) = lam (i, j) • (Q * Matrix.single i j 1))
    (ρ : r → F) (hρ : ∀ i, ρ i ≠ 0) (A' B' : Matrix r r F) (hA' : ∀ i j, A' i j ≠ 0)
    (hB' : ∀ i j, B' i j ≠ 0)
    (h2 : ∀ i j, Qinv * T₂ (Q * Matrix.single i j 1) = ρ i • (A' * Matrix.single i j 1 * B'))
    {a₀ : Matrix r r F} (ha₀ : a₀ ≠ 0) : IsKrylovFull T₁ T₂ a₀ := by
  intro W ha hT₁ hT₂
  set b : r × r → Matrix r r F := fun κ => Q * Matrix.single κ.1 κ.2 1
  have hcoef : ∀ a ∈ W, ∀ κ : r × r, (Qinv * a) κ.1 κ.2 ≠ 0 → b κ ∈ W := by
    intro a haW κ hκ
    have hsum : ∑ κ ∈ Finset.univ, (Qinv * a) κ.1 κ.2 • b κ ∈ W := by
      rw [← eq_sum_basis hQ a]; exact haW
    have := W.smul_mem ((Qinv * a) κ.1 κ.2)⁻¹ (mem_of_sum_mem_of_eigen W T₁ hT₁ b lam
      (fun κ => h1 κ.1 κ.2) hlam Finset.univ _ hsum κ (Finset.mem_univ _))
    rwa [smul_smul, inv_mul_cancel₀ hκ, one_smul] at this
  -- one basis vector
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ : r × r, (Qinv * a₀) κ.1 κ.2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply ha₀
    rw [eq_sum_basis hQ a₀]
    exact Finset.sum_eq_zero fun κ _ => by rw [hcon κ, zero_smul]
  have hb₀ := hcoef a₀ ha κ₀ hκ₀
  -- all basis vectors
  have hall : ∀ κ, b κ ∈ W := by
    intro κ
    refine hcoef _ (hT₂ _ hb₀) κ ?_
    change (Qinv * T₂ (Q * Matrix.single κ₀.1 κ₀.2 1)) κ.1 κ.2 ≠ 0
    rw [h2, Matrix.smul_apply, mul_single_mul_apply, smul_eq_mul]
    exact mul_ne_zero (hρ _) (mul_ne_zero (hA' _ _) (hB' _ _))
  rw [eq_top_iff]
  intro a _
  rw [eq_sum_basis hQ a]
  exact W.sum_mem fun κ _ => W.smul_mem _ (hall κ)

end LemmaKAux

open LemmaKAux

/-- **Lemma K, the certificate point** (§8.4, conjugation moved to `R₊`). Let `M⁻¹M = 1`,
`QQ⁻¹ = 1`, `R₊ = Q diag(ρ) Q⁻¹`, `R₋ = M diag(q)`. If (a) the `(1 + ρ_i)(1 − q_j)` are distinct,
(b) all `ρ_i ≠ 0`, (c) `Q⁻¹M diag(q) Q` and (d) `M⁻¹Q diag(ρ) Q⁻¹ diag(q)` have no zero entry, and
(e) `a₀ ≠ 0`, then `a₀` is Krylov full for `𝒳, 𝒴`. -/
theorem isKrylovFull_cert {M Minv Q Qinv : Matrix r r F} (hM : Minv * M = 1) (hQ : Q * Qinv = 1)
    (ρ q : r → F) (ha : Function.Injective fun κ : r × r => (1 + ρ κ.1) * (1 - q κ.2))
    (hb : ∀ i, ρ i ≠ 0) (hc : ∀ i' i, (Qinv * M * diagonal q * Q) i' i ≠ 0)
    (hd : ∀ j j', (Minv * Q * diagonal ρ * Qinv * diagonal q) j j' ≠ 0)
    (he : lkA0 Minv (Q * diagonal ρ * Qinv) (M * diagonal q) ≠ 0) :
    IsKrylovFull (lkOpX Minv (Q * diagonal ρ * Qinv) (M * diagonal q))
      (lkOpY Minv (Q * diagonal ρ * Qinv) (M * diagonal q))
      (lkA0 Minv (Q * diagonal ρ * Qinv) (M * diagonal q)) := by
  have hQ' : Qinv * Q = 1 := mul_eq_one_comm.1 hQ
  have hMX : ∀ X : Matrix r r F, Minv * (M * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hM, Matrix.one_mul]
  have hQX : ∀ X : Matrix r r F, Qinv * (Q * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hQ', Matrix.one_mul]
  refine isKrylovFull_of_eigen (opXL Minv _ _) (opYL Minv _ _) hQ _ ha ?_ ρ hb _ _ hc hd ?_ he
  · intro i j
    change lkOpX _ _ _ _ = _
    have e1 : (1 : Matrix r r F) + diagonal ρ = diagonal (fun k => 1 + ρ k) := by
      rw [← diagonal_one, diagonal_add]
    have e2 : (1 : Matrix r r F) + -diagonal q = diagonal (fun k => 1 - q k) := by
      rw [← diagonal_one, diagonal_neg, diagonal_add]; congr 1; funext k; ring
    have e3 : (1 + Q * diagonal ρ * Qinv) * (Q * Matrix.single i j 1) =
        Q * ((1 + diagonal ρ) * Matrix.single i j 1) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_assoc, hQX]
    simp only [lkOpX, lkDpr, hMX]
    rw [e3, e1, e2, diagonal_mul_single]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, single_mul_diagonal, smul_smul]
  · intro i j
    change Qinv * lkOpY _ _ _ _ = _
    simp only [lkOpY, lkDpr, neg_mul, mul_neg, neg_neg, Matrix.mul_assoc, hMX, hQX]
    rw [← Matrix.mul_assoc (diagonal ρ), diagonal_mul_single, Matrix.smul_mul]
    simp only [Matrix.mul_smul]

end Cert

section Generic

variable {F : Type} [Field F] {r : Type} [Fintype r] [DecidableEq r]

namespace LemmaKAux

open MvPolynomial

/-- An invertible matrix has no zero row. -/
theorem exists_ne_zero_of_mul_eq_one {A B : Matrix r r F} (h : A * B = 1) (i : r) :
    ∃ k, A i k ≠ 0 := by
  by_contra hc
  push Not at hc
  have := congrFun (congrFun h i) i
  rw [Matrix.mul_apply, Finset.sum_eq_zero (fun k _ => by rw [hc k, zero_mul]),
    Matrix.one_apply_eq] at this
  exact zero_ne_one this

theorem poly_ne_zero_of_eval {σ : Type*} {p : MvPolynomial σ F} (x : σ → F) (h : eval x p ≠ 0) :
    p ≠ 0 := fun hp => h (by rw [hp, map_zero])

/-- A matrix `Q` with `Q, Q⁻¹` both without zero entries: `Q = 1 + tJ`, `Q⁻¹ = 1 + uJ`,
`u = −t/(1 + nt)`, for `t` avoiding the roots of `t(1 + t)(1 + nt)(1 + (n − 1)t)`. -/
theorem exists_Q [Infinite F] :
    ∃ Q Qinv : Matrix r r F, Q * Qinv = 1 ∧ (∀ a b, Q a b ≠ 0) ∧ ∀ a b, Qinv a b ≠ 0 := by
  set n : F := (Fintype.card r : F)
  set p : Polynomial F := Polynomial.X * (1 + Polynomial.X) * (1 + Polynomial.C n * Polynomial.X) *
    (1 + Polynomial.C (n - 1) * Polynomial.X)
  have h1 : ∀ c : F, (1 + Polynomial.C c * Polynomial.X) ≠ 0 := fun c h => by
    simpa using congrArg (Polynomial.eval 0) h
  have hp : p ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero ?_) (h1 n)) (h1 (n - 1))
    simpa using h1 1
  obtain ⟨t, ht⟩ : ∃ t, p.eval t ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hp (Polynomial.funext fun t => by simpa using hc t)
  simp only [p, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
    Polynomial.eval_C, mul_ne_zero_iff] at ht
  obtain ⟨⟨⟨ht0, ht1⟩, htn⟩, htn1⟩ := ht
  set u : F := -t / (1 + n * t)
  have hu' : u * (1 + n * t) = -t := div_mul_cancel₀ _ htn
  have hu : u + t + n * t * u = 0 := by linear_combination hu'
  refine ⟨Matrix.of fun a b => (if a = b then 1 else 0) + t,
    Matrix.of fun a b => (if a = b then 1 else 0) + u, ?_, ?_, ?_⟩
  · ext a b
    simp only [Matrix.mul_apply, Matrix.of_apply, add_mul, mul_add, Finset.sum_add_distrib,
      ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Matrix.one_apply]
    have : (Fintype.card r : F) * (t * u) = n * t * u := by simp only [n]; ring
    rw [this]
    linear_combination hu
  · intro a b
    simp only [Matrix.of_apply]
    split_ifs
    · exact ht1
    · simpa using ht0
  · intro a b
    simp only [Matrix.of_apply]
    have hd : 1 + n * t ≠ 0 := by simpa using htn
    split_ifs
    · have h1u : 1 + u = (1 + (n - 1) * t) / (1 + n * t) := by
        rw [eq_div_iff hd]; linear_combination hu'
      rw [h1u]; exact div_ne_zero htn1 hd
    · simp only [zero_add, u]
      exact div_ne_zero (neg_ne_zero.2 ht0) hd

theorem mapMatrix_eval_map_C {σ : Type*} (x : σ → F) (A : Matrix r r F) :
    (eval x).mapMatrix (A.map C) = A := by
  ext a b; simp

theorem mapMatrix_eval_mapMatrix_C {σ : Type*} (x : σ → F) (A : Matrix r r F) :
    (eval x).mapMatrix ((C : F →+* MvPolynomial σ F).mapMatrix A) = A :=
  mapMatrix_eval_map_C x A

theorem mapMatrix_eval_diagonal {σ : Type*} (x : σ → F) (g : r → σ) :
    (eval x).mapMatrix (diagonal fun k => (X (g k) : MvPolynomial σ F)) = diagonal (x ∘ g) := by
  rw [RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _)]
  congr 1; funext k; simp

end LemmaKAux

open LemmaKAux MvPolynomial

/-- **Lemma K, existence of a certificate point.** For `F` infinite and `M⁻¹M = 1` there are
`(R₊, R₋)` at which `a₀` is Krylov full for `𝒳, 𝒴`. -/
theorem exists_isKrylovFull [Infinite F] {M Minv : Matrix r r F} (hM : Minv * M = 1) :
    ∃ Rp Rm : Matrix r r F,
      IsKrylovFull (lkOpX Minv Rp Rm) (lkOpY Minv Rp Rm) (lkA0 Minv Rp Rm) := by
  rcases isEmpty_or_nonempty r with hr | ⟨⟨a₀⟩⟩
  · refine ⟨0, 0, fun W _ _ _ => ?_⟩
    rw [eq_top_iff]; intro m _
    rw [Subsingleton.elim m 0]; exact W.zero_mem
  obtain ⟨Q, Qinv, hQ, hQe, hQie⟩ := exists_Q (F := F) (r := r)
  have hQ' : Qinv * Q = 1 := mul_eq_one_comm.1 hQ
  have hM' : M * Minv = 1 := mul_eq_one_comm.1 hM
  set gρ : r → MvPolynomial (r ⊕ r) F := fun k => X (Sum.inl k)
  set gq : r → MvPolynomial (r ⊕ r) F := fun k => X (Sum.inr k)
  set pa : (r × r) × (r × r) → MvPolynomial (r ⊕ r) F := fun κ =>
    (1 + gρ κ.1.1) * (1 - gq κ.1.2) - (1 + gρ κ.2.1) * (1 - gq κ.2.2)
  set pc : r → r → MvPolynomial (r ⊕ r) F := fun i' i =>
    (Qinv.map C * M.map C * diagonal gq * Q.map C : Matrix r r (MvPolynomial (r ⊕ r) F)) i' i
  set pd : r → r → MvPolynomial (r ⊕ r) F := fun j j' =>
    (Minv.map C * Q.map C * diagonal gρ * Qinv.map C * diagonal gq :
      Matrix r r (MvPolynomial (r ⊕ r) F)) j j'
  set pe : MvPolynomial (r ⊕ r) F :=
    (lkA0 (Minv.map C) (Q.map C * diagonal gρ * Qinv.map C) (M.map C * diagonal gq)) a₀ a₀
  -- evaluations
  have epa : ∀ x κ, eval x (pa κ) = (1 + x (Sum.inl κ.1.1)) * (1 - x (Sum.inr κ.1.2)) -
      (1 + x (Sum.inl κ.2.1)) * (1 - x (Sum.inr κ.2.2)) := by
    intro x κ; simp [pa, gρ, gq]
  have epc : ∀ x i' i, eval x (pc i' i) =
      (Qinv * M * diagonal (fun k => x (Sum.inr k)) * Q) i' i := by
    intro x i' i
    change ((eval x).mapMatrix (Qinv.map C * M.map C * diagonal gq * Q.map C)) i' i = _
    simp only [map_mul, mapMatrix_eval_map_C, gq, mapMatrix_eval_diagonal]; rfl
  have epd : ∀ x j j', eval x (pd j j') = (Minv * Q * diagonal (fun k => x (Sum.inl k)) * Qinv *
      diagonal (fun k => x (Sum.inr k))) j j' := by
    intro x j j'
    change ((eval x).mapMatrix
      (Minv.map C * Q.map C * diagonal gρ * Qinv.map C * diagonal gq)) j j' = _
    simp only [map_mul, mapMatrix_eval_map_C, gq, gρ, mapMatrix_eval_diagonal]; rfl
  have epe : ∀ x, eval x pe = (lkA0 Minv (Q * diagonal (fun k => x (Sum.inl k)) * Qinv)
      (M * diagonal (fun k => x (Sum.inr k)))) a₀ a₀ := by
    intro x
    change ((eval x).mapMatrix (lkA0 (Minv.map C) (Q.map C * diagonal gρ * Qinv.map C)
      (M.map C * diagonal gq))) a₀ a₀ = _
    rw [RingHom.mapMatrix_apply, map_lkA0]
    simp only [← RingHom.mapMatrix_apply, map_mul, mapMatrix_eval_mapMatrix_C, gq, gρ,
      mapMatrix_eval_diagonal]; rfl
  -- nonvanishing
  have hpa : ∀ κ ∈ (Finset.univ : Finset (r × r)).offDiag, pa κ ≠ 0 := by
    intro κ hκ
    obtain ⟨-, -, hne⟩ := Finset.mem_offDiag.1 hκ
    by_cases h1 : κ.1.1 = κ.2.1
    · have h2 : κ.1.2 ≠ κ.2.2 := fun h2 => hne (Prod.ext h1 h2)
      refine poly_ne_zero_of_eval (Sum.elim 0 (Pi.single κ.1.2 1)) ?_
      rw [epa]; simp [h2.symm]
    · refine poly_ne_zero_of_eval (Sum.elim (Pi.single κ.1.1 1) 0) ?_
      rw [epa]; simp [Ne.symm h1]
  have hpb : ∀ i ∈ (Finset.univ : Finset r), gρ i ≠ 0 :=
    fun i _ => poly_ne_zero_of_eval (fun _ => 1) (by simp [gρ])
  have hpc : ∀ i' ∈ (Finset.univ : Finset r), ∏ i, pc i' i ≠ 0 := by
    intro i' _
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    obtain ⟨k, hk⟩ := exists_ne_zero_of_mul_eq_one (A := Qinv * M) (B := Minv * Q)
      (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc M, hM', Matrix.one_mul, hQ']) i'
    refine poly_ne_zero_of_eval (Sum.elim 0 (Pi.single k 1)) ?_
    rw [epc]
    simp only [Sum.elim_inr]
    rw [diagonal_single, mul_single_mul_apply]
    exact mul_ne_zero hk (hQe _ _)
  have hpd : ∀ j ∈ (Finset.univ : Finset r), ∏ j', pd j j' ≠ 0 := by
    intro j _
    refine Finset.prod_ne_zero_iff.2 fun j' _ => ?_
    obtain ⟨k, hk⟩ := exists_ne_zero_of_mul_eq_one (A := Minv * Q) (B := Qinv * M)
      (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ, Matrix.one_mul, hM]) j
    refine poly_ne_zero_of_eval (Sum.elim (Pi.single k 1) (fun _ => 1)) ?_
    rw [epd]
    simp only [Sum.elim_inr, Sum.elim_inl]
    rw [diagonal_single, diagonal_one, Matrix.mul_one, mul_single_mul_apply]
    exact mul_ne_zero hk (hQie _ _)
  have hpe : pe ≠ 0 := by
    refine poly_ne_zero_of_eval (Sum.elim 0 (Pi.single a₀ 1)) ?_
    rw [epe]
    simp only [Sum.elim_inr, Sum.elim_inl, Pi.zero_apply]
    rw [diagonal_single, diagonal_zero, Matrix.mul_zero, Matrix.zero_mul]
    have hE : (Matrix.single a₀ a₀ (1 : F) : Matrix r r F) * Matrix.single a₀ a₀ 1 =
        Matrix.single a₀ a₀ 1 := by rw [Matrix.single_mul_single_same, mul_one]
    have : lkA0 Minv 0 (M * Matrix.single a₀ a₀ 1) = -Matrix.single a₀ a₀ 1 := by
      simp only [lkA0, lkDpr, ← Matrix.mul_assoc Minv, hM, Matrix.one_mul, add_zero,
        Matrix.mul_add, Matrix.mul_one, Matrix.mul_neg, Matrix.mul_assoc, hE, add_neg_cancel,
        sub_zero]
    rw [this]; simp
  set P := (∏ κ ∈ (Finset.univ : Finset (r × r)).offDiag, pa κ) * (∏ i, gρ i) *
    (∏ i', ∏ i, pc i' i) * (∏ j, ∏ j', pd j j') * pe
  have hP : P ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 hpa)
      (Finset.prod_ne_zero_iff.2 hpb)) (Finset.prod_ne_zero_iff.2 hpc))
      (Finset.prod_ne_zero_iff.2 hpd)) hpe
  obtain ⟨x, hx⟩ : ∃ x, eval x P ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hP (MvPolynomial.funext fun x => by rw [hc x, map_zero])
  simp only [P, map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hx
  obtain ⟨⟨⟨⟨hxa, hxb⟩, hxc⟩, hxd⟩, hxe⟩ := hx
  set ρ : r → F := fun k => x (Sum.inl k)
  set q : r → F := fun k => x (Sum.inr k)
  refine ⟨Q * diagonal ρ * Qinv, M * diagonal q, isKrylovFull_cert hM hQ ρ q ?_ ?_ ?_ ?_ ?_⟩
  · intro κ κ' h
    by_contra hne
    have := hxa (κ, κ') (Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩)
    rw [epa] at this
    exact this (sub_eq_zero.2 h)
  · intro i; have := hxb i (Finset.mem_univ _); simpa [gρ] using this
  · intro i' i; rw [← epc]; exact hxc i' (Finset.mem_univ _) i (Finset.mem_univ _)
  · intro j j'; rw [← epd]; exact hxd j (Finset.mem_univ _) j' (Finset.mem_univ _)
  · intro h0; apply hxe; rw [epe, h0]; rfl

/-- **Lemma K** (§8.4), every characteristic, any invertible `M`. For `F` infinite and
`MM⁻¹ = 1` there is a nonzero polynomial `P` in the entries of `(R₊, R₋)` (variables
`(false, a, b) ↦ (R₊)_{ab}`, `(true, a, b) ↦ (R₋)_{ab}`) such that wherever `P ≠ 0`, the smallest
subspace of `M_r(F)` containing `a₀` and stable under `𝒳, 𝒴` is all of `M_r(F)`. -/
theorem lemmaK [Infinite F] {M Minv : Matrix r r F} (hM : M * Minv = 1) :
    ∃ P : MvPolynomial (Bool × r × r) F, P ≠ 0 ∧ ∀ Rp Rm : Matrix r r F,
      eval (lkPt Rp Rm) P ≠ 0 →
        IsKrylovFull (lkOpX Minv Rp Rm) (lkOpY Minv Rp Rm) (lkA0 Minv Rp Rm) := by
  obtain ⟨Rp, Rm, hfull⟩ := exists_isKrylovFull (mul_eq_one_comm.1 hM)
  obtain ⟨e, he⟩ := exists_det_ne_zero hfull
  refine ⟨lkKrylovPoly Minv e, fun h0 => he ?_, fun Rp' Rm' h => ?_⟩
  · rw [← eval_lkKrylovPoly Minv e Rp Rm, h0, map_zero]
  · rw [eval_lkKrylovPoly] at h
    exact isKrylovFull_of_det_ne_zero h

/-- The swap `(β, a, b) ↦ (¬β, a, b)` of the parameter space (`R₊ ↔ R₋`). -/
def lkSwap {r : Type} : Bool × r × r → Bool × r × r := fun x => (!x.1, x.2)

/-- **Lemma K for both blocks.** One nonzero polynomial whose nonvanishing gives Krylov fullness
for `(R₊, R₋)` and for `(R₋, R₊)` (the blocks `(+, −)` and `(−, +)` of §8.3). -/
theorem lemmaK_both [Infinite F] {M Minv : Matrix r r F} (hM : M * Minv = 1) :
    ∃ P : MvPolynomial (Bool × r × r) F, P ≠ 0 ∧ ∀ Rp Rm : Matrix r r F,
      eval (lkPt Rp Rm) P ≠ 0 →
        IsKrylovFull (lkOpX Minv Rp Rm) (lkOpY Minv Rp Rm) (lkA0 Minv Rp Rm) ∧
        IsKrylovFull (lkOpX Minv Rm Rp) (lkOpY Minv Rm Rp) (lkA0 Minv Rm Rp) := by
  obtain ⟨P, hP, hfull⟩ := lemmaK hM
  have hsw : Function.Injective (lkSwap (r := r)) := by
    rintro ⟨b, a⟩ ⟨b', a'⟩ h
    simp only [lkSwap, Prod.mk.injEq, Bool.not_inj_iff] at h
    rw [h.1, h.2]
  have hpt : ∀ Rp Rm : Matrix r r F, lkPt Rp Rm ∘ lkSwap = lkPt Rm Rp := by
    intro Rp Rm; funext ⟨b, a, c⟩; cases b <;> rfl
  refine ⟨P * rename lkSwap P, mul_ne_zero hP ?_, fun Rp Rm h => ?_⟩
  · rw [Ne, ← map_zero (rename (R := F) lkSwap)]
    exact fun h => hP (rename_injective _ hsw h)
  · rw [map_mul, mul_ne_zero_iff, eval_rename, hpt] at h
    exact ⟨hfull _ _ h.1, hfull _ _ h.2⟩

end Generic

section Levi

variable {F : Type} [Field F] {r : Type} [Fintype r] [DecidableEq r]

namespace LemmaKAux

/-- `a ↦ ã` (block `(u, v)`) as a linear map. -/
def lkBlkL (u v : Fin 3) : Matrix r r F →ₗ[F] Matrix (Fin 3 × r) (Fin 3 × r) F where
  toFun := lkBlk u v
  map_add' a b := by
    ext p q; simp only [lkBlk, lkBlk3, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
  map_smul' c a := by
    ext p q; simp only [lkBlk, lkBlk3, Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

theorem single_eq_lkBlk (p q : Fin 3 × r) :
    (Matrix.single p q (1 : F) : Matrix (Fin 3 × r) (Fin 3 × r) F) =
      lkBlk p.1 q.1 (Matrix.single p.2 q.2 1) := by
  obtain ⟨i, a⟩ := p; obtain ⟨j, b⟩ := q
  ext ⟨i', a'⟩ ⟨j', b'⟩
  simp only [lkBlk, lkBlk3, Matrix.of_apply, Matrix.single, Prod.mk.injEq]
  by_cases h1 : i = i' <;> by_cases h2 : j = j' <;> simp [h1, h2, eq_comm]

/-- Brackets of matrix units. -/
theorem single_bracket {n : Type} [Fintype n] [DecidableEq n] {x y z : n} (hxz : x ≠ z) :
    (Matrix.single x y (1 : F) : Matrix n n F) * Matrix.single y z 1 -
      Matrix.single y z 1 * Matrix.single x y 1 = Matrix.single x z 1 := by
  rw [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne (1 : F) y z x (Ne.symm hxz),
    sub_zero, mul_one]

theorem single_bracket_diag {n : Type} [Fintype n] [DecidableEq n] (x y : n) :
    (Matrix.single x y (1 : F) : Matrix n n F) * Matrix.single y x 1 -
      Matrix.single y x 1 * Matrix.single x y 1 = Matrix.single x x 1 - Matrix.single y y 1 := by
  rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same, mul_one]

end LemmaKAux

open LemmaKAux

/-- **The Levi algebra from the two weight-`±2` blocks** (§8.5 step 2). If `L` is closed under
brackets and contains every `a` placed in block `(+, −)` and every `b` placed in block `(−, +)`,
then `L ⊇ 𝔩(U, Z) = sl(U) ⊕ 0`. Every characteristic. -/
theorem leviAlg_frame_subset (L : Submodule F (Matrix (Fin 3 × r) (Fin 3 × r) F))
    (hB : ∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L) (h01 : ∀ a, lkBlk 0 1 a ∈ L)
    (h10 : ∀ b, lkBlk 1 0 b ∈ L) : ∀ X ∈ leviAlg (frameU (F := F) (r := r)) frameZ, X ∈ L := by
  set E : Fin 3 × r → Fin 3 × r → Matrix (Fin 3 × r) (Fin 3 × r) F :=
    fun p q => Matrix.single p q 1
  -- mixed pairs
  have hmix : ∀ p q : Fin 3 × r, p.1 ≠ 2 → q.1 ≠ 2 → p.1 ≠ q.1 → E p q ∈ L := by
    rintro ⟨i, a⟩ ⟨j, b⟩ hi hj hij
    simp only [E, single_eq_lkBlk]
    simp only at hi hj hij
    fin_cases i <;> fin_cases j <;> simp_all
  -- the other block
  have hoth : ∀ p : Fin 3 × r, p.1 ≠ 2 → ∃ y : Fin 3 × r, y.1 ≠ 2 ∧ y.1 ≠ p.1 := by
    rintro ⟨i, a⟩ hi
    fin_cases i
    · exact ⟨(1, a), by simp, by simp⟩
    · exact ⟨(0, a), by simp, by simp⟩
    · exact absurd rfl hi
  have hoff : ∀ p q : Fin 3 × r, p.1 ≠ 2 → q.1 ≠ 2 → p ≠ q → E p q ∈ L := by
    intro p q hp hq hpq
    by_cases h : p.1 = q.1
    · obtain ⟨y, hy, hyp⟩ := hoth p hp
      have := hB _ (hmix p y hp hy (Ne.symm hyp)) _ (hmix y q hy hq (h ▸ hyp))
      rwa [single_bracket hpq] at this
    · exact hmix p q hp hq h
  have hdiag : ∀ p q : Fin 3 × r, p.1 ≠ 2 → q.1 ≠ 2 → E p p - E q q ∈ L := by
    intro p q hp hq
    by_cases hpq : p = q
    · rw [hpq, sub_self]; exact L.zero_mem
    have := hB _ (hoff p q hp hq hpq) _ (hoff q p hq hp (Ne.symm hpq))
    rwa [single_bracket_diag] at this
  intro X ⟨htr, hZ, hU⟩
  -- support of `X`
  have hsupp : ∀ p q : Fin 3 × r, X p q ≠ 0 → p.1 ≠ 2 ∧ q.1 ≠ 2 := by
    intro p q hpq
    have hcol : ∀ v : Fin 3 × r → F, (X *ᵥ Pi.single q 1) = v → X p q = v p := by
      rintro v rfl; simp
    by_cases hq : q.1 = 2
    · exfalso; apply hpq
      have hz : Pi.single q 1 ∈ (frameZ (F := F) (r := r)) := by
        intro p' hp'
        exact Pi.single_eq_of_ne (fun h => hp' (by rw [h]; exact hq)) _
      rw [hcol _ (hZ _ hz)]; rfl
    refine ⟨fun hp => hpq ?_, hq⟩
    have hu : Pi.single q 1 ∈ (frameU (F := F) (r := r)) := by
      intro k
      exact Pi.single_eq_of_ne (fun h => hq (by rw [← h])) _
    have := hU _ hu p.2
    rw [hcol _ rfl]
    obtain ⟨i, a⟩ := p
    simp only at hp
    rw [hp]; exact this
  rcases isEmpty_or_nonempty r with hr | ⟨⟨c⟩⟩
  · rw [Subsingleton.elim X 0]; exact L.zero_mem
  set p₀ : Fin 3 × r := (0, c)
  have hp₀ : p₀.1 ≠ 2 := by simp [p₀]
  set T : Fin 3 × r → Fin 3 × r → Matrix (Fin 3 × r) (Fin 3 × r) F := fun p q =>
    X p q • E p q - if p = q then X p p • E p₀ p₀ else 0
  have hX : X = ∑ p, ∑ q, T p q := by
    simp only [T, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.sum_smul]
    have : ∑ p, X p p = 0 := htr
    rw [this, zero_smul, sub_zero]
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp only [E, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hX]
  refine L.sum_mem fun p _ => L.sum_mem fun q _ => ?_
  by_cases h0 : X p q = 0
  · by_cases hpq : p = q
    · subst hpq
      simp only [T, ite_true, h0, zero_smul, sub_self]; exact L.zero_mem
    · simp only [T, hpq, ite_false, h0, zero_smul, sub_zero]; exact L.zero_mem
  obtain ⟨hp, hq⟩ := hsupp p q h0
  by_cases hpq : p = q
  · subst hpq
    simp only [T, ite_true, ← smul_sub]
    exact L.smul_mem _ (hdiag p p₀ hp hp₀)
  · simp only [T, hpq, ite_false, sub_zero]
    exact L.smul_mem _ (hoff p q hp hq hpq)

/-- **§8.3 + Lemma K + §8.5 step 2: `sl(U) ⊕ 0 ⊆ L`.** Let `H ≤ SL(Fin 3 × r)`, `c ∈ \bar H` with
`c = c₃ = lkC R` and `c⁻¹ = lkC R''` (`R'' = −M⁻¹R`), let `lieSub H` be stable under the weight
projections and contain `h_D` (Lemma 8.2), and let `a₀` be Krylov full for `𝒳, 𝒴` at `(R₊, R₋)`
and at `(R₋, R₊)` (Lemma K). Then `lieSub H ⊇ 𝔩(U, Z)`, in the form `hL` of
`isZariskiDense_of_twoLevi`. -/
theorem leviAlg_le_lieSub (H : Subgroup (SpecialLinearGroup (Fin 3 × r) F))
    (Minv : Matrix r r F) (R : Fin 3 → Matrix r r F) {c : SpecialLinearGroup (Fin 3 × r) F}
    (hc : c ∈ zclSub H) (hcR : (c : Matrix (Fin 3 × r) (Fin 3 × r) F) = lkC R)
    (hcR' : ((c⁻¹ : SpecialLinearGroup (Fin 3 × r) F) : Matrix (Fin 3 × r) (Fin 3 × r) F) =
      lkC fun i => lkDpr Minv (R i))
    (hπ : ∀ X : Matrix (Fin 3 × r) (Fin 3 × r) F, matPt X ∈ lieSub H →
      ∀ k : ℤ, matPt (wtProj 1 1 k X) ∈ lieSub H)
    (hD : matPt (hD 1 1 : Matrix (Fin 3 × r) (Fin 3 × r) F) ∈ lieSub H)
    (hK : IsKrylovFull (lkOpX Minv (R 0) (R 1)) (lkOpY Minv (R 0) (R 1)) (lkA0 Minv (R 0) (R 1)))
    (hK' : IsKrylovFull (lkOpX Minv (R 1) (R 0)) (lkOpY Minv (R 1) (R 0))
      (lkA0 Minv (R 1) (R 0))) :
    ∀ X ∈ leviAlg (frameU (F := F) (r := r)) frameZ, matPt X ∈ lieSub H := by
  set L : Submodule F (Matrix (Fin 3 × r) (Fin 3 × r) F) :=
    (lieSub H).comap (matPtLin (K := F))
  have hcL : ∀ X ∈ L, lkC R * X * lkC (fun i => lkDpr Minv (R i)) ∈ L := by
    intro X hX
    have := conj_mem_lieSub H hc hX
    rwa [hcR, hcR'] at this
  obtain ⟨⟨hA0, hA⟩, ⟨hB0, hBst⟩⟩ := blocks L Minv R hcL (fun X hX k => hπ X hX k) hD
  have h01 : ∀ a, lkBlk 0 1 a ∈ L := by
    have := hK (L.comap (lkBlkL 0 1)) hA0 (fun a ha => (hA a ha).1) (fun a ha => (hA a ha).2)
    intro a
    have ha : a ∈ L.comap (lkBlkL 0 1) := by rw [this]; trivial
    exact ha
  have h10 : ∀ b, lkBlk 1 0 b ∈ L := by
    have := hK' (L.comap (lkBlkL 1 0)) hB0 (fun b hb => (hBst b hb).1) (fun b hb => (hBst b hb).2)
    intro b
    have hb : b ∈ L.comap (lkBlkL 1 0) := by rw [this]; trivial
    exact hb
  have hbr : ∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L := fun X hX Y hY =>
    lieBracket_mem_tangentSpace H hX hY
  exact leviAlg_frame_subset L hbr h01 h10

end Levi

end Cited.Gerhardt
