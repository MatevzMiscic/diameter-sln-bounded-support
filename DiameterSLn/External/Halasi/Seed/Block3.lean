import DiameterSLn.External.Halasi.Seed.Gauge

/-!
# The 3-dimensional block

Three transvections `s, r, a` of `SL_n(F)` with non-zero weights `x = tr(N_r N_s)`, `y = tr(N_a
N_s)`, `z = tr(N_a N_r)` and `d = tr(N_a (N_s N_r + N_r N_s)) ≠ 0` are the image of the gauge triple
`t_0(1), t_1(1), t_2(1)` (`External/Halasi/Seed/Gauge.lean`) under a hom `ι : SL_3(F) →* SL_n(F)`,
with `ι(t_0(c)) = 1 + c N_s` for every `c`.

* `blockHomGen`: `M ↦ 1 + E (M - 1) P` for `P E = 1`, any block size (the `Fin 2` case is
  `blockHom` of `Block.lean`).
* `exists_block3`: the block. `E = [u_s | μ₁ u_r | μ₂ u_a]` with `μ₁ = φ_r(u_s)`, `μ₂ = μ₁
  φ_a(u_r)`; `Φ'` has rows `φ_s, φ_r/μ₁, φ_a/μ₂`, so that `Φ' E = Mᵀ` for the gauge matrix `M =
  gaugeM x y z aT`; and `P = (Mᵀ)⁻¹ Φ'`. Since `det M = a_T + b_T = d` (`det_gaugeM`) in every
  characteristic, no assumption on the characteristic is needed.
-/

open Matrix Matrix.SpecialLinearGroup

namespace Cited.Halasi

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

section BlockGen

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- `M ↦ 1 + E (M - 1) P`, any block size. -/
def blockMatGen (E : Matrix n m F) (P : Matrix m n F) (M : Matrix m m F) : Matrix n n F :=
  1 + E * (M - 1) * P

variable {E : Matrix n m F} {P : Matrix m n F}

theorem blockMatGen_mul (hPE : P * E = 1) (M M' : Matrix m m F) :
    blockMatGen E P (M * M') = blockMatGen E P M * blockMatGen E P M' := by
  have key : M * M' - 1 = (M - 1) + (M' - 1) + (M - 1) * (M' - 1) := by noncomm_ring
  have hmid : E * (M - 1) * P * (E * (M' - 1) * P) = E * ((M - 1) * (M' - 1)) * P := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P E, hPE, Matrix.one_mul]
  simp only [blockMatGen, key, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
    hmid]
  abel

theorem det_blockMatGen (hPE : P * E = 1) (M : Matrix m m F) :
    (blockMatGen E P M).det = M.det := by
  rw [blockMatGen, det_one_add_mul_comm, ← Matrix.mul_assoc, hPE, Matrix.one_mul,
    add_sub_cancel]

/-- `M ↦ 1 + E (M - 1) P` for `P E = 1`, any size (generalises `blockHom`, which is `Fin 2`). -/
def blockHomGen (hPE : P * E = 1) : SpecialLinearGroup m F →* SpecialLinearGroup n F where
  toFun M := ⟨blockMatGen E P M, by rw [det_blockMatGen hPE]; exact M.2⟩
  map_one' := Subtype.ext (by simp [blockMatGen])
  map_mul' M M' := Subtype.ext (blockMatGen_mul hPE M M')

theorem blockHomGen_coe (hPE : P * E = 1) (M : SpecialLinearGroup m F) :
    ((blockHomGen hPE M : SpecialLinearGroup n F) : Matrix n n F) = blockMatGen E P M := rfl

omit [Fintype n] [DecidableEq n] in
theorem mul_single_mul (E : Matrix n m F) (Q : Matrix m n F) (i : m) :
    E * single i i (1 : F) * Q = vecMulVec (Eᵀ i) (Q i) := by
  ext a b
  simp [Matrix.mul_apply, single, vecMulVec_apply, ite_and, ite_mul, Finset.sum_ite_eq]

end BlockGen

/-! ### Trace bookkeeping for rank-one matrices -/

omit [DecidableEq n] in
theorem trace_vecMulVec_mul₂ (u₁ f₁ u₂ f₂ : n → F) :
    trace (vecMulVec u₁ f₁ * vecMulVec u₂ f₂) = (f₁ ⬝ᵥ u₂) * (f₂ ⬝ᵥ u₁) := by
  simp only [vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_comm u₁ f₂]

omit [DecidableEq n] in
theorem trace_vecMulVec_mul₃ (u₁ f₁ u₂ f₂ u₃ f₃ : n → F) :
    trace (vecMulVec u₁ f₁ * vecMulVec u₂ f₂ * vecMulVec u₃ f₃) =
      (f₁ ⬝ᵥ u₂) * (f₂ ⬝ᵥ u₃) * (f₃ ⬝ᵥ u₁) := by
  simp only [vecMulVec_mul_vecMulVec, trace_vecMulVec, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm u₁ f₃]

/-- The column form of a gauge transvection: `e_i ⊗ φ_i = E_ii Mᵀ`. -/
theorem vecMulVec_single_col (M : Matrix (Fin 3) (Fin 3) F) (i : Fin 3) :
    vecMulVec (Pi.single i 1) (fun k => M k i) = single i i (1 : F) * Mᵀ := by
  ext a b
  fin_cases i <;> fin_cases a <;> simp [vecMulVec_apply, Matrix.mul_apply, single]

/-! ### The block -/

set_option linter.flexible false in
/-- Prop 10.6(3) with the §13.2 gauge: three transvections with non-zero weights and `d ≠ 0`
are the image of the gauge triple. -/
theorem exists_block3 {s r a : SpecialLinearGroup n F}
    (hs : s.IsTransvection) (hr : r.IsTransvection) (ha : a.IsTransvection)
    (hx : trace (Nmat r * Nmat s) ≠ 0) (hy : trace (Nmat a * Nmat s) ≠ 0)
    (hz : trace (Nmat a * Nmat r) ≠ 0)
    (hd : trace (Nmat a * (Nmat s * Nmat r + Nmat r * Nmat s)) ≠ 0) :
    let x := trace (Nmat r * Nmat s); let y := trace (Nmat a * Nmat s)
    let z := trace (Nmat a * Nmat r); let aT := trace (Nmat s * Nmat a * Nmat r)
    aT ≠ 0 ∧ triD x y z aT = trace (Nmat a * (Nmat s * Nmat r + Nmat r * Nmat s)) ∧
    ∃ ι : SpecialLinearGroup (Fin 3) F →* SpecialLinearGroup n F,
      (∀ c, (ι (tg x y z aT 0 c) : Matrix n n F) = 1 + c • Nmat s) ∧
      ι (tg x y z aT 1 1) = r ∧ ι (tg x y z aT 2 1) = a := by
  intro x y z aT
  obtain ⟨us, fs, -, -, hfus, hs'⟩ := (isTransvection_iff s).1 hs
  obtain ⟨ur, fr, -, -, hfur, hr'⟩ := (isTransvection_iff r).1 hr
  obtain ⟨ua, fa, -, -, hfua, ha'⟩ := (isTransvection_iff a).1 ha
  have hNs : Nmat s = vecMulVec us fs := by simp [Nmat, hs']
  have hNr : Nmat r = vecMulVec ur fr := by simp [Nmat, hr']
  have hNa : Nmat a = vecMulVec ua fa := by simp [Nmat, ha']
  have ex : x = (fr ⬝ᵥ us) * (fs ⬝ᵥ ur) := by
    simp only [x, hNs, hNr, trace_vecMulVec_mul₂]
  have ey : y = (fa ⬝ᵥ us) * (fs ⬝ᵥ ua) := by
    simp only [y, hNs, hNa, trace_vecMulVec_mul₂]
  have ez : z = (fa ⬝ᵥ ur) * (fr ⬝ᵥ ua) := by
    simp only [z, hNa, hNr, trace_vecMulVec_mul₂]
  have eaT : aT = (fs ⬝ᵥ ua) * (fa ⬝ᵥ ur) * (fr ⬝ᵥ us) := by
    simp only [aT, hNs, hNa, hNr, trace_vecMulVec_mul₃]
  have ed : trace (Nmat a * (Nmat s * Nmat r + Nmat r * Nmat s)) =
      (fs ⬝ᵥ ua) * (fa ⬝ᵥ ur) * (fr ⬝ᵥ us) + (fs ⬝ᵥ ur) * (fr ⬝ᵥ ua) * (fa ⬝ᵥ us) := by
    rw [hNs, hNr, hNa, Matrix.mul_add, trace_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      trace_mul_cycle, trace_vecMulVec_mul₃, trace_mul_cycle, trace_vecMulVec_mul₃]
    ring
  replace hx : (fr ⬝ᵥ us) * (fs ⬝ᵥ ur) ≠ 0 := by rw [← ex]; exact hx
  replace hy : (fa ⬝ᵥ us) * (fs ⬝ᵥ ua) ≠ 0 := by rw [← ey]; exact hy
  replace hz : (fa ⬝ᵥ ur) * (fr ⬝ᵥ ua) ≠ 0 := by rw [← ez]; exact hz
  have h1 : fr ⬝ᵥ us ≠ 0 := left_ne_zero_of_mul hx
  have h2 : fs ⬝ᵥ ur ≠ 0 := right_ne_zero_of_mul hx
  have h3 : fa ⬝ᵥ us ≠ 0 := left_ne_zero_of_mul hy
  have h4 : fs ⬝ᵥ ua ≠ 0 := right_ne_zero_of_mul hy
  have h5 : fa ⬝ᵥ ur ≠ 0 := left_ne_zero_of_mul hz
  have h6 : fr ⬝ᵥ ua ≠ 0 := right_ne_zero_of_mul hz
  have haT : aT ≠ 0 := by rw [eaT]; exact mul_ne_zero (mul_ne_zero h4 h5) h1
  have hD : triD x y z aT = trace (Nmat a * (Nmat s * Nmat r + Nmat r * Nmat s)) := by
    rw [ed, triD, ex, ey, ez, eaT]
    field_simp
  refine ⟨haT, hD, ?_⟩
  -- the block
  let E : Matrix n (Fin 3) F :=
    (Matrix.of ![us, (fr ⬝ᵥ us) • ur, ((fr ⬝ᵥ us) * (fa ⬝ᵥ ur)) • ua])ᵀ
  let Φ : Matrix (Fin 3) n F :=
    Matrix.of ![fs, (fr ⬝ᵥ us)⁻¹ • fr, ((fr ⬝ᵥ us) * (fa ⬝ᵥ ur))⁻¹ • fa]
  let M := gaugeM x y z aT
  have hΦE : Φ * E = Mᵀ := by
    have hrow : ∀ i j, (Φ * E) i j =
        (![fs, (fr ⬝ᵥ us)⁻¹ • fr, ((fr ⬝ᵥ us) * (fa ⬝ᵥ ur))⁻¹ • fa] i) ⬝ᵥ
          (![us, (fr ⬝ᵥ us) • ur, ((fr ⬝ᵥ us) * (fa ⬝ᵥ ur)) • ua] j) := fun _ _ => rfl
    ext i j
    rw [hrow]
    simp only [M, gaugeM, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;>
      simp [smul_dotProduct, dotProduct_smul, hfus, hfur, hfua] <;>
      first
        | (rw [ex])
        | (rw [ey, eaT]; field_simp)
        | (rw [ez]; field_simp)
        | (rw [eaT]; field_simp)
        | (field_simp)
  have hMdet : IsUnit Mᵀ.det := by
    rw [det_transpose, det_gaugeM, hD]
    exact hd.isUnit
  let P : Matrix (Fin 3) n F := Mᵀ⁻¹ * Φ
  have hPE : P * E = 1 := by
    simp only [P, Matrix.mul_assoc, hΦE]
    exact nonsing_inv_mul _ hMdet
  have hMP : Mᵀ * P = Φ := by
    simp only [P, ← Matrix.mul_assoc]
    rw [mul_nonsing_inv _ hMdet, Matrix.one_mul]
  have himg : ∀ (i : Fin 3) (c : F),
      ((blockHomGen hPE (tg x y z aT i c) : SpecialLinearGroup n F) : Matrix n n F) =
        1 + c • vecMulVec (Eᵀ i) (Φ i) := by
    intro i c
    have key : E * (single i i (1 : F) * Mᵀ) * P = E * single i i (1 : F) * Φ := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hMP, ← Matrix.mul_assoc]
    rw [blockHomGen_coe, blockMatGen, tg_coe, add_sub_cancel_left, vecMulVec_single_col,
      Matrix.mul_smul, Matrix.smul_mul, key, mul_single_mul]
  refine ⟨blockHomGen hPE, ?_, ?_, ?_⟩
  · intro c
    rw [himg, hNs]
    rfl
  · apply Subtype.ext
    rw [himg, hr', one_smul]
    congr 1
    ext k l
    simp [E, Φ, vecMulVec_apply]
    field_simp
  · apply Subtype.ext
    rw [himg, ha', one_smul]
    congr 1
    ext k l
    simp [E, Φ, vecMulVec_apply]
    field_simp

end Cited.Halasi
