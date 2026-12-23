import DiameterSLn.External.Halasi.Block

/-!
# The gauge triple

    M = gaugeM x y z a = !![0, 1, y/a; x, 0, 1; a, z, 0].

Their weights are `tr(N_1 N_0) = x`, `tr(N_2 N_0) = y`, `tr(N_2 N_1) = z` (for `a ≠ 0`), the two
triangle traces are `tr(N_0 N_2 N_1) = a` and `tr(N_0 N_1 N_2) = xyz/a`, and their sum
`d = triD x y z a = a + xyz/a` is `tr(N_2 (N_0 N_1 + N_1 N_0))` and `det M`.

`E0`, `E1`, `E2` and `Good` are the goodness conditions of §14.2, `GenG` is the group `⟨t_0(1),
t_1(1), t_2(1)⟩`.
-/

open Matrix Matrix.SpecialLinearGroup

namespace Cited.Halasi

variable {F : Type*} [Field F]

/-- The gauge pairing matrix `M i j = φ_j(u_i)` (§13.2): weights `x = w₀₁`, `y = w₀₂`, `z = w₁₂`,
triangle trace `a = M₀₁ M₁₂ M₂₀`. -/
def gaugeM (x y z a : F) : Matrix (Fin 3) (Fin 3) F := !![0, 1, y / a; x, 0, 1; a, z, 0]

theorem gaugeM_dot (x y z a : F) (i : Fin 3) :
    (fun k => gaugeM x y z a k i) ⬝ᵥ (Pi.single i 1 : Fin 3 → F) = 0 := by
  fin_cases i <;> simp [gaugeM, dotProduct, Fin.sum_univ_three]

/-- `t_i(c) = 1 + c e_i ⊗ φ_i`, `φ_i(e_k) = M k i`. -/
noncomputable def tg (x y z a : F) (i : Fin 3) (c : F) : SpecialLinearGroup (Fin 3) F :=
  tvmSL (gaugeM_dot x y z a i) c

/-- The sum of the two triangle traces, `d = a + xyz/a`. -/
def triD (x y z a : F) : F := a + x * y * z / a

/-- `E_0 = d² + xyz`. -/
def E0 (x y z d : F) : F := d ^ 2 + x * y * z

/-- `E_1 = σ₂ d² + σ₃ σ₁²`. -/
def E1 (x y z d : F) : F := (x * y + x * z + y * z) * d ^ 2 + x * y * z * (x + y + z) ^ 2

/-- `E_2 = (σ₂ + σ₃) d² + σ₃ (σ₁² + σ₃)`. -/
def E2 (x y z d : F) : F :=
  (x * y + x * z + y * z + x * y * z) * d ^ 2 + x * y * z * ((x + y + z) ^ 2 + x * y * z)

/-- A *good* invariant `(x, y, z, d)`. (The fourth argument is called `D` only because the field `d`
would shadow it.) -/
structure Good (x y z D : F) : Prop where
  xyz : x * y * z ≠ 0
  d : D ≠ 0
  e0 : E0 x y z D ≠ 0
  e1 : E1 x y z D ≠ 0
  e2 : E2 x y z D ≠ 0

/-- `G = ⟨t_0(1), t_1(1), t_2(1)⟩`. -/
def GenG (x y z a : F) : Subgroup (SpecialLinearGroup (Fin 3) F) :=
  Subgroup.closure {tg x y z a 0 1, tg x y z a 1 1, tg x y z a 2 1}

variable (x y z a : F)

/-- The column `φ_i` of the gauge. -/
theorem tg_coe (i : Fin 3) (c : F) :
    ((tg x y z a i c : SpecialLinearGroup (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) =
      1 + c • vecMulVec (Pi.single i 1) (fun k => gaugeM x y z a k i) := rfl

theorem tg_mul (i : Fin 3) (c c' : F) :
    tg x y z a i c * tg x y z a i c' = tg x y z a i (c + c') :=
  tvmSL_mul _ c c'

theorem tg_zero (i : Fin 3) : tg x y z a i 0 = 1 := tvmSL_zero _

theorem tg_inv (i : Fin 3) (c : F) : (tg x y z a i c)⁻¹ = tg x y z a i (-c) :=
  inv_eq_of_mul_eq_one_right (by rw [tg_mul, add_neg_cancel, tg_zero])

/-- In characteristic `2`, `t_i(c)` is an involution. -/
theorem tg_mul_self (h2 : (2 : F) = 0) (i : Fin 3) (c : F) :
    tg x y z a i c * tg x y z a i c = 1 := by
  rw [tg_mul, ← two_mul, h2, zero_mul, tg_zero]

theorem tg_one_mul_self (h2 : (2 : F) = 0) (i : Fin 3) : tg x y z a i 1 * tg x y z a i 1 = 1 :=
  tg_mul_self x y z a h2 i 1

theorem tg_mem_GenG (i : Fin 3) : tg x y z a i 1 ∈ GenG x y z a := by
  apply Subgroup.subset_closure
  fin_cases i <;> simp

theorem Nmat_tg (i : Fin 3) :
    Nmat (tg x y z a i 1) = vecMulVec (Pi.single i 1) (fun k => gaugeM x y z a k i) :=
  Nmat_tvmSL _

theorem Nmat_tg_c (i : Fin 3) (c : F) :
    ((tg x y z a i c : SpecialLinearGroup (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) =
      1 + c • Nmat (tg x y z a i 1) := by
  rw [tg_coe, Nmat_tg]

/-- `N_0`, `N_1`, `N_2` as explicit matrices. -/
theorem Nmat_tg_zero : Nmat (tg x y z a 0 1) = !![0, x, a; 0, 0, 0; 0, 0, 0] := by
  rw [Nmat_tg]; ext i j; fin_cases i <;> fin_cases j <;> simp [gaugeM, vecMulVec_apply]

theorem Nmat_tg_one : Nmat (tg x y z a 1 1) = !![0, 0, 0; 1, 0, z; 0, 0, 0] := by
  rw [Nmat_tg]; ext i j; fin_cases i <;> fin_cases j <;> simp [gaugeM, vecMulVec_apply]

theorem Nmat_tg_two : Nmat (tg x y z a 2 1) = !![0, 0, 0; 0, 0, 0; y / a, 1, 0] := by
  rw [Nmat_tg]; ext i j; fin_cases i <;> fin_cases j <;> simp [gaugeM, vecMulVec_apply]

/-! ### Weights and triangle traces -/

theorem trace_tg_one_zero : trace (Nmat (tg x y z a 1 1) * Nmat (tg x y z a 0 1)) = x := by
  rw [Nmat_tg_zero, Nmat_tg_one]
  simp [trace_fin_three]

theorem trace_tg_two_zero (ha : a ≠ 0) :
    trace (Nmat (tg x y z a 2 1) * Nmat (tg x y z a 0 1)) = y := by
  rw [Nmat_tg_zero, Nmat_tg_two]
  simp [trace_fin_three]
  field_simp

theorem trace_tg_two_one : trace (Nmat (tg x y z a 2 1) * Nmat (tg x y z a 1 1)) = z := by
  rw [Nmat_tg_one, Nmat_tg_two]
  simp [trace_fin_three]

/-- The triangle trace `tr(N_0 N_2 N_1) = M₀₁ M₁₂ M₂₀ = a`. -/
theorem trace_tg_triangle :
    trace (Nmat (tg x y z a 0 1) * Nmat (tg x y z a 2 1) * Nmat (tg x y z a 1 1)) = a := by
  rw [Nmat_tg_zero, Nmat_tg_one, Nmat_tg_two]
  simp [trace_fin_three]

/-- The other triangle trace `tr(N_0 N_1 N_2) = M₀₂ M₂₁ M₁₀ = xyz/a`. -/
theorem trace_tg_triangle' :
    trace (Nmat (tg x y z a 0 1) * Nmat (tg x y z a 1 1) * Nmat (tg x y z a 2 1)) =
      x * y * z / a := by
  rw [Nmat_tg_zero, Nmat_tg_one, Nmat_tg_two]
  simp [trace_fin_three]
  ring

/-- `d = tr(N_2 (N_0 N_1 + N_1 N_0)) = a + xyz/a`. -/
theorem trace_tg_triD :
    trace (Nmat (tg x y z a 2 1) *
      (Nmat (tg x y z a 0 1) * Nmat (tg x y z a 1 1) +
        Nmat (tg x y z a 1 1) * Nmat (tg x y z a 0 1))) = triD x y z a := by
  rw [Nmat_tg_zero, Nmat_tg_one, Nmat_tg_two, triD]
  simp [trace_fin_three]
  ring

/-- `det M = d` (in every characteristic: both non-zero terms are `3`-cycles). -/
theorem det_gaugeM : (gaugeM x y z a).det = triD x y z a := by
  rw [gaugeM, det_fin_three, triD]
  simp
  ring

end Cited.Halasi
