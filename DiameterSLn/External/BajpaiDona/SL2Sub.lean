import DiameterSLn.External.Halasi.Block

/-!
# Bajpai–Dona, type A: the subgroups `H(γ) ≅ SL_2`

Index type `n` (finite, decidable equality) with two distinguished indices `i ≠ j`; they play the
roles of `1` and `N`. `k` is any field (nothing here needs `k` algebraically
closed). `N = card n ≥ 2` is forced by `i ≠ j`.

* `xEl hij t = x(t) = 1 + t E_ij ∈ SL_n(k)` (`SpecialLinearGroup.transvection`).
* `tau i j g = τ(g) = g_ji (g⁻¹)_ji`; `Omega i j = Ω = {g | τ(g) ≠ 0}`.
* `tau_eq_trace : τ(g) = tr(x(1) g x(1) g⁻¹) − N`, and `tau_eq_trace_single :
  τ(g) = tr(E_ij g E_ij g⁻¹)` (the form used in L11.3).

For `γ` with `τ(γ) ≠ 0`:
* `Psub γ = P = ⟨e_i, γ e_i⟩` (`finrank_Psub : dim P = 2`),
  `Qsub γ = Q = ker e_jᵀ ∩ ker (e_jᵀ γ⁻¹)` (`mem_Qsub : w ∈ Q ↔ w_j = 0 ∧ (γ⁻¹ w)_j = 0`,
  `finrank_Qsub : dim Q = N − 2`), `isCompl_Psub_Qsub : k^N = P ⊕ Q`.
* `Hset γ = H(γ) = {h ∈ SL_N | h|_Q = id, h P ⊆ P}` (for invertible `h` and finite-dimensional
  `P`, `h P ⊆ P` is the same as `h P = P`).
* `phi hij γ hγ = φ_γ : SL_2(k) →* SL_N(k)`, `M ↦ 1 + E (M − 1) P_mat`, where the columns of `E`
  are the basis `f_1 = e_i`, `f_2 = γ e_i / γ_ji` of `P` and `P_mat` the dual functionals extended
  by `0` on `Q`. It is the block embedding `Cited.Halasi.sbHom` of the transvections `x(1)` and
  `γ x(1) γ⁻¹`. Results:
  - `phi_injective`;
  - `range_phi : Set.range φ_γ = H(γ)` (so `φ_γ : SL_2(k) ≅ H(γ)`; `phiEquiv` packages it);
  - `phi_u : φ_γ (u(t)) = x(t)` and `phi_l : φ_γ (l(τ(γ) t)) = γ x(t) γ⁻¹`, for all `t ∈ k`,
    with `u = Cited.Halasi.E12`, `l = Cited.Halasi.E21`;
  - `phi_mulVec_ei : φ_γ(M) e_i = M_00 e_i + M_10 f_2` (`φ_γ(M)` acts on `P` by `M` in the basis
    `f_1, f_2`), `phi_mulVec_of_mem_Qsub` (`φ_γ(M)` fixes `Q` pointwise);
  - `trace_phi : tr φ_γ(M) = tr M + (N − 2)`.

**What L11.2 uses.** `φ_γ` is an injective hom with image `H(γ)` (`range_phi`); `phi_u` and
`phi_l` for all `t` (giving `Δ'' ⊇ u(F_V) ∪ l(τ F_V)` and `h_a = x(a) γ x(1) γ⁻¹ ↦ u(a) l(τ)`);
`h_a ↦ u(a) l(τ)` is `map_mul` with `phi_u` and `phi_l` at `t = 1` (`phi_l` is stated with
`τ(γ) * t`, so `t = 1` gives `l(τ(γ) * 1)`); injectivity with `phi_u` gives
`φ_γ(M) = x(t) ↔ M = u(t)` (`phi_eq_xEl_iff`, i.e. `φ_γ⁻¹(V) = U`); `phi_mulVec_ei` reads off
whether `φ_γ(M)` fixes the line `k e_i` from the first column of `M`. `trace_phi` converts traces.
Nothing here needs `Γ`, `F_V` or algebraic closedness.
-/

open Matrix Matrix.SpecialLinearGroup Module
open Cited.Halasi (E12 E21 blockE blockP sbHom blockHom blockMat)

namespace Cited.BajpaiDona

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Field k] {i j : n}

/-! ### `x(t)` and `τ` -/

/-- `x(t) = 1 + t E_ij`. -/
def xEl (hij : i ≠ j) (t : k) : SpecialLinearGroup n k := SpecialLinearGroup.transvection hij t

theorem xEl_coe (hij : i ≠ j) (t : k) :
    (xEl hij t : Matrix n n k) = 1 + single i j t := rfl

theorem inv_mul_coe (g : SpecialLinearGroup n k) :
    ((g⁻¹ : SpecialLinearGroup n k) : Matrix n n k) * (g : Matrix n n k) = 1 :=
  congrArg Subtype.val (inv_mul_cancel g)

theorem mul_inv_coe (g : SpecialLinearGroup n k) :
    (g : Matrix n n k) * ((g⁻¹ : SpecialLinearGroup n k) : Matrix n n k) = 1 :=
  congrArg Subtype.val (mul_inv_cancel g)

/-- `τ(g) = g_ji (g⁻¹)_ji`. -/
def tau (i j : n) (g : SpecialLinearGroup n k) : k :=
  (g : Matrix n n k) j i * ((g⁻¹ : SpecialLinearGroup n k) : Matrix n n k) j i

/-- `Ω = {g | τ(g) ≠ 0}`. -/
def Omega (i j : n) : Set (SpecialLinearGroup n k) := {g | tau i j g ≠ 0}

theorem tau_eq_trace_single (g : SpecialLinearGroup n k) :
    tau i j g = trace (single i j (1 : k) * (g : Matrix n n k) * single i j 1 *
      ((g⁻¹ : SpecialLinearGroup n k) : Matrix n n k)) := by
  simp [tau, trace, Matrix.mul_apply, single_apply, Finset.sum_ite_eq, ite_and]

theorem tau_eq_trace (hij : i ≠ j) (g : SpecialLinearGroup n k) :
    tau i j g = trace ((xEl hij 1 * g * xEl hij 1 * g⁻¹ : SpecialLinearGroup n k) :
      Matrix n n k) - Fintype.card n := by
  have hg : (g : Matrix n n k) * ((g⁻¹ : SpecialLinearGroup n k) : Matrix n n k) = 1 := by
    exact congrArg Subtype.val (mul_inv_cancel g)
  have hg' : ((g⁻¹ : SpecialLinearGroup n k) : Matrix n n k) * (g : Matrix n n k) = 1 := by
    exact congrArg Subtype.val (inv_mul_cancel g)
  have e : ((xEl hij 1 * g * xEl hij 1 * g⁻¹ : SpecialLinearGroup n k) : Matrix n n k) =
      1 + single i j 1 + (g : Matrix n n k) * single i j 1 *
        ((g⁻¹ : SpecialLinearGroup n k) : Matrix n n k) +
      single i j (1 : k) * (g : Matrix n n k) * single i j 1 *
        ((g⁻¹ : SpecialLinearGroup n k) : Matrix n n k) := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, xEl_coe, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, hg]
    abel
  rw [e, trace_add, trace_add, trace_add, ← tau_eq_trace_single, trace_one,
    Matrix.trace_mul_cycle, hg', Matrix.one_mul, trace_single_eq_of_ne _ _ _ hij]
  ring

/-! ### The two transvections and their block -/

/-- `γ e_i`, the `i`-th column of `γ`. -/
def colv (i : n) (γ : SpecialLinearGroup n k) : n → k := (γ : Matrix n n k) *ᵥ Pi.single i 1

/-- `e_jᵀ γ⁻¹`, the `j`-th row of `γ⁻¹`. -/
def rowv (j : n) (γ : SpecialLinearGroup n k) : n → k :=
  Pi.single j 1 ᵥ* ((γ⁻¹ : SpecialLinearGroup n k) : Matrix n n k)

theorem single_dotProduct_single (hij : i ≠ j) :
    (Pi.single j (1 : k) : n → k) ⬝ᵥ Pi.single i 1 = 0 := by
  simp [hij]

theorem single_dotProduct_colv (γ : SpecialLinearGroup n k) :
    (Pi.single j (1 : k) : n → k) ⬝ᵥ colv i γ = (γ : Matrix n n k) j i := by
  simp [colv]

theorem rowv_dotProduct_single (γ : SpecialLinearGroup n k) :
    rowv j γ ⬝ᵥ (Pi.single i (1 : k) : n → k) =
      ((γ⁻¹ : SpecialLinearGroup n k) : Matrix n n k) j i := by
  simp [rowv]

theorem rowv_dotProduct_colv (hij : i ≠ j) (γ : SpecialLinearGroup n k) :
    rowv j γ ⬝ᵥ colv i γ = 0 := by
  have hg' : ((γ⁻¹ : SpecialLinearGroup n k) : Matrix n n k) * (γ : Matrix n n k) = 1 :=
    congrArg Subtype.val (inv_mul_cancel γ)
  rw [rowv, colv, dotProduct_mulVec, vecMul_vecMul, hg', vecMul_one]
  exact single_dotProduct_single hij

theorem tau_eq_mul (γ : SpecialLinearGroup n k) :
    tau i j γ = ((Pi.single j (1 : k) : n → k) ⬝ᵥ colv i γ) * (rowv j γ ⬝ᵥ Pi.single i 1) := by
  rw [single_dotProduct_colv, rowv_dotProduct_single, tau]

theorem tau_ne_zero_left {γ : SpecialLinearGroup n k} (hγ : tau i j γ ≠ 0) :
    (Pi.single j (1 : k) : n → k) ⬝ᵥ colv i γ ≠ 0 :=
  left_ne_zero_of_mul (tau_eq_mul (i := i) (j := j) γ ▸ hγ)

theorem tau_ne_zero_right {γ : SpecialLinearGroup n k} (hγ : tau i j γ ≠ 0) :
    rowv j γ ⬝ᵥ (Pi.single i (1 : k) : n → k) ≠ 0 :=
  right_ne_zero_of_mul (tau_eq_mul (i := i) (j := j) γ ▸ hγ)

/-- The columns `f_1 = e_i`, `f_2 = γ e_i / γ_ji` (a basis of `P`). -/
def Emat (i j : n) (γ : SpecialLinearGroup n k) : Matrix n (Fin 2) k :=
  blockE (Pi.single i 1) (Pi.single j 1) (colv i γ)

/-- The rows `e_jᵀ γ⁻¹ / (γ⁻¹)_ji`, `e_jᵀ` (dual to `f_1, f_2`, vanishing on `Q`). -/
def Pmat (i j : n) (γ : SpecialLinearGroup n k) : Matrix (Fin 2) n k :=
  blockP (Pi.single i 1) (Pi.single j 1) (rowv j γ)

theorem Pmat_mul_Emat (hij : i ≠ j) {γ : SpecialLinearGroup n k} (hγ : tau i j γ ≠ 0) :
    Pmat i j γ * Emat i j γ = 1 :=
  Cited.Halasi.blockP_mul_blockE (single_dotProduct_single hij) (rowv_dotProduct_colv hij γ)
    (tau_ne_zero_left hγ) (tau_ne_zero_right hγ)

/-- **`φ_γ : SL_2(k) → SL_N(k)`**, `M ↦ 1 + E (M − 1) P_mat`: the block embedding of the
transvections `x(1)` and `γ x(1) γ⁻¹` (`Cited.Halasi.sbHom`). -/
def phi (hij : i ≠ j) (γ : SpecialLinearGroup n k) (hγ : tau i j γ ≠ 0) :
    SpecialLinearGroup (Fin 2) k →* SpecialLinearGroup n k :=
  blockHom (Pmat_mul_Emat hij hγ)

section phi

variable (hij : i ≠ j) {γ : SpecialLinearGroup n k} (hγ : tau i j γ ≠ 0)
include hij hγ

theorem phi_coe (M : SpecialLinearGroup (Fin 2) k) :
    (phi hij γ hγ M : Matrix n n k) = 1 + Emat i j γ * ((M : Matrix (Fin 2) (Fin 2) k) - 1) *
      Pmat i j γ := rfl

theorem phi_injective : Function.Injective (phi hij γ hγ) :=
  Cited.Halasi.blockHom_injective _

omit [Fintype n] hij hγ in
theorem vecMulVec_single_single (t : k) :
    t • vecMulVec (Pi.single i (1 : k) : n → k) (Pi.single j 1) = single i j t := by
  ext a b
  simp only [Matrix.smul_apply, vecMulVec_apply, single_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp_all

/-- `φ_γ(u(t)) = x(t)`. -/
theorem phi_u (t : k) : phi hij γ hγ (E12 t) = xEl hij t := by
  apply Subtype.ext
  rw [phi, Cited.Halasi.blockHom_E12, xEl_coe, ← vecMulVec_single_single]
  congr 3

/-- `φ_γ(l(τ(γ) t)) = γ x(t) γ⁻¹`. -/
theorem phi_l (t : k) : phi hij γ hγ (E21 (tau i j γ * t)) = γ * xEl hij t * γ⁻¹ := by
  apply Subtype.ext
  have hg : (γ : Matrix n n k) * ((γ⁻¹ : SpecialLinearGroup n k) : Matrix n n k) = 1 :=
    congrArg Subtype.val (mul_inv_cancel γ)
  have h1 := tau_ne_zero_left (i := i) (j := j) hγ
  have h2 := tau_ne_zero_right (i := i) (j := j) hγ
  have e : ((γ * xEl hij t * γ⁻¹ : SpecialLinearGroup n k) : Matrix n n k) =
      1 + t • vecMulVec (colv i γ) (rowv j γ) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, xEl_coe,
      ← vecMulVec_single_single, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hg,
      Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul]
    rfl
  rw [e, phi, Cited.Halasi.blockHom_E21, tau_eq_mul]
  congr 1
  ext a b
  simp only [dotProduct_single, single_dotProduct, one_mul, mul_one] at h1 h2
  simp [Emat, Pmat, blockE, blockP, vecMulVec_apply]
  field_simp

end phi

/-! ### `P`, `Q` and `H(γ)` -/

/-- `P = ⟨e_i, γ e_i⟩`. -/
def Psub (i : n) (γ : SpecialLinearGroup n k) : Submodule k (n → k) :=
  Submodule.span k {Pi.single i 1, colv i γ}

/-- `Q = ker e_jᵀ ∩ ker (e_jᵀ γ⁻¹)`. -/
def Qsub (j : n) (γ : SpecialLinearGroup n k) : Submodule k (n → k) where
  carrier := {w | w j = 0 ∧ (((γ⁻¹ : SpecialLinearGroup n k) : Matrix n n k) *ᵥ w) j = 0}
  add_mem' := by
    intro a b ha hb
    simp_all [Matrix.mulVec_add]
  zero_mem' := by simp
  smul_mem' := by
    intro c w hw
    simp_all [Matrix.mulVec_smul]

theorem mem_Qsub {γ : SpecialLinearGroup n k} {w : n → k} :
    w ∈ Qsub j γ ↔ w j = 0 ∧ (((γ⁻¹ : SpecialLinearGroup n k) : Matrix n n k) *ᵥ w) j = 0 :=
  Iff.rfl

/-- `H(γ) = {h ∈ SL_N | h|_Q = id, h P ⊆ P}`. -/
def Hset (i j : n) (γ : SpecialLinearGroup n k) : Set (SpecialLinearGroup n k) :=
  {h | (∀ w ∈ Qsub j γ, (h : Matrix n n k) *ᵥ w = w) ∧
    ∀ v ∈ Psub i γ, (h : Matrix n n k) *ᵥ v ∈ Psub i γ}

section sub

variable (hij : i ≠ j) {γ : SpecialLinearGroup n k} (hγ : tau i j γ ≠ 0)
include hij hγ

omit hij in
theorem Psub_eq_range : Psub i γ = LinearMap.range (Emat i j γ).mulVecLin := by
  have h1 := tau_ne_zero_left (i := i) (j := j) hγ
  rw [Matrix.range_mulVecLin, Emat, blockE]
  change _ = Submodule.span k (Set.range ![_, _])
  rw [Matrix.range_cons_cons_empty, Psub, Submodule.span_insert, Submodule.span_insert,
    Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero h1))]

omit hij in
theorem Qsub_eq_ker : Qsub j γ = LinearMap.ker (Pmat i j γ).mulVecLin := by
  ext w
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Pmat,
    Cited.Halasi.blockP_mulVec_eq_zero_iff (tau_ne_zero_right hγ), mem_Qsub, single_dotProduct,
    rowv, ← dotProduct_mulVec, single_dotProduct]
  simp

theorem finrank_Psub : finrank k (Psub i γ) = 2 := by
  rw [Psub_eq_range hγ, LinearMap.finrank_range_of_inj, Module.finrank_fin_fun]
  intro c d h
  have := congrArg (Pmat i j γ *ᵥ ·) h
  simpa [Matrix.mulVec_mulVec, Pmat_mul_Emat hij hγ] using this

theorem finrank_Qsub : finrank k (Qsub j γ) = Fintype.card n - 2 := by
  have hr := LinearMap.finrank_range_add_finrank_ker (Pmat i j γ).mulVecLin
  have htop : LinearMap.range (Pmat i j γ).mulVecLin = ⊤ := by
    refine LinearMap.range_eq_top.2 fun c => ⟨Emat i j γ *ᵥ c, ?_⟩
    simp [Matrix.mulVec_mulVec, Pmat_mul_Emat hij hγ]
  rw [htop, finrank_top, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card] at hr
  rw [Qsub_eq_ker hγ]
  omega

/-- `k^N = P ⊕ Q`. -/
theorem isCompl_Psub_Qsub : IsCompl (Psub i γ) (Qsub j γ) := by
  have hPE := Pmat_mul_Emat hij hγ
  rw [Psub_eq_range hγ, Qsub_eq_ker hγ]
  constructor
  · rw [Submodule.disjoint_def]
    rintro v ⟨c, rfl⟩ hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      hPE, Matrix.one_mulVec] at hv
    simp [hv]
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro v
    obtain ⟨h1, h2⟩ := Cited.Halasi.decomp hPE v
    have := Submodule.add_mem_sup (LinearMap.mem_range_self (Emat i j γ).mulVecLin
      (Pmat i j γ *ᵥ v)) (show v - _ ∈ LinearMap.ker (Pmat i j γ).mulVecLin from h2)
    rw [Matrix.mulVecLin_apply, ← h1] at this
    exact this

theorem phi_mulVec_Emat (M : SpecialLinearGroup (Fin 2) k) (c : Fin 2 → k) :
    (phi hij γ hγ M : Matrix n n k) *ᵥ (Emat i j γ *ᵥ c) =
      Emat i j γ *ᵥ ((M : Matrix (Fin 2) (Fin 2) k) *ᵥ c) := by
  rw [Matrix.mulVec_mulVec, phi, Cited.Halasi.blockHom_mul_E, ← Matrix.mulVec_mulVec]

/-- `φ_γ(M)` fixes `Q` pointwise. -/
theorem phi_mulVec_of_mem_Qsub (M : SpecialLinearGroup (Fin 2) k) {w : n → k}
    (hw : w ∈ Qsub j γ) : (phi hij γ hγ M : Matrix n n k) *ᵥ w = w := by
  rw [Qsub_eq_ker hγ] at hw
  exact Cited.Halasi.blockHom_mulVec_of_P _ M hw

/-- `φ_γ(M) e_i = M_00 e_i + M_10 f_2` with `f_2 = γ e_i / γ_ji`: on `P`, `φ_γ(M)` acts by `M`
in the basis `f_1 = e_i`, `f_2`. -/
theorem phi_mulVec_ei (M : SpecialLinearGroup (Fin 2) k) :
    (phi hij γ hγ M : Matrix n n k) *ᵥ Pi.single i 1 =
      (M : Matrix (Fin 2) (Fin 2) k) 0 0 • Pi.single i 1 +
        (M : Matrix (Fin 2) (Fin 2) k) 1 0 • ((γ : Matrix n n k) j i)⁻¹ • colv i γ := by
  have e : (Pi.single i 1 : n → k) = Emat i j γ *ᵥ Pi.single 0 1 := by
    ext r
    simp [Emat, blockE, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [e, phi_mulVec_Emat hij hγ, ← e]
  have hd := single_dotProduct_colv (i := i) (j := j) γ
  ext r
  simp only [dotProduct] at hd
  simp [Emat, blockE, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hd]
  ring

/-- **`φ_γ` has image `H(γ)`.** -/
theorem range_phi : Set.range (phi hij γ hγ) = Hset i j γ := by
  have hPE := Pmat_mul_Emat hij hγ
  ext h
  constructor
  · rintro ⟨M, rfl⟩
    refine ⟨fun w hw => phi_mulVec_of_mem_Qsub hij hγ M hw, ?_⟩
    intro v hv
    rw [Psub_eq_range hγ] at hv ⊢
    obtain ⟨c, rfl⟩ := hv
    rw [Matrix.mulVecLin_apply, phi_mulVec_Emat hij hγ]
    exact ⟨_, rfl⟩
  · rintro ⟨hQ, hP⟩
    set E := Emat i j γ with hE
    set P := Pmat i j γ with hP'
    set M : Matrix (Fin 2) (Fin 2) k := P * (h : Matrix n n k) * E with hM
    have hv : ∀ v : n → k, (h : Matrix n n k) *ᵥ v = blockMat E P M *ᵥ v := by
      intro v
      obtain ⟨h1, h2⟩ := Cited.Halasi.decomp hPE v
      have hw : v - E *ᵥ (P *ᵥ v) ∈ Qsub j γ := by
        rw [Qsub_eq_ker hγ]
        exact h2
      rw [h1, Matrix.mulVec_add, Matrix.mulVec_add, hQ _ hw,
        Cited.Halasi.blockMat_mulVec_of_P (E := E) M h2,
        Matrix.mulVec_mulVec (M := blockMat E P M),
        Cited.Halasi.blockMat_mul_E hPE, ← Matrix.mulVec_mulVec]
      congr 1
      have hmem : (h : Matrix n n k) *ᵥ (E *ᵥ (P *ᵥ v)) ∈ Psub i γ := by
        refine hP _ ?_
        rw [Psub_eq_range hγ]
        exact ⟨_, rfl⟩
      rw [Psub_eq_range hγ] at hmem
      obtain ⟨d, hd⟩ := hmem
      rw [Matrix.mulVecLin_apply] at hd
      have hMd : M *ᵥ (P *ᵥ v) = d := by
        rw [hM, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hd,
          Matrix.mulVec_mulVec (M := P) (N := E), hPE, Matrix.one_mulVec]
      rw [hMd, hd]
    have key : (h : Matrix n n k) = blockMat E P M :=
      Matrix.ext_of_mulVec_single fun r => hv _
    have hdet : M.det = 1 := by
      rw [← Cited.Halasi.det_blockMat hPE M, ← key]
      exact h.2
    exact ⟨⟨M, hdet⟩, Subtype.ext key.symm⟩

/-- `φ_γ` is an isomorphism of `SL_2(k)` onto `H(γ)`. -/
noncomputable def phiEquiv : SpecialLinearGroup (Fin 2) k ≃* (phi hij γ hγ).range :=
  MonoidHom.ofInjective (phi_injective hij hγ)

theorem mem_range_phi_iff (h : SpecialLinearGroup n k) :
    h ∈ (phi hij γ hγ).range ↔ h ∈ Hset i j γ := by
  rw [MonoidHom.mem_range, ← range_phi hij hγ]
  rfl

/-- `tr φ_γ(M) = tr M + (N − 2)`. -/
theorem trace_phi (M : SpecialLinearGroup (Fin 2) k) :
    trace (phi hij γ hγ M : Matrix n n k) =
      trace (M : Matrix (Fin 2) (Fin 2) k) + ((Fintype.card n : k) - 2) := by
  rw [phi_coe, trace_add, trace_one, Matrix.trace_mul_cycle, Pmat_mul_Emat hij hγ,
    Matrix.one_mul, trace_sub, trace_one, Fintype.card_fin]
  push_cast
  ring

/-- `φ_γ(M) ∈ V` iff `M ∈ U`: `φ_γ(M) = x(t) ↔ M = u(t)`. -/
theorem phi_eq_xEl_iff (M : SpecialLinearGroup (Fin 2) k) (t : k) :
    phi hij γ hγ M = xEl hij t ↔ M = E12 t := by
  rw [← phi_u hij hγ t]
  exact (phi_injective hij hγ).eq_iff

end sub

end Cited.BajpaiDona
