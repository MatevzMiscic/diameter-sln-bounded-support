import DiameterSLn.External.Steinberg.Kolchin

/-!
# Flags, maximal `p`-subgroups and normalising an automorphism (steps C2)

Over an algebraically closed field `F` of characteristic `p`, algebraic over `F_p` (e.g. `F̄_p`),
with a linear order on `n` (in applications `letI := chosenLinearOrder n`).

## C2 (flags)

* `mem_upperGL_of_conj`: if `k⁻¹ U k ≤ U` in `GL_N` then `k ∈ B`. The proof is entrywise, by
  induction on the column, and uses only the root elements `x_ba(1)`, `b < a` (this is the
  uniqueness of the flag fixed by `U`, in matrix form).
* In `PGL`: `isPGroup_uPGL`, `mem_upperGL_of_le`, `map_conj_uPGL_eq_of_le` (`U ≤ kUk⁻¹` forces
  `k ∈ B` and equality), `normalizer_uPGL` (`N(U) = B`), `normalizer_uMinusPGL` (`N(U⁻) = B⁻`, via
  `w₀`), `bPGL_inf_bMinusPGL` (`B ∩ B⁻ = T`), `uPGL_inf_uMinusPGL` (`U ∩ U⁻ = 1`),
  `eq_uPGL_of_le`, `eq_map_conj_uPGL_of_le`, `isMaximalPGroup_iff` (the maximal `p`-subgroups
  are exactly the conjugates of `U`).

## C3 (opposite flags and normalisation)

* `det_block_ne_zero`, `exists_unip_mul_lower` (`GL_N`): if `U ∩ m U⁻ m⁻¹ = 1` then `m = u ℓ` with
  `u ∈ U`, `ℓ ∈ B⁻`.
* `exists_map_conj_uMinusPGL_eq` (in `PGL`), `map_tPGL_eq` (`T = N(U) ∩ N(U⁻)`),
  `isPGroup_map`, `isMaximalPGroup_map`.
* **Interface for S4**: `exists_inner_normalize`: for every `σ : PGL F o ≃* PGL F o` there is
  `h : GL n F` such that `σ' = MulAut.conj (toPGL o h) * σ` (so `σ' A = Ad(h) σ(A) Ad(h)⁻¹`) maps
  `U`, `U⁻` and `T` onto themselves.
-/

open Matrix Module

namespace Cited.Steinberg

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

local notation "scalar" => GeneralLinearGroup.scalar n

section Tri

variable [LinearOrder n]

omit [DecidableEq n] in
theorem upper_mul_diag {M N : Matrix n n F} (hM : M.BlockTriangular id) (hN : N.BlockTriangular id)
    (i : n) : (M * N) i i = M i i * N i i := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single i (fun k _ hk => ?_) (fun h => absurd (Finset.mem_univ i) h)
  rcases lt_or_gt_of_ne hk with h | h
  · rw [hM h, zero_mul]
  · rw [hN h, mul_zero]

/-- Elements of `U` are unipotent. -/
theorem isUnip_of_mem_unipGL {x : GL n F} (hx : x ∈ unipGL) : IsUnip x := by
  obtain ⟨h1, h2⟩ := mem_unipGL.1 hx
  have hT : (x.val - 1).IsUpperTriangular := fun i j hij => by
    rw [Matrix.sub_apply, h1 i j hij, one_apply_ne (ne_of_lt (show j < i from hij)).symm, sub_zero]
  have hc := charpoly_of_isUpperTriangular _ hT
  have hd : ∀ i, (x.val - 1) i i = 0 := fun i => by
    rw [Matrix.sub_apply, h2 i, one_apply_eq, sub_self]
  simp only [hd, map_zero, sub_zero, Finset.prod_const, Finset.card_univ] at hc
  refine ⟨Fintype.card n, ?_⟩
  have := aeval_self_charpoly (x.val - 1)
  rwa [hc, map_pow, Polynomial.aeval_X] at this

omit [DecidableEq n] in
theorem lower_mul_diag {M N : Matrix n n F} (hM : M.BlockTriangular OrderDual.toDual)
    (hN : N.BlockTriangular OrderDual.toDual) (i : n) : (M * N) i i = M i i * N i i := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single i (fun k _ hk => ?_) (fun h => absurd (Finset.mem_univ i) h)
  rcases lt_or_gt_of_ne hk with h | h
  · rw [hN (show OrderDual.toDual i < OrderDual.toDual k from h), mul_zero]
  · rw [hM (show OrderDual.toDual k < OrderDual.toDual i from h), zero_mul]

/-- `B` normalises `U`. -/
theorem conj_mem_unipGL {b x : GL n F} (hb : b ∈ upperGL) (hx : x ∈ unipGL) :
    b * x * b⁻¹ ∈ unipGL := by
  have hbi : b⁻¹ ∈ upperGL := inv_mem hb
  have hbx : b * x ∈ upperGL := mul_mem hb (unipGL_le_upperGL hx)
  refine mem_unipGL.2 ⟨mem_upperGL.1 (mul_mem hbx hbi), fun i => ?_⟩
  have h1 : (b * b⁻¹).val i i = 1 := by rw [mul_inv_cancel, Units.val_one, one_apply_eq]
  rw [Units.val_mul, upper_mul_diag hbx hbi, Units.val_mul,
    upper_mul_diag hb (unipGL_le_upperGL hx), (mem_unipGL.1 hx).2, mul_one,
    ← upper_mul_diag hb hbi, ← Units.val_mul, h1]

/-- `B⁻` normalises `U⁻`. -/
theorem conj_mem_unipLowerGL {b x : GL n F} (hb : b ∈ lowerGL) (hx : x ∈ unipLowerGL) :
    b * x * b⁻¹ ∈ unipLowerGL := by
  have hbi : b⁻¹ ∈ lowerGL := inv_mem hb
  have hbx : b * x ∈ lowerGL := mul_mem hb (unipLowerGL_le_lowerGL hx)
  refine mem_unipLowerGL.2 ⟨mem_lowerGL.1 (mul_mem hbx hbi), fun i => ?_⟩
  have h1 : (b * b⁻¹).val i i = 1 := by rw [mul_inv_cancel, Units.val_one, one_apply_eq]
  rw [Units.val_mul, lower_mul_diag hbx hbi, Units.val_mul,
    lower_mul_diag hb (unipLowerGL_le_lowerGL hx), (mem_unipLowerGL.1 hx).2, mul_one,
    ← lower_mul_diag hb hbi, ← Units.val_mul, h1]

/-- **C2, `GL` form.** If `k⁻¹ U k ≤ U`, then `k ∈ B`. (Already the root elements
`x_ba(1)`, `b < a`, suffice; entrywise, by induction on the column.) -/
theorem mem_upperGL_of_conj {k : GL n F} (hk : ∀ x ∈ unipGL, k⁻¹ * x * k ∈ unipGL) :
    k ∈ upperGL := by
  rw [mem_upperGL]
  intro a b hba
  induction b using WellFoundedLT.induction generalizing a with
  | _ b ih =>
  have hy := hk _ (rootElt_mem_unipGL hba 1)
  set y := k⁻¹ * rootElt b a 1 * k with hydef
  have hxy : rootElt b a 1 * k = k * y := by simp [y, mul_assoc]
  have e := congrArg (fun z : GL n F => z.val b b) hxy
  simp only [Units.val_mul] at e
  rw [rootElt_val hba.ne, Matrix.add_mul, one_mul, Matrix.add_apply, Matrix.single_mul_apply_same,
    one_mul, Matrix.mul_apply] at e
  rw [Finset.sum_eq_single b (fun c _ hc => ?_) (fun h => absurd (Finset.mem_univ b) h),
    (mem_unipGL.1 hy).2 b, mul_one] at e
  · linear_combination e
  · rcases lt_or_gt_of_ne hc with h | h
    · rw [ih c h b h, zero_mul]
    · rw [(mem_unipGL.1 hy).1 c b h, mul_zero]

end Tri

/-! ### The opposite-flag lemma -/

section Opposite

variable [LinearOrder n]

/-- Extension by zero from `{c // b ≤ c}` to `n`. -/
def extZ (b : n) (g : {c // b ≤ c} → F) : n → F := fun c => if h : b ≤ c then g ⟨c, h⟩ else 0

omit [Fintype n] [DecidableEq n] in
theorem extZ_of_not_le {b c : n} (g : {c // b ≤ c} → F) (h : ¬ b ≤ c) : extZ b g c = 0 := by
  simp [extZ, h]

omit [DecidableEq n] in
theorem sum_mul_extZ (b : n) (f : n → F) (g : {c // b ≤ c} → F) :
    ∑ c, f c * extZ b g c = ∑ c : {c // b ≤ c}, f c * g c := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun c => b ≤ c)]
  have h2 : ∑ c : {c // ¬ b ≤ c}, f c * extZ b g c = 0 :=
    Finset.sum_eq_zero fun c _ => by rw [extZ_of_not_le _ c.2, mul_zero]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [extZ, c.2]

omit [DecidableEq n] in
theorem sum_extZ_mul (b : n) (f : n → F) (g : {c // b ≤ c} → F) :
    ∑ c, extZ b g c * f c = ∑ c : {c // b ≤ c}, g c * f c := by
  simp_rw [mul_comm _ (f _)]
  exact sum_mul_extZ b f g

omit [Fintype n] [DecidableEq n] in
theorem extZ_ne_zero {b : n} {g : {c // b ≤ c} → F} (hg : g ≠ 0) : extZ b g ≠ 0 := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 hg
  intro h
  have := congrFun h c.1
  simp only [extZ, c.2, dite_true, Pi.zero_apply] at this
  exact hc this

/-- **Opposite flags, step 1.** If `U ∩ m U⁻ m⁻¹ = 1`, every lower right block
`(m_ac)_{a, c ≥ b}` of `m` is invertible. Otherwise a kernel vector `x` of the block and a kernel
vector `φ` of its transpose give `v = m x ≠ 0` supported on `{a < b}`, and the transvection
`1 + v φᵀ` lies in `U ∩ m U⁻ m⁻¹` and is not `1`. -/
theorem det_block_ne_zero {m : GL n F}
    (hm : ∀ y ∈ unipLowerGL, m * y * m⁻¹ ∈ unipGL → y = 1) (b : n) :
    (m.val.submatrix (Subtype.val : {c // b ≤ c} → n) Subtype.val).det ≠ 0 := by
  intro h
  obtain ⟨x', hx'0, hx'⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  obtain ⟨φ', hφ'0, hφ'⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  set x := extZ b x' with hxdef
  set φ := extZ b φ' with hφdef
  set v := m.val *ᵥ x with hvdef
  set ψ := φ ᵥ* m.val with hψdef
  have hv : ∀ a, b ≤ a → v a = 0 := by
    intro a ha
    have := congrFun hx' ⟨a, ha⟩
    change (m.val *ᵥ extZ b x') a = 0
    simp only [mulVec, dotProduct, submatrix_apply, Pi.zero_apply] at this ⊢
    rw [sum_mul_extZ]
    exact this
  have hψ : ∀ c, b ≤ c → ψ c = 0 := by
    intro c hc
    have := congrFun hφ' ⟨c, hc⟩
    change (extZ b φ' ᵥ* m.val) c = 0
    simp only [vecMul, dotProduct, submatrix_apply, Pi.zero_apply] at this ⊢
    rw [sum_extZ_mul]
    exact this
  have hx : ∀ c, ¬ b ≤ c → x c = 0 := fun c hc => extZ_of_not_le _ hc
  have hφ : ∀ c, ¬ b ≤ c → φ c = 0 := fun c hc => extZ_of_not_le _ hc
  have hφv : ∀ d, φ d * v d = 0 := fun d => by
    by_cases hd : b ≤ d
    · rw [hv d hd, mul_zero]
    · rw [hφ d hd, zero_mul]
  have hxψ : ∀ d, x d * ψ d = 0 := fun d => by
    by_cases hd : b ≤ d
    · rw [hψ d hd, mul_zero]
    · rw [hx d hd, zero_mul]
  set N := vecMulVec v φ with hNdef
  have hNN : N * N = 0 := by
    rw [hNdef, vecMulVec_mul, vecMul_vecMulVec]
    have : φ ⬝ᵥ v = 0 := Finset.sum_eq_zero fun d _ => hφv d
    rw [this, zero_smul, vecMulVec_zero]
  let X : GL n F := ⟨1 + N, 1 - N, by simp [add_mul, mul_sub, hNN], by
    simp [sub_mul, mul_add, hNN]⟩
  have hX : X ∈ unipGL := by
    refine mem_unipGL.2 ⟨fun a c hca => ?_, fun a => ?_⟩
    · change (1 + N) a c = 0
      rw [Matrix.add_apply, one_apply_ne hca.ne', zero_add, hNdef, vecMulVec_apply]
      by_cases ha : b ≤ a
      · rw [hv a ha, zero_mul]
      · rw [hφ c fun hbc => ha (hbc.trans hca.le), mul_zero]
    · change (1 + N) a a = 1
      rw [Matrix.add_apply, one_apply_eq, hNdef, vecMulVec_apply, mul_comm, hφv, add_zero]
  set y := m⁻¹ * X * m with hydef
  have hyval : y.val = 1 + vecMulVec x ψ := by
    have hmx : m⁻¹.val *ᵥ v = x := by
      rw [hvdef, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
    change m⁻¹.val * (1 + N) * m.val = _
    rw [mul_add, add_mul, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one, hNdef,
      mul_vecMulVec, vecMulVec_mul, hmx]
  have hy : y ∈ unipLowerGL := by
    refine mem_unipLowerGL.2 ⟨fun a c hac => ?_, fun a => ?_⟩
    · rw [hyval, Matrix.add_apply, one_apply_ne hac.ne, zero_add, vecMulVec_apply]
      by_cases ha : b ≤ a
      · rw [hψ c (ha.trans hac.le), mul_zero]
      · rw [hx a ha, zero_mul]
    · rw [hyval, Matrix.add_apply, one_apply_eq, vecMulVec_apply, hxψ, add_zero]
  have hmy : m * y * m⁻¹ = X := by simp [y, mul_assoc]
  have hy1 := hm y hy (hmy ▸ hX)
  have h0 : vecMulVec x ψ = 0 := by
    have := congrArg Units.val hy1
    rw [hyval, Units.val_one] at this
    simpa using this
  have hψ0 : ψ ≠ 0 := by
    intro h0'
    have : φ = ψ ᵥ* m⁻¹.val := by
      rw [hψdef, vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, vecMul_one]
    rw [h0', zero_vecMul] at this
    exact extZ_ne_zero hφ'0 this
  rcases vecMulVec_eq_zero.1 h0 with h1 | h1
  · exact extZ_ne_zero hx'0 h1
  · exact hψ0 h1

/-- **Opposite flags, step 2 (UL decomposition).** If `U ∩ m U⁻ m⁻¹ = 1` (in `GL_N`), then
`m = u ℓ` with `u ∈ U` and `ℓ ∈ B⁻`. The column `b` of `m ℓ⁻¹` is `m z_b` with `z_b` supported on
`{c ≥ b}` and solving `(m z_b)_a = δ_ab` for `a ≥ b` (the block of `det_block_ne_zero`). -/
theorem exists_unip_mul_lower {m : GL n F}
    (hm : ∀ y ∈ unipLowerGL, m * y * m⁻¹ ∈ unipGL → y = 1) :
    ∃ u ∈ unipGL, ∃ l ∈ lowerGL, m = u * l := by
  let A : ∀ b : n, Matrix {c // b ≤ c} {c // b ≤ c} F := fun b =>
    m.val.submatrix Subtype.val Subtype.val
  have hA : ∀ b, IsUnit (A b).det := fun b => isUnit_iff_ne_zero.2 (det_block_ne_zero hm b)
  let z : ∀ b : n, {c // b ≤ c} → F := fun b => (A b)⁻¹ *ᵥ Pi.single ⟨b, le_rfl⟩ 1
  have hz : ∀ b, A b *ᵥ z b = Pi.single ⟨b, le_rfl⟩ 1 := fun b => by
    simp only [z, mulVec_mulVec, mul_nonsing_inv _ (hA b), one_mulVec]
  let L : Matrix n n F := Matrix.of fun c b => extZ b (z b) c
  have hL : L.BlockTriangular OrderDual.toDual := fun c b hbc =>
    extZ_of_not_le _ (not_le.2 (show c < b from hbc))
  have hmL : ∀ a b, b ≤ a → (m.val * L) a b = if a = b then 1 else 0 := by
    intro a b hba
    rw [mul_apply]
    simp only [L, of_apply]
    rw [sum_mul_extZ]
    have := congrFun (hz b) ⟨a, hba⟩
    simp only [A, mulVec, dotProduct, submatrix_apply] at this
    rw [this, Pi.single_apply]
    simp [Subtype.ext_iff]
  have hT : (m.val * L).IsUpperTriangular := fun a b hba => by
    rw [hmL a b (le_of_lt (show b < a from hba))]
    simp [(ne_of_lt (show b < a from hba)).symm]
  have hdet : (m.val * L).det = 1 := by
    rw [det_of_isUpperTriangular hT]
    exact Finset.prod_eq_one fun a _ => by rw [hmL a a le_rfl]; simp
  have huU : IsUnit (m.val * L) := (isUnit_iff_isUnit_det _).2 (hdet ▸ isUnit_one)
  have hlU : IsUnit L := by
    refine (isUnit_iff_isUnit_det _).2 (IsUnit.of_mul_eq_one_right (m.val.det) ?_)
    rw [← det_mul, hdet]
  refine ⟨huU.unit, mem_unipGL.2 ⟨fun a b hba => ?_, fun a => ?_⟩, hlU.unit⁻¹,
    inv_mem (show hlU.unit ∈ lowerGL from hL), eq_mul_inv_of_mul_eq (Units.ext rfl)⟩
  · exact hT hba
  · change (m.val * L) a a = 1
    rw [hmL a a le_rfl]; simp

end Opposite

/-! ### Conjugation of subgroups -/

section Conj

variable {G : Type*} [Group G]

theorem map_mulAut_mul (a b : MulAut G) (H : Subgroup G) :
    H.map (a * b).toMonoidHom = (H.map b.toMonoidHom).map a.toMonoidHom := by
  rw [Subgroup.map_map]
  rfl

theorem map_conj_mul (H : Subgroup G) (a b : G) :
    (H.map (MulAut.conj b).toMonoidHom).map (MulAut.conj a).toMonoidHom =
      H.map (MulAut.conj (a * b)).toMonoidHom := by
  rw [map_mul, map_mulAut_mul]

theorem map_conj_one (H : Subgroup G) : H.map (MulAut.conj (1 : G)).toMonoidHom = H := by
  ext x
  simp

/-- An automorphism `τ` carries `a H a⁻¹` to `τ(a) τ(H) τ(a)⁻¹`. -/
theorem map_map_conj (τ : MulAut G) (H : Subgroup G) (a : G) :
    (H.map (MulAut.conj a).toMonoidHom).map τ.toMonoidHom =
      (H.map τ.toMonoidHom).map (MulAut.conj (τ a)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp

end Conj

/-! ### `PGL`: flags, normalisers and maximal `p`-subgroups (C2) -/

section PGL

variable [LinearOrder n]

omit [LinearOrder n] in
theorem IsUnip.conj {u : GL n F} (hu : IsUnip u) (k : GL n F) : IsUnip (k * u * k⁻¹) := by
  obtain ⟨r, hr⟩ := hu
  refine ⟨r, ?_⟩
  have : (k * u * k⁻¹).val - 1 = k.val * (u.val - 1) * (↑k⁻¹ : Matrix n n F) := by
    rw [mul_sub, sub_mul, mul_one, ← Units.val_mul k k⁻¹, mul_inv_cancel, Units.val_one]
    rfl
  rw [this, Units.conj_pow, hr, mul_zero, zero_mul]

theorem map_conj_unipGL {k : GL n F} (hk : k ∈ upperGL) :
    unipGL.map (MulAut.conj k).toMonoidHom = unipGL := by
  refine le_antisymm ?_ fun x hx => ⟨k⁻¹ * x * k, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact conj_mem_unipGL hk hx
  · simpa using conj_mem_unipGL (inv_mem hk) hx
  · simp [mul_assoc]

theorem map_conj_unipLowerGL {k : GL n F} (hk : k ∈ lowerGL) :
    unipLowerGL.map (MulAut.conj k).toMonoidHom = unipLowerGL := by
  refine le_antisymm ?_ fun x hx => ⟨k⁻¹ * x * k, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact conj_mem_unipLowerGL hk hx
  · simpa using conj_mem_unipLowerGL (inv_mem hk) hx
  · simp [mul_assoc]

/-- `w₀ B w₀⁻¹ = B⁻`. -/
theorem w0_conj_mem_lowerGL_iff {x : GL n F} : w0 * x * w0⁻¹ ∈ lowerGL ↔ x ∈ upperGL := by
  simp only [mem_lowerGL, mem_upperGL, w0_conj_val]
  constructor
  · intro h i j hij
    simpa using h (revPerm i) (revPerm j) (revPerm_lt_revPerm.2 hij)
  · intro h i j hij
    exact h _ _ (revPerm_lt_revPerm.2 hij)

variable [IsAlgClosed F] {p : ℕ} [hp : Fact p.Prime] [CharP F p] (o : n)

omit [LinearOrder n] in
theorem map_conj_map_toPGL (H : Subgroup (GL n F)) (k : GL n F) :
    (H.map (toPGL o)).map (MulAut.conj (toPGL o k)).toMonoidHom =
      (H.map (MulAut.conj k).toMonoidHom).map (toPGL o) := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  refine MonoidHom.ext fun x => ?_
  change MulAut.conj (toPGL o k) (toPGL o x) = toPGL o (MulAut.conj k x)
  rw [← toPGL_conj, MulAut.conj_apply]

/-- `B` normalises `U` (in `PGL`). -/
theorem map_conj_uPGL_of_mem {k : GL n F} (hk : k ∈ upperGL) :
    (uPGL o).map (MulAut.conj (toPGL o k)).toMonoidHom = uPGL o := by
  rw [uPGL, map_conj_map_toPGL, map_conj_unipGL hk]

/-- `B⁻` normalises `U⁻` (in `PGL`). -/
theorem map_conj_uMinusPGL_of_mem {k : GL n F} (hk : k ∈ lowerGL) :
    (uMinusPGL o).map (MulAut.conj (toPGL o k)).toMonoidHom = uMinusPGL o := by
  rw [uMinusPGL, map_conj_map_toPGL, map_conj_unipLowerGL hk]

/-- `w₀ B w₀⁻¹ = B⁻` in `PGL`. -/
theorem map_conj_w0_bPGL :
    (bPGL (F := F) o).map (MulAut.conj (toPGL o w0)).toMonoidHom = bMinusPGL o := by
  rw [bPGL, bMinusPGL, Subgroup.map_map]
  ext A
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, w0_conj_mem_lowerGL_iff.2 hx, (toPGL_conj o w0 x)⟩
  · rintro ⟨x, hx, rfl⟩
    have hx' : w0 * (w0 * x * w0⁻¹) * w0⁻¹ ∈ lowerGL := by
      rw [w0_inv, ← mul_assoc, ← mul_assoc, w0_mul_w0, one_mul, mul_assoc, w0_mul_w0, mul_one]
      exact hx
    refine ⟨_, w0_conj_mem_lowerGL_iff.1 hx', ?_⟩
    change MulAut.conj (toPGL o w0) (toPGL o (w0 * x * w0⁻¹)) = _
    rw [← toPGL_conj, w0_inv, ← mul_assoc, ← mul_assoc, w0_mul_w0, one_mul, mul_assoc,
      w0_mul_w0, mul_one]

/-- `w₀ U⁻ w₀⁻¹ = U` in `PGL`. -/
theorem map_conj_w0_uMinusPGL :
    (uMinusPGL (F := F) o).map (MulAut.conj (toPGL o w0)).toMonoidHom = uPGL o := by
  rw [← map_conj_w0_uPGL, map_conj_mul, ← map_mul, w0_mul_w0, map_one, map_conj_one]

/-- `B ∩ B⁻ = T` in `PGL`. -/
theorem bPGL_inf_bMinusPGL : bPGL (F := F) o ⊓ bMinusPGL o = tPGL o := by
  refine le_antisymm ?_ (le_inf (tPGL_le_bPGL o) (tPGL_le_bMinusPGL o))
  rintro _ ⟨⟨x, hx, rfl⟩, hx'⟩
  obtain ⟨c, hc⟩ := (mem_map_toPGL o).1 hx'
  have hs : scalar c ∈ lowerGL :=
    diagGL_le_lowerGL (scalar_eq_diagHom (n := n) c ▸ diagHom_mem_diagGL _)
  have h := mul_mem (inv_mem hs) hc
  rw [inv_mul_cancel_left] at h
  exact ⟨x, ⟨hx, h⟩, rfl⟩

/-- `U ∩ U⁻ = 1` in `PGL`. -/
theorem uPGL_inf_uMinusPGL : uPGL (F := F) o ⊓ uMinusPGL o = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, e⟩⟩
  have hxy : y = x :=
    eq_of_toPGL_eq_of_diag o e o ((mem_unipLowerGL.1 hy).2 o) ((mem_unipGL.1 hx).2 o)
  subst hxy
  have : y = 1 := by
    refine Units.ext (Matrix.ext fun i j => ?_)
    rcases lt_trichotomy i j with h | rfl | h
    · rw [(mem_unipLowerGL.1 hy).1 i j h, Units.val_one, one_apply_ne h.ne]
    · rw [(mem_unipGL.1 hx).2 i, Units.val_one, one_apply_eq]
    · rw [(mem_unipGL.1 hx).1 i j h, Units.val_one, one_apply_ne h.ne']
  rw [this, map_one]
  exact Subgroup.one_mem _

variable (p) in
include hp in
/-- `U` is a `p`-group. -/
theorem isPGroup_uPGL : IsPGroup p (uPGL (F := F) o) := by
  have : Nonempty n := ⟨o⟩
  rintro ⟨_, x, hx, rfl⟩
  obtain ⟨k, hk⟩ := (isUnip_iff_exists_pow_eq_one p).1 (isUnip_of_mem_unipGL hx)
  refine ⟨k, Subtype.ext ?_⟩
  change toPGL o x ^ p ^ k = 1
  rw [← map_pow, hk, map_one]

variable (p) in
include hp in
/-- **C2.** If `U ≤ k U k⁻¹` in `PGL`, then `k ∈ B`. -/
theorem mem_upperGL_of_le {k : GL n F}
    (h : uPGL o ≤ (uPGL o).map (MulAut.conj (toPGL o k)).toMonoidHom) : k ∈ upperGL := by
  have : Nonempty n := ⟨o⟩
  refine mem_upperGL_of_conj fun x hx => ?_
  obtain ⟨A, ⟨y, hy, rfl⟩, e⟩ := h ⟨x, hx, rfl⟩
  have e' : toPGL o (k * y * k⁻¹) = toPGL o x := by rw [toPGL_conj]; exact e
  have := unip_lift_unique p o ((isUnip_of_mem_unipGL hy).conj k) (isUnip_of_mem_unipGL hx) e'
  rw [← this]
  simpa [mul_assoc] using hy

variable (p) in
include hp in
/-- **C2.** If `U ≤ k U k⁻¹` in `PGL`, then equality holds. -/
theorem map_conj_uPGL_eq_of_le {k : GL n F}
    (h : uPGL o ≤ (uPGL o).map (MulAut.conj (toPGL o k)).toMonoidHom) :
    (uPGL o).map (MulAut.conj (toPGL o k)).toMonoidHom = uPGL o :=
  map_conj_uPGL_of_mem o (mem_upperGL_of_le p o h)

variable (p) in
include hp in
/-- **C2.** The normaliser of `U` is `B`. -/
theorem normalizer_uPGL :
    Subgroup.normalizer (uPGL (F := F) o : Set (PGL F o)) = bPGL o := by
  ext A
  obtain ⟨k, rfl⟩ := toPGL_surjective o A
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  constructor
  · intro h
    exact ⟨k, mem_upperGL_of_le p o (le_of_eq h.symm), rfl⟩
  · rintro ⟨k', hk', e⟩
    rw [← e]
    exact map_conj_uPGL_of_mem o hk'

variable (p) in
include hp in
/-- **C2.** The normaliser of `U⁻` is `B⁻`. -/
theorem normalizer_uMinusPGL :
    Subgroup.normalizer (uMinusPGL (F := F) o : Set (PGL F o)) = bMinusPGL o := by
  rw [← map_conj_w0_uPGL, ← Subgroup.map_equiv_normalizer_eq, normalizer_uPGL p o,
    map_conj_w0_bPGL]

variable [Algebra (ZMod p) F] [Algebra.IsAlgebraic (ZMod p) F]

/-- **C2.** A `p`-subgroup of `PGL` containing `U` is `U`. -/
theorem eq_uPGL_of_le {P : Subgroup (PGL F o)} (hP : IsPGroup p P) (h : uPGL o ≤ P) :
    P = uPGL o := by
  obtain ⟨k, hk⟩ := exists_conj_le_uPGL o hP
  have := map_conj_uPGL_eq_of_le p o (h.trans hk)
  exact le_antisymm (this ▸ hk) h

/-- **C2.** A `p`-subgroup of `PGL` containing `g U g⁻¹` is `g U g⁻¹`. -/
theorem eq_map_conj_uPGL_of_le {P : Subgroup (PGL F o)} (hP : IsPGroup p P) (g : GL n F)
    (h : (uPGL o).map (MulAut.conj (toPGL o g)).toMonoidHom ≤ P) :
    P = (uPGL o).map (MulAut.conj (toPGL o g)).toMonoidHom := by
  have h1 : P.map (MulAut.conj (toPGL o g⁻¹)).toMonoidHom = uPGL o := by
    refine eq_uPGL_of_le o (hP.map _) ?_
    have := Subgroup.map_mono (f := (MulAut.conj (toPGL o g⁻¹)).toMonoidHom) h
    rwa [map_conj_mul, ← map_mul, inv_mul_cancel, map_one, map_conj_one] at this
  rw [← h1, map_conj_mul, ← map_mul, mul_inv_cancel, map_one, map_conj_one]

/-- **C2.** The maximal `p`-subgroups of `PGL` are exactly the conjugates of `U`. -/
theorem isMaximalPGroup_iff {P : Subgroup (PGL F o)} (hP : IsPGroup p P) :
    (∀ Q : Subgroup (PGL F o), IsPGroup p Q → P ≤ Q → Q = P) ↔
      ∃ g : GL n F, P = (uPGL o).map (MulAut.conj (toPGL o g)).toMonoidHom := by
  constructor
  · intro hmax
    obtain ⟨g, hg⟩ := exists_conj_le_uPGL o hP
    exact ⟨g, (hmax _ ((isPGroup_uPGL p o).map _) hg).symm⟩
  · rintro ⟨g, rfl⟩ Q hQ hle
    exact eq_map_conj_uPGL_of_le o hQ g hle

end PGL

/-! ### Normalising `σ` (C3) -/

section Normalize

/-- An automorphism maps `p`-subgroups to `p`-subgroups. -/
theorem isPGroup_map {G : Type*} [Group G] {p : ℕ} (σ : MulAut G) {P : Subgroup G}
    (hP : IsPGroup p P) : IsPGroup p (P.map σ.toMonoidHom) :=
  hP.map _

/-- An automorphism maps maximal `p`-subgroups to maximal `p`-subgroups. -/
theorem isMaximalPGroup_map {G : Type*} [Group G] {p : ℕ} (σ : MulAut G) {P : Subgroup G}
    (hP : ∀ Q : Subgroup G, IsPGroup p Q → P ≤ Q → Q = P) :
    ∀ Q : Subgroup G, IsPGroup p Q → P.map σ.toMonoidHom ≤ Q → Q = P.map σ.toMonoidHom := by
  intro Q hQ hle
  have h1 : P ≤ Q.map σ.symm.toMonoidHom := by
    intro x hx
    exact ⟨σ x, hle ⟨x, hx, rfl⟩, by simp⟩
  have h2 := hP _ (hQ.map _) h1
  rw [← h2, Subgroup.map_map]
  ext x
  simp

variable [LinearOrder n] [IsAlgClosed F] {p : ℕ} [hp : Fact p.Prime] [CharP F p] (o : n)

/-- **C3, opposite flags, in `PGL`.** If `U ∩ m U⁻ m⁻¹ = 1`, then `m U⁻ m⁻¹ = u U⁻ u⁻¹` for some
`u ∈ U`. -/
theorem exists_map_conj_uMinusPGL_eq {m : GL n F}
    (h : uPGL o ⊓ (uMinusPGL o).map (MulAut.conj (toPGL o m)).toMonoidHom = ⊥) :
    ∃ u ∈ unipGL, (uMinusPGL o).map (MulAut.conj (toPGL o m)).toMonoidHom =
      (uMinusPGL o).map (MulAut.conj (toPGL o u)).toMonoidHom := by
  have hm : ∀ y ∈ unipLowerGL, m * y * m⁻¹ ∈ unipGL → y = 1 := by
    intro y hy hmy
    have h1 : toPGL o (m * y * m⁻¹) ∈
        uPGL o ⊓ (uMinusPGL o).map (MulAut.conj (toPGL o m)).toMonoidHom :=
      ⟨⟨_, hmy, rfl⟩, ⟨toPGL o y, ⟨y, hy, rfl⟩, (toPGL_conj o m y).symm⟩⟩
    rw [h, Subgroup.mem_bot, toPGL_conj] at h1
    have h2 : toPGL o y = toPGL o 1 := by
      rw [map_one]
      exact (MulEquiv.map_eq_one_iff _).1 h1
    exact toPGL_injOn_unipLowerGL o hy (Subgroup.one_mem _) h2
  obtain ⟨u, hu, l, hl, rfl⟩ := exists_unip_mul_lower hm
  refine ⟨u, hu, ?_⟩
  rw [show toPGL o (u * l) = toPGL o u * toPGL o l from map_mul _ _ _, ← map_conj_mul,
    map_conj_uMinusPGL_of_mem o hl]

variable (p) in
include hp in
/-- An automorphism of `PGL` fixing `U` and `U⁻` fixes `T = N(U) ∩ N(U⁻)`. -/
theorem map_tPGL_eq (τ : MulAut (PGL F o)) (hU : (uPGL o).map τ.toMonoidHom = uPGL o)
    (hU' : (uMinusPGL o).map τ.toMonoidHom = uMinusPGL o) :
    (tPGL o).map τ.toMonoidHom = tPGL o := by
  rw [← bPGL_inf_bMinusPGL, ← normalizer_uPGL p o, ← normalizer_uMinusPGL p o,
    Subgroup.map_inf_eq _ _ _ τ.injective, Subgroup.map_equiv_normalizer_eq,
    Subgroup.map_equiv_normalizer_eq, hU, hU']

variable [Algebra (ZMod p) F] [Algebra.IsAlgebraic (ZMod p) F]

variable (p) in
include hp in
/-- **C3, the interface for S4.** For every automorphism `σ` of `PGL_N(F)` there is
`h ∈ GL_N(F)` such that `σ' = Int(Ad h) ∘ σ` (i.e. `σ' A = Ad(h) σ(A) Ad(h)⁻¹`; in `MulAut`,
`σ' = MulAut.conj (toPGL o h) * σ`) satisfies `σ' U = U`, `σ' U⁻ = U⁻` and `σ' T = T`. -/
theorem exists_inner_normalize (σ : PGL F o ≃* PGL F o) :
    ∃ h : GL n F,
      (uPGL o).map (MulAut.conj (toPGL o h) * σ).toMonoidHom = uPGL o ∧
      (uMinusPGL o).map (MulAut.conj (toPGL o h) * σ).toMonoidHom = uMinusPGL o ∧
      (tPGL o).map (MulAut.conj (toPGL o h) * σ).toMonoidHom = tPGL o := by
  -- Step 1: `σ U` is a maximal `p`-subgroup, hence `σ U = g U g⁻¹`.
  obtain ⟨g, hg⟩ := exists_conj_le_uPGL o (isPGroup_map (p := p) σ (isPGroup_uPGL p o))
  have hσU : (uPGL o).map σ.toMonoidHom =
      (uPGL o).map (MulAut.conj (toPGL o g)).toMonoidHom :=
    ((isMaximalPGroup_iff o (isPGroup_uPGL p o)).2 ⟨1, by rw [map_one (toPGL o), map_conj_one]⟩
      |> isMaximalPGroup_map (p := p) σ) _ ((isPGroup_uPGL p o).map _) hg |>.symm
  set σ1 : MulAut (PGL F o) := MulAut.conj (toPGL o g⁻¹) * σ with hσ1
  have h1 : (uPGL o).map σ1.toMonoidHom = uPGL o := by
    rw [hσ1, map_mulAut_mul, hσU, map_conj_mul, ← map_mul, inv_mul_cancel, map_one,
      map_conj_one]
  -- Step 2: `σ1 U⁻ = m U⁻ m⁻¹` and `U ∩ m U⁻ m⁻¹ = 1`.
  obtain ⟨k0, hk0⟩ := toPGL_surjective o (σ1 (toPGL o w0))
  have h2 : (uMinusPGL o).map σ1.toMonoidHom =
      (uMinusPGL o).map (MulAut.conj (toPGL o (k0 * w0))).toMonoidHom := by
    rw [← map_conj_w0_uPGL, map_map_conj, h1, ← hk0, map_mul (toPGL o) k0 w0, ← map_conj_mul,
      map_conj_w0_uPGL, map_conj_w0_uMinusPGL]
  have h3 : uPGL o ⊓ (uMinusPGL o).map (MulAut.conj (toPGL o (k0 * w0))).toMonoidHom = ⊥ := by
    rw [← h2, ← h1, ← Subgroup.map_inf_eq _ _ _ σ1.injective, uPGL_inf_uMinusPGL,
      Subgroup.map_bot]
  -- Step 3: the opposite-flag lemma gives `u ∈ U` with `σ1 U⁻ = u U⁻ u⁻¹`.
  obtain ⟨u, hu, hu'⟩ := exists_map_conj_uMinusPGL_eq o h3
  refine ⟨u⁻¹ * g⁻¹, ?_⟩
  have hσ : MulAut.conj (toPGL o (u⁻¹ * g⁻¹)) * σ = MulAut.conj (toPGL o u⁻¹) * σ1 := by
    rw [hσ1, map_mul, map_mul, mul_assoc]
  have hU : (uPGL o).map (MulAut.conj (toPGL o (u⁻¹ * g⁻¹)) * σ).toMonoidHom = uPGL o := by
    rw [hσ, map_mulAut_mul, h1, map_conj_uPGL_of_mem o (unipGL_le_upperGL (inv_mem hu))]
  have hU' : (uMinusPGL o).map (MulAut.conj (toPGL o (u⁻¹ * g⁻¹)) * σ).toMonoidHom =
      uMinusPGL o := by
    rw [hσ, map_mulAut_mul, h2, hu', map_conj_mul, ← map_mul, inv_mul_cancel, map_one,
      map_conj_one]
  exact ⟨hU, hU', map_tPGL_eq p o _ hU hU'⟩

end Normalize

end Cited.Steinberg
