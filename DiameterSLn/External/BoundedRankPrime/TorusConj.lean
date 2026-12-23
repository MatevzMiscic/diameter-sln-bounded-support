import DiameterSLn.External.BoundedRankPrime.TorusLie
import DiameterSLn.External.BoundedRankPrime.RowUnip

/-!
# [BDH21] Corollary 5.2: transverse conjugates of a non-maximal torus

BDH. For the subtori `T'_{ac}` of a maximal torus `b · diag · b⁻¹` (all that Cor 5.6 needs; D6),
with `y = b (1 + Y) b⁻¹` from Prop 5.1 (`Y² = 0`, `Y D Y = 0`, so `Ad_{1+Y} D = D + [Y, D]`).
-/

namespace BDH21

open BDH Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {L : Type} [Field L]

omit [Fintype n] in
theorem colNil_eq_transpose (j : n) : (colNil j : Matrix n n L) = (rowNil j)ᵀ := by
  ext i k
  simp only [colNil, of_apply, transpose_apply, rowNil_apply]

theorem colNil_mul_colNil (j : n) : (colNil j : Matrix n n L) * colNil j = 0 := by
  rw [colNil_eq_transpose, ← transpose_mul, rowNil_mul_rowNil, transpose_zero]

theorem colNil_mul_diagonal_mul_colNil (j : n) (σ : n → L) :
    (colNil j : Matrix n n L) * diagonal σ * colNil j = 0 := by
  rw [colNil_eq_transpose, ← diagonal_transpose σ, ← transpose_mul, ← transpose_mul,
    ← Matrix.mul_assoc, rowNil_mul_diagonal_mul_rowNil, transpose_zero]

theorem det_one_add_colNil (j : n) : (1 + colNil j : Matrix n n L).det = 1 := by
  rw [colNil_eq_transpose, ← transpose_one, ← transpose_add, det_transpose, det_one_add_rowNil]

/-- `b (1 + Y) b⁻¹ ∈ SL_N` for `Y² = 0`, `det (1 + Y) = 1`, with inverse `b (1 - Y) b⁻¹`. -/
theorem exists_conj_unip {b : Matrix n n L} (hb : IsUnit b) {Y : Matrix n n L}
    (hY : Y * Y = 0) (hdet : (1 + Y).det = 1) :
    ∃ y : SpecialLinearGroup n L, (y : Matrix n n L) = b * (1 + Y) * b⁻¹ ∧
      ((y⁻¹ : SpecialLinearGroup n L) : Matrix n n L) = b * (1 - Y) * b⁻¹ := by
  have hbd : IsUnit b.det := (Matrix.isUnit_iff_isUnit_det b).mp hb
  have hdet' : (b * (1 + Y) * b⁻¹).det = 1 := by
    rw [det_mul, det_mul, hdet, mul_one, ← det_mul, Matrix.mul_nonsing_inv _ hbd, det_one]
  refine ⟨⟨_, hdet'⟩, rfl, ?_⟩
  have h1 : (b * (1 + Y) * b⁻¹) * (b * (1 - Y) * b⁻¹) = 1 := by
    have : (1 + Y) * (1 - Y) = 1 := by
      rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, hY, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul]
      abel
    calc (b * (1 + Y) * b⁻¹) * (b * (1 - Y) * b⁻¹)
        = b * (1 + Y) * (b⁻¹ * b) * (1 - Y) * b⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [Matrix.nonsing_inv_mul _ hbd, Matrix.mul_one, Matrix.mul_assoc b, this,
          Matrix.mul_one, Matrix.mul_nonsing_inv _ hbd]
  refine (Matrix.SpecialLinearGroup.coe_inv (⟨_, hdet'⟩ : SpecialLinearGroup n L)).trans ?_
  change adjugate (b * (1 + Y) * b⁻¹) = _
  rw [← Matrix.inv_eq_right_inv h1, Matrix.inv_def (b * (1 + Y) * b⁻¹), hdet']
  simp

/-- `Ad_{b(1+Y)b⁻¹} (b D b⁻¹) = b (D + [Y, D]) b⁻¹` when `Y D Y = 0`. -/
theorem conj_conj_unip {b : Matrix n n L} (hb : IsUnit b) {Y D : Matrix n n L}
    (hYDY : Y * D * Y = 0) :
    (b * (1 + Y) * b⁻¹) * (b * D * b⁻¹) * (b * (1 - Y) * b⁻¹) =
      b * (D + (Y * D - D * Y)) * b⁻¹ := by
  have hbd : IsUnit b.det := (Matrix.isUnit_iff_isUnit_det b).mp hb
  have : (1 + Y) * D * (1 - Y) = D + (Y * D - D * Y) := by
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hYDY]
    abel
  calc (b * (1 + Y) * b⁻¹) * (b * D * b⁻¹) * (b * (1 - Y) * b⁻¹)
      = b * (1 + Y) * (b⁻¹ * b) * D * (b⁻¹ * b) * (1 - Y) * b⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = b * ((1 + Y) * D * (1 - Y)) * b⁻¹ := by
        rw [Matrix.nonsing_inv_mul _ hbd]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by rw [this]

/-- **Corollary 5.2** (BDH), for `T'_{ac}`. If `N ≠ 0` in `L`, `b` invertible and `a ≠ c`, there are
`y₁, …, y_{N+1} ∈ SL_N(L)` such that `𝔱', Ad_{y₁} 𝔱', …, Ad_{y_{N+1}} 𝔱'` are linearly independent
and each `Ad_{y_k}` is injective on `𝔱'` (`𝔱' = subtorusLie b a c`). -/
theorem exists_transverse_conj (hchar : (Fintype.card n : L) ≠ 0) {b : Matrix n n L}
    (hb : IsUnit b) {a c : n} (hac : a ≠ c) :
    ∃ y : Fin (Fintype.card n + 1) → SpecialLinearGroup n L,
      ∀ v : Fin (Fintype.card n + 2) → Matrix n n L, (∀ j, v j ∈ subtorusLie b a c) →
        v 0 + (∑ k : Fin (Fintype.card n + 1),
          (y k : Matrix n n L) * v k.succ * ((y k)⁻¹ : SpecialLinearGroup n L)) = 0 →
        v = 0 := by
  have hbd : IsUnit b.det := (Matrix.isUnit_iff_isUnit_det b).mp hb
  set e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let Y : Fin (Fintype.card n + 1) → Matrix n n L :=
    Fin.cases (rowNil a) (fun i => colNil (e i))
  have hY2 : ∀ k, Y k * Y k = 0 := Fin.cases (rowNil_mul_rowNil a) fun i => colNil_mul_colNil _
  have hYdet : ∀ k, (1 + Y k).det = 1 :=
    Fin.cases (det_one_add_rowNil a) fun i => det_one_add_colNil _
  have hYDY : ∀ k σ, Y k * diagonal σ * Y k = 0 :=
    Fin.cases (rowNil_mul_diagonal_mul_rowNil a) fun i => colNil_mul_diagonal_mul_colNil _
  choose y hy hyi using fun k => exists_conj_unip hb (hY2 k) (hYdet k)
  refine ⟨y, fun v hv hsum => ?_⟩
  choose σ hσs hσac hσ using hv
  -- rewrite the relation as `b X b⁻¹ = 0`
  have hterm : ∀ k, (y k : Matrix n n L) * v k.succ * ((y k)⁻¹ : SpecialLinearGroup n L) =
      b * (diagonal (σ k.succ) + (Y k * diagonal (σ k.succ) - diagonal (σ k.succ) * Y k)) *
        b⁻¹ := by
    intro k
    rw [hy, hyi, hσ, conj_conj_unip hb (hYDY k _)]
  simp only [hterm, hσ 0] at hsum
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← Matrix.add_mul, ← Matrix.mul_add] at hsum
  set X := diagonal (σ 0) + ∑ k, (diagonal (σ k.succ) +
    (Y k * diagonal (σ k.succ) - diagonal (σ k.succ) * Y k)) with hXdef
  have hX : X = 0 := by
    calc X = b⁻¹ * b * X * (b⁻¹ * b) := by
          rw [Matrix.nonsing_inv_mul _ hbd, Matrix.one_mul, Matrix.mul_one]
      _ = b⁻¹ * (b * X * b⁻¹) * b := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hsum, Matrix.mul_zero, Matrix.zero_mul]
  -- the form of Prop 5.1
  have hdsum : ∑ k : Fin (Fintype.card n + 1), diagonal (σ k.succ) =
      diagonal (∑ k : Fin (Fintype.card n + 1), σ k.succ) :=
    (map_sum (diagonalAddMonoidHom n L) _ _).symm
  have hda : diagonal (σ 0 + ∑ k : Fin (Fintype.card n + 1), σ k.succ) =
      diagonal (σ 0) + diagonal (∑ k : Fin (Fintype.card n + 1), σ k.succ) :=
    map_add (diagonalAddMonoidHom n L) _ _
  have hX' : X = diagonal (σ 0 + ∑ k : Fin (Fintype.card n + 1), σ k.succ) +
      (rowNil a * diagonal (σ 1) - diagonal (σ 1) * rowNil a) +
      ∑ j, (colNil j * diagonal (σ (e.symm j).succ.succ) -
        diagonal (σ (e.symm j).succ.succ) * colNil j) := by
    rw [hXdef, Finset.sum_add_distrib, Fin.sum_univ_succ (f := fun k =>
      Y k * diagonal (σ k.succ) - diagonal (σ k.succ) * Y k)]
    rw [← e.sum_comp, hda, ← hdsum]
    simp only [Equiv.symm_apply_apply, Y, Fin.cases_zero, Fin.cases_succ, Fin.succ_zero_eq_one]
    abel
  have hmem : ∀ τ : n → L, ∑ i, τ i = 0 → τ a = τ c → diagonal τ ∈ subtorusLie 1 a c :=
    fun τ h1 h2 => ⟨τ, h1, h2, by simp⟩
  obtain ⟨h0, h1, h2⟩ := torusLie_indep hchar hac
    (hmem (σ 0 + ∑ k : Fin (Fintype.card n + 1), σ k.succ)
      (by simp only [Pi.add_apply, Finset.sum_apply, Finset.sum_add_distrib, hσs]
          rw [Finset.sum_comm]; simp [hσs])
      (by simp [Finset.sum_apply, hσac]))
    (hmem _ (hσs 1) (hσac 1)) (fun j => hmem _ (hσs _) (hσac _)) (hX' ▸ hX)
  have hsucc : ∀ k : Fin (Fintype.card n + 1), σ k.succ = 0 := by
    refine Fin.cases ?_ fun i => ?_
    · exact diagonal_injective (by simpa using h1)
    · have := h2 (e i)
      simp only [Equiv.symm_apply_apply] at this
      exact diagonal_injective (by simpa using this)
  have hall : ∀ j, σ j = 0 := by
    refine Fin.cases ?_ fun k => hsucc k
    have := diagonal_injective (h0.trans diagonal_zero.symm)
    funext i
    simpa [hsucc] using congrFun this i
  funext j
  rw [hσ, hall]
  simp

end BDH21
