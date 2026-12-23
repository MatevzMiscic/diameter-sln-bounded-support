import DiameterSLn.External.BoundedRank.SU.Field
import DiameterSLn.External.Statements.BoundedRankQ
import DiameterSLn.Paper.DiamTransport

/-!
# `SU_2(q) ≅ SL_2(q)`, and Theorem 6.10 for `SU_2(q)`

For a field `F` with the involution `σ : x ↦ x ^ q` (`IsFrobInvolution σ q`), the special unitary
group `SU_2(q) = {g ∈ SL_2(F) | σ(g) gᵀ = 1}` is isomorphic to `SL_2(F_q)`, where
`F_q = Fix σ = RingHom.eqLocusField σ (RingHom.id F)` (`unitaryFinTwoEquiv`).

Proof. Let `J = [[0, 1], [-1, 0]]`. Since `hᵀ J h = det(h) J` for `2 × 2` matrices, an `h ∈ SL_2(F)`
lies in `SU_2(q)` iff `σ(h) J = J h` (`map_mul_J_iff`). Pick `l` with `l σ(l) = -1` and `ζ ∉ F_q`,
and put `P = [[1, ζ], [l⁻¹, σ(ζ) l⁻¹]]`, so that `σ(P) = l J P` and `det P ≠ 0`. Then
`g ↦ P g P⁻¹` maps `SL_2(F_q)` injectively onto `SU_2(q)`: for `h ∈ SU_2(q)` the matrix
`P⁻¹ h P` is fixed by `σ`.

Transporting the diameter along this isomorphism gives Theorem 6.10 for `SU_d(q)` with `d = 2` from
the theorem for `SL_2` (`cayleyDiam_unitary_dim2_le`).
-/

namespace BDH

open Matrix Matrix.SpecialLinearGroup

/-! ### Reindexing -/

section Reindex

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- `SL_n(R) ≃* SL_m(R)` along a bijection `n ≃ m`. -/
def slReindex {R : Type*} [CommRing R] (e : n ≃ m) :
    SpecialLinearGroup n R ≃* SpecialLinearGroup m R where
  toFun g := ⟨g.val.submatrix e.symm e.symm, by rw [det_submatrix_equiv_self]; exact g.prop⟩
  invFun g := ⟨g.val.submatrix e e, by rw [det_submatrix_equiv_self]; exact g.prop⟩
  left_inv g := Subtype.ext (by simp)
  right_inv g := Subtype.ext (by simp)
  map_mul' g h := Subtype.ext (by
    change (g.val * h.val).submatrix _ _ = g.val.submatrix _ _ * h.val.submatrix _ _
    rw [submatrix_mul_equiv])

variable {F : Type*} [Field F] (σ : F →+* F)

theorem slReindex_mem_unitary (e : n ≃ m) (g : SpecialLinearGroup n F) :
    slReindex e g ∈ unitary σ ↔ g ∈ unitary σ := by
  rw [mem_unitary, mem_unitary]
  have h : (slReindex e g).val.map σ * (slReindex e g).valᵀ =
      (g.val.map σ * g.valᵀ).submatrix e.symm e.symm := by
    change (g.val.submatrix e.symm e.symm).map σ * (g.val.submatrix e.symm e.symm)ᵀ = _
    rw [← submatrix_map, transpose_submatrix, submatrix_mul_equiv]
  rw [h]
  constructor
  · intro h1
    have h2 := congrArg (fun M => M.submatrix e e) h1
    simpa using h2
  · intro h1
    rw [h1, submatrix_one_equiv]

/-- `SU_n(q) ≃* SU_m(q)` along a bijection `n ≃ m`. -/
def unitaryReindex (e : n ≃ m) :
    (unitary σ : Subgroup (SpecialLinearGroup n F)) ≃*
      (unitary σ : Subgroup (SpecialLinearGroup m F)) :=
  ((slReindex e).subgroupMap (unitary σ)).trans (MulEquiv.subgroupCongr (by
    ext h
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact (slReindex_mem_unitary σ e g).2 hg
    · intro hh
      refine ⟨(slReindex e).symm h, ?_, by simp⟩
      change (slReindex e).symm h ∈ unitary σ
      rwa [← slReindex_mem_unitary σ e, MulEquiv.apply_symm_apply]))

end Reindex

/-! ### `SU_2(q) ≅ SL_2(q)` -/

section Two

variable {F : Type} [Field F] {σ : F →+* F} {q : ℕ}

/-- The matrix `J = [[0, 1], [-1, 0]]`. -/
def matJ (F : Type*) [Field F] : Matrix (Fin 2) (Fin 2) F := !![0, 1; -1, 0]

theorem transpose_mul_matJ_mul (h : Matrix (Fin 2) (Fin 2) F) :
    hᵀ * matJ F * h = h.det • matJ F := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matJ, Matrix.mul_apply, Fin.sum_univ_two, det_fin_two] <;> ring

theorem matJ_mul_neg_matJ : matJ F * -matJ F = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matJ, Matrix.mul_apply, Fin.sum_univ_two]

/-- For `h ∈ SL_2(F)`: `σ(h) hᵀ = 1` iff `σ(h) J = J h`. -/
theorem map_mul_J_iff (h : Matrix (Fin 2) (Fin 2) F) (hdet : h.det = 1) :
    h.map σ * hᵀ = 1 ↔ h.map σ * matJ F = matJ F * h := by
  have hJ : hᵀ * matJ F * h = matJ F := by rw [transpose_mul_matJ_mul, hdet, one_smul]
  constructor
  · intro H
    calc h.map σ * matJ F = h.map σ * (hᵀ * matJ F * h) := by rw [hJ]
      _ = (h.map σ * hᵀ) * matJ F * h := by simp only [Matrix.mul_assoc]
      _ = matJ F * h := by rw [H, Matrix.one_mul]
  · intro H
    have hN : matJ F * h * (adjugate h * -matJ F) = 1 := by
      calc matJ F * h * (adjugate h * -matJ F) = matJ F * (h * adjugate h) * -matJ F := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [mul_adjugate, hdet, one_smul, Matrix.mul_one, matJ_mul_neg_matJ]
    calc h.map σ * hᵀ = h.map σ * hᵀ * (matJ F * h * (adjugate h * -matJ F)) := by
          rw [hN, Matrix.mul_one]
      _ = h.map σ * (hᵀ * matJ F * h) * (adjugate h * -matJ F) := by
          simp only [Matrix.mul_assoc]
      _ = matJ F * h * (adjugate h * -matJ F) := by rw [hJ, H]
      _ = 1 := hN

/-- The fixed field `F_q` of `σ`. -/
local notation "Fq" => RingHom.eqLocusField σ (RingHom.id F)

/-- The matrix `P = [[1, ζ], [l⁻¹, σ(ζ) l⁻¹]]`. -/
def matP (σ : F →+* F) (l ζ : F) : Matrix (Fin 2) (Fin 2) F := !![1, ζ; l⁻¹, σ ζ * l⁻¹]

theorem map_matP (hF : IsFrobInvolution σ q) {l : F} (hl : l * σ l = -1) (ζ : F) :
    (matP σ l ζ).map σ = l • (matJ F * matP σ l ζ) := by
  have hl0 : l ≠ 0 := by rintro rfl; simp at hl
  have hσl : σ l = -l⁻¹ := by
    field_simp
    linear_combination hl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matP, matJ, map_inv₀, hσl, hF.involutive, hl0]
  all_goals field_simp

theorem det_matP_ne_zero {l ζ : F} (hl0 : l ≠ 0) (hζ : σ ζ ≠ ζ) : (matP σ l ζ).det ≠ 0 := by
  have h : (matP σ l ζ).det = (σ ζ - ζ) * l⁻¹ := by
    simp [matP, det_fin_two]
    ring
  rw [h]
  exact mul_ne_zero (sub_ne_zero.2 hζ) (inv_ne_zero hl0)

/-- **`SU_2(q) ≅ SL_2(F_q)`.** -/
theorem nonempty_unitaryFinTwoEquiv (hF : IsFrobInvolution σ q) :
    Nonempty ((unitary σ : Subgroup (SpecialLinearGroup (Fin 2) F)) ≃*
      SpecialLinearGroup (Fin 2) Fq) := by
  -- the data `l`, `ζ`, `P`, `Q = P⁻¹`
  obtain ⟨⟨l, hl⟩⟩ := (Nat.card_ne_zero.1 (by rw [hF.card_norm_eq_neg_one]; omega)).1
  obtain ⟨ζ, hζ⟩ := hF.exists_ne
  have hl0 : l ≠ 0 := by rintro rfl; simp at hl
  set P := matP σ l ζ with hPdef
  set Q := P⁻¹ with hQdef
  have hσP : P.map σ = l • (matJ F * P) := map_matP hF hl ζ
  have hPu : IsUnit P.det := isUnit_iff_ne_zero.2 (det_matP_ne_zero hl0 hζ)
  have hPQ : P * Q = 1 := mul_nonsing_inv P hPu
  have hQP : Q * P = 1 := nonsing_inv_mul P hPu
  have hmap1 : (1 : Matrix (Fin 2) (Fin 2) F).map σ = 1 := Matrix.map_one _ (map_zero σ) (map_one σ)
  have hσQP : Q.map σ * P.map σ = 1 := by rw [← Matrix.map_mul, hQP, hmap1]
  have hdetPQ : P.det * Q.det = 1 := by rw [← det_mul, hPQ, det_one]
  -- `l σ(Q) J = Q`
  have hQ' : l • (Q.map σ * matJ F) = Q := by
    have h1 : P.map σ * (l • (Q.map σ * matJ F)) = P.map σ * Q := by
      calc P.map σ * (l • (Q.map σ * matJ F)) = l • ((P.map σ * Q.map σ) * matJ F) := by
            rw [Matrix.mul_smul, Matrix.mul_assoc]
        _ = l • matJ F := by rw [← Matrix.map_mul, hPQ, hmap1, Matrix.one_mul]
        _ = P.map σ * Q := by rw [hσP, Matrix.smul_mul, Matrix.mul_assoc, hPQ, Matrix.mul_one]
    calc l • (Q.map σ * matJ F) = Q.map σ * (P.map σ * (l • (Q.map σ * matJ F))) := by
          rw [← Matrix.mul_assoc, hσQP, Matrix.one_mul]
      _ = Q := by rw [h1, ← Matrix.mul_assoc, hσQP, Matrix.one_mul]
  let ι := (Fq).subtype
  have hι : Function.Injective ι := (Fq).subtype.injective
  -- the homomorphism `g ↦ P g P⁻¹`
  let ψ : SpecialLinearGroup (Fin 2) Fq →* SpecialLinearGroup (Fin 2) F :=
    { toFun := fun g => ⟨P * g.val.map ι * Q, by
        rw [det_mul, det_mul, mul_right_comm, hdetPQ, one_mul,
          show (g.val.map ι).det = ι g.val.det from (RingHom.map_det ι g.val).symm, g.prop,
          map_one]⟩
      map_one' := Subtype.ext (by
        change P * (1 : Matrix (Fin 2) (Fin 2) Fq).map ι * Q = 1
        rw [Matrix.map_one _ (map_zero ι) (map_one ι), Matrix.mul_one, hPQ])
      map_mul' := fun g h => Subtype.ext (by
        change P * (g.val * h.val).map ι * Q = (P * g.val.map ι * Q) * (P * h.val.map ι * Q)
        rw [Matrix.map_mul]
        calc P * (g.val.map ι * h.val.map ι) * Q
            = P * g.val.map ι * (Q * P) * h.val.map ι * Q := by
              rw [hQP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = _ := by simp only [Matrix.mul_assoc]) }
  have hψ : ∀ g, (ψ g).val = P * g.val.map ι * Q := fun _ => rfl
  have hinj : Function.Injective ψ := by
    intro g h hgh
    have h1 : P * g.val.map ι * Q = P * h.val.map ι * Q := by
      rw [← hψ, ← hψ, hgh]
    have h2 : g.val.map ι = h.val.map ι := by
      calc g.val.map ι = Q * (P * g.val.map ι * Q) * P := by
            simp only [← Matrix.mul_assoc, hQP, Matrix.one_mul]
            rw [Matrix.mul_assoc, hQP, Matrix.mul_one]
        _ = Q * (P * h.val.map ι * Q) * P := by rw [h1]
        _ = h.val.map ι := by
            simp only [← Matrix.mul_assoc, hQP, Matrix.one_mul]
            rw [Matrix.mul_assoc, hQP, Matrix.mul_one]
    exact Subtype.ext (Matrix.map_injective hι h2)
  have hrange : ψ.range = unitary σ := by
    ext h
    rw [MonoidHom.mem_range, mem_unitary, map_mul_J_iff h.val h.prop]
    constructor
    · rintro ⟨g, rfl⟩
      rw [hψ]
      have hA : (g.val.map ι).map σ = g.val.map ι := by
        ext i j
        exact (g.val i j).prop
      calc (P * g.val.map ι * Q).map σ * matJ F
          = l • (matJ F * P) * g.val.map ι * Q.map σ * matJ F := by
            rw [Matrix.map_mul, Matrix.map_mul, hA, hσP]
        _ = matJ F * P * g.val.map ι * (l • (Q.map σ * matJ F)) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
        _ = matJ F * (P * g.val.map ι * Q) := by rw [hQ']; simp only [Matrix.mul_assoc]
    · intro H
      set B := Q * h.val * P with hBdef
      have hmain : P.map σ * B.map σ = P.map σ * B := by
        calc P.map σ * B.map σ = (P.map σ * Q.map σ) * (h.val.map σ * matJ F) * (l • P) := by
              rw [hBdef, Matrix.map_mul, Matrix.map_mul, hσP]
              simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
          _ = (P.map σ * Q.map σ) * (matJ F * h.val) * (l • P) := by rw [H]
          _ = l • (matJ F * (P * Q) * h.val * P) := by
              rw [← Matrix.map_mul, hPQ, hmap1]
              simp only [Matrix.mul_smul, Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one]
          _ = P.map σ * B := by
              rw [hσP, hBdef]
              simp only [Matrix.smul_mul, Matrix.mul_assoc]
      have hB : B.map σ = B := by
        calc B.map σ = Q.map σ * (P.map σ * B.map σ) := by
              rw [← Matrix.mul_assoc, hσQP, Matrix.one_mul]
          _ = B := by rw [hmain, ← Matrix.mul_assoc, hσQP, Matrix.one_mul]
      let g' : Matrix (Fin 2) (Fin 2) Fq := Matrix.of fun i j =>
        ⟨B i j, (congrFun (congrFun hB i) j : σ (B i j) = B i j)⟩
      have hg' : g'.map ι = B := by ext; rfl
      have hdet : g'.det = 1 := by
        apply hι
        rw [RingHom.map_det, map_one, RingHom.mapMatrix_apply, hg', hBdef, det_mul, det_mul,
          h.prop, mul_one, mul_comm, hdetPQ]
      refine ⟨⟨g', hdet⟩, Subtype.ext ?_⟩
      change P * g'.map ι * Q = h.val
      rw [hg', hBdef]
      simp only [← Matrix.mul_assoc, hPQ, Matrix.one_mul]
      rw [Matrix.mul_assoc, hPQ, Matrix.mul_one]
  exact ⟨((MonoidHom.ofInjective (f := ψ) hinj).trans (MulEquiv.subgroupCongr hrange)).symm⟩

end Two

/-! ### Theorem 6.10 for `SU_2(q)` -/

/-- **Theorem 6.10 for `SU_d(q)`, `d = 2`**, from Theorem 6.10 for `SL_2`, in the setting of
`BoundedRankSUThm`, with the constant of `BoundedRankSLThm`. -/
theorem cayleyDiam_unitary_dim2_le (hSL : BoundedRankSLThm) :
    ∃ c : ℝ, ∀ (n : Type) [Fintype n] [DecidableEq n], Fintype.card n = 2 →
      ∀ (p : ℕ) [Fact p.Prime] (e : ℕ), 1 ≤ e →
      ∀ S : Set (unitary (iterateFrobenius (AlgebraicClosure (ZMod p)) p e) :
          Subgroup (SpecialLinearGroup n (AlgebraicClosure (ZMod p)))), IsSymmGen S →
        (cayleyDiam (unitary (iterateFrobenius (AlgebraicClosure (ZMod p)) p e) :
          Subgroup (SpecialLinearGroup n (AlgebraicClosure (ZMod p)))) S : ℝ) ≤
          boundedRankBound c (Fintype.card n) (p ^ e) := by
  obtain ⟨c, hc⟩ := hSL
  refine ⟨c, fun n _ _ hn p _ e he S hS => ?_⟩
  let K := AlgebraicClosure (ZMod p)
  have hF := isFrobInvolution_hermInvolution (K := K) (p := p) he
  let φ := SpecialLinearGroup.map (n := n) (SpecialLinearGroup.hermField K p e).subtype
  have hφ : Function.Injective φ := fun g h hgh =>
    Subtype.ext (Matrix.map_injective (SpecialLinearGroup.hermField K p e).subtype.injective
      (congrArg Subtype.val hgh))
  let eqv := (MulEquiv.subgroupCongr
      (SpecialLinearGroup.unitary_eq_map (n := n) (K := K) (p := p) (e := e))).trans
    (Subgroup.equivMapOfInjective (SpecialLinearGroup.unitary
      (SpecialLinearGroup.hermInvolution K p e)) φ hφ).symm
  obtain ⟨eqv3⟩ := nonempty_unitaryFinTwoEquiv hF
  let E := eqv.trans ((unitaryReindex (hermInvolution K p e) (Fintype.equivFinOfCardEq hn)).trans
    eqv3)
  rw [← cayleyDiam_image_mulEquiv E S]
  have : Finite (hermField K p e) := finite_hermField he
  have h := hc (Fin 2) (by simp) (RingHom.eqLocusField (hermInvolution K p e) (RingHom.id _))
    (E '' S) (hS.image_mulEquiv E)
  rw [hn]
  rwa [hF.card_eqLocusField] at h

end BDH
