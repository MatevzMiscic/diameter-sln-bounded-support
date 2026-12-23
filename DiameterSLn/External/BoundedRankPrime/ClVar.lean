import DiameterSLn.External.BoundedRankPrime.TangentDim
import DiameterSLn.External.BoundedRank.Growth.RegSS

/-!
# [BDH21] Proposition 2.6: the conjugacy class of a regular semisimple element

BDH. Proved via `charpolyVar_spec`, `exists_units_conj_diagonal_of_isRegSS` and `FibreDimLowerThm`.

* `Cl(g) = charpolyVar χ_g`: a matrix of `SL_N` with characteristic polynomial `χ_g` is
  diagonalised with the same (distinct) eigenvalues as `g`, so it is `R g R⁻¹` with `R ∈ GL_N`;
  rescaling `R` by an `N`-th root of `det R⁻¹` puts it in `SL_N`.
* `Cl(g)` is the image of the irreducible `SL_N` under `φ : y ↦ y g adj(y)`, closed (by the
  first point and `charpolyVar_spec`), hence irreducible.
* Dimension: `≤ N² - N` by `charpolyVar_spec`; `≥` by `FibreDimLowerThm` for `φ` at `1`: the fibre
  `C_{SL_N}(g)` lies in the closure `W` of `{U diag(μ) U⁻¹}` (dimension `≤ N`, irreducible) and
  misses `0 ∈ W`, so it has dimension `≤ N - 1`.
* Degree: `charpolyVar_spec`.
-/

namespace BDH21

open BDH MvPolynomial Matrix StarAux

variable {n : Type} [Fintype n] [DecidableEq n] {L : Type} [Field L]

private theorem clv_isIrreducibleVariety_univ {ι : Type} [Infinite L] :
    IsIrreducibleVariety (Set.univ : Set (ι → L)) := by
  refine ⟨isZariskiClosed_univ, ?_⟩
  have : vanishingIdeal L (Set.univ : Set (ι → L)) = ⊥ := by
    ext p
    simp only [mem_vanishingIdeal_iff, Set.mem_univ, true_implies, Submodule.mem_bot]
    constructor
    · intro h
      exact MvPolynomial.funext fun x => by simpa [aeval_eq_eval] using h x
    · rintro rfl x; simp
  rw [this]; exact Ideal.isPrime_bot

/-- A matrix whose characteristic polynomial has the distinct roots `lam k` is diagonalisable:
`M P = P diag(lam)` with `P` invertible. -/
private theorem clv_exists_eigenbasis {M : Matrix n n L} {lam : n → L}
    (hinj : Function.Injective lam) (hroot : ∀ k, M.charpoly.IsRoot (lam k)) :
    ∃ P : Matrix n n L, IsUnit P ∧ M * P = P * diagonal lam := by
  have hv : ∀ k, ∃ v : n → L, v ≠ 0 ∧ M *ᵥ v = lam k • v := by
    intro k
    have h0 : (scalar n (lam k) - M).det = 0 := by
      rw [← eval_charpoly]; exact hroot k
    obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 h0
    refine ⟨v, hv0, ?_⟩
    rw [sub_mulVec, sub_eq_zero] at hv
    rw [← hv, scalar_apply]
    ext a
    simp [mulVec_diagonal]
  choose v hv0 hv using hv
  let P : Matrix n n L := Matrix.of fun a k => v k a
  have hli : LinearIndependent L v :=
    Module.End.eigenvectors_linearIndependent' (toLin' M) lam hinj v fun k =>
      ⟨Module.End.mem_eigenspace_iff.2 (by rw [toLin'_apply]; exact hv k), hv0 k⟩
  have hcol : P.col = v := by ext k a; rfl
  refine ⟨P, linearIndependent_cols_iff_isUnit.1 (hcol ▸ hli), ?_⟩
  ext a k
  rw [mul_diagonal]
  have := congrFun (hv k) a
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
  simp only [mul_apply, P, of_apply, this, mul_comm]

/-- `g` regular semisimple: `U⁻¹ g U = diag d` with `d` injective, over `L` itself. -/
private theorem clv_diag [IsAlgClosed L] {g : Matrix n n L} (hg : IsRegSS g) :
    ∃ (U : (Matrix n n L)ˣ) (d : n → L), Function.Injective d ∧
      (U⁻¹).val * g * U = diagonal d :=
  exists_units_conj_diagonal (IsAlgClosed.splits _) (Polynomial.nodup_roots hg)

/-- A matrix with the characteristic polynomial of a regular semisimple `G` is `Y G Y⁻¹` with
`det Y = 1`. -/
private theorem clv_conj [IsAlgClosed L] (hn : 1 ≤ Fintype.card n) {G M : Matrix n n L}
    (hg : IsRegSS G) (hcp : M.charpoly = G.charpoly) :
    ∃ Y : Matrix n n L, Y.det = 1 ∧ M * Y = Y * G := by
  obtain ⟨U, d, hd, hU⟩ := clv_diag hg
  have hroot : ∀ k, M.charpoly.IsRoot (d k) := by
    intro k
    have h1 : G.charpoly = ∏ j, (Polynomial.X - Polynomial.C (d j)) := by
      rw [← charpoly_diagonal, ← hU, Matrix.coe_units_inv]
      exact (charpoly_units_conj' U _).symm
    rw [hcp, h1, Polynomial.IsRoot.def, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
  obtain ⟨Q, hQ, hxQ⟩ := clv_exists_eigenbasis hd hroot
  set R : Matrix n n L := Q * (U⁻¹).val with hR
  have hRdet : R.det ≠ 0 := by
    rw [hR, det_mul]
    refine mul_ne_zero ((isUnit_iff_isUnit_det Q).1 hQ).ne_zero ?_
    exact ((isUnit_iff_isUnit_det _).1 (U⁻¹).isUnit).ne_zero
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (R.det)⁻¹ (show 0 < Fintype.card n by omega)
  refine ⟨c • R, by rw [det_smul, hc, inv_mul_cancel₀ hRdet], ?_⟩
  rw [mul_smul_comm, smul_mul_assoc, hR, ← Matrix.mul_assoc, hxQ, Matrix.mul_assoc,
    Matrix.mul_assoc, ← hU]
  simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

/-- **`Cl(g) = charpolyVar χ_g`.** -/
private theorem clv_eq [IsAlgClosed L] (hn : 1 ≤ Fintype.card n) {g : SpecialLinearGroup n L}
    (hg : IsRegSS (g : Matrix n n L)) :
    clVar (g : Matrix n n L) = charpolyVar n (g : Matrix n n L).charpoly := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨?_, ?_⟩
    · change (toMat (matPt _)).det = 1
      rw [toMat_matPt']
      rw [det_mul, det_mul, y.2, g.2, (y⁻¹).2, one_mul, one_mul]
    · have h : ((y⁻¹ : SpecialLinearGroup n L) : Matrix n n L) * (y : Matrix n n L) = 1 := by
        change adjugate (y : Matrix n n L) * (y : Matrix n n L) = 1
        rw [adjugate_mul, y.2, one_smul]
      rw [toMat_matPt', charpoly_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]
  · rintro ⟨hx, hcp⟩
    change (toMat x).det = 1 at hx
    obtain ⟨Y, hY, hxY⟩ := clv_conj hn hg hcp
    refine ⟨⟨Y, hY⟩, ?_⟩
    change x = matPt (Y * (g : Matrix n n L) * adjugate Y)
    rw [← hxY, Matrix.mul_assoc, mul_adjugate, hY, one_smul, Matrix.mul_one, matPt_toMat']

/-- `φ : y ↦ y g adj(y)`. -/
private noncomputable def clv_phi (g : Matrix n n L) : PolyMap L (n × n) (n × n) :=
  pmat (Xmat * Cmat g * adjugate Xmat)

private theorem clv_phi_eval (g : Matrix n n L) (x : n × n → L) :
    (clv_phi g).eval x = matPt (toMat x * g * adjugate (toMat x)) := by
  have h1 := RingHom.map_adjugate (MvPolynomial.eval x) (Xmat : Matrix n n (MvPolynomial _ L))
  simp only [RingHom.mapMatrix_apply] at h1
  simp only [clv_phi, pmat_eval, Matrix.map_mul, Xmat_map, Cmat_map, h1]

private theorem clv_image (g : Matrix n n L) :
    (clv_phi g).eval '' SLvar n L = clVar g := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨toMat z, hz⟩, ?_⟩
    rw [clv_phi_eval]
    rfl
  · rintro ⟨y, rfl⟩
    refine ⟨matPt (y : Matrix n n L), y.2, ?_⟩
    rw [clv_phi_eval]
    rfl

/-- `μ ↦ U diag(μ) U⁻¹`. -/
private noncomputable def clv_torus (U : (Matrix n n L)ˣ) : PolyMap L n (n × n) :=
  pmat (Cmat U.val * diagonal (fun k => X k) * Cmat (U⁻¹).val)

private theorem clv_torus_eval (U : (Matrix n n L)ˣ) (μ : n → L) :
    (clv_torus U).eval μ = matPt (U.val * diagonal μ * (U⁻¹).val) := by
  rw [clv_torus, pmat_eval, Matrix.map_mul, Matrix.map_mul, Cmat_map, Cmat_map,
    diagonal_map (map_zero _)]
  simp only [eval_X]

/-- The centraliser of `g` in `SL_N` (the fibre of `φ` over `g`) has dimension `≤ N - 1`. -/
private theorem clv_fib_dim (hT : TextbookFacts) [IsAlgClosed L] (hn : 1 ≤ Fintype.card n)
    {g : Matrix n n L} (hg : IsRegSS g) :
    vdim (fib (SLvar n L) (clv_phi g) (matPt g)) < (Fintype.card n : WithBot ℕ∞) := by
  obtain ⟨-, hGF, -⟩ := hT
  obtain ⟨U, d, hd, hU⟩ := clv_diag hg
  set W := zcl ((clv_torus U).eval '' Set.univ)
  have hWirr : IsIrreducibleVariety W :=
    isIrreducibleVariety_zcl_image clv_isIrreducibleVariety_univ _
  have hWdim : vdim W ≤ (Fintype.card n : WithBot ℕ∞) := by
    refine (vdim_zcl_image_le hGF clv_isIrreducibleVariety_univ _).trans ?_
    rw [vdim_univ]
  have hSLcl : IsZariskiClosed (SLvar n L) := by
    have : SLvar n L = zeroSet ((Xmat : Matrix n n (MvPolynomial (n × n) L)).det - 1) := by
      ext x
      simp only [SLvar, zeroSet, Set.mem_ofPred_eq, map_sub, map_one, sub_eq_zero]
      rw [RingHom.map_det, RingHom.mapMatrix_apply, Xmat_map]
    rw [this]; exact isZariskiClosed_zeroSet' _
  have hFcl := isZariskiClosed_fib hSLcl (clv_phi g) (matPt g)
  have hFW : fib (SLvar n L) (clv_phi g) (matPt g) ⊆ W := by
    rintro x ⟨hx, hfx⟩
    change (toMat x).det = 1 at hx
    rw [clv_phi_eval] at hfx
    have hgx : toMat x * g * adjugate (toMat x) = g := matPt_injective hfx
    have hcomm : toMat x * g = g * toMat x := by
      calc toMat x * g = toMat x * g * (adjugate (toMat x) * toMat x) := by
            rw [adjugate_mul, hx, one_smul, Matrix.mul_one]
        _ = g * toMat x := by rw [← Matrix.mul_assoc, hgx]
    have h1 := conj_eq_diagonal_of_commute hd hU hcomm
    refine subset_zcl' _ ⟨((U⁻¹).val * toMat x * U).diag, Set.mem_univ _, ?_⟩
    rw [clv_torus_eval, ← h1]
    simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, matPt_toMat']
  have h0W : (0 : n × n → L) ∈ W := by
    refine subset_zcl' _ ⟨0, Set.mem_univ _, ?_⟩
    rw [clv_torus_eval]
    have hz : diagonal (0 : n → L) = 0 := diagonal_zero
    rw [hz, Matrix.mul_zero, Matrix.zero_mul]
    rfl
  have h0F : (0 : n × n → L) ∉ fib (SLvar n L) (clv_phi g) (matPt g) := by
    rintro ⟨h0, -⟩
    change (toMat (0 : n × n → L)).det = 1 at h0
    have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
    have h00 : toMat (0 : n × n → L) = 0 := by ext; rfl
    rw [h00, det_zero] at h0
    exact zero_ne_one h0
  exact (vdim_lt_of_ssubset hWirr hFcl hFW (fun h => h0F (h ▸ h0W))).trans_le hWdim

/-- **Proposition 2.6** (BDH), for `SL_N`. For `g ∈ SL_N(L)` regular semisimple, `Cl(g)` is the
closed set `{x ∈ SL_N : χ_x = χ_g}`, irreducible, of dimension `N² - N = dim G - r` and of
degree at most `N! = r! deg G`. -/
theorem clVar_spec (hT : TextbookFacts) [IsAlgClosed L] (hn : 2 ≤ Fintype.card n)
    {g : SpecialLinearGroup n L} (hg : IsRegSS (g : Matrix n n L)) :
    clVar (g : Matrix n n L) = charpolyVar n (g : Matrix n n L).charpoly ∧
      IsIrreducibleVariety (clVar (g : Matrix n n L)) ∧
      vdim (clVar (g : Matrix n n L)) =
        ((Fintype.card n ^ 2 - Fintype.card n : ℕ) : WithBot ℕ∞) ∧
      varietyDegree (clVar (g : Matrix n n L)) ≤ (Fintype.card n).factorial := by
  have heq := clv_eq (by omega) hg
  obtain ⟨hcl, hdimle, hdeg⟩ := charpolyVar_spec n hT hn hg
  rw [← heq] at hcl hdimle hdeg
  obtain ⟨hSLirr, hSLdim⟩ := hT.2.2.2.2.2.2.2.2.2.1 L n
  have hzcl : zcl ((clv_phi (g : Matrix n n L)).eval '' SLvar n L) = clVar (g : Matrix n n L) := by
    rw [clv_image]; exact zcl_eq_of_closed hcl
  have hirr : IsIrreducibleVariety (clVar (g : Matrix n n L)) := by
    rw [← hzcl]; exact isIrreducibleVariety_zcl_image hSLirr _
  refine ⟨heq, hirr, le_antisymm hdimle ?_, hdeg⟩
  -- the lower bound: fibre dimension at `1`
  set N := Fintype.card n with hN
  have h1 : matPt (1 : Matrix n n L) ∈ SLvar n L := by
    change (toMat (matPt (1 : Matrix n n L))).det = 1
    rw [toMat_matPt', det_one]
  have hf1 : (clv_phi (g : Matrix n n L)).eval (matPt 1) = matPt (g : Matrix n n L) := by
    rw [clv_phi_eval, toMat_matPt', adjugate_one, Matrix.one_mul, Matrix.mul_one]
  have hSLcl := hSLirr.1
  have hFcl := isZariskiClosed_fib hSLcl (clv_phi (g : Matrix n n L)) (matPt (g : Matrix n n L))
  have h1F : matPt (1 : Matrix n n L) ∈ fib (SLvar n L) (clv_phi (g : Matrix n n L))
      (matPt (g : Matrix n n L)) := ⟨h1, hf1⟩
  rw [eq_sUnion_isIrredComponent hFcl] at h1F
  obtain ⟨C, hC, h1C⟩ := h1F
  have hlow := hT.1 L (n × n) (n × n) (SLvar n L) (clv_phi (g : Matrix n n L)) hSLirr
    (matPt 1) h1 C (by rwa [hf1])
  rw [hzcl, hSLdim] at hlow
  have hCdim : vdim C < (N : WithBot ℕ∞) :=
    (vdim_mono hC.2.1).trans_lt (clv_fib_dim hT (by omega) hg)
  obtain ⟨c, -, hc⟩ := exists_vdim_eq_nat ⟨_, h1C⟩
  obtain ⟨m, -, hm⟩ := exists_vdim_eq_nat (⟨_, ⟨1, rfl⟩⟩ : (clVar (g : Matrix n n L)).Nonempty)
  rw [hc, hm] at hlow
  rw [hc] at hCdim
  rw [hm]
  unfold slDim at hlow
  rw [← hN] at hlow
  have hlow' : N ^ 2 - 1 ≤ c + m := by exact_mod_cast hlow
  have hc' : c < N := by exact_mod_cast hCdim
  exact_mod_cast (by omega : N ^ 2 - N ≤ m)

end BDH21
