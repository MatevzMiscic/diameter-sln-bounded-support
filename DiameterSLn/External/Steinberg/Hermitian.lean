import DiameterSLn.Paper.ProjectiveLinear
import DiameterSLn.External.Steinberg.Lang

/-!
# The twisted Lang theorem for `GL_N`

Let `K` be an algebraically closed field of characteristic `p` and `Fr = Fr^e` the `e`-th power of
the Frobenius map, `q = p ^ e`, `e ≥ 1`.

* `Cited.Steinberg.exists_mul_map_transpose_eq`: **hermitian forms have orthonormal bases.** Over a
  field `k` with an involution `σ` as in `Matrix.IsHermitianField` (`Paper/Siegel.lean`), every
  invertible `M` with `σ(M) = Mᵀ` is `u σ(u)ᵀ`, `u ∈ GL_N(k)`. Gram–Schmidt for the form `h(x, y) =
  x M σ(y)ᵀ`: a vector with `h(x, x) ≠ 0` orthogonal to a given orthonormal family exists by
  polarisation (an element of trace `1`) and nondegeneracy; it is normalised by the surjectivity of
  the norm.
* `Cited.Steinberg.exists_mul_frobenius_transpose_eq_of_herm`: the case `k = F_{q²}`
  (`Matrix.hermField`), `σ = Fr` (`Matrix.hermInvolution`): if `w ∈ GL_N(K)` has `Fr(w) = wᵀ`,
  then `w = u Fr(u)ᵀ`.
* `Cited.Steinberg.exists_mul_frobenius_transpose_eq`: **twisted Lang.** For every `B ∈ GL_N(K)`
  there is `z ∈ GL_N(K)` with `z Fr(z)ᵀ = B`, i.e. `z` is fixed by `Ψ(z) = B Fr(z)^{-T}`.
  Proof: `Ψ²(z) = C Fr²(z)` with `C = B Fr(B)^{-T}`; Lang for `Fr² = Fr^{2e}` (`q²`,
  `Cited.Steinberg.exists_eq_mul_map`) gives `z₀ = C Fr²(z₀)`; then `w = z₀⁻¹ B Fr(z₀)^{-T}`
  has `Fr(w) = wᵀ`, and `z = z₀ u` for `w = u Fr(u)ᵀ`.
  `Cited.Steinberg.exists_sl_mul_frobenius_transpose_eq`: moreover `z = c g⁻¹`, `c ≠ 0`,
  `g ∈ SL_N(K)`.
* `Cited.Steinberg.adGL_eq_iff_exists_guFixed`: for the standard unitary Frobenius
  `x ↦ Fr(x)^{-T}`: if `w Fr(x)ᵀ = 1`, then `Ad w = Ad x` iff `Ad x = Ad y` for some
  `y ∈ GU_N(q) = guFixed Fr` (`Fr(y) yᵀ = 1`); the scalar is removed with `μ ^ (q + 1) = λ`.
* `Cited.Steinberg.exists_sl_adGL_twist_iff`: **the form used in `Main`.** For every
  `h̃ ∈ GL_N(K)` there is `g ∈ SL_N(K)` such that for all `x` and `y = Fr(x)^{-T}` (given as
  `y Fr(x)ᵀ = 1`): `Ad(h̃ y h̃⁻¹) = Ad x` iff `Ad x ∈ Ad(g⁻¹ GU_N(q) g)`, i.e. the fixed points
  of `Ad x ↦ Ad(h̃ Fr(x)^{-T} h̃⁻¹)` are `Ad(g⁻¹ (guFixed Fr) g)`, in the conventions of
  `SteinbergThm` (`MulAut.conj (toGL g)⁻¹`).
-/

open Matrix Matrix.SpecialLinearGroup Module

namespace Cited.Steinberg

section Gram

variable {k : Type*} [Field k] {σ : k →+* k} {n : Type*} [Fintype n] [DecidableEq n]

/-- The sesquilinear form `h(x, y) = x M σ(y)ᵀ = ∑ a b, x a M a b σ (y b)`. -/
def hform (σ : k →+* k) (M : Matrix n n k) (x y : n → k) : k := herm σ (x ᵥ* M) y

variable {M : Matrix n n k}

omit [DecidableEq n] in
theorem hform_add_left (x x' y : n → k) :
    hform σ M (x + x') y = hform σ M x y + hform σ M x' y := by
  simp only [hform, add_vecMul, herm_add_left]

omit [DecidableEq n] in
theorem hform_smul_left (c : k) (x y : n → k) : hform σ M (c • x) y = c * hform σ M x y := by
  simp only [hform, smul_vecMul, herm_smul_left]

omit [DecidableEq n] in
theorem hform_sub_left (x x' y : n → k) :
    hform σ M (x - x') y = hform σ M x y - hform σ M x' y := by
  simp only [hform, sub_vecMul, herm_sub_left]

omit [DecidableEq n] in
theorem hform_add_right (x y y' : n → k) :
    hform σ M x (y + y') = hform σ M x y + hform σ M x y' := herm_add_right _ _ _

omit [DecidableEq n] in
theorem hform_smul_right (c : k) (x y : n → k) : hform σ M x (c • y) = σ c * hform σ M x y :=
  herm_smul_right _ _ _

omit [DecidableEq n] in
theorem hform_sum_left {ι : Type*} (s : Finset ι) (c : ι → k) (v : ι → n → k) (y : n → k) :
    hform σ M (∑ i ∈ s, c i • v i) y = ∑ i ∈ s, c i * hform σ M (v i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hform, herm_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hform_add_left, hform_smul_left, ih]

omit [DecidableEq n] in
theorem hform_sum_right {ι : Type*} (s : Finset ι) (c : ι → k) (v : ι → n → k) (x : n → k) :
    hform σ M x (∑ i ∈ s, c i • v i) = ∑ i ∈ s, σ (c i) * hform σ M x (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hform, herm_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hform_add_right, hform_smul_right, ih]

omit [DecidableEq n] in
/-- The form is hermitian when `σ(M) = Mᵀ`. -/
theorem map_hform (hσ : ∀ a, σ (σ a) = a) (hM : M.map σ = Mᵀ) (x y : n → k) :
    σ (hform σ M x y) = hform σ M y x := by
  have hMe : ∀ a b, σ (M a b) = M b a := fun a b => by
    simpa using congrFun (congrFun hM a) b
  simp only [hform, herm, vecMul, dotProduct, map_sum, map_mul, hσ, hMe, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The form is nondegenerate when `M` is invertible. -/
theorem eq_zero_of_hform_eq_zero (hM0 : M.det ≠ 0) {x : n → k}
    (hx : ∀ z, hform σ M x z = 0) : x = 0 := by
  refine eq_zero_of_vecMul_eq_zero hM0 (funext fun b => ?_)
  have := hx (Pi.single b 1)
  rwa [hform, herm_single_right] at this

/-- Orthogonal to an orthonormal family of fewer than `N` vectors there is a vector `x` with
`h(x, x) ≠ 0`. -/
theorem exists_hform_ne_zero (H : IsHermitianField σ) (hM : M.map σ = Mᵀ) (hM0 : M.det ≠ 0)
    {m : ℕ} (hm : m < Fintype.card n) (r : Fin m → n → k)
    (hr : ∀ i j, hform σ M (r i) (r j) = if i = j then 1 else 0) :
    ∃ x, (∀ i, hform σ M x (r i) = 0) ∧ hform σ M x x ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hσ := H.involutive
  set proj : (n → k) → n → k := fun y => y - ∑ i, hform σ M y (r i) • r i with hproj_def
  have hproj : ∀ y j, hform σ M (proj y) (r j) = 0 := by
    intro y j
    simp only [hproj_def, hform_sub_left, hform_sum_left, hr, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]
  -- Polarisation: the form vanishes on the orthogonal complement.
  have hpol : ∀ x x', (∀ i, hform σ M x (r i) = 0) → (∀ i, hform σ M x' (r i) = 0) →
      hform σ M x x' = 0 := by
    intro x x' hx hx'
    by_contra hb
    obtain ⟨t, ht⟩ := H.exists_trace
    set b := hform σ M x x' with hb_def
    have hsb : σ b ≠ 0 := fun h => hb (by rw [← hσ b, h, map_zero])
    set c := t * (σ b)⁻¹ with hc
    have h1 := hcon (x + c • x') (fun i => by
      rw [hform_add_left, hform_smul_left, hx, hx', mul_zero, add_zero])
    rw [hform_add_left, hform_add_right, hform_add_right, hform_smul_left, hform_smul_left,
      hform_smul_right, hform_smul_right, hcon x hx, hcon x' hx', ← map_hform hσ hM x x',
      ← hb_def] at h1
    have h2 : σ c * b = σ t := by
      rw [hc, map_mul, map_inv₀, hσ, mul_assoc, inv_mul_cancel₀ hb, mul_one]
    have h3 : c * σ b = t := by rw [hc, mul_assoc, inv_mul_cancel₀ hsb, mul_one]
    have h4 : t + σ t = 0 := by linear_combination h1 - h2 - h3
    rw [h4] at ht
    exact zero_ne_one ht
  have hall : ∀ y : n → k, y ∈ Submodule.span k (Set.range r) := by
    intro y
    have h0 : proj y = 0 := eq_zero_of_hform_eq_zero hM0 fun z => by
      have hz : z = proj z + ∑ i, hform σ M z (r i) • r i := by
        simp only [hproj_def, sub_add_cancel]
      rw [hz, hform_add_right, hform_sum_right, hpol _ _ (hproj y) (hproj z), zero_add]
      exact Finset.sum_eq_zero fun i _ => by rw [hproj y i, mul_zero]
    rw [show y = ∑ i, hform σ M y (r i) • r i from sub_eq_zero.mp h0]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have htop : Submodule.span k (Set.range r) = ⊤ := eq_top_iff.2 fun y _ => hall y
  have hle := finrank_range_le_card (R := k) r
  rw [Set.finrank, htop, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_fin] at hle
  omega

/-- Orthonormal families of every length `m ≤ N`. -/
theorem exists_orthonormal (H : IsHermitianField σ) (hM : M.map σ = Mᵀ) (hM0 : M.det ≠ 0) :
    ∀ m ≤ Fintype.card n, ∃ r : Fin m → n → k,
      ∀ i j, hform σ M (r i) (r j) = if i = j then 1 else 0 := by
  intro m
  induction m with
  | zero => exact fun _ => ⟨Fin.elim0, fun i => i.elim0⟩
  | succ m ih =>
    intro hm
    obtain ⟨r, hr⟩ := ih (by omega)
    obtain ⟨x, hxr, hxx⟩ := exists_hform_ne_zero H hM hM0 (by omega) r hr
    have hσ := H.involutive
    have hfix : σ (hform σ M x x) = hform σ M x x := map_hform hσ hM x x
    obtain ⟨t, ht⟩ := H.exists_norm _ hfix
    have ht0 : t ≠ 0 := by rintro rfl; rw [zero_mul] at ht; exact hxx ht.symm
    set x' := t⁻¹ • x with hx'
    have h1 : hform σ M x' x' = 1 := by
      rw [hx', hform_smul_left, hform_smul_right, ← ht, map_inv₀]
      field_simp [ht0, (map_ne_zero σ).2 ht0]
    have h2 : ∀ i, hform σ M x' (r i) = 0 := fun i => by
      rw [hx', hform_smul_left, hxr i, mul_zero]
    have h3 : ∀ i, hform σ M (r i) x' = 0 := fun i => by
      rw [← map_hform hσ hM, h2 i, map_zero]
    refine ⟨Fin.cons x' r, fun i j => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp [h1]
    · simp [h2, (Fin.succ_ne_zero j).symm]
    · simp [h3, Fin.succ_ne_zero i]
    · simp [hr, Fin.succ_inj]

/-- **Hermitian forms have orthonormal bases.** If `σ` is an involution as in
`Matrix.IsHermitianField` and `M` is invertible with `σ(M) = Mᵀ`, then `M = u σ(u)ᵀ` with
`u ∈ GL_N(k)`. -/
theorem exists_mul_map_transpose_eq (H : IsHermitianField σ) (hM : M.map σ = Mᵀ)
    (hM0 : M.det ≠ 0) : ∃ u : GL n k, u.val * (u.val.map σ)ᵀ = M := by
  obtain ⟨r, hr⟩ := exists_orthonormal H hM hM0 _ le_rfl
  set eq := Fintype.equivFin n
  set v : Matrix n n k := Matrix.of fun i => r (eq i) with hv
  have hvM : v * M * (v.map σ)ᵀ = 1 := by
    ext i j
    have := hr (eq i) (eq j)
    simp only [hform, herm, vecMul, dotProduct] at this
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, hv, Matrix.of_apply,
      Matrix.one_apply, eq.injective.eq_iff] at this ⊢
    exact this
  have hdet : IsUnit v.det := by
    have h := congrArg Matrix.det hvM
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at h
    refine isUnit_iff_ne_zero.2 fun h0 => ?_
    rw [h0, zero_mul, zero_mul] at h
    exact zero_ne_one h
  set V : GL n k := Matrix.nonsingInvUnit v hdet
  refine ⟨V⁻¹, ?_⟩
  have hVv : V.val = v := rfl
  have h1 : (V.val.map σ)ᵀ * ((V⁻¹).val.map σ)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Matrix.map_mul, Units.inv_mul,
      Matrix.map_one _ (map_zero σ) (map_one σ), Matrix.transpose_one]
  calc (V⁻¹).val * ((V⁻¹).val.map σ)ᵀ
      = (V⁻¹).val * (V.val * M * (V.val.map σ)ᵀ) * ((V⁻¹).val.map σ)ᵀ := by
        rw [hVv, hvM, Matrix.mul_one]
    _ = ((V⁻¹).val * V.val) * M * ((V.val.map σ)ᵀ * ((V⁻¹).val.map σ)ᵀ) := by
        simp only [Matrix.mul_assoc]
    _ = M := by rw [Units.inv_mul, h1, Matrix.one_mul, Matrix.mul_one]

end Gram

section Frobenius

variable {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p] {e : ℕ}
  {n : Type*} [Fintype n] [DecidableEq n]

/-- **Orthonormal bases over `F_{q²}`.** If `w ∈ GL_N(K)` satisfies `Fr(w) = wᵀ` (so its entries
lie in `F_{q²}` and it is hermitian), then `w = u Fr(u)ᵀ` with `u ∈ GL_N(F_{q²}) ≤ GL_N(K)`. -/
theorem exists_mul_frobenius_transpose_eq_of_herm (he : 1 ≤ e) {w : Matrix n n K}
    (hw : w.map (iterateFrobenius K p e) = wᵀ) (hw0 : w.det ≠ 0) :
    ∃ u : GL n K, u.val * (u.val.map (iterateFrobenius K p e))ᵀ = w := by
  set φ := iterateFrobenius K p e with hφ
  have hwe : ∀ i j, φ (w i j) = w j i := fun i j => by
    simpa using congrFun (congrFun hw i) j
  set k := hermField K p e
  set W : Matrix n n k := Matrix.of fun i j => ⟨w i j, mem_hermField.2 (by rw [hwe, hwe])⟩
    with hW
  have hWw : W.map k.subtype = w := by ext i j; rfl
  have hWh : W.map (hermInvolution K p e) = Wᵀ := by
    ext i j
    exact hwe i j
  have hW0 : W.det ≠ 0 := by
    intro h
    apply hw0
    rw [← hWw, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero]
  obtain ⟨U, hU⟩ := exists_mul_map_transpose_eq (isHermitianField_hermInvolution he) hWh hW0
  refine ⟨Units.map (k.subtype.mapMatrix : Matrix n n k →+* Matrix n n K).toMonoidHom U, ?_⟩
  have hval : (Units.map (k.subtype.mapMatrix : Matrix n n k →+* Matrix n n K).toMonoidHom
      U).val = U.val.map k.subtype := rfl
  have hmap : (U.val.map k.subtype).map φ = (U.val.map (hermInvolution K p e)).map k.subtype := by
    ext i j; rfl
  rw [hval, hmap, ← Matrix.transpose_map, ← Matrix.map_mul, hU, hWw]

/-- **Twisted Lang theorem.** For every `B ∈ GL_N(K)` there is `z ∈ GL_N(K)` with
`z Fr(z)ᵀ = B`, i.e. `z = B Fr(z)^{-T}`. -/
theorem exists_mul_frobenius_transpose_eq (he : 1 ≤ e) (B : GL n K) :
    ∃ z : GL n K, z.val * (z.val.map (iterateFrobenius K p e))ᵀ = B.val := by
  set φ := iterateFrobenius K p e with hφ
  have hone : (1 : Matrix n n K).map φ = 1 := Matrix.map_one _ (map_zero φ) (map_one φ)
  -- The matrices `B`, `B⁻¹` and `C = B Fr(B⁻¹)ᵀ`, `C⁻¹ = Fr(B)ᵀ B⁻¹`.
  set b := B.val
  set bi := (B⁻¹).val
  have hbbi : b.map φ * bi.map φ = 1 := by
    rw [← Matrix.map_mul, Units.mul_inv, hone]
  have hbib : bi.map φ * b.map φ = 1 := by
    rw [← Matrix.map_mul, Units.inv_mul, hone]
  let C : GL n K :=
    ⟨b * (bi.map φ)ᵀ, (b.map φ)ᵀ * bi,
      by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (bi.map φ)ᵀ, ← Matrix.transpose_mul, hbbi,
        Matrix.transpose_one, Matrix.one_mul, Units.mul_inv],
      by rw [Matrix.mul_assoc, ← Matrix.mul_assoc bi, Units.inv_mul, Matrix.one_mul,
        ← Matrix.transpose_mul, hbib, Matrix.transpose_one]⟩
  -- Lang for `Fr² = Fr^{2e}`, `q² = p^e p^e`.
  have hq : 2 ≤ p ^ e * p ^ e := by
    have hp := (Fact.out : p.Prime).two_le
    have h1 : 2 ≤ p ^ e := hp.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < p) he)
    nlinarith
  have hφ2 : ∀ y, (φ.comp φ) y = y ^ (p ^ e * p ^ e) := fun y => by
    rw [RingHom.comp_apply, hφ, iterateFrobenius_def, iterateFrobenius_def, ← pow_mul]
  obtain ⟨z₀, hz₀⟩ := exists_eq_mul_map hq hφ2 C
  rw [RingHom.coe_comp, ← Matrix.map_map] at hz₀
  set Z := z₀.val
  set Zi := (z₀⁻¹).val
  have hZZi : Z * Zi = 1 := Units.mul_inv z₀
  have hZiZ : Zi * Z = 1 := Units.inv_mul z₀
  have hφZ : Z.map φ * Zi.map φ = 1 := by rw [← Matrix.map_mul, hZZi, hone]
  have hφφZ : (Z.map φ).map φ * (Zi.map φ).map φ = 1 := by
    rw [← Matrix.map_mul, hφZ, hone]
  -- `Fr²(z₀⁻¹) = z₀⁻¹ C`.
  have hZi2 : (Zi.map φ).map φ = Zi * C.val := by
    calc (Zi.map φ).map φ = (Zi * C.val * (Z.map φ).map φ) * (Zi.map φ).map φ := by
          rw [Matrix.mul_assoc Zi, ← hz₀, hZiZ, Matrix.one_mul]
      _ = Zi * C.val := by rw [Matrix.mul_assoc, hφφZ, Matrix.mul_one]
  -- `w = z₀⁻¹ B Fr(z₀⁻¹)ᵀ` is hermitian.
  set w := Zi * b * (Zi.map φ)ᵀ with hw
  have hwh : w.map φ = wᵀ := by
    have key : (Zi.map φ).map φ * (b.map φ)ᵀ = Zi * b := by
      rw [hZi2]
      change Zi * (b * (bi.map φ)ᵀ) * (b.map φ)ᵀ = Zi * b
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.transpose_mul, hbbi, Matrix.transpose_one,
        Matrix.mul_one]
    rw [hw, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc, Matrix.transpose_map, ← key, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hw0 : w.det ≠ 0 := by
    have hZi0 : Zi.det ≠ 0 := fun h => by
      have := congrArg Matrix.det hZiZ
      rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
      exact zero_ne_one this
    have hb0 : b.det ≠ 0 := fun h => by
      have := congrArg Matrix.det (Units.mul_inv B)
      rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
      exact zero_ne_one this
    rw [hw, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det]
    exact mul_ne_zero (mul_ne_zero hZi0 hb0) ((map_ne_zero φ).2 hZi0)
  obtain ⟨u, hu⟩ := exists_mul_frobenius_transpose_eq_of_herm he hwh hw0
  refine ⟨z₀ * u, ?_⟩
  rw [Units.val_mul, Matrix.map_mul, Matrix.transpose_mul]
  calc Z * u.val * ((u.val.map φ)ᵀ * (Z.map φ)ᵀ)
      = Z * (u.val * (u.val.map φ)ᵀ) * (Z.map φ)ᵀ := by simp only [Matrix.mul_assoc]
    _ = (Z * Zi) * b * ((Z.map φ) * (Zi.map φ))ᵀ := by
        rw [hu, hw, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = b := by rw [hZZi, hφZ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- **Twisted Lang theorem, with `SL_N`.** For every `B ∈ GL_N(K)` there are `c ≠ 0` and
`g ∈ SL_N(K)` such that `z = c g⁻¹` satisfies `z Fr(z)ᵀ = B`. -/
theorem exists_sl_mul_frobenius_transpose_eq (he : 1 ≤ e) (B : GL n K) :
    ∃ (c : K) (g : SpecialLinearGroup n K), c ≠ 0 ∧
      (c • ((SpecialLinearGroup.toGL g)⁻¹).val) *
        ((c • ((SpecialLinearGroup.toGL g)⁻¹).val).map (iterateFrobenius K p e))ᵀ = B.val := by
  obtain ⟨z, hz⟩ := exists_mul_frobenius_transpose_eq (p := p) he B
  obtain ⟨c, g, hc, hzg⟩ := exists_eq_smul_inv_sl z
  exact ⟨c, g, hc, by rw [← hzg]; exact hz⟩

omit [IsAlgClosed K] [CharP K p] [Fact p.Prime] in
/-- `Ad x = Ad y` iff `x = c y` for a scalar `c`. -/
theorem adGL_eq_adGL_iff_smul (o : n) {x y : GL n K} :
    adGL o x = adGL o y ↔ ∃ c : K, x.val = c • y.val := by
  have h1 : adGL o x = adGL o y ↔ adGL o (x * y⁻¹) = 1 := by
    rw [map_mul, map_inv, mul_inv_eq_one]
  rw [h1, adGL_eq_one_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    calc x.val = (x * y⁻¹).val * y.val := by
          rw [Units.val_mul, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
      _ = c • y.val := by rw [hc, Matrix.smul_mul, Matrix.one_mul]
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [Units.val_mul, hc, Matrix.smul_mul, Units.mul_inv]⟩

/-- **The standard unitary Frobenius.** If `w Fr(x)ᵀ = 1` (so `w = Fr(x)^{-T}`), then
`Ad w = Ad x` iff `Ad x = Ad y` for some `y ∈ GU_N(q)`, i.e. `Fr(y) yᵀ = 1`. -/
theorem adGL_eq_iff_exists_guFixed (o : n) {x w : GL n K}
    (hw : w.val * (x.val.map (iterateFrobenius K p e))ᵀ = 1) :
    adGL o w = adGL o x ↔ ∃ y ∈ guFixed (iterateFrobenius K p e), adGL o y = adGL o x := by
  set φ := iterateFrobenius K p e with hφ
  have hφy : ∀ y, φ y = y ^ p ^ e := fun y => iterateFrobenius_def p e y
  have hmap : ∀ (c : K) (A : Matrix n n K), (c • A).map φ = φ c • A.map φ := fun c A => by
    ext i j; simp
  have : Nonempty n := ⟨o⟩
  constructor
  · intro h
    obtain ⟨l, hl⟩ := (adGL_eq_adGL_iff_smul o).1 h
    have hl1 : l • (x.val * (x.val.map φ)ᵀ) = 1 := by rw [← Matrix.smul_mul, ← hl, hw]
    have hl0 : l ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hl1
      exact zero_ne_one hl1
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq l (Nat.succ_pos (p ^ e))
    have hμ0 : μ ≠ 0 := by rintro rfl; rw [zero_pow (Nat.succ_ne_zero _)] at hμ; exact hl0 hμ.symm
    let Y : GL n K := Units.map (algebraMap K (Matrix n n K)).toMonoidHom (Units.mk0 μ hμ0) * x
    have hY : Y.val = μ • x.val := by
      change algebraMap K (Matrix n n K) μ * x.val = _
      rw [Algebra.smul_def]
    refine ⟨Y, ?_, (adGL_eq_adGL_iff_smul o).2 ⟨μ, hY⟩⟩
    rw [mem_guFixed, hY, hmap, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      show φ μ * μ = l by rw [hφy, ← pow_succ]; exact hμ]
    have := congrArg Matrix.transpose hl1
    rwa [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_one] at this
  · rintro ⟨y, hy, hyx⟩
    obtain ⟨ν, hν⟩ := (adGL_eq_adGL_iff_smul o).1 hyx
    rw [mem_guFixed, hν, hmap, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul] at hy
    have hy' : (φ ν * ν) • (x.val * (x.val.map φ)ᵀ) = 1 := by
      have := congrArg Matrix.transpose hy
      rwa [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_one,
        ← Matrix.transpose_map, Matrix.transpose_transpose] at this
    refine (adGL_eq_adGL_iff_smul o).2 ⟨φ ν * ν, ?_⟩
    have hw' : (x.val.map φ)ᵀ * w.val = 1 := mul_eq_one_comm.1 hw
    calc w.val = ((φ ν * ν) • x.val * (x.val.map φ)ᵀ) * w.val := by
          rw [Matrix.smul_mul, hy', Matrix.one_mul]
      _ = (φ ν * ν) • x.val := by rw [Matrix.mul_assoc, hw', Matrix.mul_one]

/-- **Twisted Lang, in the form used for `SteinbergThm`.** For every `h̃ ∈ GL_N(K)` there is
`g ∈ SL_N(K)` such that for every `x ∈ GL_N(K)` and `y = Fr(x)^{-T}` (given by `y Fr(x)ᵀ = 1`):
`Ad(h̃ y h̃⁻¹) = Ad x` iff `Ad x ∈ Ad(g⁻¹ GU_N(q) g)`. So the fixed points of
`Ad x ↦ Ad(h̃ Fr(x)^{-T} h̃⁻¹)` are `Ad(g⁻¹ (guFixed Fr^e) g)`. -/
theorem exists_sl_adGL_twist_iff (he : 1 ≤ e) (o : n) (h : GL n K) :
    ∃ g : SpecialLinearGroup n K, ∀ x y : GL n K,
      y.val * (x.val.map (iterateFrobenius K p e))ᵀ = 1 →
      (adGL o (h * y * h⁻¹) = adGL o x ↔
        adGL o x ∈ ((guFixed (iterateFrobenius K p e)).map
          (MulAut.conj (SpecialLinearGroup.toGL g)⁻¹).toMonoidHom).map (adGL o)) := by
  set φ := iterateFrobenius K p e with hφ
  obtain ⟨z, hz⟩ := exists_mul_frobenius_transpose_eq (p := p) he h
  obtain ⟨c, g, _, hzg⟩ := exists_eq_smul_inv_sl z
  refine ⟨g, fun x y hy => ?_⟩
  set G := SpecialLinearGroup.toGL g
  have hone : (1 : Matrix n n K).map φ = 1 := Matrix.map_one _ (map_zero φ) (map_one φ)
  -- `R = z⁻¹ h̃ = Fr(z)ᵀ`.
  have hR : (z⁻¹ * h).val = (z.val.map φ)ᵀ := by
    rw [Units.val_mul, ← hz, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have hRi : ((z⁻¹ * h)⁻¹).val = ((z⁻¹).val.map φ)ᵀ := by
    have h1 : ((z⁻¹).val.map φ)ᵀ * (z⁻¹ * h).val = 1 := by
      rw [hR, ← Matrix.transpose_mul, ← Matrix.map_mul, Units.mul_inv, hone, Matrix.transpose_one]
    calc ((z⁻¹ * h)⁻¹).val = (((z⁻¹).val.map φ)ᵀ * (z⁻¹ * h).val) * ((z⁻¹ * h)⁻¹).val := by
          rw [h1, Matrix.one_mul]
      _ = ((z⁻¹).val.map φ)ᵀ := by rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  -- Conjugating by `z⁻¹`: `P = z⁻¹ (h̃ y h̃⁻¹) z = R y R⁻¹`, `X = z⁻¹ x z`, and `P Fr(X)ᵀ = 1`.
  have hP : (z⁻¹ * (h * y * h⁻¹) * z).val * ((z⁻¹ * x * z).val.map φ)ᵀ = 1 := by
    have e1 : z⁻¹ * (h * y * h⁻¹) * z = (z⁻¹ * h) * y * (z⁻¹ * h)⁻¹ := by group
    rw [e1, Units.val_mul (z⁻¹ * h * y), hRi, Units.val_mul (z⁻¹ * h), hR]
    simp only [Units.val_mul, Matrix.map_mul, Matrix.transpose_mul]
    calc (z.val.map φ)ᵀ * y.val * ((z⁻¹).val.map φ)ᵀ *
          ((z.val.map φ)ᵀ * ((x.val.map φ)ᵀ * ((z⁻¹).val.map φ)ᵀ))
        = (z.val.map φ)ᵀ * y.val * (((z.val.map φ) * ((z⁻¹).val.map φ))ᵀ *
            (x.val.map φ)ᵀ) * ((z⁻¹).val.map φ)ᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (z.val.map φ)ᵀ * (y.val * (x.val.map φ)ᵀ) * ((z⁻¹).val.map φ)ᵀ := by
          rw [← Matrix.map_mul, Units.mul_inv, hone, Matrix.transpose_one, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hy, Matrix.mul_one, ← Matrix.transpose_mul, ← Matrix.map_mul, Units.inv_mul, hone,
            Matrix.transpose_one]
  have hconj : ∀ a b : GL n K, adGL o (z⁻¹ * a * z) = adGL o (z⁻¹ * b * z) ↔
      adGL o a = adGL o b := fun a b => by
    simp only [map_mul, mul_left_inj, mul_right_inj]
  -- `Ad z = Ad g⁻¹`.
  have hzG : adGL o z = adGL o G⁻¹ := (adGL_eq_adGL_iff_smul o).2 ⟨c, hzg⟩
  rw [← hconj, adGL_eq_iff_exists_guFixed o hP]
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    exists_exists_and_eq_and]
  refine exists_congr fun Y => and_congr_right fun _ => ?_
  have e2 : z⁻¹ * (z * Y * z⁻¹) * z = Y := by group
  have e3 : adGL o (G⁻¹ * Y * G⁻¹⁻¹) = adGL o (z * Y * z⁻¹) := by
    simp only [map_mul, map_inv, hzG]
  rw [e3, ← hconj (z * Y * z⁻¹) x, e2]

end Frobenius

end Cited.Steinberg
