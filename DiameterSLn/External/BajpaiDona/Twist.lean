import DiameterSLn.External.BajpaiDona.Model
import DiameterSLn.External.BajpaiDona.DimEst
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.FibreImage
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.GenericEmpty
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.Bezout
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.Prod
import Mathlib.FieldTheory.Perfect

/-!
# Bajpai–Dona, type A: the Frobenius twist `Φ` and `Φ(S) = S`

**(1) Finite defining family** (`exists_finite_defining_family`). A closed `X ⊆ k^ι` (`k`
algebraically closed) of degree `≤ D` is the common zero set of finitely many polynomials of total
degree `≤ D`: a basis of the finite-dimensional space of polynomials of degree `≤ D` vanishing on
`X`, by `exists_eval_ne_zero_of_varietyDegree_le` and Heintz's theorem (`BDH.heintzThm`).

**(2) The twist.** For `L ∈ GL_m(k)` and a ring automorphism `σ` of `k`, `Φ(A) = L A^σ L⁻¹`
(`twistMat`, on points `twistPt`), with `A^σ` the entrywise image. For `σ = Fr_q`
(`iterateFrobeniusEquiv k p r`, `k` perfect of characteristic `p`) this is BD's
`Φ(A) = L A^{(q)} L⁻¹`. If `X = {P = 0, P ∈ 𝒫}` then
`Φ(X) = {A : P^σ(L⁻¹ A L) = 0 ∀ P ∈ 𝒫}` (`mem_twist_image_iff`), where `P^σ` applies `σ` to the
coefficients; this uses `σ(P(B)) = P^σ(σ(B))` and the bijectivity of `σ` (for `Fr_q`: the
perfectness of `k`). The polynomial `twistPoly L σ P = P^σ(L⁻¹ X L)` has degree `≤ deg P`
(`totalDegree_twistPoly_le`), so `Φ(X)` is closed and cut out by polynomials of degree `≤ D`.

*Escape set.* For a polynomial map `F : 𝔸^{N²} → 𝔸^{m²}`, `Y = {g ∈ SL_N : F(g) ∈ Φ(S)}` is the
fibre over `0` of `g ↦ (P_j^σ(L⁻¹ F(g) L))_j` on `SL_N`, so (`DegreeFibreThm`, `deg SL_N ≤ N`,
`dim SL_N = δ`) `deg Y ≤ N · max(1, D · mdeg F)^δ` (`twistEscapeSet`). With `D ≤ N^{δ+1}` (A1)
and `mdeg F ≤ N`: `deg Y ≤ N (N^{δ+2})^δ = N^{(δ+1)²} = N^{N⁴} ≤ D_*` (`twistEscapeSet_le_Dstar`).
This is chain, verified.

**(3) `Φ(S) = S`.** If `Φ` fixes `f(Γ)` pointwise and `Γ` lies in no proper closed subset of
`SL_N` of degree `≤ D_*`, then `Y ⊇ Γ`, so `Y = SL_N` and `S ⊆ Φ(S)` (`range_subset_twist`).
Then `S ⊆ Φ(S) ⊆ Φ²(S) ⊆ … ⊆ Φ^s(S) = S` (`image_eq_of_subset_image_of_iterate`) as soon as `Φ^s`
is an entrywise automorphism `τ` fixing the coefficients of `F` (`twistPt_iterate`: if
`L P^σ = P` and `P^{σ^s} = P` then `Φ^s = σ^s` entrywise; `mapPt_image_range`: then `τ(S) = S`).
`twist_range_eq` is the general statement, `twist_range_eq_frob` the Frobenius one, and
`twist_range_eq_of_G3` replaces the escape hypothesis by G3 (`q > C_*`).
-/

open MvPolynomial Matrix BDH BDH.StarAux

namespace Cited.BajpaiDona

/-! ### Degrees of substitutions -/

section Subst

variable {K : Type*} [Field K] {ι : Type*}

/-- Applying a ring hom to the coefficients does not raise the degree. -/
theorem totalDegree_map_le' (σ : K →+* K) (P : MvPolynomial ι K) :
    (map σ P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset σ P)

/-- `σ(P(w)) = P^σ(σ(w))`. -/
theorem eval_map_comp (σ : K →+* K) (w : ι → K) (P : MvPolynomial ι K) :
    eval (fun i => σ (w i)) (map σ P) = σ (eval w P) := by
  rw [eval_map]
  change _ = σ (eval₂ (RingHom.id K) w P)
  rw [eval₂_comp_left, RingHom.comp_id]
  rfl

end Subst

/-! ### (2) The twist `Φ(A) = L A^σ L⁻¹` -/

section Twist

variable {k : Type} [Field k] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Entrywise application of `τ` to a point of `ι × ι → k` (for `τ = Fr_q`: `A ↦ A^{(q)}`). -/
def mapPt (τ : k ≃+* k) (x : ι × ι → k) : ι × ι → k := fun p => τ (x p)

/-- `Φ(A) = L A^σ L⁻¹`, with `A^σ` the entrywise image of `A`. -/
def twistMat (L : GL ι k) (σ : k ≃+* k) (A : Matrix ι ι k) : Matrix ι ι k :=
  (L : Matrix ι ι k) * A.map σ * ((L⁻¹ : GL ι k) : Matrix ι ι k)

/-- `Φ` on points of `ι × ι → k`. -/
def twistPt (L : GL ι k) (σ : k ≃+* k) (x : ι × ι → k) : ι × ι → k :=
  matPt (twistMat L σ (toMat x))

/-- The inverse of `Φ`: `B ↦ (L⁻¹ B L)^{σ⁻¹}`. -/
def untwistMat (L : GL ι k) (σ : k ≃+* k) (B : Matrix ι ι k) : Matrix ι ι k :=
  (((L⁻¹ : GL ι k) : Matrix ι ι k) * B * (L : Matrix ι ι k)).map σ.symm

/-- The inverse of `Φ` on points. -/
def untwistPt (L : GL ι k) (σ : k ≃+* k) (y : ι × ι → k) : ι × ι → k :=
  matPt (untwistMat L σ (toMat y))

theorem twistMat_untwistMat (L : GL ι k) (σ : k ≃+* k) (B : Matrix ι ι k) :
    twistMat L σ (untwistMat L σ B) = B := by
  simp only [twistMat, untwistMat, Matrix.map_map]
  have : ((fun x => σ (σ.symm x)) : k → k) = id := funext fun x => σ.apply_symm_apply x
  rw [Function.comp_def, this, Matrix.map_id, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Units.mul_inv, Matrix.one_mul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

theorem untwistMat_twistMat (L : GL ι k) (σ : k ≃+* k) (A : Matrix ι ι k) :
    untwistMat L σ (twistMat L σ A) = A := by
  simp only [twistMat, untwistMat]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, Matrix.mul_assoc,
    Units.inv_mul, Matrix.mul_one, Matrix.map_map]
  have : ((fun x => σ.symm (σ x)) : k → k) = id := funext fun x => σ.symm_apply_apply x
  rw [Function.comp_def, this, Matrix.map_id]

theorem twistPt_untwistPt (L : GL ι k) (σ : k ≃+* k) (y : ι × ι → k) :
    twistPt L σ (untwistPt L σ y) = y := by
  simp only [twistPt, untwistPt, toMat_matPt, twistMat_untwistMat, matPt_toMat]

theorem untwistPt_twistPt (L : GL ι k) (σ : k ≃+* k) (x : ι × ι → k) :
    untwistPt L σ (twistPt L σ x) = x := by
  simp only [twistPt, untwistPt, toMat_matPt, untwistMat_twistMat, matPt_toMat]

/-- `y ∈ Φ(X) ↔ Φ⁻¹(y) ∈ X`. -/
theorem mem_twist_image_iff' (L : GL ι k) (σ : k ≃+* k) (X : Set (ι × ι → k)) (y : ι × ι → k) :
    y ∈ twistPt L σ '' X ↔ untwistPt L σ y ∈ X := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [untwistPt_twistPt]
  · intro h
    exact ⟨_, h, twistPt_untwistPt L σ y⟩

/-- The entries of `L⁻¹ X L`, linear forms in the entries of `X`. -/
noncomputable def invConjPM (L : GL ι k) : PolyMap k (ι × ι) (ι × ι) := fun p =>
  ∑ a, ∑ b, C (((L⁻¹ : GL ι k) : Matrix ι ι k) p.1 a * (L : Matrix ι ι k) b p.2) * X (a, b)

theorem invConjPM_eval (L : GL ι k) (y : ι × ι → k) :
    (invConjPM L).eval y =
      matPt (((L⁻¹ : GL ι k) : Matrix ι ι k) * toMat y * (L : Matrix ι ι k)) := by
  funext p
  simp only [PolyMap.eval, invConjPM, map_sum, map_mul, eval_C, eval_X, matPt, toMat,
    Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

theorem totalDegree_invConjPM_le (L : GL ι k) (p : ι × ι) : (invConjPM L p).totalDegree ≤ 1 := by
  refine totalDegree_finsetSum_le fun a _ => totalDegree_finsetSum_le fun b _ =>
    (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, totalDegree_X]

/-- `P^σ(L⁻¹ A L)`, the polynomial in `A` cutting out `Φ(zeroSet P)`. -/
noncomputable def twistPoly (L : GL ι k) (σ : k ≃+* k) (P : MvPolynomial (ι × ι) k) :
    MvPolynomial (ι × ι) k :=
  bind₁ (invConjPM L) (map (σ : k →+* k) P)

theorem totalDegree_twistPoly_le (L : GL ι k) (σ : k ≃+* k) (P : MvPolynomial (ι × ι) k) :
    (twistPoly L σ P).totalDegree ≤ P.totalDegree :=
  (totalDegree_bind₁_le _ (totalDegree_invConjPM_le L) _).trans
    ((Nat.mul_one _).le.trans (totalDegree_map_le' _ _))

/-- `P^σ(L⁻¹ y L) = σ(P(Φ⁻¹(y)))`. -/
theorem eval_twistPoly (L : GL ι k) (σ : k ≃+* k) (P : MvPolynomial (ι × ι) k)
    (y : ι × ι → k) : eval y (twistPoly L σ P) = σ (eval (untwistPt L σ y) P) := by
  rw [twistPoly, eval_bind₁', invConjPM_eval]
  have h := eval_map_comp (σ : k →+* k) (untwistPt L σ y) P
  convert h using 3
  · funext p
    simp [untwistPt, untwistMat, matPt, toMat]
  · rfl

/-- **E1 (2), defining equations.** If `X = {P_j = 0 ∀ j}` then
`Φ(X) = {A : P_j^σ(L⁻¹ A L) = 0 ∀ j}`. -/
theorem mem_twist_image_iff {κ : Type*} (L : GL ι k) (σ : k ≃+* k) {X : Set (ι × ι → k)}
    {P : κ → MvPolynomial (ι × ι) k} (hP : ∀ x, x ∈ X ↔ ∀ j, eval x (P j) = 0)
    (y : ι × ι → k) :
    y ∈ twistPt L σ '' X ↔ ∀ j, eval y (twistPoly L σ (P j)) = 0 := by
  rw [mem_twist_image_iff', hP]
  simp only [eval_twistPoly, map_eq_zero_iff σ σ.injective]

/-- **E1 (2).** For `X` closed of degree `≤ D`, `Φ(X)` is the common zero set of finitely many
polynomials of total degree `≤ D`. -/
theorem exists_twist_defining_family [IsAlgClosed k] (L : GL ι k) (σ : k ≃+* k)
    {X : Set (ι × ι → k)} (hX : IsZariskiClosed X) {D : ℕ} (hD : varietyDegree X ≤ D) :
    ∃ (r : ℕ) (Q : Fin r → MvPolynomial (ι × ι) k), (∀ j, (Q j).totalDegree ≤ D) ∧
      ∀ y, y ∈ twistPt L σ '' X ↔ ∀ j, eval y (Q j) = 0 := by
  obtain ⟨r, P, hPdeg, hP⟩ := exists_finite_defining_family hX hD
  exact ⟨r, fun j => twistPoly L σ (P j), fun j => (totalDegree_twistPoly_le L σ _).trans (hPdeg j),
    mem_twist_image_iff L σ hP⟩

/-- `Φ(X)` is closed if `X` is. -/
theorem isZariskiClosed_twist_image (L : GL ι k) (σ : k ≃+* k)
    {X : Set (ι × ι → k)} (hX : IsZariskiClosed X) : IsZariskiClosed (twistPt L σ '' X) := by
  obtain ⟨P, hP⟩ := isZariskiClosed_iff.1 hX
  rw [isZariskiClosed_iff]
  refine ⟨twistPoly L σ '' P, fun y => ?_⟩
  rw [mem_twist_image_iff (P := fun f : P => (f : MvPolynomial (ι × ι) k)) L σ
    (fun x => by simpa using hP x)]
  simp

end Twist

/-! ### (2) The escape set `Y = {g ∈ SL_N : F(g) ∈ Φ(S)}` -/

section Escape

variable {k : Type} [Field k] {ι : Type} [Fintype ι] [DecidableEq ι]
  {n : Type} [Fintype n] [DecidableEq n]

/-- `Y = {g ∈ SL_N : F(g) ∈ Φ(S)}`. -/
def twistEscapeSet (F : PolyMap k (n × n) (ι × ι)) (L : GL ι k) (σ : k ≃+* k)
    (S : Set (ι × ι → k)) : Set (n × n → k) :=
  {x | x ∈ SLvar n k ∧ F.eval x ∈ twistPt L σ '' S}

/-- **E1 (2), escape set.** For `S` closed of degree `≤ D` and a polynomial map `F`,
`Y = {g ∈ SL_N : F(g) ∈ Φ(S)}` is closed of degree `≤ N · max(1, D · mdeg F)^δ`. -/
theorem twistEscapeSet_spec [IsAlgClosed k] [Nonempty n] (F : PolyMap k (n × n) (ι × ι))
    (L : GL ι k) (σ : k ≃+* k) {S : Set (ι × ι → k)} (hS : IsZariskiClosed S) {D : ℕ}
    (hD : varietyDegree S ≤ D) :
    IsZariskiClosed (twistEscapeSet F L σ S) ∧
      varietyDegree (twistEscapeSet F L σ S) ≤
        (Fintype.card n * (max 1 (D * F.mdeg)) ^ slDim n : ℕ) := by
  obtain ⟨r, Q, hQdeg, hQ⟩ := exists_twist_defining_family L σ hS hD
  let G : PolyMap k (n × n) (Fin r) := fun j => bind₁ F (Q j)
  have hY : twistEscapeSet F L σ S = fib (SLvar n k) G 0 := by
    ext x
    simp only [twistEscapeSet, fib, Set.mem_ofPred_eq, hQ, funext_iff, PolyMap.eval, G,
      eval_bind₁', Pi.zero_apply]
  have hG : G.mdeg ≤ D * F.mdeg := Finset.sup_le fun j _ =>
    (totalDegree_bind₁_le F (fun i => Finset.le_sup (f := fun i => (F i).totalDegree)
      (Finset.mem_univ i)) (Q j)).trans (Nat.mul_le_mul_right _ (hQdeg j))
  rw [hY]
  refine ⟨isZariskiClosed_fib isZariskiClosed_SLvar G 0, ?_⟩
  have hDF : DegreeFibreThm := degreeFibreThm_of_hyp (degreeHypersurfaceThm_of_prod degreeProdThm)
  have hdim : vdim (zcl (G.eval '' SLvar n k)) ≤ (slDim n : WithBot ℕ∞) :=
    (vdim_zcl_image_le_of_irred (sLIrredDimThm k n).1 G).trans (sLIrredDimThm k n).2.le
  refine (hDF k _ _ _ G 0 isZariskiClosed_SLvar (slDim n) hdim).trans ?_
  have h1 := BDH21.TorusBoundAux.varietyDegree_SLvar_le (L := k) (n := n) Fintype.card_pos
  have h2 : ((max 1 G.mdeg : ℕ) : ℕ∞) ^ slDim n ≤ ((max 1 (D * F.mdeg) ^ slDim n : ℕ) : ℕ∞) := by
    exact_mod_cast Nat.pow_le_pow_left (max_le_max le_rfl hG) _
  push_cast at h2 ⊢
  exact mul_le_mul' h1 h2

/-- The arithmetic of E1: `N · max(1, D e)^δ ≤ N (N^{δ+2})^δ = N^{N⁴} ≤ D_*` when
`D ≤ N^{δ+1}` and `e ≤ N`. -/
theorem escape_degree_le_Dstar {N D e : ℕ} (hN : 1 ≤ N) (hD : D ≤ N ^ (N ^ 2 - 1 + 1))
    (he : e ≤ N) : N * (max 1 (D * e)) ^ (N ^ 2 - 1) ≤ Dstar N := by
  set δ := N ^ 2 - 1 with hδ
  have hN2 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ hN
  have hδ1 : δ + 1 = N ^ 2 := by omega
  have h1 : max 1 (D * e) ≤ N ^ (δ + 2) := max_le (Nat.one_le_pow _ _ hN)
    (calc D * e ≤ N ^ (δ + 1) * N := Nat.mul_le_mul hD he
      _ = N ^ (δ + 2) := by rw [← pow_succ])
  calc N * (max 1 (D * e)) ^ δ ≤ N * (N ^ (δ + 2)) ^ δ :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
    _ = N ^ (N ^ 4) := by
        rw [← pow_mul, ← pow_succ']
        congr 1
        have : (δ + 2) * δ + 1 = (δ + 1) * (δ + 1) := by ring
        rw [this, hδ1]
        ring
    _ ≤ (2 * N) ^ (2 * N ^ 4) :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

/-- **E1 (2), the bound used.** For `S = f(SL_N)` with `f` polynomial of degree `≤ N` (A1:
`deg S ≤ N^{δ+1}`), `Y = {g ∈ SL_N : f(g) ∈ Φ(S)}` is closed of degree `≤ N^{N⁴} ≤ D_*`. -/
theorem twistEscapeSet_le_Dstar [IsAlgClosed k] [Nonempty n]
    {f : Matrix.SpecialLinearGroup n k →* GL ι k} {F : PolyMap k (n × n) (ι × ι)}
    (hF : IsPolyRep f F) (hFdeg : F.mdeg ≤ Fintype.card n) (L : GL ι k) (σ : k ≃+* k) :
    IsZariskiClosed (twistEscapeSet F L σ (entrySet f.range)) ∧
      varietyDegree (twistEscapeSet F L σ (entrySet f.range)) ≤ Dstar (Fintype.card n) := by
  obtain ⟨hSc, -, hSd⟩ := closedImage hF
  have hN := Fintype.card_pos (α := n)
  have hD : varietyDegree (entrySet f.range) ≤
      ((Fintype.card n ^ (Fintype.card n ^ 2 - 1 + 1) : ℕ) : ℕ∞) := by
    refine hSd.trans ?_
    have : Fintype.card n * max 1 F.mdeg ^ slDim n ≤
        Fintype.card n ^ (Fintype.card n ^ 2 - 1 + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (max_le hN hFdeg) _)
    exact_mod_cast this
  obtain ⟨hYc, hYd⟩ := twistEscapeSet_spec F L σ hSc hD
  exact ⟨hYc, hYd.trans (by exact_mod_cast escape_degree_le_Dstar hN le_rfl hFdeg)⟩

end Escape

/-! ### (3) `Φ(S) = S` -/

section Fix

/-- The chain `S ⊆ Φ(S) ⊆ Φ²(S) ⊆ … ⊆ Φ^s(S) = S` forces `Φ(S) = S`. -/
theorem image_eq_of_subset_image_of_iterate {α : Type*} (Φ : α → α) {S : Set α}
    (h : S ⊆ Φ '' S) {s : ℕ} (hs : 1 ≤ s) (hS : Φ^[s] '' S = S) : Φ '' S = S := by
  have step : ∀ m, Φ^[m] '' S ⊆ Φ^[m + 1] '' S := fun m => by
    rw [Function.iterate_succ, Set.image_comp]
    exact Set.image_mono h
  have h1 : Φ '' S ⊆ S := by
    have := monotone_nat_of_le_succ (f := fun m => Φ^[m] '' S) step hs
    simpa [hS] using this
  exact h1.antisymm h

variable {k : Type} [Field k] {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem map_mul_equiv (τ : k ≃+* k) (A B : Matrix ι ι k) :
    (A * B).map τ = A.map τ * B.map τ :=
  Matrix.map_mul (f := (τ : k →+* k))

/-- **E1, telescoping.** If `L P^σ = P` and `P^τ = P`, where `τ = σ^s` entrywise, then
`Φ^s(A) = A^τ`. -/
theorem twistMat_iterate (L P : GL ι k) (σ τ : k ≃+* k)
    (hL : (L : Matrix ι ι k) * (P : Matrix ι ι k).map σ = P) {s : ℕ}
    (hτ : ∀ x, τ x = σ^[s] x) (hP : (P : Matrix ι ι k).map τ = P) (A : Matrix ι ι k) :
    (twistMat L σ)^[s] A = A.map τ := by
  set Pm : Matrix ι ι k := (P : Matrix ι ι k)
  set Pi : Matrix ι ι k := ((P⁻¹ : GL ι k) : Matrix ι ι k)
  have hPP : Pm * Pi = 1 := Units.mul_inv P
  have hPP' : Pi * Pm = 1 := Units.inv_mul P
  have hmap1 : ∀ ρ : k ≃+* k, (1 : Matrix ι ι k).map ρ = 1 := fun ρ =>
    Matrix.map_one _ (map_zero ρ) (map_one ρ)
  have hQ : Pm.map σ * Pi.map σ = 1 := by rw [← map_mul_equiv, hPP, hmap1]
  have hL' : (L : Matrix ι ι k) = Pm * Pi.map σ := by
    rw [← hL, Matrix.mul_assoc, hQ, Matrix.mul_one]
  have hLi : ((L⁻¹ : GL ι k) : Matrix ι ι k) = Pm.map σ * Pi :=
    Units.inv_eq_of_mul_eq_one_right (by rw [← Matrix.mul_assoc, hL, hPP])
  have key : ∀ B, Pi * twistMat L σ B * Pm = (Pi * B * Pm).map σ := fun B => by
    rw [twistMat, hL', hLi, map_mul_equiv, map_mul_equiv]
    simp only [Matrix.mul_assoc]
    rw [hPP', Matrix.mul_one]
    rw [← Matrix.mul_assoc Pi Pm, hPP', Matrix.one_mul]
  have iter : ∀ m, Pi * (twistMat L σ)^[m] A * Pm = (Pi * A * Pm).map (σ^[m]) := by
    intro m
    induction m with
    | zero => simp [Matrix.map_id]
    | succ m ih =>
      rw [Function.iterate_succ_apply', key, ih, Matrix.map_map, Function.iterate_succ']
  have hτ' : (σ^[s] : k → k) = τ := funext fun x => (hτ x).symm
  have hPi : Pi.map τ = Pi := by
    have h1 : Pi.map τ * Pm = 1 := by
      conv_lhs => rw [← hP]
      rw [← map_mul_equiv, hPP', hmap1]
    calc Pi.map τ = Pi.map τ * (Pm * Pi) := by rw [hPP, Matrix.mul_one]
      _ = Pi := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hs := iter s
  rw [hτ', map_mul_equiv, map_mul_equiv, hPi, hP] at hs
  calc (twistMat L σ)^[s] A = Pm * (Pi * (twistMat L σ)^[s] A * Pm) * Pi := by
        simp only [Matrix.mul_assoc]
        rw [hPP, Matrix.mul_one, ← Matrix.mul_assoc, hPP, Matrix.one_mul]
    _ = A.map τ := by
        rw [hs]
        simp only [Matrix.mul_assoc]
        rw [hPP, Matrix.mul_one, ← Matrix.mul_assoc, hPP, Matrix.one_mul]

/-- `Φ^s = τ` entrywise on points. -/
theorem twistPt_iterate (L P : GL ι k) (σ τ : k ≃+* k)
    (hL : (L : Matrix ι ι k) * (P : Matrix ι ι k).map σ = P) {s : ℕ}
    (hτ : ∀ x, τ x = σ^[s] x) (hP : (P : Matrix ι ι k).map τ = P) (x : ι × ι → k) :
    (twistPt L σ)^[s] x = mapPt τ x := by
  have h : ∀ m, (twistPt L σ)^[m] x = matPt ((twistMat L σ)^[m] (toMat x)) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl
  rw [h, twistMat_iterate L P σ τ hL hτ hP]
  rfl

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **E1, Frobenius stability of `S`.** If the coefficients of `F` are fixed by `τ`, then
`S = f(SL_N)` is stable under entrywise `τ`: `τ(S) = S`. -/
theorem mapPt_image_range {f : Matrix.SpecialLinearGroup n k →* GL ι k}
    {F : PolyMap k (n × n) (ι × ι)} (hF : IsPolyRep f F) (τ : k ≃+* k)
    (hFτ : ∀ j, map (τ : k →+* k) (F j) = F j) :
    mapPt τ '' entrySet f.range = entrySet f.range := by
  rw [← ClosedImageAux.image_SLvar_eq hF]
  have hev : ∀ x : n × n → k, F.eval (fun p => τ (x p)) = mapPt τ (F.eval x) := fun x => by
    funext j
    have := eval_map_comp (τ : k →+* k) x (F j)
    rw [hFτ j] at this
    simpa [PolyMap.eval, mapPt] using this
  have hSL : ∀ x : n × n → k, (fun p => τ (x p)) ∈ SLvar n k ↔ x ∈ SLvar n k := fun x => by
    have : (toMat fun p => τ (x p)).det = τ (toMat x).det := by
      rw [show τ (toMat x).det = (τ : k →+* k) (toMat x).det from rfl,
        RingHom.map_det (τ : k →+* k)]
      rfl
    simp only [mem_SLvar_iff, this, map_eq_one_iff τ τ.injective]
  ext y
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, (hSL x).2 hx, hev x⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨F.eval fun p => τ.symm (x p), ⟨_, (hSL _).1 (by simpa using hx), rfl⟩, ?_⟩
    rw [← hev]
    simp

/-- **E1 (3), first half.** If `Φ` fixes `f(Γ)` pointwise and `Γ` lies in no proper closed subset
of `SL_N` of degree `≤ D_*`, then `S ⊆ Φ(S)` for `S = f(SL_N)`, `f` polynomial of degree `≤ N`. -/
theorem range_subset_twist [IsAlgClosed k] [Nonempty n]
    {f : Matrix.SpecialLinearGroup n k →* GL ι k} {F : PolyMap k (n × n) (ι × ι)}
    (hF : IsPolyRep f F) (hFdeg : F.mdeg ≤ Fintype.card n) (L : GL ι k) (σ : k ≃+* k)
    (Γ : Set (Matrix.SpecialLinearGroup n k))
    (hfix : ∀ γ ∈ Γ, twistPt L σ (glPt (f γ)) = glPt (f γ))
    (hesc : ∀ X : Set (n × n → k), IsZariskiClosed X → X ⊆ SLvar n k →
      varietyDegree X ≤ Dstar (Fintype.card n) →
      (∀ γ ∈ Γ, matPt (γ : Matrix n n k) ∈ X) → X = SLvar n k) :
    entrySet f.range ⊆ twistPt L σ '' entrySet f.range := by
  obtain ⟨hYc, hYd⟩ := twistEscapeSet_le_Dstar hF hFdeg L σ
  have hmem : ∀ g, glPt (f g) ∈ entrySet f.range := fun g => ⟨f g, ⟨g, rfl⟩, rfl⟩
  have hY := hesc _ hYc (fun x hx => hx.1) hYd fun γ hγ =>
    ⟨matPt_mem_SLvar γ, by rw [hF γ]; exact ⟨_, hmem γ, hfix γ hγ⟩⟩
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  have hg : matPt (g : Matrix n n k) ∈ twistEscapeSet F L σ (entrySet f.range) :=
    hY ▸ matPt_mem_SLvar g
  have := hg.2
  rwa [hF g] at this

/-- **E1 (3), `Φ(S) = S`** (general form). Hypotheses: `f` polynomial of degree `≤ N`; `Φ` fixes
`f(Γ)` pointwise; `Γ` escapes closed subsets of degree `≤ D_*`; `Φ^s = τ` entrywise, `s ≥ 1`; and
`S` is `τ`-stable (`τ(S) = S`, e.g. by `mapPt_image_range`). -/
theorem twist_range_eq [IsAlgClosed k] [Nonempty n]
    {f : Matrix.SpecialLinearGroup n k →* GL ι k} {F : PolyMap k (n × n) (ι × ι)}
    (hF : IsPolyRep f F) (hFdeg : F.mdeg ≤ Fintype.card n) (L : GL ι k) (σ τ : k ≃+* k)
    {s : ℕ} (hs : 1 ≤ s) (hiter : ∀ x, (twistPt L σ)^[s] x = mapPt τ x)
    (hSτ : mapPt τ '' entrySet f.range = entrySet f.range)
    (Γ : Set (Matrix.SpecialLinearGroup n k))
    (hfix : ∀ γ ∈ Γ, twistPt L σ (glPt (f γ)) = glPt (f γ))
    (hesc : ∀ X : Set (n × n → k), IsZariskiClosed X → X ⊆ SLvar n k →
      varietyDegree X ≤ Dstar (Fintype.card n) →
      (∀ γ ∈ Γ, matPt (γ : Matrix n n k) ∈ X) → X = SLvar n k) :
    twistPt L σ '' entrySet f.range = entrySet f.range := by
  refine image_eq_of_subset_image_of_iterate _ (range_subset_twist hF hFdeg L σ Γ hfix hesc) hs ?_
  rw [show (twistPt L σ)^[s] = mapPt τ from funext hiter, hSτ]

/-- **E1 (3), Frobenius form.** `k` algebraically closed of characteristic `p`, `q = p^r`,
`Φ(A) = L A^{(q)} L⁻¹` with `L P^{(q)} = P` and `P^{(q^s)} = P` (`P` has entries in `F_{q^s}`),
and the coefficients of `F` in `F_p` (`c^p = c`, i.e. an `F_p`-rational basis of the model).
If `Φ` fixes `f(Γ)` pointwise and `Γ` escapes closed subsets of degree `≤ D_*`, then
`Φ(S) = S`. -/
theorem twist_range_eq_frob [IsAlgClosed k] [Nonempty n] (p : ℕ) [Fact p.Prime] [CharP k p]
    {f : Matrix.SpecialLinearGroup n k →* GL ι k} {F : PolyMap k (n × n) (ι × ι)}
    (hF : IsPolyRep f F) (hFdeg : F.mdeg ≤ Fintype.card n)
    (hFp : ∀ j m, (F j).coeff m ^ p = (F j).coeff m) (r s : ℕ) (hs : 1 ≤ s) (L P : GL ι k)
    (hL : (L : Matrix ι ι k) * (P : Matrix ι ι k).map (fun x => x ^ p ^ r) = P)
    (hP : (P : Matrix ι ι k).map (fun x => x ^ p ^ (r * s)) = P)
    (Γ : Set (Matrix.SpecialLinearGroup n k))
    (hfix : ∀ γ ∈ Γ, twistPt L (iterateFrobeniusEquiv k p r) (glPt (f γ)) = glPt (f γ))
    (hesc : ∀ X : Set (n × n → k), IsZariskiClosed X → X ⊆ SLvar n k →
      varietyDegree X ≤ Dstar (Fintype.card n) →
      (∀ γ ∈ Γ, matPt (γ : Matrix n n k) ∈ X) → X = SLvar n k) :
    twistPt L (iterateFrobeniusEquiv k p r) '' entrySet f.range = entrySet f.range := by
  set σ := iterateFrobeniusEquiv k p r
  set τ := iterateFrobeniusEquiv k p (r * s)
  have hτ : ∀ x, τ x = σ^[s] x := by
    intro x
    simp only [τ, σ, iterateFrobeniusEquiv_def]
    clear hs hP
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Function.iterate_succ_apply', ← ih, iterateFrobeniusEquiv_def, ← pow_mul, ← pow_add,
        Nat.mul_succ]
  have hFτ : ∀ j, map (τ : k →+* k) (F j) = F j := fun j => by
    ext m
    rw [coeff_map]
    change (F j).coeff m ^ p ^ (r * s) = _
    induction r * s with
    | zero => simp
    | succ a ih => rw [pow_succ, pow_mul, ih, hFp]
  exact twist_range_eq hF hFdeg L σ τ hs
    (twistPt_iterate L P σ τ hL hτ hP) (mapPt_image_range hF τ hFτ) Γ hfix hesc

/-- **E1 (3) with G3.** The escape hypothesis holds for `Γ = Δ` finite, `AdIrred`, with
`|Δ| > C_*^δ` (requirement R1, `exists_not_mem_of_Cstar_pow_lt`). -/
theorem escape_of_G3 [IsAlgClosed k] (hn : 2 ≤ Fintype.card n)
    (Δ : Subgroup (Matrix.SpecialLinearGroup n k)) [Finite Δ]
    (hΔ : AdIrred (Δ : Set (Matrix.SpecialLinearGroup n k)))
    (hcard : Cstar (Fintype.card n) ^ slDim n < Nat.card Δ) :
    ∀ X : Set (n × n → k), IsZariskiClosed X → X ⊆ SLvar n k →
      varietyDegree X ≤ Dstar (Fintype.card n) →
      (∀ γ ∈ (Δ : Set (Matrix.SpecialLinearGroup n k)), matPt (γ : Matrix n n k) ∈ X) →
      X = SLvar n k := by
  intro X hXc hXG hXD hΔX
  by_contra hne
  obtain ⟨g, hg, hgX⟩ := exists_not_mem_of_Cstar_pow_lt hn Δ hΔ hXc hXG hne hXD hcard
  exact hgX (hΔX g hg)

/-- **E1 (3), Frobenius form with G3.** -/
theorem twist_range_eq_of_G3 [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hn : 2 ≤ Fintype.card n)
    {f : Matrix.SpecialLinearGroup n k →* GL ι k} {F : PolyMap k (n × n) (ι × ι)}
    (hF : IsPolyRep f F) (hFdeg : F.mdeg ≤ Fintype.card n)
    (hFp : ∀ j m, (F j).coeff m ^ p = (F j).coeff m) (r s : ℕ) (hs : 1 ≤ s) (L P : GL ι k)
    (hL : (L : Matrix ι ι k) * (P : Matrix ι ι k).map (fun x => x ^ p ^ r) = P)
    (hP : (P : Matrix ι ι k).map (fun x => x ^ p ^ (r * s)) = P)
    (Δ : Subgroup (Matrix.SpecialLinearGroup n k)) [Finite Δ]
    (hΔ : AdIrred (Δ : Set (Matrix.SpecialLinearGroup n k)))
    (hcard : Cstar (Fintype.card n) ^ slDim n < Nat.card Δ)
    (hfix : ∀ γ ∈ Δ, twistPt L (iterateFrobeniusEquiv k p r) (glPt (f γ)) = glPt (f γ)) :
    twistPt L (iterateFrobeniusEquiv k p r) '' entrySet f.range = entrySet f.range :=
  have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  twist_range_eq_frob p hF hFdeg hFp r s hs L P hL hP (Δ : Set _) hfix (escape_of_G3 hn Δ hΔ hcard)

end Fix

end Cited.BajpaiDona
