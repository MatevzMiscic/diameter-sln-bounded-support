import DiameterSLn.External.BajpaiDona.ClosedImage
import DiameterSLn.External.Statements.LarsenPink
import DiameterSLn.External.BoundedRank.DimEst.AdIrred
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.FibreImage
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.GenericEmpty
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.Bezout
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.Prod

/-!
# The hypothesis of Theorem 6.1 gives `AdIrred`

This is the only use of the hypothesis "`Ad H` lies in no proper algebraic subgroup of `PGL_N` of
degree `≤ B`" (`IsSufficientlyGeneral.eq_of_le`).

**Construction.** For `x ∈ End(sl_N)` (a matrix in the basis `slElem`) and `Z ∈ Mat_N`, write
`Z = Z₀ + c E_oo` with `c = tr Z` (so `Z₀ ∈ sl_N`, also when `p ∣ N`), fix `j ≠ o` and put
`x̂(Z) = x(Z₀) + c · x(E_oj) · x(E_jo)` (`hatMat`). For `x = Ad g`, `x̂(Z) = g Z g⁻¹`
(`hatMat_adSL`), since `E_oo = E_oj E_jo`. The entries of `x̂(Z)` are polynomials of degree `≤ 2`
in the entries of `x` (`hatPoly`, `totalDegree_hatPoly_le`).

`Stab(W) = {x ∈ PGL_N(k) | x̂(W) ⊆ W}` (`stab`) is a subgroup. Choosing `φ` with `ker φ = W` and a
basis `(w_t)` of `W`, `Stab(W)` is the fibre over `0` of `x ↦ (φ(x̂(w_t))_{il})` on `PGL_N`
(`entrySet_stab_eq`), so it is closed, and by `DegreeFibreThm` (proved: `degreeFibreThm_of_hyp`)
with `e = δ = N² - 1`, `deg Stab(W) ≤ deg PGL_N · 2^δ ≤ N^{N²} 2^{N²-1} = Bstab N`
(`varietyDegree_entrySet_stab_le`; `Bstab_le : Bstab N ≤ (2N)^{N²}`).

If `W` is `H`-invariant, `Ad H ≤ Stab(W)` (`map_adSL_le_stab`), so `Stab(W) = PGL_N` when
`B ≥ Bstab N`, i.e. `W` is `SL_N(k)`-invariant; `BDH.adIrred_transvSet` with `t ∈ {1, t₂}`
gives the dichotomy (`adIrred_of_isSufficientlyGeneral`).

Neither the finiteness of `H`, nor `K < |Ad H|`, nor `N ≥ 4` is used: the conclusion holds for
every algebraically closed `k` (so `|k| ≥ 3` is automatic) and `N ≥ 2`.
-/

open MvPolynomial Matrix BDH BDH.StarAux

namespace Cited.BajpaiDona

namespace AdIrredAux

variable {n : Type} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

/-- The coordinates of `Z` in the standard basis of `sl_N`: its entries outside `(o, o)`. -/
def slCoords (o : n) (Z : Matrix n n R) : SlIndex o → R := fun b => Z b.1.1 b.1.2

/-- The trace-zero matrix with coordinates `v`. -/
def slMat (o : n) (v : SlIndex o → R) : Matrix n n R := ∑ a, v a • slElem R o a

/-- `x(Z₀)`, `Z₀ = Z - tr(Z) E_oo`, for a matrix `x` of an endomorphism of `sl_N`. -/
def xlin (o : n) (x : Matrix (SlIndex o) (SlIndex o) R) (Z : Matrix n n R) : Matrix n n R :=
  slMat o (x *ᵥ slCoords o Z)

theorem slMat_slCoords (o : n) (Z : Matrix n n R) :
    slMat o (slCoords o Z) = Z - Z.trace • Matrix.single o o (1 : R) := by
  set g : n × n → Matrix n n R := fun p => Z p.1 p.2 •
    (Matrix.single p.1 p.2 (1 : R) - if p.1 = p.2 then Matrix.single o o 1 else 0) with hg
  have h1 : slMat o (slCoords o Z) = ∑ a : SlIndex o, g a.1 := rfl
  have h2 : ∑ a : SlIndex o, g a.1 = ∑ p ∈ Finset.univ.erase (o, o), g p :=
    (Finset.sum_subtype (Finset.univ.erase (o, o)) (p := fun p => p ≠ (o, o)) (by simp) g).symm
  have h3 : ∑ p ∈ Finset.univ.erase (o, o), g p = ∑ p, g p :=
    Finset.sum_erase _ (by simp [g])
  rw [h1, h2, h3]
  simp only [g, smul_sub, Finset.sum_sub_distrib, Fintype.sum_prod_type]
  congr 1
  · conv_rhs => rw [Matrix.matrix_eq_sum_single Z]
    simp [Matrix.smul_single]
  · simp [smul_ite, Finset.sum_ite_eq, Matrix.trace, Finset.sum_smul]

theorem adMat_mulVec (o : n) (g g' : Matrix n n R) (v : SlIndex o → R) :
    adMat o g g' *ᵥ v = slCoords o (g * slMat o v * g') := by
  funext a
  simp only [mulVec, dotProduct, adMat, of_apply, slMat, slCoords, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.sum_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
    smul_eq_mul, mul_comm]

/-- For `g' g = 1`: the matrix `x = adMat o g g'` of `Z ↦ g Z g'` sends `Z₀` to `g Z₀ g'`. -/
theorem xlin_adMat (o : n) {g g' : Matrix n n R} (hg : g' * g = 1) (Z : Matrix n n R) :
    xlin o (adMat o g g') Z = g * (Z - Z.trace • Matrix.single o o (1 : R)) * g' := by
  rw [xlin, adMat_mulVec, slMat_slCoords, slMat_slCoords]
  have : (g * (Z - Z.trace • Matrix.single o o (1 : R)) * g').trace = 0 := by
    rw [Matrix.trace_mul_cycle, hg, Matrix.one_mul, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_single_eq_same, smul_eq_mul, mul_one, sub_self]
  rw [this, zero_smul, sub_zero]

end AdIrredAux

open AdIrredAux

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **The quadratic extension `x̂` of `x ∈ PGL_N` to `Mat_N`**. Write `Z = Z₀ + c E_oo` with `Z₀ ∈
sl_N`, `c = tr Z`, and fix `j ≠ o`: `x̂(Z) = x(Z₀) + c · x(E_oj) · x(E_jo)`. For `x = Ad g` this is
`g Z g⁻¹` (`hatMat_adMat`), also when `p ∣ N`. Its entries are polynomials of degree `≤ 2` in the
entries of `x` (`totalDegree_hatPoly_le`). -/
def hatMat {R : Type*} [CommRing R] (o j : n) (x : Matrix (SlIndex o) (SlIndex o) R)
    (Z : Matrix n n R) : Matrix n n R :=
  xlin o x Z + Z.trace • (xlin o x (Matrix.single o j 1) * xlin o x (Matrix.single j o 1))

theorem hatMat_adMat {R : Type*} [CommRing R] {o j : n} (hj : j ≠ o) {g g' : Matrix n n R}
    (hg : g' * g = 1) (Z : Matrix n n R) : hatMat o j (adMat o g g') Z = g * Z * g' := by
  rw [hatMat, xlin_adMat o hg, xlin_adMat o hg, xlin_adMat o hg,
    Matrix.trace_single_eq_of_ne _ _ _ hj.symm, Matrix.trace_single_eq_of_ne _ _ _ hj,
    zero_smul, sub_zero, sub_zero]
  have : g * Matrix.single o j (1 : R) * g' * (g * Matrix.single j o 1 * g') =
      g * Matrix.single o o 1 * g' := by
    calc _ = g * Matrix.single o j (1 : R) * (g' * g) * Matrix.single j o 1 * g' := by
          simp only [Matrix.mul_assoc]
      _ = g * (Matrix.single o j (1 : R) * Matrix.single j o 1) * g' := by
          rw [hg, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.single_mul_single_same, one_mul]
  rw [this]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  abel

theorem hatMat_map {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (o j : n)
    (x : Matrix (SlIndex o) (SlIndex o) R) (Z : Matrix n n R) :
    (hatMat o j x Z).map f = hatMat o j (x.map f) (Z.map f) := by
  have hs : ∀ v : SlIndex o → R, (slMat o v).map f = slMat o (f ∘ v) := fun v => by
    ext a b
    simp only [slMat, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      map_sum, map_mul, Function.comp_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← slElem_map f o c, Matrix.map_apply]
  have hx : ∀ Y : Matrix n n R, (xlin o x Y).map f = xlin o (x.map f) (Y.map f) := fun Y => by
    rw [xlin, xlin, hs]
    congr 1
    funext a
    exact RingHom.map_mulVec f x (slCoords o Y) a
  have h1 : ∀ a b : n, (Matrix.single a b (1 : R)).map f = Matrix.single a b 1 := fun a b => by
    rw [Matrix.map_single, map_one]
  have htr : f Z.trace = (Z.map f).trace := by simp [Matrix.trace, map_sum]
  rw [hatMat, hatMat, Matrix.map_add _ (map_add f), Matrix.map_smul' _ _ _ (map_mul f),
    Matrix.map_mul, hx, hx, hx, h1, h1, htr]

section Poly

variable {k : Type} [Field k]

/-- The entries of `x̂(Z)` as polynomials in the entries of `x`. -/
noncomputable def hatPoly (o j : n) (Z : Matrix n n k) :
    Matrix n n (MvPolynomial (SlIndex o × SlIndex o) k) :=
  hatMat o j Xmat (Cmat Z)

theorem hatPoly_map (o j : n) (Z : Matrix n n k) (x : SlIndex o × SlIndex o → k) :
    (hatPoly o j Z).map (eval x) = hatMat o j (toMat x) Z := by
  rw [hatPoly, hatMat_map, Xmat_map, Cmat_map]

namespace AdIrredAux

open G2Aux

theorem degLe_C_smul {σ : Type} {d : ℕ} (c : k) {M : Matrix n n (MvPolynomial σ k)}
    (hM : DegLe M d) : DegLe ((C c : MvPolynomial σ k) • M) d := fun a b => by
  rw [Matrix.smul_apply, smul_eq_mul]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact hM _ _

theorem degLe_slMat {σ : Type} {d : ℕ} (o : n) {v : SlIndex o → MvPolynomial σ k}
    (hv : ∀ a, (v a).totalDegree ≤ d) : DegLe (slMat o v) d := fun a b => by
  simp only [slMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine totalDegree_finsetSum_le fun c _ => (totalDegree_mul _ _).trans ?_
  rw [← slElem_map (C : k →+* MvPolynomial σ k), Matrix.map_apply, totalDegree_C, add_zero]
  exact hv c

theorem degLe_xlin_Xmat (o : n) (Y : Matrix n n k) :
    DegLe (xlin o (Xmat : Matrix (SlIndex o) (SlIndex o) (MvPolynomial _ k)) (Cmat Y)) 1 := by
  refine degLe_slMat o fun a => ?_
  simp only [mulVec, dotProduct]
  refine totalDegree_finsetSum_le fun c _ => (totalDegree_mul _ _).trans ?_
  simp only [Xmat, of_apply, slCoords, Cmat, Matrix.map_apply, totalDegree_X, totalDegree_C]
  rfl

end AdIrredAux

open AdIrredAux in
/-- The entries of `x̂(Z)` have degree `≤ 2` in the entries of `x`. -/
theorem totalDegree_hatPoly_le (o j : n) (Z : Matrix n n k) (a b : n) :
    ((hatPoly o j Z) a b).totalDegree ≤ 2 := by
  have htr : (Cmat Z : Matrix n n (MvPolynomial (SlIndex o × SlIndex o) k)).trace = C Z.trace := by
    simp [Cmat, Matrix.trace, map_sum]
  have h1 := degLe_xlin_Xmat (k := k) o Z
  have hE : ∀ a b : n, (Cmat (Matrix.single a b (1 : k)) :
      Matrix n n (MvPolynomial (SlIndex o × SlIndex o) k)) = Matrix.single a b 1 := fun a b => by
    rw [Cmat, Matrix.map_single, map_one]
  have h2 := (degLe_xlin_Xmat (k := k) o (Matrix.single o j 1)).mul
    (degLe_xlin_Xmat (k := k) o (Matrix.single j o 1))
  rw [hE, hE] at h2
  have := G2Aux.DegLe.add (d := 2) (fun a b => (h1 a b).trans (by norm_num : 1 ≤ 2))
    (degLe_C_smul Z.trace h2)
  rw [hatPoly, hatMat, htr]
  exact this a b

end Poly

section Stab

variable {k : Type} [Field k]

theorem hatMat_adSL {o j : n} (hj : j ≠ o) (g : SpecialLinearGroup n k) (Z : Matrix n n k) :
    hatMat o j (adSL o g).val Z =
      (g : Matrix n n k) * Z * ((g⁻¹ : SpecialLinearGroup n k) : Matrix n n k) := by
  rw [coe_adSL]
  exact hatMat_adMat hj (sl_inv_mul g) Z

namespace AdIrredAux

/-- A subspace mapped into itself by `Z ↦ G Z G'`, `G G' = G' G = 1`, is mapped into itself by
`Z ↦ G' Z G` (finite dimension). -/
theorem conj_inv_mem {G G' : Matrix n n k} (h1 : G * G' = 1) (h2 : G' * G = 1)
    {W : Submodule k (Matrix n n k)} (hW : ∀ Z ∈ W, G * Z * G' ∈ W) :
    ∀ Z ∈ W, G' * Z * G ∈ W := by
  let T : Matrix n n k ≃ₗ[k] Matrix n n k :=
    { toFun := fun Z => G * Z * G'
      invFun := fun Z => G' * Z * G
      map_add' := fun _ _ => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ => by simp
      left_inv := fun Z => by
        simp only [← Matrix.mul_assoc, h2, Matrix.one_mul]
        rw [Matrix.mul_assoc, h2, Matrix.mul_one]
      right_inv := fun Z => by
        simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
        rw [Matrix.mul_assoc, h1, Matrix.mul_one] }
  have hle : W.map (T : Matrix n n k →ₗ[k] Matrix n n k) ≤ W :=
    Submodule.map_le_iff_le_comap.2 fun Z hZ => hW Z hZ
  have heq : W.map (T : Matrix n n k →ₗ[k] Matrix n n k) = W :=
    Submodule.eq_of_le_of_finrank_eq hle (LinearEquiv.finrank_map_eq T W)
  intro Z hZ
  rw [← heq] at hZ
  obtain ⟨Y, hY, rfl⟩ := hZ
  change G' * (G * Y * G') * G ∈ W
  have : G' * (G * Y * G') * G = Y := T.left_inv Y
  rw [this]
  exact hY

end AdIrredAux

open AdIrredAux

/-- **`Stab(W)`**: the `x ∈ PGL_N(k)` with `x̂(W) ⊆ W`. For `x = Ad g` this says `g W g⁻¹ ⊆ W`
(`adSL_mem_stab_iff`). -/
noncomputable def stab (o j : n) (hj : j ≠ o) (W : Submodule k (Matrix n n k)) :
    Subgroup (GL (SlIndex o) k) where
  carrier := {x | x ∈ PGL k o ∧ ∀ Z ∈ W, hatMat o j x.val Z ∈ W}
  one_mem' := by
    refine ⟨one_mem _, fun Z hZ => ?_⟩
    rw [show (1 : GL (SlIndex o) k) = adSL o 1 from (map_one _).symm, hatMat_adSL hj]
    simpa using hZ
  mul_mem' := by
    rintro _ _ ⟨⟨g, rfl⟩, hx⟩ ⟨⟨h, rfl⟩, hy⟩
    refine ⟨⟨g * h, map_mul _ _ _⟩, fun Z hZ => ?_⟩
    rw [← map_mul, hatMat_adSL hj]
    have := hx _ (hy Z hZ)
    rw [hatMat_adSL hj, hatMat_adSL hj] at this
    convert this using 1
    simp [Matrix.mul_assoc]
  inv_mem' := by
    rintro _ ⟨⟨g, rfl⟩, hx⟩
    refine ⟨⟨g⁻¹, map_inv _ _⟩, fun Z hZ => ?_⟩
    rw [← map_inv, hatMat_adSL hj, inv_inv]
    have hx' : ∀ Z ∈ W, (g : Matrix n n k) * Z * ((g⁻¹ : SpecialLinearGroup n k) :
        Matrix n n k) ∈ W := fun Z hZ => by
      rw [← hatMat_adSL hj]
      exact hx Z hZ
    exact conj_inv_mem (sl_mul_inv g) (sl_inv_mul g) hx' Z hZ

theorem adSL_mem_stab_iff {o j : n} (hj : j ≠ o) (W : Submodule k (Matrix n n k))
    (g : SpecialLinearGroup n k) : adSL o g ∈ stab o j hj W ↔
      ∀ Z ∈ W, (g : Matrix n n k) * Z * ((g⁻¹ : SpecialLinearGroup n k) : Matrix n n k) ∈ W := by
  change (adSL o g ∈ PGL k o ∧ ∀ Z ∈ W, hatMat o j (adSL o g).val Z ∈ W) ↔ _
  simp only [hatMat_adSL hj]
  exact ⟨fun h => h.2, fun h => ⟨⟨g, rfl⟩, h⟩⟩

theorem stab_le_PGL {o j : n} (hj : j ≠ o) (W : Submodule k (Matrix n n k)) :
    stab o j hj W ≤ PGL k o := fun _ hx => hx.1

namespace AdIrredAux

omit [Fintype n] [DecidableEq n] in
theorem exists_ker_eq (W : Submodule k (Matrix n n k)) :
    ∃ φ : Matrix n n k →ₗ[k] Matrix n n k, LinearMap.ker φ = W := by
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  refine ⟨W'.subtype ∘ₗ Submodule.projectionOnto W' W hW'.symm, ?_⟩
  rw [LinearMap.ker_comp_of_ker_eq_bot _ (Submodule.ker_subtype _),
    Submodule.ker_projectionOnto]

theorem linearMap_apply_eq_sum (φ : Matrix n n k →ₗ[k] Matrix n n k) (M : Matrix n n k)
    (i j : n) : φ M i j = ∑ a, ∑ b, M a b * φ (Matrix.single a b 1) i j := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show Matrix.single a b (M a b) = M a b • Matrix.single a b (1 : k) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, Matrix.smul_apply, smul_eq_mul]

/-- The equations of `Stab(W)`: `φ(x̂(w_t))_{il} = 0`, where `ker φ = W` and `(w_t)` is a basis
of `W`. -/
noncomputable def stabPoly (o j : n) (φ : Matrix n n k →ₗ[k] Matrix n n k) {r : ℕ}
    (w : Fin r → Matrix n n k) : PolyMap k (SlIndex o × SlIndex o) (Fin r × n × n) :=
  fun t => ∑ a, ∑ b, hatPoly o j (w t.1) a b * C (φ (Matrix.single a b 1) t.2.1 t.2.2)

theorem stabPoly_eval (o j : n) (φ : Matrix n n k →ₗ[k] Matrix n n k) {r : ℕ}
    (w : Fin r → Matrix n n k) (x : SlIndex o × SlIndex o → k) (t : Fin r × n × n) :
    (stabPoly o j φ w).eval x t = φ (hatMat o j (toMat x) (w t.1)) t.2.1 t.2.2 := by
  rw [linearMap_apply_eq_sum, ← hatPoly_map]
  simp [PolyMap.eval, stabPoly, map_sum, eval_C, Matrix.map_apply]

theorem mdeg_stabPoly_le (o j : n) (φ : Matrix n n k →ₗ[k] Matrix n n k) {r : ℕ}
    (w : Fin r → Matrix n n k) : (stabPoly o j φ w).mdeg ≤ 2 := by
  refine Finset.sup_le fun t _ => ?_
  refine totalDegree_finsetSum_le fun a _ => totalDegree_finsetSum_le fun b _ => ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, add_zero]
  exact totalDegree_hatPoly_le o j _ a b

end AdIrredAux

theorem entrySet_stab_eq {o j : n} (hj : j ≠ o) (W : Submodule k (Matrix n n k))
    {φ : Matrix n n k →ₗ[k] Matrix n n k} (hφ : LinearMap.ker φ = W) {r : ℕ}
    (w : Fin r → Matrix n n k) (hwW : ∀ t, w t ∈ W)
    (hw : ∀ Z ∈ W, ∃ c : Fin r → k, Z = ∑ t, c t • w t) :
    entrySet (stab o j hj W) = fib (entrySet (PGL k o)) (stabPoly o j φ w) 0 := by
  have hker : ∀ M, M ∈ W ↔ φ M = 0 := fun M => by rw [← hφ, LinearMap.mem_ker]
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, hx.1, rfl⟩, funext fun t => ?_⟩
    rw [stabPoly_eval]
    have := (hker _).1 (hx.2 (w t.1) (hwW t.1))
    exact congrFun (congrFun this t.2.1) t.2.2
  · rintro ⟨⟨x, hxP, rfl⟩, h0⟩
    refine ⟨x, ⟨hxP, ?_⟩, rfl⟩
    obtain ⟨g, rfl⟩ := hxP
    have hgw : ∀ t, (g : Matrix n n k) * w t * ((g⁻¹ : SpecialLinearGroup n k) : Matrix n n k)
        ∈ W := fun t => by
      rw [← hatMat_adSL hj, hker]
      ext a b
      have := congrFun h0 (t, a, b)
      rw [stabPoly_eval] at this
      exact this
    intro Z hZ
    rw [hatMat_adSL hj]
    obtain ⟨c, rfl⟩ := hw Z hZ
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    exact W.sum_mem fun t _ => W.smul_mem _ (hgw t)

/-- **The bound on the degree of `Stab(W)`**: `N^{N²} · 2^{N² - 1}`
(`deg PGL_N ≤ N^{δ+1}` times `2^δ` for the degree-2 equations, `δ = N² - 1`). -/
def Bstab (N : ℕ) : ℕ := N ^ (N ^ 2) * 2 ^ (N ^ 2 - 1)

theorem Bstab_le (N : ℕ) : Bstab N ≤ (2 * N) ^ (N ^ 2) := by
  rw [Bstab, mul_pow, mul_comm (2 ^ (N ^ 2))]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))

variable [IsAlgClosed k]

/-- **A2: `Stab(W)` is an algebraic subgroup of `PGL_N`.** -/
theorem isAlgebraicSubgroupPGL_stab {o j : n} (hj : j ≠ o) (W : Submodule k (Matrix n n k)) :
    IsAlgebraicSubgroupPGL o (stab o j hj W) := by
  refine ⟨stab_le_PGL hj W, ?_⟩
  obtain ⟨φ, hφ⟩ := exists_ker_eq W
  let bW := Module.finBasis k W
  rw [entrySet_stab_eq hj W hφ (fun t => (bW t : Matrix n n k)) (fun t => (bW t).2) ?_]
  · exact isZariskiClosed_fib (isZariskiClosed_entrySet_PGL o) _ _
  · intro Z hZ
    refine ⟨bW.repr ⟨Z, hZ⟩, ?_⟩
    have := congrArg Subtype.val (bW.sum_repr ⟨Z, hZ⟩)
    rw [Submodule.coe_sum] at this
    simpa using this.symm

/-- **A2: the degree of `Stab(W)`** is at most `Bstab N`. -/
theorem varietyDegree_entrySet_stab_le {o j : n} (hj : j ≠ o) (W : Submodule k (Matrix n n k)) :
    varietyDegree (entrySet (stab o j hj W)) ≤ (Bstab (Fintype.card n) : ℕ∞) := by
  have hDF : DegreeFibreThm := degreeFibreThm_of_hyp (degreeHypersurfaceThm_of_prod degreeProdThm)
  obtain ⟨φ, hφ⟩ := exists_ker_eq W
  let bW := Module.finBasis k W
  rw [entrySet_stab_eq hj W hφ (fun t => (bW t : Matrix n n k)) (fun t => (bW t).2) ?_]
  · set F := stabPoly o j φ (fun t => (bW t : Matrix n n k))
    have hirr : IsIrreducibleVariety (entrySet (PGL k o)) := by
      rw [PGL, entrySet_range_eq_zcl (isPolyRep_adSL o)]
      exact isIrreducibleVariety_zcl_image (sLIrredDimThm k n).1 _
    have hdim : vdim (zcl (F.eval '' entrySet (PGL k o))) ≤ (slDim n : WithBot ℕ∞) :=
      (vdim_zcl_image_le_of_irred hirr F).trans (vdim_entrySet_PGL_le o)
    refine (hDF k _ _ _ F 0 (isZariskiClosed_entrySet_PGL o) (slDim n) hdim).trans ?_
    have hm : (max 1 F.mdeg) ^ slDim n ≤ 2 ^ slDim n :=
      Nat.pow_le_pow_left (max_le (by norm_num) (mdeg_stabPoly_le o j φ _)) _
    have hm' : ((max 1 F.mdeg : ℕ) : ℕ∞) ^ slDim n ≤ ((2 ^ slDim n : ℕ) : ℕ∞) := by
      exact_mod_cast hm
    have hN : slDim n + 1 = Fintype.card n ^ 2 := by
      have : 1 ≤ Fintype.card n ^ 2 := Nat.one_le_pow _ _ (Fintype.card_pos_iff.2 ⟨o⟩)
      rw [slDim]
      omega
    calc varietyDegree (entrySet (PGL k o)) * ((max 1 F.mdeg : ℕ) : ℕ∞) ^ slDim n
        ≤ ((Fintype.card n ^ (slDim n + 1) : ℕ) : ℕ∞) * ((2 ^ slDim n : ℕ) : ℕ∞) :=
          mul_le_mul' (varietyDegree_entrySet_PGL_le o) hm'
      _ = (Bstab (Fintype.card n) : ℕ∞) := by
          rw [Bstab, ← hN]
          push_cast
          rfl
  · intro Z hZ
    refine ⟨bW.repr ⟨Z, hZ⟩, ?_⟩
    have := congrArg Subtype.val (bW.sum_repr ⟨Z, hZ⟩)
    rw [Submodule.coe_sum] at this
    simpa using this.symm

omit [IsAlgClosed k] in
/-- **A2: `Stab(W)` contains `Ad H`** when `W` is invariant under conjugation by `H`. -/
theorem map_adSL_le_stab {o j : n} (hj : j ≠ o) {W : Submodule k (Matrix n n k)}
    {H : Subgroup (SpecialLinearGroup n k)}
    (hW : ∀ γ ∈ (H : Set (SpecialLinearGroup n k)), ∀ Z ∈ W,
      (γ : Matrix n n k) * Z * ((γ⁻¹ : SpecialLinearGroup n k) : Matrix n n k) ∈ W) :
    H.map (adSL o) ≤ stab o j hj W := by
  rintro _ ⟨γ, hγ, rfl⟩
  exact (adSL_mem_stab_iff hj W γ).2 (hW γ hγ)

end Stab

/-- . Let `k` be algebraically closed, `N = |n| ≥ 2`, and `H ≤ SL_N(k)` with
`IsSufficientlyGeneral B K o H`, where `B ≥ Bstab N = N^{N²} 2^{N²-1}`. Then `AdIrred H`:
every subspace of `Mat_N(k)` invariant under conjugation by `H` consists of scalars or
contains `sl_N(k)`. -/
theorem adIrred_of_isSufficientlyGeneral {k : Type} [Field k] [IsAlgClosed k] (o : n)
    (hn : 2 ≤ Fintype.card n) {B K : ℕ} {H : Subgroup (SpecialLinearGroup n k)}
    (hH : IsSufficientlyGeneral B K o H) (hB : Bstab (Fintype.card n) ≤ B) :
    AdIrred (H : Set (SpecialLinearGroup n k)) := by
  classical
  intro W hW
  have : Nontrivial n := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨j, hj⟩ := exists_ne o
  have hS := hH.eq_of_le (stab o j hj W) (isAlgebraicSubgroupPGL_stab hj W)
    ((varietyDegree_entrySet_stab_le hj W).trans (by exact_mod_cast hB)) (map_adSL_le_stab hj hW)
  have hall : ∀ g : SpecialLinearGroup n k, ∀ Z ∈ W,
      (g : Matrix n n k) * Z * ((g⁻¹ : SpecialLinearGroup n k) : Matrix n n k) ∈ W := fun g =>
    (adSL_mem_stab_iff hj W g).1 (hS ▸ ⟨g, rfl⟩)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset k)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  exact adIrred_transvSet hn one_ne_zero ht.1 (Ne.symm ht.2) W fun γ _ Z hZ => hall γ Z hZ

end Cited.BajpaiDona
