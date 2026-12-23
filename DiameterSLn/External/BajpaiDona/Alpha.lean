import DiameterSLn.External.BajpaiDona.Form
import DiameterSLn.External.BajpaiDona.Twist
import DiameterSLn.External.BajpaiDona.FixedPoints

/-!
# Bajpai–Dona, type A, `Φ(S) = S`, `α`, `IsSteinberg`

**E1 (i): an `F_p`-rational basis of `M = sl_N / (sl_N ∩ k·1)`** (`k` any field of
characteristic `p`, `o' ≠ o`). `ratBasis p o o' k hoo` (`b₀`) is the family `[E_a]`,
`E_a = slElem a` (`E_ab`, `a ≠ b`, and `E_aa - E_oo`, `a ≠ o`), indexed by `BIdx n p o o'`:
`SlIndex o` without `(o', o')` when `p ∣ N`. Its coordinate functionals are explicit,
`ℓ_a(Z) = Z_a - [p ∣ N, a diagonal] Z_{o'o'}` (`ellM`, `ratBasis_repr`); they kill the trace-zero
scalars (`ellM_smul_one`), and `Z - Σ_a ℓ_a(Z) E_a` is scalar for `tr Z = 0`
(`exists_sub_sum_ellM_eq_smul_one`; when `p ∣ N`, `Σ_{a ≠ o} (E_aa - E_oo) = 1`). So
`ρ(g)_{ab} = ℓ_a(g E_b g⁻¹)` (`rhoMat_ratBasis_apply`), and `F₀ = ratPoly`, the polynomials
`ℓ_a(X E_b adj X)`, satisfy `IsPolyRep (rhoMat b₀) F₀` (`isPolyRep_ratBasis`), `mdeg F₀ ≤ N`
(`mdeg_ratPoly_le`) and are images of integer polynomials (`ratPoly_eq_map`). Hence their
coefficients satisfy `c^p = c` (`ratPoly_coeff_pow`, the `hFp` of `twist_range_eq_of_G3`) and
`ρ(f(g)) = f(ρ(g))` entrywise for every ring endomorphism `f` (`glPt_rhoMat_ratBasis_map`).
(`Model.rhoPoly b₀` is not used: its coefficients come from a chosen linear extension of the
coordinates to `Mat_N` and need not lie in `F_p`.)

**E1 (ii)** (`exists_twist_ratBasis`, over `K = F̄_p`). Let `P` be the matrix, in `b₀`, of the
`F`-rational basis `modelBasis` of L11.4 (reindexed by `Basis.indexEquiv`). Then
`ρ(γ) = P R_γ P⁻¹` with `R_γ` having entries in `F`; with `L = P (P^{(p^r)})⁻¹`:
`L P^{(p^r)} = P`, `P^{(p^{rs})} = P` (`s` = product of the degrees of the entries of `P` over
`F_p`, `exists_matrix_pow_eq_self`), `Φ(ρ(γ)) = P R_γ^{(p^r)} P⁻¹ = ρ(γ)`, and
`twist_range_eq_of_G3` gives `Φ(S) = S`.

**E2** (`exists_alpha_isSteinberg`). `rhoBar o b : PGL ≃* ρ(SL_N)` is built from Noether's
isomorphism and `ker ρ = ker Ad` (`ker_rhoMat`, from `ker_rho`); `alphaOf o b Φ hΦ` is
`ρ̄⁻¹ ∘ Φ ∘ ρ̄` for `Φ ∈ Aut(GL_ι)` with `Φ(ρ(SL_N)) = ρ(SL_N)`. For
`Φ(B) = L B^{(p^r)} L⁻¹`: `α` fixes `Ad Γ` (`alphaOf_adSL_of_fix`), and
`α^[s] = (Fr^{rs})~` (`rhoBar_alphaOf_iterate`, `twistMat_iterate`, and `ρ̄ ∘ f̃ = f ∘ ρ̄`,
`rhoBar_pglMapEquiv`). Polynomiality: `autClassification` writes `α = Int(h) ∘ f̃ ∘ γ^ε`,
`frobenius_twist_of_iterate` gives `f = Fr^r`, and `isPolyPGL_decomp` shows such maps are
polynomial: `Int(toPGL h)` is `A ↦ Ad(h) A Ad(h⁻¹)` (`coe_conj_val`), `(Fr^e)~` is entrywise
`p^e`-th powering, and `γ(A) = 𝒯 A 𝒯` with `𝒯` the transpose on `sl_N` in the `slElem` basis
(`coe_gammaPGL_val`, from `Ad(x^{-T}) = 𝒯 ∘ Ad(x) ∘ 𝒯`, `adRep_invTranspose`).
-/

open Matrix Module MvPolynomial BDH BDH.StarAux

namespace Cited.BajpaiDona

/-! ### E1 (i): an `F_p`-rational basis of the model -/

section RationalBasis

variable {n : Type} [Fintype n] [DecidableEq n]

variable (n) in
/-- The index set of `b₀`: `SlIndex o`, without `(o', o')` when `p ∣ N`. -/
abbrev BIdx (p : ℕ) (o o' : n) : Type :=
  {a : SlIndex o // ¬ (p ∣ Fintype.card n ∧ a.1 = (o', o'))}

variable {p : ℕ} {o o' : n}

/-- The coordinate functionals of `b₀`, on matrices over any commutative ring:
`ℓ_a(M) = M_a - [p ∣ N, a diagonal] M_{o'o'}`. -/
def ellM {R : Type*} [CommRing R] (M : Matrix n n R) (a : BIdx n p o o') : R :=
  M a.1.1.1 a.1.1.2 - if p ∣ Fintype.card n ∧ a.1.1.1 = a.1.1.2 then M o' o' else 0

theorem ellM_map {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (M : Matrix n n R)
    (a : BIdx n p o o') : f (ellM M a) = ellM (M.map f) a := by
  unfold ellM
  split_ifs <;> simp

variable {k : Type} [Field k]

variable (p o o' k) in
/-- `ℓ = (ℓ_a)_a`, a `k`-linear map `Mat_N(k) → k^{BIdx}`. -/
def ellLin : Matrix n n k →ₗ[k] (BIdx n p o o' → k) where
  toFun M a := ellM M a
  map_add' M M' := by
    funext a
    simp only [ellM, Pi.add_apply, Matrix.add_apply]
    split_ifs <;> ring
  map_smul' c M := by
    funext a
    simp only [ellM, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

theorem ellLin_apply (M : Matrix n n k) (a : BIdx n p o o') : ellLin p o o' k M a = ellM M a :=
  rfl

/-- `ℓ_b(E_a) = δ_ab` on the basis matrices `E_a = slElem a`. -/
theorem ellM_slElem (hoo : o' ≠ o) (a b : BIdx n p o o') :
    ellM (slElem k o a.1) b = if b = a then 1 else 0 := by
  unfold ellM
  rw [slElem_apply o b.1 a.1]
  have h2 : (if p ∣ Fintype.card n ∧ b.1.1.1 = b.1.1.2 then slElem k o a.1 o' o' else 0) = 0 := by
    split_ifs with h
    · have e := slElem_apply (R := k) o ⟨(o', o'), fun h' => hoo (congrArg Prod.fst h')⟩ a.1
      simp only at e
      rw [e, ite_eq_right]
      intro h'
      exact a.2 ⟨h.1, h'.symm ▸ rfl⟩
    · rfl
  rw [h2, sub_zero]
  simp only [Subtype.ext_iff]

variable [CharP k p]

/-- `ℓ` kills the trace-zero scalars. -/
theorem ellM_smul_one {c : k} (hc : trace (c • (1 : Matrix n n k)) = 0) (a : BIdx n p o o') :
    ellM (c • (1 : Matrix n n k)) a = 0 := by
  unfold ellM
  by_cases hp : p ∣ Fintype.card n
  · by_cases hd : a.1.1.1 = a.1.1.2
    · simp [hp, hd]
    · simp [hd]
  · rw [trace_smul, trace_one, smul_eq_mul] at hc
    have hN : (Fintype.card n : k) ≠ 0 := fun h => hp ((CharP.cast_eq_zero_iff k p _).1 h)
    have hc0 : c = 0 := (mul_eq_zero.1 hc).resolve_right hN
    simp [hc0]

omit [DecidableEq n] in
/-- Two matrices with the same trace that agree off `(o, o)` are equal. -/
theorem eq_of_trace_eq_of_ne (o : n) {M M' : Matrix n n k} (ht : trace M = trace M')
    (h : ∀ x y, (x, y) ≠ (o, o) → M x y = M' x y) : M = M' := by
  classical
  have hoo : M o o = M' o o := by
    have e : ∀ A : Matrix n n k, trace A = A o o + ∑ x ∈ Finset.univ.erase o, A x x := fun A => by
      exact (Finset.add_sum_erase _ (fun x => A x x) (Finset.mem_univ o)).symm
    rw [e, e] at ht
    have : ∑ x ∈ Finset.univ.erase o, M x x = ∑ x ∈ Finset.univ.erase o, M' x x :=
      Finset.sum_congr rfl fun x hx => h x x fun h' => (Finset.mem_erase.1 hx).1
        (congrArg Prod.fst h')
    rw [this] at ht
    exact add_right_cancel ht
  ext x y
  by_cases hxy : (x, y) = (o, o)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
    exact hoo
  · exact h x y hxy

/-- **Reconstruction.** For `tr Z = 0`, `Z - Σ_a ℓ_a(Z) E_a` is scalar. -/
theorem exists_sub_sum_ellM_eq_smul_one (hoo : o' ≠ o) {Z : Matrix n n k} (hZ : trace Z = 0) :
    ∃ c : k, Z - ∑ a : BIdx n p o o', ellM Z a • slElem k o a.1 = c • 1 := by
  set c : k := if p ∣ Fintype.card n then Z o' o' else 0
  refine ⟨c, eq_of_trace_eq_of_ne o ?_ fun x y hxy => ?_⟩
  · rw [trace_sub, trace_sum, hZ, trace_smul, trace_one, smul_eq_mul]
    simp only [trace_smul, trace_slElem, smul_zero, Finset.sum_const_zero, sub_zero]
    by_cases hp : p ∣ Fintype.card n
    · rw [(CharP.cast_eq_zero_iff k p _).2 hp, mul_zero]
    · simp [c, hp]
  · set q : SlIndex o := ⟨(x, y), hxy⟩
    have hW : (∑ a : BIdx n p o o', ellM Z a • slElem k o a.1) x y =
        if hq : (p ∣ Fintype.card n ∧ q.1 = (o', o')) then 0 else ellM Z ⟨q, hq⟩ := by
      rw [Matrix.sum_apply]
      simp only [Matrix.smul_apply, smul_eq_mul]
      have e : ∀ a : BIdx n p o o', slElem k o a.1 x y = if a.1 = q then 1 else 0 := fun a => by
        have := slElem_apply (R := k) o q a.1
        simp only [q] at this
        rw [this]
        simp only [eq_comm]
        rfl
      simp only [e, mul_ite, mul_one, mul_zero]
      split_ifs with hq
      · refine Finset.sum_eq_zero fun a _ => ?_
        rw [ite_eq_right]
        intro h
        exact absurd (h ▸ hq) a.2
      · rw [Finset.sum_eq_single ⟨q, hq⟩]
        · simp
        · intro b _ hb
          rw [ite_eq_right]
          intro h
          exact absurd (Subtype.ext h) hb
        · simp
    rw [Matrix.sub_apply, hW, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with hq h1 h1
    · obtain ⟨hp, hq⟩ := hq
      simp only [q, Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      simp [c, hp]
    · obtain ⟨hp, hq⟩ := hq
      simp only [q, Prod.mk.injEq] at hq
      exact absurd (hq.1.trans hq.2.symm) h1
    · subst h1
      simp only [ellM, q]
      by_cases hp : p ∣ Fintype.card n <;> simp [hp, c]
    · simp only [ellM, q]
      simp [h1]

variable (p o o' k) in
/-- The coordinates in `b₀`, `[Z] ↦ (ℓ_a(Z))_a`, well defined on `M = sl_N / (sl_N ∩ k·1)`. -/
noncomputable def coordM : Model n k →ₗ[k] (BIdx n p o o' → k) :=
  (scalSub n k).liftQ ((ellLin p o o' k) ∘ₗ (slSub n k).subtype) (by
    intro Z hZ
    obtain ⟨c, hc⟩ := mem_scalSub.1 hZ
    refine LinearMap.mem_ker.2 (funext fun a => ?_)
    have ht : trace (c • (1 : Matrix n n k)) = 0 := hc ▸ mem_slSub.1 Z.2
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply, ellLin_apply,
      Pi.zero_apply]
    rw [hc]
    exact ellM_smul_one ht a)

theorem coordM_mkM (Z : Matrix n n k) (hZ : trace Z = 0) (a : BIdx n p o o') :
    coordM p o o' k (mkM Z hZ) a = ellM Z a := rfl

variable (p o o' k) in
/-- `c ↦ Σ_a c_a [E_a]`. -/
noncomputable def spanM : (BIdx n p o o' → k) →ₗ[k] Model n k :=
  Fintype.linearCombination k fun a => mkM (slElem k o a.1) (trace_slElem o a.1)

theorem coordM_spanM (hoo : o' ≠ o) (c : BIdx n p o o' → k) :
    coordM p o o' k (spanM p o o' k c) = c := by
  funext b
  rw [spanM, Fintype.linearCombination_apply, map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, coordM_mkM, ellM_slElem hoo, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem spanM_coordM (hoo : o' ≠ o) (m : Model n k) :
    spanM p o o' k (coordM p o o' k m) = m := by
  obtain ⟨Z, hZ, rfl⟩ := mkM_surjective m
  rw [spanM, Fintype.linearCombination_apply]
  simp only [coordM_mkM]
  have e : ∑ a : BIdx n p o o', ellM Z a • mkM (slElem k o a.1) (trace_slElem o a.1) =
      Submodule.Quotient.mk (p := scalSub n k)
        (∑ a : BIdx n p o o', ellM Z a • (⟨slElem k o a.1, mem_slSub.2 (trace_slElem o a.1)⟩ :
          slSub n k)) := by
    simp only [mkM, ← Submodule.mkQ_apply, map_sum, map_smul]
  rw [e, mkM, Submodule.Quotient.eq, mem_scalSub]
  obtain ⟨c, hc⟩ := exists_sub_sum_ellM_eq_smul_one (p := p) hoo hZ
  refine ⟨-c, ?_⟩
  simp only [Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul]
  rw [neg_smul, ← hc, neg_sub]

variable (p o o' k) in
/-- **E1 (i).** The `F_p`-rational basis `b₀` of `M`: the classes `[E_ab]` (`a ≠ b`) and
`[E_aa - E_oo]` (`a ≠ o`), without `a = o'` when `p ∣ N`. -/
noncomputable def ratBasis (hoo : o' ≠ o) : Basis (BIdx n p o o') k (Model n k) :=
  Basis.ofEquivFun (LinearEquiv.ofLinearMap (coordM p o o' k) (spanM p o o' k)
    (LinearMap.ext fun c => coordM_spanM hoo c) (LinearMap.ext fun m => spanM_coordM hoo m))

theorem ratBasis_repr (hoo : o' ≠ o) (m : Model n k) (a : BIdx n p o o') :
    (ratBasis p o o' k hoo).repr m a = coordM p o o' k m a := by
  rw [ratBasis, Basis.ofEquivFun_repr_apply]
  rfl

theorem ratBasis_apply (hoo : o' ≠ o) (a : BIdx n p o o') :
    ratBasis p o o' k hoo a = mkM (slElem k o a.1) (trace_slElem o a.1) := by
  refine (ratBasis p o o' k hoo).repr.injective (Finsupp.ext fun b => ?_)
  rw [Basis.repr_self, ratBasis_repr, coordM_mkM, ellM_slElem hoo, Finsupp.single_apply]
  simp only [eq_comm]

/-- `ρ` in the basis `b₀`: `ρ(g)_{ab} = ℓ_a(g E_b g⁻¹)`. -/
theorem rhoMat_ratBasis_apply (hoo : o' ≠ o) (g : SpecialLinearGroup n k)
    (a b : BIdx n p o o') :
    (rhoMat (ratBasis p o o' k hoo) g : Matrix _ _ k) a b =
      ellM ((g : Matrix n n k) * slElem k o b.1 *
        ((g⁻¹ : SpecialLinearGroup n k) : Matrix n n k)) a := by
  rw [rhoMat_apply, ratBasis_apply, rho_mkM, ratBasis_repr, coordM_mkM]

/-! #### `ρ` in the basis `b₀` is a polynomial map with coefficients in `F_p` -/

/-- The matrix of coordinate functions over a commutative ring. -/
noncomputable def XmatR (R : Type) [CommRing R] : Matrix n n (MvPolynomial (n × n) R) :=
  Matrix.of fun i j => X (i, j)

variable (p o o') in
/-- The polynomials `ρ(g)_{ab} = ℓ_a(X E_b adj X)` over a commutative ring `R`. -/
noncomputable def ratPolyR (R : Type) [CommRing R] :
    BIdx n p o o' × BIdx n p o o' → MvPolynomial (n × n) R := fun j =>
  ellM ((XmatR R * (slElem R o j.2.1).map C * (XmatR R).adjugate :
    Matrix n n (MvPolynomial (n × n) R))) j.1

variable (p o o' k) in
/-- `F₀`: the polynomial map of `ρ` in the basis `b₀`. -/
noncomputable abbrev ratPoly : PolyMap k (n × n) (BIdx n p o o' × BIdx n p o o') :=
  ratPolyR p o o' k

theorem isPolyRep_ratBasis (hoo : o' ≠ o) :
    IsPolyRep (rhoMat (ratBasis p o o' k hoo)) (ratPoly p o o' k) := by
  intro g
  funext j
  simp only [PolyMap.eval, glPt]
  rw [rhoMat_ratBasis_apply]
  simp only [ratPoly, ratPolyR]
  rw [ellM_map]
  congr 1
  ext x y
  exact eval_conj _ g x y

omit [CharP k p] in
/-- The polynomials over `k` are the images of the polynomials over `ℤ`. -/
theorem ratPoly_eq_map (j : BIdx n p o o' × BIdx n p o o') :
    ratPoly p o o' k j = map (Int.castRingHom k) (ratPolyR p o o' ℤ j) := by
  simp only [ratPoly, ratPolyR]
  rw [ellM_map]
  congr 1
  have hadj := RingHom.map_adjugate (MvPolynomial.map (Int.castRingHom k)) (XmatR (n := n) ℤ)
  simp only [RingHom.mapMatrix_apply] at hadj
  rw [Matrix.map_mul, Matrix.map_mul, hadj]
  have hX : (XmatR ℤ : Matrix n n (MvPolynomial (n × n) ℤ)).map (MvPolynomial.map
      (Int.castRingHom k)) = XmatR k := by
    ext; simp [XmatR]
  have hA : ((slElem ℤ o j.2.1).map C : Matrix n n (MvPolynomial (n × n) ℤ)).map
      (MvPolynomial.map (Int.castRingHom k)) = (slElem k o j.2.1).map C := by
    rw [← slElem_map (Int.castRingHom k) o j.2.1]
    ext; simp
  rw [hX, hA]

/-- **E1 (i), `hFp`.** The coefficients of `F₀` lie in `F_p`. -/
theorem ratPoly_coeff_pow [Fact p.Prime] (j : BIdx n p o o' × BIdx n p o o')
    (m : (n × n) →₀ ℕ) : (ratPoly p o o' k j).coeff m ^ p = (ratPoly p o o' k j).coeff m := by
  rw [ratPoly_eq_map, coeff_map]
  have := map_intCast (frobenius k p) ((ratPolyR p o o' ℤ j).coeff m)
  rwa [frobenius_def] at this

omit [CharP k p] in
/-- Every ring automorphism fixes the coefficients of `F₀`. -/
theorem map_ratPoly (f : k →+* k) (j : BIdx n p o o' × BIdx n p o o') :
    map f (ratPoly p o o' k j) = ratPoly p o o' k j := by
  rw [ratPoly_eq_map, MvPolynomial.map_map,
    RingHom.ext_int (f.comp (Int.castRingHom k)) (Int.castRingHom k)]

omit [CharP k p] in
theorem totalDegree_conj_entry_le (A : Matrix n n k) (x y : n) :
    ((Xmat * A.map C * Xmat.adjugate : Matrix n n (MvPolynomial (n × n) k)) x y).totalDegree ≤
      Fintype.card n := by
  simp only [Matrix.mul_apply]
  refine totalDegree_finsetSum_le fun c _ => (totalDegree_mul _ _).trans ?_
  have h2 := ClosedImageAux.totalDegree_adjugate_le (k := k) c y
  have hpos : 1 ≤ Fintype.card n := Fintype.card_pos_iff.2 ⟨x⟩
  have h1 : (∑ j, (Xmat : Matrix n n (MvPolynomial (n × n) k)) x j *
      A.map C j c).totalDegree ≤ 1 := by
    refine totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans ?_
    simp only [Xmat, of_apply, map_apply, totalDegree_C, totalDegree_X]
    rfl
  omega

omit [CharP k p] in
/-- `mdeg F₀ ≤ N`. -/
theorem mdeg_ratPoly_le : (ratPoly p o o' k).mdeg ≤ Fintype.card n := by
  refine Finset.sup_le fun j _ => ?_
  refine (totalDegree_sub _ _).trans (max_le (totalDegree_conj_entry_le (k := k) _ _ _) ?_)
  split_ifs
  · exact totalDegree_conj_entry_le (k := k) _ _ _
  · simp

/-- **E1 (i), Frobenius compatibility.** `ρ(f(g)) = f(ρ(g))` entrywise in the basis `b₀`, for every
ring endomorphism `f` of `k` (the coefficients of `F₀` are integers). -/
theorem glPt_rhoMat_ratBasis_map (hoo : o' ≠ o) (f : k →+* k) (g : SpecialLinearGroup n k) :
    glPt (rhoMat (ratBasis p o o' k hoo) (SpecialLinearGroup.map f g)) =
      fun q => f (glPt (rhoMat (ratBasis p o o' k hoo) g) q) := by
  rw [← isPolyRep_ratBasis hoo, ← isPolyRep_ratBasis hoo]
  funext q
  simp only [PolyMap.eval]
  rw [← eval_map_comp f (matPt (g : Matrix n n k)) (ratPoly p o o' k q), map_ratPoly]
  rfl

end RationalBasis

/-! ### E1 (ii): the twist `Φ` and `Φ(S) = S` -/

section E1

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n] {o o' : n}

local notation "K" => AlgebraicClosure (ZMod p)

theorem pow_pow_eq_of_dvd {x : K} {d m : ℕ} (hx : x ^ p ^ d = x) (hdm : d ∣ m) :
    x ^ p ^ m = x := by
  obtain ⟨t, rfl⟩ := hdm
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]

/-- The entries of a matrix over `F̄_p` lie in a finite field `F_{p^d}`, `d ≥ 1`. -/
theorem exists_matrix_pow_eq_self {ι : Type} [Finite ι] (P : Matrix ι ι K) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ a b, P a b ^ p ^ d = P a b := by
  have := Fintype.ofFinite ι
  choose d hd0 hd using fun q : ι × ι => Cited.Steinberg.exists_pow_eq_self (p := p) (P q.1 q.2)
  refine ⟨∏ q, d q, Finset.prod_pos fun q _ => hd0 q, fun a b => ?_⟩
  exact pow_pow_eq_of_dvd (hd (a, b)) (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))

theorem rhoMat_val_eq_toMatrix {k ι : Type} [Field k] [Fintype ι] [DecidableEq ι]
    (b : Basis ι k (Model n k)) (g : SpecialLinearGroup n k) :
    (rhoMat b g : Matrix ι ι k) = LinearMap.toMatrix b b (rho g : Module.End k (Model n k)) := by
  ext a c
  rw [rhoMat_apply, LinearMap.toMatrix_apply]

theorem twistPt_glPt {ι : Type} [Fintype ι] [DecidableEq ι] (L : GL ι K) (σ : K ≃+* K)
    (A : GL ι K) :
    twistPt L σ (glPt A) = glPt (L * Cited.Steinberg.mapGLEquiv σ A * L⁻¹) := rfl

/-- **E1 (ii).** Let `F ≤ F̄_p` be a subfield with `x^(p^r) = x` on `F`, and `Γ ≤ SL_N(F̄_p)`
finite, `AdIrred`, with `τ(Γ) ⊆ F` and `|Γ| > C_*^δ`. Let `P` be the matrix, in the
`F_p`-rational basis `b₀`, of the `F`-rational basis `modelBasis` (reindexed). Then
`L = P (P^{(p^r)})⁻¹` and some `s ≥ 1` satisfy `L P^{(p^r)} = P`, `P^{(p^{rs})} = P`;
`Φ(A) = L A^{(p^r)} L⁻¹` fixes `ρ(Γ)` pointwise (in `b₀`), and `Φ(S) = S` for
`S = ρ(SL_N)`. -/
theorem exists_twist_ratBasis (hoo : o' ≠ o) {i j : n} (hij : i ≠ j) (F : Subfield K) {r : ℕ}
    (hFr : ∀ x ∈ F, x ^ p ^ r = x) (Γ : Subgroup (SpecialLinearGroup n K)) [Finite Γ]
    (hΓ : AdIrred (Γ : Set (SpecialLinearGroup n K))) (hτ : ∀ γ ∈ Γ, tau i j γ ∈ F)
    (hcard : Cstar (Fintype.card n) ^ slDim n < Nat.card Γ) :
    ∃ (s : ℕ) (L P : GL (BIdx n p o o') K), 1 ≤ s ∧
      (L : Matrix (BIdx n p o o') (BIdx n p o o') K) *
        (P : Matrix (BIdx n p o o') (BIdx n p o o') K).map (fun x => x ^ p ^ r) = P ∧
      (P : Matrix (BIdx n p o o') (BIdx n p o o') K).map (fun x => x ^ p ^ (r * s)) = P ∧
      (∀ γ ∈ Γ, twistPt L (iterateFrobeniusEquiv K p r)
        (glPt (rhoMat (ratBasis p o o' K hoo) γ)) = glPt (rhoMat (ratBasis p o o' K hoo) γ)) ∧
      twistPt L (iterateFrobeniusEquiv K p r) '' entrySet (rhoMat (ratBasis p o o' K hoo)).range =
        entrySet (rhoMat (ratBasis p o o' K hoo)).range := by
  set b0 := ratBasis p o o' K hoo
  set B0 := modelBasis hij F hΓ hτ
  set B := B0.reindex (B0.indexEquiv b0)
  have hB : ∀ γ ∈ Γ, ∀ a c, (rhoMat B γ : Matrix (BIdx n p o o') (BIdx n p o o') K) a c ∈ F := by
    intro γ hγ a c
    rw [rhoMat_apply, Basis.reindex_apply, Basis.repr_reindex_apply, ← rhoMat_apply]
    exact rhoMat_modelBasis_mem hij F hΓ hτ hγ _ _
  let Pm : GL (BIdx n p o o') K := ⟨b0.toMatrix B, B.toMatrix b0,
    Basis.toMatrix_mul_toMatrix_flip _ _, Basis.toMatrix_mul_toMatrix_flip _ _⟩
  have hconj : ∀ g, rhoMat b0 g = Pm * rhoMat B g * Pm⁻¹ := fun g => by
    refine Units.ext ?_
    simp only [Units.val_mul]
    rw [rhoMat_val_eq_toMatrix, rhoMat_val_eq_toMatrix]
    exact (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b0 B b0 B _).symm
  set σ := iterateFrobeniusEquiv K p r
  have hσ : ∀ x : K, σ x = x ^ p ^ r := fun x => iterateFrobeniusEquiv_def K p r x
  set φ := Cited.Steinberg.mapGLEquiv (n := BIdx n p o o') σ
  let L : GL (BIdx n p o o') K := Pm * (φ Pm)⁻¹
  obtain ⟨d, hd1, hd⟩ := exists_matrix_pow_eq_self (p := p)
    (Pm : Matrix (BIdx n p o o') (BIdx n p o o') K)
  have hn : 2 ≤ Fintype.card n := Fintype.one_lt_card_iff.2 ⟨o', o, hoo⟩
  have hmapσ : (Pm : Matrix (BIdx n p o o') (BIdx n p o o') K).map (fun x => x ^ p ^ r) =
      (φ Pm : Matrix (BIdx n p o o') (BIdx n p o o') K) := by
    ext a c
    simp [φ, hσ]
  have hL : (L : Matrix (BIdx n p o o') (BIdx n p o o') K) *
      (Pm : Matrix (BIdx n p o o') (BIdx n p o o') K).map (fun x => x ^ p ^ r) = Pm := by
    rw [hmapσ, ← Units.val_mul]
    simp [L]
  have hP : (Pm : Matrix (BIdx n p o o') (BIdx n p o o') K).map
      (fun x => x ^ p ^ (r * d)) = Pm := by
    ext a c
    exact pow_pow_eq_of_dvd (hd a c) (dvd_mul_left d r)
  have hfix : ∀ γ ∈ Γ, twistPt L σ (glPt (rhoMat b0 γ)) = glPt (rhoMat b0 γ) := by
    intro γ hγ
    rw [twistPt_glPt]
    congr 1
    have hR : φ (rhoMat B γ) = rhoMat B γ := by
      refine Units.ext ?_
      ext a c
      simp only [φ, Cited.Steinberg.mapGLEquiv_val, Matrix.map_apply, hσ]
      exact hFr _ (hB γ hγ a c)
    rw [hconj, map_mul, map_mul, map_inv, hR]
    simp only [L, φ]
    group
  refine ⟨d, L, Pm, hd1, hL, hP, hfix, ?_⟩
  exact twist_range_eq_of_G3 p hn (isPolyRep_ratBasis hoo) mdeg_ratPoly_le
    (fun j m => ratPoly_coeff_pow j m) r d hd1 L Pm hL hP Γ hΓ hcard hfix

end E1

/-! ### E2: the automorphism `α = ρ̄⁻¹ ∘ Φ ∘ ρ̄` -/

section E2

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {o : n}
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem rhoMat_eq_one_iff (b : Basis ι k (Model n k)) (g : SpecialLinearGroup n k) :
    rhoMat b g = 1 ↔ rho g = 1 := by
  constructor
  · intro h
    refine Units.ext ((LinearMap.toMatrixAlgEquiv b).injective ?_)
    have := congrArg Units.val h
    simpa [rhoMat] using this
  · intro h
    simp [rhoMat, h]

theorem ker_rhoMat (o : n) (b : Basis ι k (Model n k)) :
    (adSL (F := k) o).ker = (rhoMat b).ker := by
  rw [← ker_rho o]
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, rhoMat_eq_one_iff]

variable (o) in
/-- `ρ̄ : PGL_N = Ad(SL_N) ≅ ρ(SL_N)`, induced by `ρ` (same kernel as `Ad`, `ker_rho`). -/
noncomputable def rhoBar (b : Basis ι k (Model n k)) : PGL k o ≃* (rhoMat b).range :=
  (QuotientGroup.quotientKerEquivRange (adSL (F := k) o)).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq (ker_rhoMat o b)).trans
      (QuotientGroup.quotientKerEquivRange (rhoMat b)))

theorem rhoBar_adSL (b : Basis ι k (Model n k)) (g : SpecialLinearGroup n k) :
    rhoBar o b ⟨adSL o g, g, rfl⟩ = ⟨rhoMat b g, g, rfl⟩ := by
  have h : (QuotientGroup.quotientKerEquivRange (adSL (F := k) o)).symm ⟨adSL o g, g, rfl⟩ =
      (g : SpecialLinearGroup n k ⧸ (adSL (F := k) o).ker) := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  change QuotientGroup.quotientKerEquivRange (rhoMat b) (QuotientGroup.quotientMulEquivOfEq
    (ker_rhoMat o b) ((QuotientGroup.quotientKerEquivRange (adSL (F := k) o)).symm
      ⟨adSL o g, g, rfl⟩)) = _
  rw [h, QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

theorem exists_eq_adSL (A : PGL k o) : ∃ g : SpecialLinearGroup n k, A = ⟨adSL o g, g, rfl⟩ := by
  obtain ⟨_, g, rfl⟩ := A
  exact ⟨g, rfl⟩

variable (o) in
/-- `α = ρ̄⁻¹ ∘ Φ ∘ ρ̄`, for an automorphism `Φ` of `GL_ι` with `Φ(ρ(SL_N)) = ρ(SL_N)`. -/
noncomputable def alphaOf (b : Basis ι k (Model n k)) (Φ : GL ι k ≃* GL ι k)
    (hΦ : (rhoMat b).range.map (Φ : GL ι k →* GL ι k) = (rhoMat b).range) :
    PGL k o ≃* PGL k o :=
  (rhoBar o b).trans (((Φ.subgroupMap (rhoMat b).range).trans
    (MulEquiv.subgroupCongr hΦ)).trans (rhoBar o b).symm)

theorem rhoBar_alphaOf (b : Basis ι k (Model n k)) (Φ : GL ι k ≃* GL ι k)
    (hΦ : (rhoMat b).range.map (Φ : GL ι k →* GL ι k) = (rhoMat b).range) (A : PGL k o) :
    (rhoBar o b (alphaOf o b Φ hΦ A) : GL ι k) = Φ (rhoBar o b A) := by
  simp only [alphaOf, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  rfl

theorem rhoBar_alphaOf_iterate (b : Basis ι k (Model n k)) (Φ : GL ι k ≃* GL ι k)
    (hΦ : (rhoMat b).range.map (Φ : GL ι k →* GL ι k) = (rhoMat b).range) (m : ℕ)
    (A : PGL k o) :
    (rhoBar o b ((alphaOf o b Φ hΦ)^[m] A) : GL ι k) = Φ^[m] (rhoBar o b A) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', rhoBar_alphaOf, ih]

/-- `α` fixes `Ad(g)` whenever `Φ` fixes `ρ(g)`. -/
theorem alphaOf_adSL_of_fix (b : Basis ι k (Model n k)) (Φ : GL ι k ≃* GL ι k)
    (hΦ : (rhoMat b).range.map (Φ : GL ι k →* GL ι k) = (rhoMat b).range)
    (g : SpecialLinearGroup n k) (hg : Φ (rhoMat b g) = rhoMat b g) :
    alphaOf o b Φ hΦ ⟨adSL o g, g, rfl⟩ = ⟨adSL o g, g, rfl⟩ := by
  refine (rhoBar o b).injective (Subtype.ext ?_)
  rw [rhoBar_alphaOf, rhoBar_adSL]
  exact hg

end E2


/-! ### E2, polynomiality: `Int(h) ∘ (Fr^e)~ ∘ γ^ε` is given by polynomials -/

section Poly

open Cited.Steinberg LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : Type} [Fintype n] [DecidableEq n] {F : Type} [Field F] [IsAlgClosed F] {o : n}

variable (o) in
/-- The polynomiality clause of `IsSteinberg`: `φ` is given by polynomials in the matrix entries
(in the standard basis of `sl_N`). -/
def IsPolyPGL (φ : PGL F o → PGL F o) : Prop :=
  ∃ f : SlIndex o × SlIndex o → MvPolynomial (SlIndex o × SlIndex o) F, ∀ (g : PGL F o) (a b),
    (φ g).1.val a b = eval (fun c => g.1.val c.1 c.2) (f (a, b))

omit [IsAlgClosed F] in
theorem isPolyPGL_comp {φ ψ : PGL F o → PGL F o} (hφ : IsPolyPGL o φ) (hψ : IsPolyPGL o ψ) :
    IsPolyPGL o (φ ∘ ψ) := by
  obtain ⟨f, hf⟩ := hφ
  obtain ⟨f', hf'⟩ := hψ
  refine ⟨fun ab => bind₁ f' (f ab), fun g a b => ?_⟩
  have e : (fun c : SlIndex o × SlIndex o => (ψ g).1.val c.1 c.2) =
      PolyMap.eval f' (fun c => g.1.val c.1 c.2) := funext fun c => hf' g c.1 c.2
  rw [Function.comp_apply, hf, eval_bind₁', e]

omit [IsAlgClosed F] in
theorem isPolyPGL_id : IsPolyPGL o (id : PGL F o → PGL F o) :=
  ⟨fun ab => X ab, fun g a b => by simp⟩

omit [IsAlgClosed F] in
theorem isPolyPGL_iterate {φ : PGL F o → PGL F o} (hφ : IsPolyPGL o φ) (m : ℕ) :
    IsPolyPGL o φ^[m] := by
  induction m with
  | zero => exact isPolyPGL_id
  | succ m ih =>
    rw [Function.iterate_succ]
    exact isPolyPGL_comp ih hφ

omit [IsAlgClosed F] in
/-- Maps `A ↦ T₁ A T₂` are polynomial (linear). -/
theorem isPolyPGL_of_linear {φ : PGL F o → PGL F o} (T₁ T₂ : Matrix (SlIndex o) (SlIndex o) F)
    (hφ : ∀ g, (φ g).1.val = T₁ * g.1.val * T₂) : IsPolyPGL o φ := by
  refine ⟨fun ab => ∑ d, (∑ c, C (T₁ ab.1 c) * X (c, d)) * C (T₂ d ab.2), fun g a b => ?_⟩
  rw [hφ]
  simp [Matrix.mul_apply, map_sum]

omit [IsAlgClosed F] in
/-- Entrywise `m`-th powers are polynomial. -/
theorem isPolyPGL_of_pow {φ : PGL F o → PGL F o} (m : ℕ)
    (hφ : ∀ g a b, (φ g).1.val a b = g.1.val a b ^ m) : IsPolyPGL o φ :=
  ⟨fun ab => X ab ^ m, fun g a b => by rw [hφ]; simp⟩

theorem coe_conj_val (h : GL n F) (A : PGL F o) :
    (MulAut.conj (toPGL o h) A).1.val = (adGL o h).val * A.1.val * (adGL o h⁻¹).val := by
  simp only [MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv, coe_toPGL, Units.val_mul,
    map_inv]

variable (n F) in
/-- The transpose `𝒯 : Z ↦ Zᵀ` on `sl_N`. -/
def transposeSl : sl n F →ₗ[F] sl n F where
  toFun Z := ⟨Z.valᵀ, mem_sl_iff.2 (by rw [trace_transpose]; exact mem_sl_iff.1 Z.2)⟩
  map_add' Z Z' := Subtype.ext (by simp)
  map_smul' c Z := Subtype.ext (by simp)

omit [IsAlgClosed F] in
/-- `Ad(x^{-T}) = 𝒯 ∘ Ad(x) ∘ 𝒯`, from `x^{-T} Z x^T = (x Zᵀ x⁻¹)ᵀ`. -/
theorem adRep_invTranspose (x : GL n F) :
    adRep n F (invTranspose x) = transposeSl n F ∘ₗ adRep n F x ∘ₗ transposeSl n F := by
  refine LinearMap.ext fun Z => Subtype.ext ?_
  change (invTranspose x).val * Z.val * ((invTranspose x)⁻¹).val =
    (x.val * Z.valᵀ * (x⁻¹).val)ᵀ
  rw [invTranspose_val, invTranspose_inv_val, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]

/-- `γ(A) = 𝒯 A 𝒯` in the standard basis of `sl_N`. -/
theorem coe_gammaPGL_val (A : PGL F o) :
    (gammaPGL o A).1.val =
      LinearMap.toMatrix (slBasis (F := F) o) (slBasis o) (transposeSl n F) * A.1.val *
        LinearMap.toMatrix (slBasis (F := F) o) (slBasis o) (transposeSl n F) := by
  obtain ⟨x, rfl⟩ := toPGL_surjective o A
  rw [gammaPGL_toPGL, coe_toPGL, coe_toPGL, coe_adGL, coe_adGL, ← toMatrix_adRep (F := F) o,
    ← toMatrix_adRep (F := F) o, adRep_invTranspose]
  set B := slBasis (F := F) o
  rw [LinearMap.toMatrix_comp B B B, LinearMap.toMatrix_comp B B B, Matrix.mul_assoc]

/-- **E2, polynomiality.** `Int(toPGL h) ∘ (Fr^e)~ ∘ γ^ε` is given by polynomials in the entries
(conjugation by `Ad h` and `𝒯` are linear, `(Fr^e)~` is entrywise `p^e`-th powering). -/
theorem isPolyPGL_decomp {p : ℕ} [Fact p.Prime] [CharP F p] (h : GL n F) (e ε : ℕ) :
    IsPolyPGL o ⇑(MulAut.conj (toPGL o h) * pglMapEquiv o (iterateFrobeniusEquiv F p e) *
      gammaPGL o ^ ε : MulAut (PGL F o)) := by
  have hfun : ⇑(MulAut.conj (toPGL o h) * pglMapEquiv o (iterateFrobeniusEquiv F p e) *
      gammaPGL o ^ ε : MulAut (PGL F o)) = ⇑(MulAut.conj (toPGL o h)) ∘
        ⇑(pglMapEquiv o (iterateFrobeniusEquiv F p e)) ∘ (⇑(gammaPGL (F := F) o))^[ε] := by
    funext A
    simp only [MulAut.mul_apply, Function.comp_apply, mulAut_pow_apply]
  rw [hfun]
  refine isPolyPGL_comp (isPolyPGL_of_linear _ _ fun g => coe_conj_val h g)
    (isPolyPGL_comp (isPolyPGL_of_pow (p ^ e) fun g a b => ?_)
      (isPolyPGL_iterate (isPolyPGL_of_linear _ _ fun g => coe_gammaPGL_val g) ε))
  rw [coe_pglMapEquiv_val, Matrix.map_apply, iterateFrobeniusEquiv_def]

end Poly


/-! ### E2: assembly -/

section Main

open Cited.Steinberg

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n] {o o' : n}

local notation "K" => AlgebraicClosure (ZMod p)

/-- `ρ̄` commutes with entrywise field automorphisms, since `b₀` is `F_p`-rational. -/
theorem rhoBar_pglMapEquiv (hoo : o' ≠ o) (f : K ≃+* K) (A : PGL K o) :
    (rhoBar o (ratBasis p o o' K hoo) (pglMapEquiv o f A) : GL (BIdx n p o o') K) =
      mapGLEquiv f (rhoBar o (ratBasis p o o' K hoo) A : GL (BIdx n p o o') K) := by
  obtain ⟨g, rfl⟩ := exists_eq_adSL A
  have e : pglMapEquiv o f ⟨adSL o g, g, rfl⟩ =
      ⟨adSL o (SpecialLinearGroup.map (f : K →+* K) g), _, rfl⟩ := by
    have e1 : (⟨adSL o g, g, rfl⟩ : PGL K o) = toPGL o (SpecialLinearGroup.toGL g) := rfl
    rw [e1, pglMapEquiv_toPGL]
    refine Subtype.ext ?_
    rw [coe_toPGL]
    exact congrArg (adGL o) (Units.ext rfl)
  rw [e, rhoBar_adSL, rhoBar_adSL]
  refine Units.ext (Matrix.ext fun a b => ?_)
  have := congrFun (glPt_rhoMat_ratBasis_map hoo (f : K →+* K) g) (a, b)
  simpa [glPt] using this

theorem iterateFrobeniusEquiv_mul_iterate (r s : ℕ) (x : K) :
    iterateFrobeniusEquiv K p (r * s) x = (iterateFrobeniusEquiv K p r)^[s] x := by
  simp only [iterateFrobeniusEquiv_def]
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', ← ih, iterateFrobeniusEquiv_def, ← pow_mul, ← pow_add,
      Nat.mul_succ]

/-- **E1 + E2.** Let `N ≥ 3`, `o' ≠ o`, `F ≤ F̄_p` a subfield with `x^(p^r) = x` on `F`
(`r ≥ 1`), and `Γ ≤ SL_N(F̄_p)` finite, `AdIrred`, with `τ(Γ) ⊆ F` and `|Γ| > C_*^δ`. Then
there are `L ∈ GL(M)` (in the basis `b₀`), `s ≥ 1` and an automorphism `α` of `PGL_N(F̄_p)` with
* `α = ρ̄⁻¹ ∘ Φ ∘ ρ̄`, `Φ(B) = L B^{(p^r)} L⁻¹`;
* `α^[s] = (Fr^{rs})~`;
* `α` is a Steinberg endomorphism (`IsSteinberg`, with `(m, a) = (s, rs)`);
* `Ad Γ ≤ Fix α`. -/
theorem exists_alpha_isSteinberg (hn : 3 ≤ Fintype.card n) (hoo : o' ≠ o) {i j : n}
    (hij : i ≠ j) (F : Subfield K) {r : ℕ} (hr : 1 ≤ r) (hFr : ∀ x ∈ F, x ^ p ^ r = x)
    (Γ : Subgroup (SpecialLinearGroup n K)) [Finite Γ]
    (hΓ : AdIrred (Γ : Set (SpecialLinearGroup n K))) (hτ : ∀ γ ∈ Γ, tau i j γ ∈ F)
    (hcard : Cstar (Fintype.card n) ^ slDim n < Nat.card Γ) :
    ∃ (α : PGL K o ≃* PGL K o) (L : GL (BIdx n p o o') K) (s : ℕ), 1 ≤ s ∧
      (∀ A, (rhoBar o (ratBasis p o o' K hoo) (α A) : GL (BIdx n p o o') K) =
        L * mapGLEquiv (iterateFrobeniusEquiv K p r)
          (rhoBar o (ratBasis p o o' K hoo) A : GL (BIdx n p o o') K) * L⁻¹) ∧
      (∀ A, α^[s] A = pglMapEquiv o (iterateFrobeniusEquiv K p (r * s)) A) ∧
      IsSteinberg p o (α : PGL K o →* PGL K o) ∧
      Γ.map (adSL o) ≤ fixedPGL o (α : PGL K o →* PGL K o) := by
  obtain ⟨s, L, P, hs, hL, hP, hfix, hS⟩ := exists_twist_ratBasis hoo hij F hFr Γ hΓ hτ hcard
  set b0 := ratBasis p o o' K hoo
  set σ := iterateFrobeniusEquiv K p r
  set τ := iterateFrobeniusEquiv K p (r * s)
  let ΦG : GL (BIdx n p o o') K ≃* GL (BIdx n p o o') K :=
    (mapGLEquiv σ).trans (MulAut.conj L)
  have hΦ : ∀ B, ΦG B = L * mapGLEquiv σ B * L⁻¹ := fun B => rfl
  have hinj : Function.Injective (glPt : GL (BIdx n p o o') K → _) := fun x y h =>
    Units.ext (Matrix.ext fun a b => congrFun h (a, b))
  have hglPt : ∀ B, glPt (ΦG B) = twistPt L σ (glPt B) := fun B => by
    rw [hΦ, twistPt_glPt]
  have hrange : (rhoMat b0).range.map (ΦG : GL (BIdx n p o o') K →* GL (BIdx n p o o') K) =
      (rhoMat b0).range := by
    apply SetLike.coe_injective
    rw [Subgroup.coe_map]
    apply Set.image_injective.2 hinj
    rw [← Set.image_comp]
    have e : glPt ∘ ⇑(ΦG : GL (BIdx n p o o') K →* GL (BIdx n p o o') K) =
        twistPt L σ ∘ glPt := funext fun B => hglPt B
    rw [e, Set.image_comp]
    exact hS
  set α := alphaOf o b0 ΦG hrange
  have hspec : ∀ A, (rhoBar o b0 (α A) : GL (BIdx n p o o') K) =
      L * mapGLEquiv σ (rhoBar o b0 A : GL (BIdx n p o o') K) * L⁻¹ := fun A => by
    rw [rhoBar_alphaOf, hΦ]
  -- `Φ^s = Fr^{rs}` entrywise
  have hL' : (L : Matrix (BIdx n p o o') (BIdx n p o o') K) *
      (P : Matrix (BIdx n p o o') (BIdx n p o o') K).map σ = P := by
    convert hL using 3
    funext x
    exact iterateFrobeniusEquiv_def K p r x
  have hP' : (P : Matrix (BIdx n p o o') (BIdx n p o o') K).map τ = P := by
    convert hP using 2
    funext x
    exact iterateFrobeniusEquiv_def K p (r * s) x
  have hΦiter : ∀ B, ΦG^[s] B = mapGLEquiv τ B := fun B => by
    have h1 : ∀ m, (ΦG^[m] B).val = (twistMat L σ)^[m] B.val := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
        rfl
    refine Units.ext ?_
    rw [h1, twistMat_iterate L P σ τ hL' (iterateFrobeniusEquiv_mul_iterate r s) hP']
    rfl
  have hit : ∀ A, α^[s] A = pglMapEquiv o τ A := fun A => by
    refine (rhoBar o b0).injective (Subtype.ext ?_)
    rw [rhoBar_alphaOf_iterate, rhoBar_pglMapEquiv, hΦiter]
  have hfixα : Γ.map (adSL o) ≤ fixedPGL o (α : PGL K o →* PGL K o) := by
    rintro _ ⟨γ, hγ, rfl⟩
    refine (mem_fixedPGL o).2 ⟨⟨γ, rfl⟩, ?_⟩
    refine alphaOf_adSL_of_fix b0 ΦG hrange γ (hinj ?_)
    rw [hglPt]
    exact hfix γ hγ
  refine ⟨α, L, s, hs, hspec, hit, ⟨?_, s, r * s, hs, Nat.mul_pos hr hs, fun g a b => ?_⟩, hfixα⟩
  · obtain ⟨h, f, ε, hdec⟩ := autClassification p n o hn α
    obtain ⟨-, -, hf⟩ := frobenius_twist_of_iterate hn hs hit hdec
    obtain ⟨f', hf'⟩ := isPolyPGL_decomp (o := o) (p := p) h ((r * s) / s) ε
    refine ⟨f', fun g a b => ?_⟩
    change (α g).1.val a b = _
    rw [hdec g, hf]
    exact hf' g a b
  · change (α^[s] g).1.val a b = _
    rw [hit, coe_pglMapEquiv_val, Matrix.map_apply, iterateFrobeniusEquiv_def]

end Main

end Cited.BajpaiDona
