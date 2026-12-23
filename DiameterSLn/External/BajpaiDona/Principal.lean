import DiameterSLn.External.BoundedRank.AlgebraicGeometry.SLIrredDim
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.LinearSection
import DiameterSLn.External.BoundedRankPrime.TorusBound

/-!
# Bajpai–Dona, type A: principal opens, tori, `GL_n`, block groups, affine subspaces

Vocabulary: the varieties of `External/BoundedRank/DimEst/VarDefs.lean` (`IsIrreducibleVariety`,
`vdim`, `varietyDegree`, `SLvar`, `toMat`, `matPt`, `PolyMap`), over an algebraically closed `K`.

## Interface (for G2, L7)

* (1) `principalVar a = {(x, s) : a(x) s = 1} ⊆ 𝔸^{Option ι}` (`none` is `s`):
  `isIrreducibleVariety_principalVar (ha : a ≠ 0)`, `vdim_principalVar : vdim = |ι|`.
* (c) affine subspaces `E` (nonempty): `isZariskiClosed_affineSubspace`,
  `isIrreducibleVariety_affineSubspace`, `vdim_affineSubspace : vdim E = finrank E.direction`,
  `varietyDegree_affineSubspace : varietyDegree E = 1`.
* (b) `GLvar n K = principalVar det`: `isIrreducibleVariety_GLvar`, `vdim_GLvar = N²`.
  For `blk : n → β` (the partition `Λ` of `n` into the fibres of `blk`) and `c` with
  `IsUnit c.det`, `blockGroup blk c = {x ∈ SL_N : c⁻¹ x c block diagonal} = c S(∏ GL_{n_b}) c⁻¹`:
  `isZariskiClosed_blockGroup`, `isIrreducibleVariety_blockGroup`,
  `vdim_blockGroup : vdim = |BlkPos blk| - 1` with `card_blkPos : |BlkPos blk| = ∑_b n_b²`,
  `varietyDegree_blockGroup_le : ≤ N` (`1 ≤ N`),
  `blockGroup_eq` (it is `SLvar ∩ linear subspace`).
* (a) `torusVar c = blockGroup id c = c T c⁻¹`, `diagTorus n K = torusVar 1 = T`:
  `isIrreducibleVariety_torusVar`, `vdim_torusVar : vdim = N - 1`, `varietyDegree_torusVar_le`.
  (`torusVar b = BDH21.subtorus b a a` for any `a`.)
-/

open MvPolynomial Matrix BDH BDH.StarAux

namespace Cited.BajpaiDona

/-! ### General facts -/

section General

variable {K : Type} [Field K] {ι κ : Type}

/-- Affine space is irreducible. -/
theorem isIrreducibleVariety_univ_affine [Infinite K] :
    IsIrreducibleVariety (Set.univ : Set (ι → K)) :=
  ⟨isZariskiClosed_univ, by rw [vanishingIdeal_univ_eq_bot]; exact Ideal.isPrime_bot⟩

/-- If `X` lies in the image of a closed `Y` under a polynomial map, then `dim X ≤ dim Y`. -/
theorem vdim_le_of_subset_image [IsAlgClosed K] [Finite ι] [Finite κ] {X : Set (ι → K)}
    {Y : Set (κ → K)} (hY : IsZariskiClosed Y) (f : PolyMap K κ ι) (h : X ⊆ f.eval '' Y) :
    vdim X ≤ vdim Y :=
  (vdim_mono h).trans ((vdim_zcl (f.eval '' Y)).symm.le.trans (vdim_zcl_image_le' hY f))

/-- An irreducible hypersurface `{P = 0} ≠ 𝔸^ι` has dimension `|ι| - 1` (Krull). -/
theorem vdim_zeroSet_of_irred [IsAlgClosed K] [Fintype ι] (P : MvPolynomial ι K)
    (hP : IsIrreducibleVariety (zeroSet P)) (hne : zeroSet P ≠ Set.univ) :
    vdim (zeroSet P) = ((Fintype.card ι - 1 : ℕ) : WithBot ℕ∞) := by
  have hU := isIrreducibleVariety_univ_affine (K := K) (ι := ι)
  have hlt := vdim_lt_of_ssubset hU (isZariskiClosed_zeroSet P) (Set.subset_univ _) hne
  have hC : IsIrredComponent (zeroSet P) (Set.univ ∩ zeroSet P) := by
    rw [Set.univ_inter]
    exact ⟨hP, subset_rfl, fun C' _ h1 h2 => subset_antisymm h2 h1⟩
  have hle := vdim_le_vdim_add_one_of_isIrredComponent_inter_zeroSet hU _ hC
  obtain ⟨d, -, hd⟩ := exists_vdim_eq_nat (IsIrreducibleVariety.nonempty hP)
  rw [vdim_univ, hd] at hlt hle
  rw [hd]
  have h1 : d < Fintype.card ι := by exact_mod_cast hlt
  have h2 : Fintype.card ι ≤ d + 1 := by exact_mod_cast hle
  congr 1
  omega

end General

section DistinctProd

variable {K : Type} [Field K] {n : Type} [Fintype n]

/-- There are `N` distinct elements of `K` with product `1`. -/
theorem exists_injective_prod_eq_one [IsAlgClosed K] :
    ∃ lam : n → K, Function.Injective lam ∧ ∏ i, lam i = 1 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨isEmptyElim, fun a => isEmptyElim a, by simp⟩
  have hinf : ({0}ᶜ : Set K).Infinite := (Set.finite_singleton (0 : K)).infinite_compl
  let e := hinf.natEmbedding
  let x : n → K := fun i => (e (Fintype.equivFin n i)).1
  have hx0 : ∀ i, x i ≠ 0 := fun i => (e (Fintype.equivFin n i)).2
  have hxinj : Function.Injective x := fun i j h =>
    (Fintype.equivFin n).injective (Fin.val_injective (e.injective (Subtype.ext h)))
  have hP : ∏ i, x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hx0 i
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (∏ i, x i)⁻¹ (Fintype.card_pos (α := n))
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow (Fintype.card_pos (α := n)).ne'] at hs
    exact inv_ne_zero hP hs.symm
  refine ⟨fun i => s * x i, fun i j h => hxinj (mul_left_cancel₀ hs0 h), ?_⟩
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hs, inv_mul_cancel₀ hP]

end DistinctProd

/-! ### G1: the principal open `X_a = {a(x) s = 1}` -/

section Principal

variable {K : Type} [Field K] {ι : Type}

/-- **`X_a = {(x, s) : a(x) s = 1} ⊆ 𝔸^ι × 𝔸^1`**, with coordinates `Option ι`: `z (some i)` is
`x_i` and `z none` is `s`. -/
def principalVar (a : MvPolynomial ι K) : Set (Option ι → K) :=
  {z | eval (fun i => z (some i)) a * z none = 1}

/-- The equation `a s - 1` of `X_a`. -/
noncomputable def principalPoly (a : MvPolynomial ι K) : MvPolynomial (Option ι) K :=
  rename some a * X none - 1

theorem principalVar_eq_zeroSet (a : MvPolynomial ι K) :
    principalVar a = zeroSet (principalPoly a) := by
  ext z
  simp only [principalVar, zeroSet, principalPoly, Set.mem_ofPred_eq, map_sub, map_mul, map_one,
    eval_rename, eval_X, sub_eq_zero]
  rfl

theorem isZariskiClosed_principalVar (a : MvPolynomial ι K) :
    IsZariskiClosed (principalVar a) := by
  rw [principalVar_eq_zeroSet]
  exact isZariskiClosed_zeroSet _

/-- The point `(x, 1/a(x))`. -/
noncomputable def extPt (a : MvPolynomial ι K) (x : ι → K) : Option ι → K :=
  fun o => Option.elim o (eval x a)⁻¹ x

theorem extPt_mem (a : MvPolynomial ι K) {x : ι → K} (hx : eval x a ≠ 0) :
    extPt a x ∈ principalVar a := by
  change eval (fun i => x i) a * (eval x a)⁻¹ = 1
  exact mul_inv_cancel₀ hx

theorem eq_extPt_of_mem {a : MvPolynomial ι K} {z : Option ι → K} (hz : z ∈ principalVar a) :
    eval (fun i => z (some i)) a ≠ 0 ∧ z = extPt a (fun i => z (some i)) := by
  have hz' : eval (fun i => z (some i)) a * z none = 1 := hz
  have h0 : eval (fun i => z (some i)) a ≠ 0 := left_ne_zero_of_mul_eq_one hz'
  refine ⟨h0, funext fun o => ?_⟩
  cases o with
  | none => exact (eq_inv_of_mul_eq_one_right hz')
  | some i => rfl

/-- Clearing denominators: `a(x)^M f(x, 1/a(x))` is a polynomial in `x`. -/
theorem exists_clear_principal (a : MvPolynomial ι K) (f : MvPolynomial (Option ι) K) :
    ∃ (M : ℕ) (F : MvPolynomial ι K), ∀ x, eval x a ≠ 0 →
      eval x a ^ M * eval (extPt a x) f = eval x F := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0, C c, fun x _ => by simp⟩
  | add f g hf hg =>
    obtain ⟨M, F, hF⟩ := hf
    obtain ⟨M', G, hG⟩ := hg
    refine ⟨M + M', a ^ M' * F + a ^ M * G, fun x hx => ?_⟩
    simp only [map_add, map_mul, map_pow, ← hF x hx, ← hG x hx]
    ring
  | mul_X f o hf =>
    obtain ⟨M, F, hF⟩ := hf
    cases o with
    | none =>
      refine ⟨M + 1, F, fun x hx => ?_⟩
      rw [← hF x hx, map_mul, eval_X]
      change _ * (_ * (eval x a)⁻¹) = _
      field_simp
      ring
    | some i =>
      refine ⟨M, F * X i, fun x hx => ?_⟩
      rw [map_mul, map_mul, eval_X, eval_X, ← hF x hx]
      change _ * (_ * x i) = _
      ring

theorem mem_vanishingIdeal_principalVar {a : MvPolynomial ι K} {f : MvPolynomial (Option ι) K} :
    f ∈ vanishingIdeal K (principalVar a) ↔ ∀ x, eval x a ≠ 0 → eval (extPt a x) f = 0 := by
  rw [mem_vanishingIdeal']
  refine ⟨fun h x hx => h _ (extPt_mem a hx), fun h z hz => ?_⟩
  obtain ⟨h0, hz'⟩ := eq_extPt_of_mem hz
  rw [hz']
  exact h _ h0

/-- The ideal of `X_a` is prime (`k[x][s]/(as - 1) = k[x][1/a]` is a domain). -/
theorem isPrime_vanishingIdeal_principalVar [Infinite K] {a : MvPolynomial ι K} (ha : a ≠ 0) :
    (vanishingIdeal K (principalVar a)).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro h
    have h1 : (1 : MvPolynomial (Option ι) K) ∈ vanishingIdeal K (principalVar a) :=
      h ▸ Submodule.mem_top
    obtain ⟨x, hx⟩ : ∃ x, eval x a ≠ 0 := by
      by_contra hc
      push Not at hc
      exact ha (MvPolynomial.funext fun x => by simp [hc x])
    simpa using mem_vanishingIdeal_principalVar.1 h1 x hx
  · intro f g hfg
    rw [mem_vanishingIdeal_principalVar] at hfg
    simp only [mem_vanishingIdeal_principalVar]
    obtain ⟨M, F, hF⟩ := exists_clear_principal a f
    obtain ⟨M', G, hG⟩ := exists_clear_principal a g
    have h0 : a * (F * G) = 0 := MvPolynomial.funext fun x => by
      by_cases hx : eval x a = 0
      · simp [hx]
      · have := hfg x hx
        rw [map_mul] at this
        simp only [map_mul, map_zero, ← hF x hx, ← hG x hx]
        rw [show eval x a * (eval x a ^ M * eval (extPt a x) f *
            (eval x a ^ M' * eval (extPt a x) g)) = eval x a * eval x a ^ M * eval x a ^ M' *
            (eval (extPt a x) f * eval (extPt a x) g) by ring, this, mul_zero]
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h ha
    rcases mul_eq_zero.1 h with h | h
    · left
      intro x hx
      have := hF x hx
      rw [h, map_zero] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hx)
    · right
      intro x hx
      have := hG x hx
      rw [h, map_zero] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hx)

/-- **G1, (1): irreducibility.** For `a ≠ 0`, `X_a` is an irreducible variety. -/
theorem isIrreducibleVariety_principalVar [Infinite K] {a : MvPolynomial ι K} (ha : a ≠ 0) :
    IsIrreducibleVariety (principalVar a) :=
  ⟨isZariskiClosed_principalVar a, isPrime_vanishingIdeal_principalVar ha⟩

theorem principalVar_ne_univ (a : MvPolynomial ι K) : principalVar a ≠ Set.univ := by
  intro h
  have h0 : (0 : Option ι → K) ∈ principalVar a := h ▸ Set.mem_univ _
  have : eval (fun i => (0 : Option ι → K) (some i)) a * (0 : Option ι → K) none = 1 := h0
  simp at this

/-- **G1, (1): dimension.** For `a ≠ 0`, `dim X_a = r = |ι|`. -/
theorem vdim_principalVar [IsAlgClosed K] [Fintype ι] {a : MvPolynomial ι K} (ha : a ≠ 0) :
    vdim (principalVar a) = (Fintype.card ι : WithBot ℕ∞) := by
  have h := vdim_zeroSet_of_irred (principalPoly a)
    (principalVar_eq_zeroSet a ▸ isIrreducibleVariety_principalVar ha)
    (principalVar_eq_zeroSet a ▸ principalVar_ne_univ a)
  rw [principalVar_eq_zeroSet, h, Fintype.card_option, Nat.add_sub_cancel]

end Principal


/-! ### G1 (c): affine-linear subspaces -/

section Affine

open Module

set_option linter.unusedFintypeInType false

variable {K : Type} [Field K] {ι κ : Type} [Fintype ι]

open Classical in
/-- An affine-linear map `x ↦ v + L x` as a polynomial map (of degree `≤ 1`). -/
noncomputable def affinePM (L : (ι → K) →ₗ[K] (κ → K)) (v : κ → K) : PolyMap K ι κ :=
  fun k => C (v k) + ∑ j, C (L (fun j' => if j = j' then 1 else 0) k) * X j

open Classical in
theorem affinePM_eval (L : (ι → K) →ₗ[K] (κ → K)) (v : κ → K) (x : ι → K) :
    (affinePM L v).eval x = v + L x := by
  funext k
  rw [LinearMap.pi_apply_eq_sum_univ L x]
  simp [PolyMap.eval, affinePM, Finset.sum_apply, mul_comm]

/-- Affine subspaces are Zariski closed. -/
theorem isZariskiClosed_affineSubspace (E : AffineSubspace K (ι → K)) :
    IsZariskiClosed (E : Set (ι → K)) := by
  rcases (E : Set (ι → K)).eq_empty_or_nonempty with he | hne
  · rw [he]; exact isZariskiClosed_empty
  have hle : finrank K E.direction ≤ Fintype.card ι := by
    simpa [finrank_fintype_fun_eq_card] using Submodule.finrank_le E.direction
  obtain ⟨M, b, -, hEq⟩ := exists_esol_of_affineSubspace
    (r := Fintype.card ι - finrank K E.direction) E hne (Nat.sub_le _ _) (by omega)
  rw [hEq]
  exact isZariskiClosed_Esol M b

/-- A nonempty affine subspace `E` of dimension `r` is the image of `𝔸^r` under an affine map
`φ`, and `𝔸^r` is the image of `E` under an affine map `ψ`. -/
private theorem exists_param (E : AffineSubspace K (ι → K)) (hne : (E : Set (ι → K)).Nonempty) :
    ∃ (φ : PolyMap K (Fin (finrank K E.direction)) ι)
      (ψ : PolyMap K ι (Fin (finrank K E.direction))),
      φ.eval '' Set.univ = E ∧ Set.univ ⊆ ψ.eval '' E := by
  obtain ⟨x₀, hx₀⟩ := hne
  set D := E.direction
  let b := Module.finBasis K D
  let L₁ : (Fin (finrank K D) → K) →ₗ[K] (ι → K) := D.subtype ∘ₗ b.equivFun.symm.toLinearMap
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective D.subtype (Submodule.ker_subtype D)
  let L₂ : (ι → K) →ₗ[K] (Fin (finrank K D) → K) := b.equivFun.toLinearMap ∘ₗ g
  have hL : ∀ t, L₂ (L₁ t) = t := fun t => by
    have : g (D.subtype (b.equivFun.symm t)) = b.equivFun.symm t := by
      rw [← LinearMap.comp_apply, hg, LinearMap.id_apply]
    simp only [L₁, L₂, LinearMap.comp_apply, LinearEquiv.coe_coe, this,
      LinearEquiv.apply_symm_apply]
  refine ⟨affinePM L₁ x₀, affinePM L₂ (-L₂ x₀), ?_, ?_⟩
  · ext y
    simp only [Set.image_univ, Set.mem_range, affinePM_eval, SetLike.mem_coe]
    constructor
    · rintro ⟨t, rfl⟩
      have hv : L₁ t ∈ D := (b.equivFun.symm t).2
      have := AffineSubspace.vadd_mem_of_mem_direction hv hx₀
      rwa [vadd_eq_add, add_comm] at this
    · intro hy
      have hv : y - x₀ ∈ D := AffineSubspace.vsub_mem_direction hy hx₀
      refine ⟨b.equivFun ⟨y - x₀, hv⟩, ?_⟩
      simp only [L₁, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
        Submodule.subtype_apply]
      abel
  · intro t _
    refine ⟨x₀ + L₁ t, ?_, ?_⟩
    · have hv : L₁ t ∈ D := (b.equivFun.symm t).2
      have := AffineSubspace.vadd_mem_of_mem_direction hv hx₀
      rwa [vadd_eq_add, add_comm] at this
    · rw [affinePM_eval, map_add, hL]
      abel

variable [IsAlgClosed K]

/-- **G1 (c).** A nonempty affine subspace is an irreducible variety. -/
theorem isIrreducibleVariety_affineSubspace (E : AffineSubspace K (ι → K))
    (hne : (E : Set (ι → K)).Nonempty) : IsIrreducibleVariety (E : Set (ι → K)) := by
  obtain ⟨φ, -, hφ, -⟩ := exists_param E hne
  have h := isIrreducibleVariety_zcl_image
    (isIrreducibleVariety_univ_affine (K := K) (ι := Fin (finrank K E.direction))) φ
  rwa [hφ, zcl_eq_of_closed (isZariskiClosed_affineSubspace E)] at h

/-- **G1 (c).** A nonempty affine subspace of dimension `r` has `vdim = r`. -/
theorem vdim_affineSubspace (E : AffineSubspace K (ι → K)) (hne : (E : Set (ι → K)).Nonempty) :
    vdim (E : Set (ι → K)) = (finrank K E.direction : WithBot ℕ∞) := by
  obtain ⟨φ, ψ, hφ, hψ⟩ := exists_param E hne
  have hU := vdim_univ (K := K) (ι := Fin (finrank K E.direction))
  rw [Fintype.card_fin] at hU
  refine le_antisymm ?_ ?_
  · rw [← hU]
    exact vdim_le_of_subset_image isZariskiClosed_univ φ hφ.symm.le
  · rw [← hU]
    exact vdim_le_of_subset_image (isZariskiClosed_affineSubspace E) ψ hψ

/-- **G1 (c).** A nonempty affine subspace has degree `1`. -/
theorem varietyDegree_affineSubspace (E : AffineSubspace K (ι → K))
    (hne : (E : Set (ι → K)).Nonempty) : varietyDegree (E : Set (ι → K)) = 1 := by
  refine le_antisymm ?_ (one_le_varietyDegree (isZariskiClosed_affineSubspace E) hne)
  have h := varietyDegree_inter_affineSubspace_le
    (isZariskiClosed_univ (K := K) (ι := ι)) E
  rwa [Set.univ_inter, varietyDegree_univ] at h

end Affine

/-! ### G1 (b): `GL_n`, and the block groups `G_Λ = c S(∏ GL_{n_b}) c⁻¹` -/

section Block

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {K : Type} [Field K] {n β : Type} [Fintype n] [DecidableEq n] [DecidableEq β]

theorem eval_det_Xmat (x : n × n → K) :
    eval x (Xmat : Matrix n n (MvPolynomial (n × n) K)).det = (toMat x).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Xmat_map]

theorem det_Xmat_ne_zero : (Xmat : Matrix n n (MvPolynomial (n × n) K)).det ≠ 0 := by
  intro h
  have := eval_det_Xmat (K := K) (matPt (1 : Matrix n n K))
  rw [h, map_zero, toMat_matPt, det_one] at this
  exact zero_ne_one this

/-- **`GL_n ≅ X_det`**: the pairs `(x, s)` with `det(x) s = 1`, in `𝔸^{n×n} × 𝔸^1`. -/
def GLvar (n K : Type) [Fintype n] [DecidableEq n] [Field K] : Set (Option (n × n) → K) :=
  principalVar (Xmat : Matrix n n (MvPolynomial (n × n) K)).det

/-- **G1 (b).** `GL_n` is irreducible. -/
theorem isIrreducibleVariety_GLvar [Infinite K] : IsIrreducibleVariety (GLvar n K) :=
  isIrreducibleVariety_principalVar det_Xmat_ne_zero

/-- `dim GL_n = n²`. -/
theorem vdim_GLvar [IsAlgClosed K] :
    vdim (GLvar n K) = ((Fintype.card n ^ 2 : ℕ) : WithBot ℕ∞) := by
  rw [GLvar, vdim_principalVar det_Xmat_ne_zero, Fintype.card_prod, sq]

variable (blk : n → β)

/-- The positions `(i, j)` inside the diagonal blocks of the partition `{blk⁻¹(b)}` of `n`. -/
abbrev BlkPos := {p : n × n // blk p.1 = blk p.2}

/-- **The block group** `G_Λ = c · S(∏_b GL_{n_b}) · c⁻¹ ⊆ SL_N`, for the partition of `n` into
the fibres of `blk` and a matrix `c` (invertible in the uses): the `x ∈ SL_N` such that
`c⁻¹ x c` is block diagonal. -/
def blockGroup (c : Matrix n n K) : Set (n × n → K) :=
  {x | x ∈ SLvar n K ∧ ∀ i j, blk i ≠ blk j → (c⁻¹ * toMat x * c) i j = 0}

/-- The conjugate `c T c⁻¹` of the diagonal torus `T ⊆ SL_N` (the partition into points). -/
abbrev torusVar (c : Matrix n n K) : Set (n × n → K) := blockGroup (id : n → n) c

/-- The diagonal torus `T ⊆ SL_N`. -/
abbrev diagTorus (n K : Type) [Fintype n] [DecidableEq n] [Field K] : Set (n × n → K) :=
  torusVar (1 : Matrix n n K)

/-- The linear subspace `c · {block diagonal} · c⁻¹` of `Mat_N`. -/
def blkLin (c : Matrix n n K) : Submodule K (n × n → K) where
  carrier := {x | ∀ i j, blk i ≠ blk j → (c⁻¹ * toMat x * c) i j = 0}
  add_mem' {x y} hx hy i j h := by
    have : toMat (x + y) = toMat x + toMat y := by ext; rfl
    rw [this, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, hx i j h, hy i j h, add_zero]
  zero_mem' i j _ := by
    have : toMat (0 : n × n → K) = 0 := by ext; rfl
    simp [this]
  smul_mem' r x hx i j h := by
    have : toMat (r • x) = r • toMat x := by ext; rfl
    rw [this, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, hx i j h, smul_zero]

theorem blockGroup_eq (c : Matrix n n K) :
    blockGroup blk c = SLvar n K ∩ ((blkLin blk c).toAffineSubspace : Set (n × n → K)) := by
  ext x
  change _ ↔ x ∈ SLvar n K ∧ x ∈ (blkLin blk c).toAffineSubspace
  rw [Submodule.mem_toAffineSubspace]
  rfl

theorem isZariskiClosed_blockGroup (c : Matrix n n K) : IsZariskiClosed (blockGroup blk c) := by
  rw [blockGroup_eq]
  exact isZariskiClosed_inter isZariskiClosed_SLvar (isZariskiClosed_affineSubspace _)

/-- **G1 (b), degree.** `deg G_Λ ≤ N`: `G_Λ` is a linear section of `SL_N`. -/
theorem varietyDegree_blockGroup_le [IsAlgClosed K] (hn : 1 ≤ Fintype.card n)
    (c : Matrix n n K) : varietyDegree (blockGroup blk c) ≤ Fintype.card n := by
  rw [blockGroup_eq]
  exact (varietyDegree_inter_affineSubspace_le isZariskiClosed_SLvar _).trans
    (BDH21.TorusBoundAux.varietyDegree_SLvar_le hn)

/-! #### The model `S(∏ GL_{n_b}) ⊆ 𝔸^{BlkPos}` -/

/-- The block-diagonal matrix with block entries `y`. -/
def blkMat (y : BlkPos blk → K) : Matrix n n K :=
  Matrix.of fun i j => if h : blk i = blk j then y ⟨(i, j), h⟩ else 0

/-- `det` of the generic block-diagonal matrix. -/
noncomputable def blkDet : MvPolynomial (BlkPos blk) K :=
  (Matrix.of fun i j => if h : blk i = blk j then X ⟨(i, j), h⟩ else 0 :
    Matrix n n (MvPolynomial (BlkPos blk) K)).det

theorem eval_blkDet (y : BlkPos blk → K) : eval y (blkDet (K := K) blk) = (blkMat blk y).det := by
  rw [blkDet, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, map_apply, of_apply, blkMat]
  split_ifs <;> simp

theorem blkDet_ne_zero : blkDet (K := K) blk ≠ 0 := by
  intro h
  have := eval_blkDet (K := K) blk (fun p => if p.1.1 = p.1.2 then 1 else 0)
  have h1 : blkMat blk (fun p : BlkPos blk => if p.1.1 = p.1.2 then (1 : K) else 0) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [blkMat]
    · simp [blkMat, hij]
  rw [h, map_zero, h1, det_one] at this
  exact zero_ne_one this

/-- `S(∏ GL_{n_b})` in the coordinates `BlkPos`: the hypersurface `{det = 1}`. -/
def blkSL : Set (BlkPos blk → K) := zeroSet (blkDet (K := K) blk - 1)

theorem isZariskiClosed_blkSL : IsZariskiClosed (blkSL (K := K) blk) :=
  isZariskiClosed_zeroSet _

theorem mem_blkSL {y : BlkPos blk → K} : y ∈ blkSL blk ↔ (blkMat blk y).det = 1 := by
  simp only [blkSL, zeroSet, Set.mem_ofPred_eq, map_sub, map_one, eval_blkDet, sub_eq_zero]

/-- The map `(y, s) ↦ blkMat(y) · diag(s at i₀, 1, …, 1)`, in block coordinates. -/
noncomputable def blkScaleMap (i₀ : n) : PolyMap K (Option (BlkPos blk)) (BlkPos blk) :=
  fun p => X (some p) * (if p.1.2 = i₀ then X none else 1)

theorem blkMat_blkScaleMap (i₀ : n) (z : Option (BlkPos blk) → K) :
    blkMat blk ((blkScaleMap (K := K) blk i₀).eval z) =
      blkMat blk (fun p => z (some p)) * diagonal (fun k => if k = i₀ then z none else 1) := by
  ext i j
  simp only [blkMat, mul_diagonal, of_apply, PolyMap.eval, blkScaleMap]
  split_ifs <;> simp_all

theorem blkSL_eq_image (i₀ : n) :
    blkSL (K := K) blk = (blkScaleMap blk i₀).eval '' principalVar (blkDet blk) := by
  ext y
  constructor
  · intro hy
    refine ⟨fun o => Option.elim o 1 y, ?_, ?_⟩
    · change eval (fun p => y p) (blkDet blk) * 1 = 1
      rw [mul_one, eval_blkDet]
      exact (mem_blkSL blk).1 hy
    · funext p
      simp only [PolyMap.eval, blkScaleMap]
      split_ifs <;> simp
  · rintro ⟨z, hz, rfl⟩
    rw [mem_blkSL, blkMat_blkScaleMap, det_mul, det_diagonal, Finset.prod_ite_eq' Finset.univ i₀]
    simp only [Finset.mem_univ, ite_true]
    rw [← eval_blkDet]
    exact hz

theorem isIrreducibleVariety_blkSL [Infinite K] [Nonempty n] :
    IsIrreducibleVariety (blkSL (K := K) blk) := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have h := isIrreducibleVariety_zcl_image (isIrreducibleVariety_principalVar
    (blkDet_ne_zero (K := K) blk)) (blkScaleMap blk i₀)
  rwa [← blkSL_eq_image, zcl_eq_of_closed (isZariskiClosed_blkSL blk)] at h

theorem vdim_blkSL [IsAlgClosed K] [Nonempty n] :
    vdim (blkSL (K := K) blk) = ((Fintype.card (BlkPos blk) - 1 : ℕ) : WithBot ℕ∞) := by
  refine vdim_zeroSet_of_irred _ (isIrreducibleVariety_blkSL blk) fun h => ?_
  have h0 : (0 : BlkPos blk → K) ∈ blkSL blk := by rw [blkSL, h]; trivial
  rw [mem_blkSL] at h0
  have : blkMat blk (0 : BlkPos blk → K) = 0 := by ext i j; simp [blkMat]
  rw [this, det_zero] at h0
  exact zero_ne_one h0

/-! #### Transport to `Mat_N` and conjugation -/

/-- Extension by zero `𝔸^{BlkPos} → Mat_N`. -/
noncomputable def blkExt0 : PolyMap K (BlkPos blk) (n × n) :=
  fun p => if h : blk p.1 = blk p.2 then X ⟨p, h⟩ else 0

/-- Restriction `Mat_N → 𝔸^{BlkPos}`. -/
noncomputable def blkRes : PolyMap K (n × n) (BlkPos blk) := fun p => X p.1

theorem toMat_blkExt0_eval (y : BlkPos blk → K) :
    toMat ((blkExt0 (K := K) blk).eval y) = blkMat blk y := by
  ext i j
  simp only [toMat, of_apply, PolyMap.eval, blkExt0, blkMat]
  split_ifs <;> simp

theorem blockGroup_one_eq_image : blockGroup (K := K) blk 1 = (blkExt0 blk).eval '' blkSL blk := by
  ext x
  simp only [blockGroup, inv_one, Matrix.one_mul, Matrix.mul_one, Set.mem_ofPred_eq,
    Set.mem_image]
  constructor
  · rintro ⟨hx, hoff⟩
    have hb : blkMat blk (fun p : BlkPos blk => x p.1) = toMat x := by
      ext i j
      simp only [blkMat, of_apply]
      split_ifs with h
      · rfl
      · exact (hoff i j h).symm
    refine ⟨fun p => x p.1, ?_, ?_⟩
    · rw [mem_blkSL, hb]; exact hx
    · funext ⟨i, j⟩
      simp only [PolyMap.eval, blkExt0]
      split_ifs with h
      · simp
      · rw [map_zero]; exact (hoff i j h).symm
  · rintro ⟨y, hy, rfl⟩
    refine ⟨by rw [mem_SLvar_iff, toMat_blkExt0_eval]; exact (mem_blkSL blk).1 hy, fun i j h => ?_⟩
    rw [toMat_blkExt0_eval]
    simp [blkMat, h]

theorem blkSL_subset_image : blkSL (K := K) blk ⊆ (blkRes blk).eval '' blockGroup blk 1 := by
  intro y hy
  refine ⟨(blkExt0 blk).eval y, ?_, ?_⟩
  · rw [blockGroup_one_eq_image (K := K) blk]; exact ⟨y, hy, rfl⟩
  funext p
  obtain ⟨⟨i, j⟩, h⟩ := p
  simp [PolyMap.eval, blkRes, blkExt0, h]

theorem mem_blockGroup_iff_conj {c : Matrix n n K} (hc : IsUnit c.det) (x : n × n → K) :
    x ∈ blockGroup blk c ↔ matPt (c⁻¹ * toMat x * c) ∈ blockGroup blk 1 := by
  simp only [blockGroup, Set.mem_ofPred_eq, inv_one, Matrix.one_mul, Matrix.mul_one,
    toMat_matPt, mem_SLvar_iff, det_mul]
  have : c⁻¹.det * c.det = 1 := by
    rw [det_nonsing_inv, Ring.inverse_mul_cancel _ hc]
  rw [show c⁻¹.det * (toMat x).det * c.det = (toMat x).det by
    rw [mul_comm, ← mul_assoc, mul_comm c.det, this, one_mul]]

theorem blockGroup_eq_conj_image {c : Matrix n n K} (hc : IsUnit c.det) :
    blockGroup blk c = (conjPM c c⁻¹).eval '' blockGroup blk 1 := by
  ext x
  rw [mem_blockGroup_iff_conj blk hc]
  constructor
  · intro h
    refine ⟨_, h, ?_⟩
    rw [conjPM_eval, toMat_matPt, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_nonsing_inv _ hc, Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ hc,
      Matrix.mul_one, matPt_toMat]
  · rintro ⟨y, hy, rfl⟩
    rwa [conjPM_eval, toMat_matPt, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      nonsing_inv_mul _ hc, Matrix.one_mul, Matrix.mul_assoc, nonsing_inv_mul _ hc,
      Matrix.mul_one, matPt_toMat]

theorem blockGroup_one_subset_conj_image {c : Matrix n n K} (hc : IsUnit c.det) :
    blockGroup blk 1 ⊆ (conjPM c⁻¹ c).eval '' blockGroup blk c := by
  intro y hy
  refine ⟨(conjPM c c⁻¹).eval y, (blockGroup_eq_conj_image blk hc) ▸ ⟨y, hy, rfl⟩, ?_⟩
  rw [conjPM_eval, conjPM_eval, toMat_matPt, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    nonsing_inv_mul _ hc, Matrix.one_mul, Matrix.mul_assoc, nonsing_inv_mul _ hc,
    Matrix.mul_one, matPt_toMat]

/-- **G1 (b).** `G_Λ = c S(∏ GL_{n_b}) c⁻¹` is irreducible. -/
theorem isIrreducibleVariety_blockGroup [IsAlgClosed K] {c : Matrix n n K} (hc : IsUnit c.det) :
    IsIrreducibleVariety (blockGroup blk c) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · have h : blockGroup blk c = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      exact ⟨Matrix.det_isEmpty, fun i => (hn.false i).elim⟩
    rw [h]
    exact isIrreducibleVariety_univ_affine
  have h1 := isIrreducibleVariety_zcl_image (isIrreducibleVariety_blkSL (K := K) blk) (blkExt0 blk)
  rw [← blockGroup_one_eq_image, zcl_eq_of_closed (isZariskiClosed_blockGroup blk 1)] at h1
  have h2 := isIrreducibleVariety_zcl_image h1 (conjPM c c⁻¹)
  rwa [← blockGroup_eq_conj_image blk hc,
    zcl_eq_of_closed (isZariskiClosed_blockGroup blk c)] at h2

/-- **G1 (b), dimension.** `dim G_Λ = #(block positions) - 1 = ∑_b n_b² - 1`. -/
theorem vdim_blockGroup [IsAlgClosed K] [Nonempty n] {c : Matrix n n K} (hc : IsUnit c.det) :
    vdim (blockGroup blk c) = ((Fintype.card (BlkPos blk) - 1 : ℕ) : WithBot ℕ∞) := by
  have hc' : IsUnit c⁻¹.det := by
    exact Matrix.isUnit_nonsing_inv_det c hc
  rw [← vdim_blkSL (K := K) blk]
  refine le_antisymm ?_ ?_
  · refine (vdim_le_of_subset_image (isZariskiClosed_blockGroup blk 1) (conjPM c c⁻¹)
      (blockGroup_eq_conj_image blk hc).le).trans ?_
    exact vdim_le_of_subset_image (isZariskiClosed_zeroSet _) (blkExt0 blk)
      (blockGroup_one_eq_image blk).le
  · refine (vdim_le_of_subset_image (isZariskiClosed_blockGroup blk 1) (blkRes blk)
      (blkSL_subset_image blk)).trans ?_
    exact vdim_le_of_subset_image (isZariskiClosed_blockGroup blk c) (conjPM c⁻¹ c)
      (blockGroup_one_subset_conj_image blk hc)

/-- The number of block positions is `∑_b n_b²`. -/
theorem card_blkPos [Fintype β] :
    Fintype.card (BlkPos blk) = ∑ b, Fintype.card {i // blk i = b} ^ 2 := by
  let e : BlkPos blk ≃ Σ b : β, {i // blk i = b} × {i // blk i = b} :=
    { toFun := fun p => ⟨blk p.1.1, ⟨p.1.1, rfl⟩, ⟨p.1.2, p.2.symm⟩⟩
      invFun := fun q => ⟨(q.2.1.1, q.2.2.1), q.2.1.2.trans q.2.2.2.symm⟩
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨b, ⟨i, rfl⟩, ⟨j, hj⟩⟩; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp [sq, Fintype.card_prod]

/-! #### The torus -/

theorem card_blkPos_id : Fintype.card (BlkPos (id : n → n)) = Fintype.card n :=
  Fintype.card_congr
    { toFun := fun p => p.1.1
      invFun := fun i => ⟨(i, i), rfl⟩
      left_inv := fun ⟨⟨i, j⟩, h⟩ => by cases h; rfl
      right_inv := fun _ => rfl }

/-- **G1 (a).** Every conjugate `c T c⁻¹` of the diagonal torus is irreducible. -/
theorem isIrreducibleVariety_torusVar [IsAlgClosed K] {c : Matrix n n K} (hc : IsUnit c.det) :
    IsIrreducibleVariety (torusVar c) :=
  isIrreducibleVariety_blockGroup _ hc

/-- **G1 (a).** `dim c T c⁻¹ = N - 1`. -/
theorem vdim_torusVar [IsAlgClosed K] [Nonempty n] {c : Matrix n n K} (hc : IsUnit c.det) :
    vdim (torusVar c) = ((Fintype.card n - 1 : ℕ) : WithBot ℕ∞) := by
  rw [torusVar, vdim_blockGroup _ hc, card_blkPos_id]

/-- **G1 (a).** `deg c T c⁻¹ ≤ N`. -/
theorem varietyDegree_torusVar_le [IsAlgClosed K] (hn : 1 ≤ Fintype.card n) (c : Matrix n n K) :
    varietyDegree (torusVar c) ≤ Fintype.card n :=
  varietyDegree_blockGroup_le _ hn c

end Block

end Cited.BajpaiDona
