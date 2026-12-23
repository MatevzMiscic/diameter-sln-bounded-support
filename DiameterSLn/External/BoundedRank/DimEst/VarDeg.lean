import DiameterSLn.External.BoundedRank.DimEst.VarBasic
import DiameterSLn.External.BoundedRank.DimEst.Star
import DiameterSLn.External.BoundedRank.Textbook
import DiameterSLn.External.BoundedRank.Growth.Defs
import DiameterSLn.External.BoundedRank.Growth.EscapeRegSS

/-!
# The two varieties of Section 5 (BDH Proposition 5.4)

Over an algebraically closed `L`:

* `charpolyVar n χ = {y ∈ SL_n(L) : χ_y = χ}` (for `χ` separable this is the conjugacy class of a
  regular semisimple element) is closed, of dimension `≤ n² - n` and degree `≤ n!`
  (Bézout with the `n` equations `c_i(y) = c_i(χ)` of degrees `1, …, n`). Only the upper bound on
  the dimension is needed.
* `torusNonRegSSVar g = {x ∈ SL_n(L) : x g = g x, x not regular semisimple}` for `g` regular
  semisimple is closed, of dimension `≤ n - 2` and degree `≤ n · n(2n - 1)`: the centraliser of
  `g` in `Mat_n` is a linear space of dimension `n`; `det = 1` (degree `n`) and the discriminant
  polynomial `BDH.discPoly` (degree `≤ n(2n - 1)`, `EscapeRegSS.lean`) cut it.

Inputs: `DegreeHypersurfaceThm`, `FibreDimLowerThm`/`GenericFibreThm` (dimension via a map with
finite fibres or via a parametrisation), elementary linear algebra (`RegSS.lean`).

## Proof outline

* Degrees: `varietyDegree_iInter_zeroSet_le` (iterated `DegreeHypersurfaceThm`).
* (i), dimension: with `λ` the (distinct) roots of `χ` and `D = diag λ`, the map
  `φ : h ↦ h D adj(h)` sends `SL_n` onto a set containing `charpolyVar χ`. A generic fibre
  (`GenericFibreThm`) `{h ∈ SL_n : φ h = φ h₀}` contains `h₀ T` (`T` the diagonal torus), whose
  projection `h ↦ (diag(h₀⁻¹ h)_k)_{k ≠ j₀}` contains `(L^×)^{n-1}`, a Zariski dense subset of
  `L^{n-1}`. So the fibre has a component of dimension `≥ n - 1`, and the image has dimension
  `≤ (n² - 1) - (n - 1)`.
* (ii), dimension: `g = P D P⁻¹` with `D` diagonal with distinct entries; the elements of the set
  are `P diag(μ) P⁻¹` with `μ_i = μ_j` for some `i ≠ j`. For each pair, these lie in the closure
  `H_ij` of the image of an affine space of dimension `n - 1`, irreducible, and `0 ∈ H_ij` is not
  in the set; so each piece has dimension `< n - 1`.
-/

open MvPolynomial

namespace BDH

/-! ### Auxiliary facts -/

section Aux

open StarAux

private theorem vd_wb_cases (v : WithBot ℕ∞) : v = ⊥ ∨ v = ⊤ ∨ ∃ n : ℕ, v = n := by
  induction v using WithBot.recBotCoe with
  | bot => exact Or.inl rfl
  | coe v =>
    induction v using ENat.recTopCoe with
    | top => exact Or.inr (Or.inl rfl)
    | coe n => exact Or.inr (Or.inr ⟨n, rfl⟩)

private theorem vd_nat_ne_top (n : ℕ) : (n : WithBot ℕ∞) ≠ ⊤ := by
  have : (n : WithBot ℕ∞) = ((n : ℕ∞) : WithBot ℕ∞) := rfl
  rw [this, ← WithBot.coe_top, Ne, WithBot.coe_inj]
  exact ENat.natCast_ne_top n

variable {K : Type} [Field K] {ι κ : Type}

private theorem vd_isZariskiClosed_sUnion {S : Set (Set (ι → K))} (hS : S.Finite)
    (h : ∀ A ∈ S, IsZariskiClosed A) : IsZariskiClosed (⋃₀ S) := by
  induction S, hS using Set.Finite.induction_on with
  | empty => rw [Set.sUnion_empty]; exact isZariskiClosed_empty
  | @insert a s _ hs ih =>
    rw [Set.sUnion_insert]
    exact isZariskiClosed_union (h _ (Set.mem_insert _ _))
      (ih fun A hA => h A (Set.mem_insert_of_mem _ hA))

/-- An irreducible variety inside a finite union of closed sets lies in one of them. -/
private theorem vd_irred_subset_sUnion {C : Set (ι → K)} (hC : IsIrreducibleVariety C)
    {S : Set (Set (ι → K))} (hS : S.Finite) (h : ∀ A ∈ S, IsZariskiClosed A)
    (hCS : C ⊆ ⋃₀ S) : ∃ A ∈ S, C ⊆ A := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := IsIrreducibleVariety.nonempty hC
    simpa using hCS hx
  | @insert a s _ hs ih =>
    rw [Set.sUnion_insert] at hCS
    rcases subset_or_subset_of_subset_union hC (h a (Set.mem_insert _ _))
      (vd_isZariskiClosed_sUnion hs fun A hA => h A (Set.mem_insert_of_mem _ hA)) hCS with h1 | h1
    · exact ⟨a, Set.mem_insert _ _, h1⟩
    · obtain ⟨A, hA, hCA⟩ := ih (fun A hA => h A (Set.mem_insert_of_mem _ hA)) h1
      exact ⟨A, Set.mem_insert_of_mem _ hA, hCA⟩

private theorem vd_isIrreducibleVariety_univ [Infinite K] :
    IsIrreducibleVariety (Set.univ : Set (ι → K)) := by
  refine ⟨isZariskiClosed_univ, ?_⟩
  have : vanishingIdeal K (Set.univ : Set (ι → K)) = ⊥ := by
    ext p
    simp only [mem_vanishingIdeal_iff, Set.mem_univ, true_implies, Submodule.mem_bot]
    constructor
    · intro h
      exact MvPolynomial.funext fun x => by simpa [aeval_eq_eval] using h x
    · rintro rfl x; simp
  rw [this]; exact Ideal.isPrime_bot

/-- A set containing all points with nonzero coordinates has full dimension. -/
private theorem vd_vdim_ge_of_units [Fintype ι] [Infinite K] {S : Set (ι → K)}
    (hS : {x | ∀ k, x k ≠ 0} ⊆ S) : vdim S = (Fintype.card ι : WithBot ℕ∞) := by
  rw [← vdim_univ (K := K)]
  unfold vdim
  suffices hI : vanishingIdeal K S = vanishingIdeal K (Set.univ : Set (ι → K)) by rw [hI]
  refine le_antisymm (fun p hp => ?_) (vanishingIdeal_anti_mono (Set.subset_univ S))
  have hp' := mem_vanishingIdeal'.1 hp
  have hq : (∏ k, X k : MvPolynomial ι K) * p = 0 := by
    refine MvPolynomial.funext fun x => ?_
    simp only [map_mul, map_prod, eval_X, map_zero]
    by_cases hx : ∀ k, x k ≠ 0
    · rw [hp' x (hS hx), mul_zero]
    · push Not at hx
      obtain ⟨k, hk⟩ := hx
      rw [Finset.prod_eq_zero (Finset.mem_univ k) hk, zero_mul]
  have hX : (∏ k, X k : MvPolynomial ι K) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ => X_ne_zero k
  rw [(mul_eq_zero.1 hq).resolve_left hX]
  exact Ideal.zero_mem _

/-- The closure of the image of a closed set lies in the union of the closures of the images of
its components. -/
private theorem vd_zcl_image_subset_components [Finite ι] [IsAlgClosed K] {W : Set (ι → K)}
    (hW : IsZariskiClosed W) (f : PolyMap K ι κ) :
    zcl (f.eval '' W) ⊆ ⋃₀ ((fun D => zcl (f.eval '' D)) '' {D | IsIrredComponent D W}) := by
  refine zcl_subset_of_subset (vd_isZariskiClosed_sUnion
    ((finite_setOf_isIrredComponent hW).image _)
    (by rintro _ ⟨D, -, rfl⟩; exact isZariskiClosed_zcl _)) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [eq_sUnion_isIrredComponent hW] at hx
  obtain ⟨D, hD, hxD⟩ := hx
  exact ⟨_, ⟨D, hD, rfl⟩, subset_zcl _ ⟨x, hxD, rfl⟩⟩

/-- `dim closure f(W) ≤ dim W` for `W` closed. -/
private theorem vd_vdim_zcl_image_le [IsAlgClosed K] [Fintype ι] [Fintype κ]
    (hGen : GenericFibreThm) {W : Set (ι → K)}
    (hW : IsZariskiClosed W) (f : PolyMap K ι κ) : vdim (zcl (f.eval '' W)) ≤ vdim W := by
  rw [vdim_le_iff_components (isZariskiClosed_zcl _)]
  intro G hG
  obtain ⟨_, ⟨D, hD, rfl⟩, hGA⟩ := vd_irred_subset_sUnion hG.1
    ((finite_setOf_isIrredComponent hW).image _)
    (by rintro _ ⟨D, -, rfl⟩; exact isZariskiClosed_zcl _)
    (hG.2.1.trans (vd_zcl_image_subset_components hW f))
  exact (vdim_mono hGA).trans ((vdim_zcl_image_le hGen hD.1 f).trans (vdim_mono hD.2.1))

/-- A closed set of dimension `≥ e + 1` has a component of dimension `≥ e + 1`. -/
private theorem vd_exists_component_ge [IsAlgClosed K] [Fintype ι] {W : Set (ι → K)}
    (hW : IsZariskiClosed W) (e : ℕ) (h : ((e + 1 : ℕ) : WithBot ℕ∞) ≤ vdim W) :
    ∃ C, IsIrredComponent C W ∧ ((e + 1 : ℕ) : WithBot ℕ∞) ≤ vdim C := by
  by_contra hcon
  push Not at hcon
  have hle : vdim W ≤ (e : WithBot ℕ∞) := by
    rw [vdim_le_iff_components hW]
    intro C hC
    have h1 := hcon C hC
    rcases vd_wb_cases (vdim C) with h2 | h2 | ⟨m, h2⟩ <;> rw [h2] at h1 ⊢
    · exact bot_le
    · exact absurd h1 (not_lt.2 le_top)
    · have h3 : m < e + 1 := by exact_mod_cast h1
      exact_mod_cast (by omega : m ≤ e)
  have := h.trans hle
  norm_cast at this
  omega

/-- Iterated Bézout with hypersurfaces. -/
private theorem vd_varietyDegree_iInter_le (hD : DegreeHypersurfaceThm) [IsAlgClosed K]
    [Fintype ι] {α : Type} (s : Finset α) (p : α → MvPolynomial ι K) :
    IsZariskiClosed (⋂ a ∈ s, zeroSet (p a)) ∧
      varietyDegree (⋂ a ∈ s, zeroSet (p a)) ≤
        ((∏ a ∈ s, max 1 (p a).totalDegree : ℕ) : ℕ∞) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ, Finset.prod_empty,
      Nat.cast_one]
    exact ⟨isZariskiClosed_univ, varietyDegree_univ.le⟩
  | insert b s hb ih =>
    have heq : (⋂ a ∈ insert b s, zeroSet (p a)) = (⋂ a ∈ s, zeroSet (p a)) ∩ zeroSet (p b) := by
      rw [Finset.set_biInter_insert, Set.inter_comm]
    rw [heq, Finset.prod_insert hb]
    refine ⟨isZariskiClosed_inter' ih.1 (isZariskiClosed_zeroSet' _), ?_⟩
    refine (hD K ι _ (p b) ih.1).trans ?_
    rw [Nat.cast_mul, mul_comm ((max 1 (p b).totalDegree : ℕ) : ℕ∞)]
    exact mul_le_mul_left ih.2 _

end Aux

/-! ### Linear algebra: diagonalisation with distinct eigenvalues -/

section LinAlg

open Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {L : Type} [Field L]

omit [DecidableEq n] in
/-- The roots of a separable polynomial of degree `|n|` over an algebraically closed field, indexed
by `n`. -/
private theorem vd_exists_roots [IsAlgClosed L] {χ : Polynomial L} (hχ : χ.Separable)
    (hdeg : χ.natDegree = Fintype.card n) :
    ∃ lam : n → L, Function.Injective lam ∧ ∀ k, χ.IsRoot (lam k) := by
  classical
  have h0 : χ ≠ 0 := hχ.ne_zero
  have hcard : χ.roots.toFinset.card = Fintype.card n := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hχ), ← hdeg]
    exact Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits χ)
  let e : n ≃ χ.roots.toFinset := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hcard])
  refine ⟨fun k => (e k : L), fun a b h => e.injective (Subtype.ext h), fun k => ?_⟩
  have := (e k).2
  rw [Multiset.mem_toFinset, Polynomial.mem_roots h0] at this
  exact this

/-- A matrix whose characteristic polynomial has the distinct roots `lam k` is diagonalisable:
`M P = P diag(lam)` with `P` invertible. -/
private theorem vd_exists_eigenbasis {M : Matrix n n L} {lam : n → L}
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

/-- Conjugate matrices have the same characteristic polynomial. -/
private theorem vd_charpoly_eq_of_mul_eq {x P y : Matrix n n L} (hP : IsUnit P)
    (h : x * P = P * y) : x.charpoly = y.charpoly := by
  have hdet : IsUnit P.det := (isUnit_iff_isUnit_det P).1 hP
  have hx : x = P * (y * P⁻¹) := by
    rw [← mul_assoc, ← h, mul_assoc, mul_nonsing_inv _ hdet, mul_one]
  rw [hx, charpoly_mul_comm, mul_assoc, nonsing_inv_mul _ hdet, mul_one]

/-- A matrix commuting with `P diag(lam) P⁻¹`, `lam` injective, is `P diag(μ) P⁻¹`. -/
private theorem vd_comm_diag {P g x : Matrix n n L} (hP : IsUnit P) {lam : n → L}
    (hinj : Function.Injective lam) (hg : g * P = P * diagonal lam) (hx : x * g = g * x) :
    ∃ μ : n → L, x * P = P * diagonal μ := by
  have hdet : IsUnit P.det := (isUnit_iff_isUnit_det P).1 hP
  have hPi : P⁻¹ * P = 1 := nonsing_inv_mul _ hdet
  have hPi' : P * P⁻¹ = 1 := mul_nonsing_inv _ hdet
  have h1 : P⁻¹ * g = diagonal lam * P⁻¹ := by
    calc P⁻¹ * g = P⁻¹ * (g * P) * P⁻¹ := by rw [mul_assoc, mul_assoc, hPi', mul_one]
      _ = diagonal lam * P⁻¹ := by rw [hg, ← mul_assoc, hPi, one_mul]
  set y := P⁻¹ * x * P with hy
  have hyD : y * diagonal lam = diagonal lam * y := by
    calc y * diagonal lam = P⁻¹ * x * (P * diagonal lam) := by rw [hy, mul_assoc]
      _ = P⁻¹ * (x * g) * P := by rw [← hg]; simp only [mul_assoc]
      _ = P⁻¹ * g * x * P := by rw [hx]; simp only [mul_assoc]
      _ = diagonal lam * y := by rw [h1, hy]; simp only [mul_assoc]
  have hydiag : y = diagonal fun a => y a a := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · rw [diagonal_apply_ne _ hab]
      have := congrFun (congrFun hyD a) b
      rw [mul_diagonal, diagonal_mul] at this
      have h2 : y a b * (lam b - lam a) = 0 := by rw [mul_sub, this, mul_comm]; ring
      exact (mul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 fun h => hab (hinj h).symm)
  refine ⟨fun a => y a a, ?_⟩
  rw [← hydiag, hy, ← mul_assoc, ← mul_assoc, hPi', one_mul]

end LinAlg

variable (n : Type) [Fintype n] [DecidableEq n] {L : Type} [Field L]

/-- The elements of `SL_n(L)` with characteristic polynomial `χ`, as a set of points. -/
def charpolyVar (χ : Polynomial L) : Set (n × n → L) :=
  {x ∈ SLvar n L | (toMat x).charpoly = χ}

variable {n} in
/-- The elements of the centraliser of `g` in `SL_n(L)` that are not regular semisimple. -/
def torusNonRegSSVar (g : Matrix n n L) : Set (n × n → L) :=
  {x ∈ SLvar n L | toMat x * g = g * toMat x ∧ ¬ IsRegSS (toMat x)}

section Proofs

open Matrix StarAux

variable {n}

private theorem vd_arith {a b : WithBot ℕ∞} {e s : ℕ} (ha : (e : WithBot ℕ∞) ≤ a)
    (h : a + b = (s : WithBot ℕ∞)) : b ≤ ((s - e : ℕ) : WithBot ℕ∞) := by
  rcases vd_wb_cases a with rfl | rfl | ⟨c, rfl⟩
  · exact absurd ha (by simp)
  · rcases vd_wb_cases b with rfl | rfl | ⟨d, rfl⟩
    · exact bot_le
    · exact absurd h.symm (by simpa using vd_nat_ne_top s)
    · exact absurd h.symm (by simpa using vd_nat_ne_top s)
  · rcases vd_wb_cases b with rfl | rfl | ⟨d, rfl⟩
    · exact bot_le
    · exact absurd h.symm (by simpa using vd_nat_ne_top s)
    · have ha' : e ≤ c := by exact_mod_cast ha
      have h' : c + d = s := by exact_mod_cast h
      exact_mod_cast (by omega : d ≤ s - e)

private theorem vd_le_of_lt {a b : WithBot ℕ∞} {m : ℕ} (h : a < b)
    (hb : b ≤ ((m + 1 : ℕ) : WithBot ℕ∞)) : a ≤ (m : WithBot ℕ∞) := by
  rcases vd_wb_cases a with rfl | rfl | ⟨c, rfl⟩
  · exact bot_le
  · exact absurd h (not_lt.2 le_top)
  · rcases vd_wb_cases b with rfl | rfl | ⟨d, rfl⟩
    · exact absurd h (not_lt.2 bot_le)
    · exact absurd hb (by simpa using vd_nat_ne_top (m + 1))
    · have h1 : c < d := by exact_mod_cast h
      have h2 : d ≤ m + 1 := by exact_mod_cast hb
      exact_mod_cast (by omega : c ≤ m)

private theorem vd_card_ne (j : n) : Fintype.card {k // k ≠ j} = Fintype.card n - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

private theorem vd_eval_det (x : n × n → L) :
    eval x ((Xmat : Matrix n n (MvPolynomial (n × n) L)).det) = (toMat x).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Xmat_map]

/-! #### Part (i) -/

/-- The defining polynomials of `charpolyVar`: `c_k(x) - χ_k`, `k < n`. -/
private noncomputable def vd_cpoly (χ : Polynomial L) (k : ℕ) : MvPolynomial (n × n) L :=
  (charpoly.univ L n).coeff k - C (χ.coeff k)

private theorem vd_eval_cpoly (χ : Polynomial L) (k : ℕ) (x : n × n → L) :
    eval x (vd_cpoly χ k) = (toMat x).charpoly.coeff k - χ.coeff k := by
  rw [vd_cpoly, map_sub, eval_C]
  congr 1
  exact charpoly.univ_coeff_eval₂Hom n (RingHom.id L) x k

private theorem vd_totalDegree_cpoly (χ : Polynomial L) {k : ℕ} (hk : k < Fintype.card n) :
    max 1 (vd_cpoly (n := n) χ k).totalDegree ≤ Fintype.card n - k := by
  refine max_le (by omega) ?_
  refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
  exact (charpoly.univ_coeff_isHomogeneous L n k (Fintype.card n - k) (by omega)).totalDegree_le

private theorem vd_charpolyVar_eq {χ : Polynomial L} (hne : (charpolyVar n χ).Nonempty) :
    charpolyVar n χ = ⋂ k ∈ Finset.range (Fintype.card n), zeroSet (vd_cpoly (n := n) χ k) := by
  obtain ⟨y0, hy0, rfl⟩ := hne
  ext x
  simp only [Set.mem_iInter, Finset.mem_range, zeroSet, Set.mem_ofPred_eq, vd_eval_cpoly,
    sub_eq_zero]
  constructor
  · rintro ⟨-, hx⟩ k -
    rw [hx]
  · intro hx
    have hcp : (toMat x).charpoly = (toMat y0).charpoly := by
      ext k
      rcases lt_trichotomy k (Fintype.card n) with hk | rfl | hk
      · exact hx k hk
      · have h1 := (charpoly_monic (toMat x)).coeff_natDegree
        have h2 := (charpoly_monic (toMat y0)).coeff_natDegree
        rw [charpoly_natDegree_eq_dim] at h1 h2
        rw [h1, h2]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rwa [charpoly_natDegree_eq_dim]),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rwa [charpoly_natDegree_eq_dim])]
    refine ⟨?_, hcp⟩
    change (toMat x).det = 1
    rw [det_eq_sign_charpoly_coeff, hcp, ← det_eq_sign_charpoly_coeff]
    exact hy0

private theorem vd_prod_le_factorial (N : ℕ) (f : ℕ → ℕ) (hf : ∀ k < N, f k ≤ N - k) :
    ∏ k ∈ Finset.range N, f k ≤ N.factorial := by
  calc ∏ k ∈ Finset.range N, f k ≤ ∏ k ∈ Finset.range N, (N - k) :=
        Finset.prod_le_prod fun k hk => hf k (Finset.mem_range.1 hk)
    _ = N.factorial := by
      rw [← Finset.prod_range_add_one_eq_factorial, ← Finset.prod_range_reflect]
      refine Finset.prod_congr rfl fun k hk => ?_
      have := Finset.mem_range.1 hk
      omega

/-- The dimension bound of part (i), given the (distinct) roots of `χ`. -/
private theorem vd_charpolyVar_dim (hT : TextbookFacts) [IsAlgClosed L]
    (hn : 2 ≤ Fintype.card n) {χ : Polynomial L} {lam : n → L} (hinj : Function.Injective lam)
    (hroot : ∀ k, χ.IsRoot (lam k)) :
    vdim (charpolyVar n χ) ≤ ((Fintype.card n ^ 2 - Fintype.card n : ℕ) : WithBot ℕ∞) := by
  obtain ⟨-, hGF, -, -, -, -, -, -, -, hSL, -, -⟩ := hT
  obtain ⟨hXirr, hXdim⟩ := hSL L n
  set N := Fintype.card n with hN
  let D : Matrix n n L := diagonal lam
  let φ : PolyMap L (n × n) (n × n) := pmat (Xmat * Cmat D * adjugate Xmat)
  have hφ : ∀ x, φ.eval x = matPt (toMat x * D * adjugate (toMat x)) := by
    intro x
    have h1 := RingHom.map_adjugate (MvPolynomial.eval x) (Xmat : Matrix n n (MvPolynomial _ L))
    simp only [RingHom.mapMatrix_apply] at h1
    simp only [φ, pmat_eval, Matrix.map_mul, Xmat_map, Cmat_map, h1]
  -- the image of `φ` contains `charpolyVar χ`
  have hsub : charpolyVar n χ ⊆ φ.eval '' SLvar n L := by
    rintro y ⟨-, hy⟩
    obtain ⟨P, hP, hyP⟩ := vd_exists_eigenbasis hinj (fun k => hy ▸ hroot k)
    have hdet : IsUnit P.det := (isUnit_iff_isUnit_det P).1 hP
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (P.det)⁻¹ (show 0 < N by omega)
    have hcdet : (c • P).det = 1 := by
      rw [det_smul, hc, inv_mul_cancel₀ hdet.ne_zero]
    refine ⟨matPt (c • P), hcdet, ?_⟩
    rw [hφ, toMat_matPt']
    have h1 : toMat y * (c • P) = (c • P) * D := by
      rw [mul_smul_comm, hyP, smul_mul_assoc]
    rw [← h1, mul_assoc, mul_adjugate, hcdet, one_smul, mul_one, matPt_toMat']
  -- a generic fibre
  obtain ⟨Z', -, hnot, hgen⟩ := hGF L (n × n) (n × n) (SLvar n L) φ hXirr
  obtain ⟨y, hy, hyZ⟩ := Set.not_subset.1 hnot
  obtain ⟨⟨h0, hh0X, hh0y⟩, hcomp⟩ := hgen y hy hyZ
  have hF : IsZariskiClosed (fib (SLvar n L) φ y) := isZariskiClosed_fib hXirr.1 φ y
  obtain ⟨j0⟩ : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  set H := toMat h0 with hHdef
  have hHdet : H.det = 1 := hh0X
  let ψ : PolyMap L (n × n) {k // k ≠ j0} := fun k =>
    ((Cmat (adjugate H) * Xmat : Matrix n n (MvPolynomial (n × n) L))) k.1 k.1
  have hψ : ∀ x k, ψ.eval x k = (adjugate H * toMat x) k.1 k.1 := by
    intro x k
    have h1 : (Cmat (adjugate H) * (Xmat : Matrix n n (MvPolynomial (n × n) L))).map
        (MvPolynomial.eval x) = adjugate H * toMat x := by
      rw [Matrix.map_mul, Cmat_map, Xmat_map]
    have h2 := congrFun (congrFun h1 k.1) k.1
    simpa [ψ, PolyMap.eval] using h2
  -- the projection of the fibre contains `(L^×)^(n-1)`
  have hunits : {μ : {k // k ≠ j0} → L | ∀ k, μ k ≠ 0} ⊆ ψ.eval '' fib (SLvar n L) φ y := by
    intro μ hμ
    let τ : n → L := fun k => if h : k = j0 then (∏ k', μ k')⁻¹ else μ ⟨k, h⟩
    have hτ : ∏ k, τ k = 1 := by
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ j0]
      have : ∏ k : {k // k ≠ j0}, τ k = ∏ k', μ k' :=
        Finset.prod_congr rfl fun k _ => by simp only [τ, k.2, ↓reduceDIte]
      rw [this]
      simp only [τ, ↓reduceDIte]
      exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun k _ => hμ k)
    have htdet : (diagonal τ).det = 1 := by rw [det_diagonal, hτ]
    refine ⟨matPt (H * diagonal τ), ⟨?_, ?_⟩, ?_⟩
    · change (toMat (matPt (H * diagonal τ))).det = 1
      rw [toMat_matPt', det_mul, hHdet, htdet, one_mul]
    · rw [← hh0y, hφ, hφ, toMat_matPt', adjugate_mul_distrib]
      congr 1
      have htD : diagonal τ * D = D * diagonal τ := by
        simp only [D, diagonal_mul_diagonal, mul_comm]
      have : H * diagonal τ * D * (adjugate (diagonal τ) * adjugate H) =
          H * D * (diagonal τ * adjugate (diagonal τ)) * adjugate H := by
        rw [mul_assoc H (diagonal τ) D, htD]; simp only [mul_assoc]
      rw [this, mul_adjugate, htdet, one_smul, mul_one]
    · funext k
      rw [hψ, toMat_matPt', ← mul_assoc, adjugate_mul, hHdet, one_smul, one_mul,
        diagonal_apply_eq]
      simp only [τ, k.2, ↓reduceDIte]
  have hFdim : ((N - 2 + 1 : ℕ) : WithBot ℕ∞) ≤ vdim (fib (SLvar n L) φ y) := by
    have h1 := vd_vdim_ge_of_units hunits
    have h2 := vd_vdim_zcl_image_le hGF hF ψ
    rw [vdim_zcl, h1, vd_card_ne] at h2
    rw [show N - 2 + 1 = N - 1 by omega]
    exact h2
  obtain ⟨C, hC, hCdim⟩ := vd_exists_component_ge hF (N - 2) hFdim
  have hsum := hcomp C hC
  rw [hXdim] at hsum
  have hY := vd_arith hCdim hsum
  have hY' : vdim (zcl (φ.eval '' SLvar n L)) ≤ ((N ^ 2 - N : ℕ) : WithBot ℕ∞) := by
    refine hY.trans ?_
    unfold slDim
    rw [← hN]
    exact_mod_cast (by
      have : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
      omega)
  exact (vdim_mono (hsub.trans (subset_zcl _))).trans hY'

/-! #### Part (ii) -/

/-- The diagonal entries `μ_k` (`k ≠ j`) with `μ_j := μ_i`. -/
private noncomputable def vd_dpoly (i j : n) (hij : i ≠ j) (k : n) :
    MvPolynomial {k // k ≠ j} L :=
  if h : k = j then X ⟨i, hij⟩ else X ⟨k, h⟩

/-- `μ ↦ P diag(μ) P⁻¹`, with `μ_j := μ_i`. -/
private noncomputable def vd_fmap (P : Matrix n n L) (i j : n) (hij : i ≠ j) :
    PolyMap L {k // k ≠ j} (n × n) :=
  pmat (Cmat P * diagonal (vd_dpoly i j hij) * Cmat P⁻¹)

private theorem vd_fmap_eval (P : Matrix n n L) (i j : n) (hij : i ≠ j)
    (z : {k // k ≠ j} → L) :
    (vd_fmap P i j hij).eval z =
      matPt (P * diagonal (fun k => if h : k = j then z ⟨i, hij⟩ else z ⟨k, h⟩) * P⁻¹) := by
  rw [vd_fmap, pmat_eval, Matrix.map_mul, Matrix.map_mul, Cmat_map, Cmat_map,
    diagonal_map (map_zero _)]
  simp only [vd_dpoly, apply_dite (MvPolynomial.eval z), eval_X]

private theorem vd_torus_dim (hT : TextbookFacts) [IsAlgClosed L] (hn : 2 ≤ Fintype.card n)
    {g : Matrix n n L} (hg : IsRegSS g) (hS : IsZariskiClosed (torusNonRegSSVar g)) :
    vdim (torusNonRegSSVar g) ≤ ((Fintype.card n - 2 : ℕ) : WithBot ℕ∞) := by
  obtain ⟨-, hGF, -⟩ := hT
  set N := Fintype.card n with hN
  obtain ⟨lam, hinj, hroot⟩ := vd_exists_roots hg (charpoly_natDegree_eq_dim g)
  obtain ⟨P, hP, hgP⟩ := vd_exists_eigenbasis hinj hroot
  have hdet : IsUnit P.det := (isUnit_iff_isUnit_det P).1 hP
  have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  let Hs : {p : n × n // p.1 ≠ p.2} → Set (n × n → L) := fun p =>
    zcl ((vd_fmap P p.1.1 p.1.2 p.2).eval '' Set.univ)
  let Zs : {p : n × n // p.1 ≠ p.2} → Set (n × n → L) := fun p => torusNonRegSSVar g ∩ Hs p
  have hZclosed : ∀ p, IsZariskiClosed (Zs p) := fun p =>
    isZariskiClosed_inter' hS (isZariskiClosed_zcl _)
  have hZdim : ∀ p, vdim (Zs p) ≤ ((N - 2 : ℕ) : WithBot ℕ∞) := by
    intro p
    have hirr : IsIrreducibleVariety (Hs p) :=
      isIrreducibleVariety_zcl_image vd_isIrreducibleVariety_univ _
    have hHdim : vdim (Hs p) ≤ ((N - 2 + 1 : ℕ) : WithBot ℕ∞) := by
      refine (vdim_zcl_image_le hGF vd_isIrreducibleVariety_univ _).trans ?_
      rw [vdim_univ, vd_card_ne, show N - 2 + 1 = N - 1 by omega]
    have h0H : (0 : n × n → L) ∈ Hs p := by
      refine subset_zcl' _ ⟨0, Set.mem_univ _, ?_⟩
      rw [vd_fmap_eval]
      simp only [Pi.zero_apply, dite_eq_ite, ite_self, diagonal_zero, mul_zero, zero_mul]
      rfl
    have h0S : (0 : n × n → L) ∉ torusNonRegSSVar g := by
      rintro ⟨h0, -⟩
      have : (toMat (0 : n × n → L)) = 0 := by ext; rfl
      change (toMat (0 : n × n → L)).det = 1 at h0
      rw [this, det_zero] at h0
      exact zero_ne_one h0
    have hlt : vdim (Zs p) < vdim (Hs p) :=
      vdim_lt_of_ssubset hirr (hZclosed p) Set.inter_subset_right
        (fun h => h0S (h ▸ h0H).1)
    exact vd_le_of_lt hlt hHdim
  -- the covering
  have hcover : torusNonRegSSVar g ⊆ ⋃₀ Set.range Zs := by
    intro x hx
    obtain ⟨-, hcomm, hnrs⟩ := id hx
    obtain ⟨μ, hμ⟩ := vd_comm_diag hP hinj hgP hcomm
    have hcp : (toMat x).charpoly = ∏ k, (Polynomial.X - Polynomial.C (μ k)) := by
      rw [vd_charpoly_eq_of_mul_eq hP hμ, charpoly_diagonal]
    have hni : ¬ Function.Injective μ := by
      intro hinjμ
      exact hnrs (by rw [IsRegSS, hcp]; exact Polynomial.separable_prod_X_sub_C_iff.2 hinjμ)
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨i, j, hμij, hij⟩ := hni
    refine ⟨Zs ⟨(i, j), hij⟩, ⟨_, rfl⟩, hx, subset_zcl' _ ⟨fun k => μ k.1, Set.mem_univ _, ?_⟩⟩
    rw [vd_fmap_eval]
    have hd : (fun k => if h : k = j then μ i else μ k) = μ := by
      funext k
      split_ifs with h
      · rw [h, hμij]
      · rfl
    simp only [hd]
    have : toMat x = P * diagonal μ * P⁻¹ := by
      rw [← hμ, mul_assoc, mul_nonsing_inv _ hdet, mul_one]
    rw [← this, matPt_toMat']
  rw [vdim_le_iff_components hS]
  intro C hC
  obtain ⟨_, ⟨p, rfl⟩, hCZ⟩ := vd_irred_subset_sUnion hC.1 (Set.finite_range Zs)
    (by rintro _ ⟨p, rfl⟩; exact hZclosed p) (hC.2.1.trans hcover)
  exact (vdim_mono hCZ).trans (hZdim p)

/-- The defining polynomials of `torusNonRegSSVar g`. -/
private noncomputable def vd_tpoly (g : Matrix n n L) :
    Option (Option (n × n)) → MvPolynomial (n × n) L
  | none => discPoly n L
  | some none => (Xmat : Matrix n n (MvPolynomial (n × n) L)).det - 1
  | some (some p) =>
    ((Xmat * Cmat g - Cmat g * Xmat : Matrix n n (MvPolynomial (n × n) L))) p.1 p.2

private theorem vd_torus_eq (g : Matrix n n L) :
    torusNonRegSSVar g = ⋂ a ∈ (Finset.univ : Finset (Option (Option (n × n)))),
      zeroSet (vd_tpoly g a) := by
  ext x
  simp only [Finset.mem_univ, Set.iInter_true, Set.mem_iInter, zeroSet, Set.mem_ofPred_eq]
  have hdisc : eval x (discPoly n L) = 0 ↔ ¬ IsRegSS (toMat x) := by
    rw [← eval_discPoly_ne_zero_iff, not_not]
    rfl
  have hcomm : ∀ p : n × n,
      eval x (((Xmat * Cmat g - Cmat g * Xmat : Matrix n n (MvPolynomial (n × n) L))) p.1 p.2) =
      (toMat x * g - g * toMat x) p.1 p.2 := by
    intro p
    have h1 : ((Xmat : Matrix n n (MvPolynomial (n × n) L)) * Cmat g - Cmat g * Xmat).map
        (MvPolynomial.eval x) = toMat x * g - g * toMat x := by
      rw [Matrix.map_sub _ (fun a b => map_sub _ a b), Matrix.map_mul, Matrix.map_mul, Cmat_map,
        Xmat_map]
    exact congrFun (congrFun h1 p.1) p.2
  constructor
  · rintro ⟨hdet, hc, hnr⟩ a
    rcases a with _ | _ | p
    · exact hdisc.2 hnr
    · simp only [vd_tpoly, map_sub, map_one, vd_eval_det, sub_eq_zero]; exact hdet
    · simp only [vd_tpoly, hcomm, hc, sub_self, Matrix.zero_apply]
  · intro h
    refine ⟨?_, ?_, hdisc.1 (h none)⟩
    · have := h (some none)
      simp only [vd_tpoly, map_sub, map_one, vd_eval_det, sub_eq_zero] at this
      exact this
    · ext a b
      have h1 : (toMat x * g - g * toMat x) a b = 0 :=
        (hcomm (a, b)).symm.trans (h (some (some (a, b))))
      exact sub_eq_zero.1 h1

private theorem vd_tpoly_deg (g : Matrix n n L) (hn : 2 ≤ Fintype.card n) :
    ∏ a : Option (Option (n × n)), max 1 (vd_tpoly g a).totalDegree ≤
      Fintype.card n * (Fintype.card n * (2 * Fintype.card n - 1)) := by
  set N := Fintype.card n
  rw [Fintype.prod_option, Fintype.prod_option]
  have h1 : ∀ p : n × n, max 1 (vd_tpoly g (some (some p))).totalDegree = 1 := by
    intro p
    refine max_eq_left ?_
    simp only [vd_tpoly, Matrix.sub_apply, Matrix.mul_apply]
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;>
      refine (totalDegree_finsetSum_le fun c _ => ?_)
    · refine (totalDegree_mul _ _).trans ?_
      simp [Xmat, Cmat, totalDegree_X]
    · refine (totalDegree_mul _ _).trans ?_
      simp [Xmat, Cmat, totalDegree_X]
  simp only [h1, Finset.prod_const_one, mul_one]
  have h2 : max 1 (vd_tpoly g none).totalDegree ≤ N * (2 * N - 1) := by
    refine max_le (Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))) ?_
    exact totalDegree_discPoly_le
  have h3 : max 1 (vd_tpoly g (some none)).totalDegree ≤ N := by
    refine max_le (by omega) ?_
    simp only [vd_tpoly]
    refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
    refine (totalDegree_det_le _ 1 fun i j => ?_).trans (le_of_eq (mul_one _))
    simp [Xmat, totalDegree_X]
  calc max 1 (vd_tpoly g none).totalDegree * max 1 (vd_tpoly g (some none)).totalDegree
      ≤ N * (2 * N - 1) * N := Nat.mul_le_mul h2 h3
    _ = N * (N * (2 * N - 1)) := by ring

end Proofs

/-- **Proposition 5.4 (i)** (BDH `pr:vardeg`). For `χ` separable, `{y ∈ SL_n(L) : χ_y = χ}` is
closed, of dimension at most `n² - n` and degree at most `n!`. -/
theorem charpolyVar_spec (hT : TextbookFacts) [IsAlgClosed L] (hn : 2 ≤ Fintype.card n)
    {χ : Polynomial L} (hχ : χ.Separable) :
    IsZariskiClosed (charpolyVar n χ) ∧
      vdim (charpolyVar n χ) ≤ ((Fintype.card n ^ 2 - Fintype.card n : ℕ) : WithBot ℕ∞) ∧
      varietyDegree (charpolyVar n χ) ≤ (Fintype.card n).factorial := by
  rcases (charpolyVar n χ).eq_empty_or_nonempty with he | hne
  · rw [he]
    exact ⟨isZariskiClosed_empty, by rw [vdim_eq_bot_iff.2 rfl]; exact bot_le,
      by rw [varietyDegree_empty]; simp⟩
  · have hD : DegreeHypersurfaceThm := hT.2.2.2.1
    obtain ⟨y0, hy0SL, hy0⟩ := hne
    have hdegχ : χ.natDegree = Fintype.card n := hy0 ▸ Matrix.charpoly_natDegree_eq_dim _
    obtain ⟨lam, hinj, hroot⟩ := vd_exists_roots hχ hdegχ
    have hdim := vd_charpolyVar_dim hT hn hinj hroot
    rw [vd_charpolyVar_eq ⟨y0, hy0SL, hy0⟩] at hdim ⊢
    obtain ⟨hcl, hdeg⟩ := vd_varietyDegree_iInter_le hD (Finset.range (Fintype.card n))
      (vd_cpoly (n := n) χ)
    refine ⟨hcl, hdim, hdeg.trans ?_⟩
    exact_mod_cast vd_prod_le_factorial _ _ fun k hk => vd_totalDegree_cpoly χ hk

/-- **Proposition 5.4 (ii)** (BDH `pr:vardeg`). For `g` regular semisimple, the set of elements of
the centraliser of `g` in `SL_n(L)` that are not regular semisimple is closed, of dimension at
most `n - 2` and degree at most `n · n(2n - 1)`. -/
theorem torusNonRegSSVar_spec (hT : TextbookFacts) [IsAlgClosed L] (hn : 2 ≤ Fintype.card n)
    {g : Matrix n n L} (hg : IsRegSS g) :
    IsZariskiClosed (torusNonRegSSVar g) ∧
      vdim (torusNonRegSSVar g) ≤ ((Fintype.card n - 2 : ℕ) : WithBot ℕ∞) ∧
      varietyDegree (torusNonRegSSVar g) ≤
        (Fintype.card n * (Fintype.card n * (2 * Fintype.card n - 1)) : ℕ) := by
  have hD : DegreeHypersurfaceThm := hT.2.2.2.1
  obtain ⟨hcl, hdeg⟩ := vd_varietyDegree_iInter_le hD Finset.univ (vd_tpoly g)
  rw [← vd_torus_eq] at hcl hdeg
  refine ⟨hcl, vd_torus_dim hT hn hg hcl, hdeg.trans ?_⟩
  exact_mod_cast vd_tpoly_deg g hn

end BDH
