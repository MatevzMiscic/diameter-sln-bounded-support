import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Hyperplane
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.IdentityComponent

/-!
# `SL_n` is irreducible of dimension `n² - 1` (`SLIrredDimThm`)

*Irreducibility.* Apply `identityComponentThm` to `H = SL_n(K)` (closed). The identity component
`H₀` contains every irreducible closed subset of `SL_n` through `1`, in particular the closure of
each root subgroup `{1 + t E_ij}` (the closure of the image of the line under a polynomial map).
So `H₀` contains all elementary transvections. These generate `SL_n(K)`: by Gaussian elimination
(`Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec`) every matrix is
`L · diag(D) · L'` with `L, L'` products of transvections, and a diagonal matrix of determinant
`1` is a product of the matrices `diag(t at i, t⁻¹ at i₀)`, each a product of six transvections
(`w(t) w(-1)` with `w(a) = x_ij(a) x_ji(-a⁻¹) x_ij(a)`). Hence `H₀ = SL_n(K)` and `SL_n` is
irreducible.

*Dimension.* `SL_n = 𝔸^{n²} ∩ {det - 1 = 0}` is its own unique irreducible component, so Krull's
principal ideal theorem (`vdim_le_vdim_add_one_of_isIrredComponent_inter_zeroSet`) gives
`n² ≤ dim SL_n + 1`; and `SL_n ⊊ 𝔸^{n²}` (the zero matrix, `n ≥ 1`) gives `dim SL_n < n²`. For
`n = 0`, `SL_n = 𝔸^0` is a point and `n² - 1 = 0` in `ℕ`.
-/

open MvPolynomial Matrix

namespace BDH

namespace SLIrredAux

open StarAux

/-! ### Elementary matrix identities -/

section Group

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- `w(a) = x_ij(a) x_ji(-a⁻¹) x_ij(a)`. -/
private theorem w_eq {i j : n} (hij : i ≠ j) {a : K} (ha : a ≠ 0) :
    transvection i j a * transvection j i (-a⁻¹) * transvection i j a =
      1 - single i i 1 - single j j 1 + single i j a - single j i a⁻¹ := by
  simp (disch := first | exact hij | exact hij.symm) only [transvection, add_mul, mul_add,
    one_mul, mul_one, single_mul_single_same, single_mul_single_of_ne]
  ext a' b'
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, single_apply, one_apply]
  by_cases h1 : i = a' <;> by_cases h2 : j = a' <;> by_cases h3 : i = b' <;>
    by_cases h4 : j = b' <;> simp_all

/-- `diag(t at i, t⁻¹ at j) = w(t) w(-1)`. -/
private theorem diag_eq {i j : n} (hij : i ≠ j) {t : K} (ht : t ≠ 0) :
    diagonal (fun k => if i = k then t else if j = k then t⁻¹ else 1) =
      (transvection i j t * transvection j i (-t⁻¹) * transvection i j t) *
        (transvection i j (-1) * transvection j i (-(-1)⁻¹) * transvection i j (-1)) := by
  rw [w_eq hij ht, w_eq hij (neg_ne_zero.2 one_ne_zero)]
  simp (disch := first | exact hij | exact hij.symm) only [add_mul, mul_add, sub_mul, mul_sub,
    one_mul, mul_one, single_mul_single_same, single_mul_single_of_ne]
  ext a' b'
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, single_apply, one_apply,
    diagonal_apply]
  by_cases h1 : i = a' <;> by_cases h2 : j = a' <;> by_cases h3 : i = b' <;>
    by_cases h4 : j = b' <;> by_cases h5 : a' = b' <;> simp_all

/-- A subgroup of `SL_n(K)` containing every elementary transvection is all of `SL_n(K)`. -/
private theorem eq_top_of_transvection_mem (H : Subgroup (SpecialLinearGroup n K))
    (hH : ∀ (i j : n) (hij : i ≠ j) (c : K), SpecialLinearGroup.transvection hij c ∈ H) :
    H = ⊤ := by
  have hmul : ∀ {A B : Matrix n n K}, (∃ u ∈ H, (u : Matrix n n K) = A) →
      (∃ u ∈ H, (u : Matrix n n K) = B) → ∃ u ∈ H, (u : Matrix n n K) = A * B := by
    rintro A B ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u * v, H.mul_mem hu hv, Matrix.SpecialLinearGroup.coe_mul u v⟩
  have htr : ∀ (i j : n), i ≠ j → ∀ c : K, ∃ u ∈ H, (u : Matrix n n K) = transvection i j c :=
    fun i j hij c => ⟨_, hH i j hij c, rfl⟩
  have hlist : ∀ L : List (TransvectionStruct n K),
      ∃ u ∈ H, (u : Matrix n n K) = (L.map TransvectionStruct.toMatrix).prod := by
    intro L
    induction L with
    | nil => exact ⟨1, H.one_mem, by simp⟩
    | cons t L ih =>
      simp only [List.map_cons, List.prod_cons]
      exact hmul (htr t.i t.j t.hij t.c) ih
  have hdiag2 : ∀ i j : n, i ≠ j → ∀ t : K, t ≠ 0 → ∃ u ∈ H, (u : Matrix n n K) =
      diagonal (fun k => if i = k then t else if j = k then t⁻¹ else 1) := by
    intro i j hij t ht
    rw [diag_eq hij ht]
    exact hmul (hmul (hmul (htr i j hij _) (htr j i hij.symm _)) (htr i j hij _))
      (hmul (hmul (htr i j hij _) (htr j i hij.symm _)) (htr i j hij _))
  have hdiag : ∀ D : n → K, ∏ k, D k = 1 → ∃ u ∈ H, (u : Matrix n n K) = diagonal D := by
    intro D hD
    rcases isEmpty_or_nonempty n with hn | ⟨⟨i0⟩⟩
    · exact ⟨1, H.one_mem, by ext a; exact (hn.false a).elim⟩
    have hD0 : ∀ k, D k ≠ 0 := fun k hk => by
      rw [Finset.prod_eq_zero (Finset.mem_univ k) hk] at hD
      exact zero_ne_one hD
    let e : n → n → K := fun j k => if j = k then D j else if i0 = k then (D j)⁻¹ else 1
    have hs : ∀ s : Finset n, i0 ∉ s →
        ∃ u ∈ H, (u : Matrix n n K) = diagonal (∏ j ∈ s, e j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; exact ⟨1, H.one_mem, by simp⟩
      | insert a s ha ih =>
        intro h0
        have ha0 : a ≠ i0 := fun h => h0 (h ▸ Finset.mem_insert_self a s)
        rw [Finset.prod_insert ha,
          show diagonal (e a * ∏ x ∈ s, e x) = diagonal (e a) * diagonal (∏ x ∈ s, e x) from
            (diagonal_mul_diagonal _ _).symm]
        refine hmul ?_ (ih fun h => h0 (Finset.mem_insert_of_mem h))
        exact hdiag2 a i0 ha0 (D a) (hD0 a)
    obtain ⟨u, hu, hu'⟩ := hs (Finset.univ.erase i0) (Finset.notMem_erase _ _)
    refine ⟨u, hu, hu'.trans (congrArg diagonal ?_)⟩
    funext k
    rw [Finset.prod_apply]
    by_cases hk : k = i0
    · subst hk
      have he : ∀ j ∈ Finset.univ.erase k, e j k = (D j)⁻¹ := fun j hj => by
        simp [e, Finset.ne_of_mem_erase hj]
      rw [Finset.prod_congr rfl he, Finset.prod_inv_distrib]
      have h1 := Finset.mul_prod_erase Finset.univ D (Finset.mem_univ k)
      rw [hD] at h1
      exact inv_eq_of_mul_eq_one_right (by rw [mul_comm]; exact h1)
    · rw [Finset.prod_eq_single k]
      · simp [e]
      · intro b _ hb
        simp [e, hb, Ne.symm hk]
      · intro h
        exact absurd (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩) h
  rw [eq_top_iff]
  intro g _
  obtain ⟨L, L', D, hg⟩ :=
    Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec (g : Matrix n n K)
  have hdet : ∏ k, D k = 1 := by
    have := g.2
    rw [hg, det_mul, det_mul, TransvectionStruct.det_toMatrix_prod,
      TransvectionStruct.det_toMatrix_prod, det_diagonal] at this
    simpa using this
  obtain ⟨u, hu, hu'⟩ := hmul (hmul (hlist L) (hdiag D hdet)) (hlist L')
  have : u = g := Subtype.ext (hu'.trans hg.symm)
  exact this ▸ hu

end Group

/-! ### Irreducibility -/

section Irred

variable {K : Type} [Field K] {n : Type} [Fintype n] [DecidableEq n]

private theorem vI_univ' [Infinite K] {ι : Type} :
    vanishingIdeal K (Set.univ : Set (ι → K)) = ⊥ := by
  ext p
  simp only [mem_vanishingIdeal', Set.mem_univ, true_implies, Ideal.mem_bot]
  constructor
  · intro h
    exact MvPolynomial.funext fun x => by simp [h x]
  · rintro rfl x
    simp

private theorem isIrreducibleVariety_univ [Infinite K] {ι : Type} :
    IsIrreducibleVariety (Set.univ : Set (ι → K)) := by
  refine ⟨isZariskiClosed_univ, ?_⟩
  rw [vI_univ']
  exact Ideal.isPrime_bot

private theorem sgSet_top : sgSet (⊤ : Subgroup (SpecialLinearGroup n K)) = SLvar n K := by
  ext x
  rw [mem_sgSet_iff']
  exact ⟨fun ⟨hx, _⟩ => hx, fun hx => ⟨hx, Subgroup.mem_top _⟩⟩

private theorem SLvar_eq_zeroSet :
    SLvar n K = zeroSet ((Xmat : Matrix n n (MvPolynomial (n × n) K)).det - 1) := by
  ext x
  simp only [zeroSet, mem_SLvar_iff, Set.mem_ofPred_eq, map_sub, map_one, sub_eq_zero]
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Xmat_map]

/-- The root subgroup curve `t ↦ 1 + t E_ij`. -/
private noncomputable def trPM (i j : n) : PolyMap K (Fin 1) (n × n) :=
  pmat (transvection i j (X 0))

set_option linter.unusedFintypeInType false in
private theorem trPM_eval (i j : n) (x : Fin 1 → K) :
    (trPM i j : PolyMap K (Fin 1) (n × n)).eval x = matPt (transvection i j (x 0)) := by
  rw [trPM, pmat_eval]
  congr 1
  ext a b
  simp only [transvection, map_apply, Matrix.add_apply, one_apply, single_apply]
  split_ifs <;> simp

theorem isIrreducibleVariety_SLvar [IsAlgClosed K] : IsIrreducibleVariety (SLvar n K) := by
  have hcl : IsZariskiClosed (sgSet (⊤ : Subgroup (SpecialLinearGroup n K))) := by
    rw [sgSet_top]
    exact isZariskiClosed_SLvar
  obtain ⟨H₀, -, hirr, hmax⟩ := identityComponentThm K n ⊤ hcl
  have hH₀ : H₀ = ⊤ := by
    apply eq_top_of_transvection_mem
    intro i j hij c
    rw [← matPt_mem_sgSet_iff]
    refine hmax (zcl ((trPM i j : PolyMap K (Fin 1) (n × n)).eval '' Set.univ))
      (isIrreducibleVariety_zcl_image isIrreducibleVariety_univ _) ?_ ?_ ?_
    · rw [sgSet_top]
      apply zcl_subset' isZariskiClosed_SLvar
      rintro _ ⟨x, -, rfl⟩
      rw [trPM_eval]
      exact det_transvection_of_ne i j hij _
    · apply subset_zcl'
      exact ⟨0, trivial, by rw [trPM_eval]; simp⟩
    · apply subset_zcl'
      exact ⟨fun _ => c, trivial, by rw [trPM_eval]; rfl⟩
  rw [hH₀, sgSet_top] at hirr
  exact hirr

end Irred

end SLIrredAux

open SLIrredAux StarAux in
/-- **`SL_n` is an irreducible variety of dimension `n² - 1`** (any `n`, including `n ≤ 1`). -/
theorem sLIrredDimThm : SLIrredDimThm := by
  intro K _ _ n _ _
  have hirr : IsIrreducibleVariety (SLvar n K) := isIrreducibleVariety_SLvar
  refine ⟨hirr, ?_⟩
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i0⟩⟩
  · have hSL : SLvar n K = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      exact Matrix.det_isEmpty
    rw [hSL, vdim_univ, slDim, Fintype.card_prod, Fintype.card_eq_zero]
    rfl
  · have hU : IsIrreducibleVariety (Set.univ : Set (n × n → K)) := isIrreducibleVariety_univ
    have hne : SLvar n K ≠ Set.univ := by
      intro h
      have h0 : (0 : n × n → K) ∈ SLvar n K := h ▸ Set.mem_univ _
      have : (toMat (0 : n × n → K)).det = 0 := by
        have h0' : toMat (0 : n × n → K) = 0 := by ext a b; rfl
        have : Nonempty n := ⟨i0⟩
        rw [h0', det_zero]
      rw [mem_SLvar_iff, this] at h0
      exact zero_ne_one h0
    have hlt := vdim_lt_of_ssubset hU isZariskiClosed_SLvar (Set.subset_univ _) hne
    have hC : IsIrredComponent (SLvar n K)
        (Set.univ ∩ zeroSet ((Xmat : Matrix n n (MvPolynomial (n × n) K)).det - 1)) := by
      rw [Set.univ_inter, ← SLvar_eq_zeroSet]
      exact ⟨hirr, subset_rfl, fun C' _ h1 h2 => subset_antisymm h2 h1⟩
    have hle := vdim_le_vdim_add_one_of_isIrredComponent_inter_zeroSet hU _ hC
    obtain ⟨d, -, hd⟩ := exists_vdim_eq_nat (IsIrreducibleVariety.nonempty hirr)
    rw [vdim_univ, hd, Fintype.card_prod] at hlt hle
    have h1 : d < Fintype.card n * Fintype.card n := by exact_mod_cast hlt
    have h2 : Fintype.card n * Fintype.card n ≤ d + 1 := by exact_mod_cast hle
    rw [hd, slDim]
    congr 1
    rw [sq]
    omega

end BDH
