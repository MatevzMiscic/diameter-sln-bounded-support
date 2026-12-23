import DiameterSLn.External.BoundedRank.Growth.Defs

/-!
# Centralisers of regular semisimple elements

Lemmas A and C. Over an algebraic closure `L` of `F`, a regular semisimple `g ∈ Mat_n(F)` is
conjugate to a diagonal matrix with distinct entries, and every matrix commuting with `g` becomes
diagonal under the same conjugation. Hence:

* matrices commuting with `g` commute with each other (`commute_of_commute_isRegSS`), so a
  regular semisimple element of `C(g)` has centraliser `C(g)` (`torus_eq_of_mem_of_isRegSS`);
* such a matrix is determined by its diagonal entries, which are roots of its characteristic
  polynomial, so at most `n ^ n` of them have a given characteristic polynomial
  (`ncard_commute_charpoly_le`);
* the centraliser of `g` in `Mat_n(F)` has `F`-dimension at most `n` (`finrank_centralizer_le`:
  `F`-independent matrices stay `L`-independent, and the diagonal entries give an injective
  `L`-linear map to `L ^ n`), so `|C_{SL_n(F_q)}(g)| (q - 1) ≤ n (q ^ n - 1)`
  (`card_torus_mul_le_of_pos`).
-/

open scoped Pointwise

namespace BDH

open Matrix Polynomial

variable {n : Type} [Fintype n] [DecidableEq n]

section Diagonal

variable {L : Type} [Field L]

/-- A matrix commuting with a diagonal matrix with distinct entries is diagonal. -/
theorem eq_diagonal_of_commute_diagonal {d : n → L} (hd : Function.Injective d)
    {w : Matrix n n L} (hw : w * diagonal d = diagonal d * w) : w = diagonal w.diag := by
  ext i j
  have h := congrFun (congrFun hw i) j
  rw [mul_diagonal, diagonal_mul] at h
  by_cases hij : i = j
  · subst hij; simp
  · rw [diagonal_apply_ne _ hij]
    have : (d j - d i) * w i j = 0 := by rw [sub_mul]; rw [mul_comm (d j)] ; rw [h]; ring
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd (hd (sub_eq_zero.1 h0)).symm hij
    · exact h0

/-- A matrix whose characteristic polynomial splits with distinct roots is diagonalisable, with
distinct diagonal entries that are roots of the characteristic polynomial. -/
theorem exists_units_conj_diagonal {G : Matrix n n L} (hs : G.charpoly.Splits)
    (hnd : G.charpoly.roots.Nodup) :
    ∃ (U : (Matrix n n L)ˣ) (d : n → L), Function.Injective d ∧
      (U⁻¹).val * G * U = diagonal d := by
  classical
  set R := G.charpoly.roots.toFinset
  have hcard : R.card = Fintype.card n := by
    rw [Multiset.toFinset_card_of_nodup hnd, ← hs.natDegree_eq_card_roots,
      charpoly_natDegree_eq_dim]
  let e : n ≃ R := Fintype.equivOfCardEq (by simp [hcard])
  let d : n → L := fun i => (e i : L)
  have hd : Function.Injective d := fun i j h => e.injective (Subtype.ext h)
  have hroot : ∀ i, G.charpoly.eval (d i) = 0 := fun i => by
    have := (e i).2
    simp only [R, Multiset.mem_toFinset] at this
    exact (mem_roots (charpoly_monic G).ne_zero).1 this
  have hv : ∀ i, ∃ v : n → L, v ≠ 0 ∧ (scalar n (d i) - G) *ᵥ v = 0 := fun i => by
    obtain ⟨v, hv0, hv⟩ := (exists_mulVec_eq_zero_iff (M := scalar n (d i) - G)).2 (by rw [← eval_charpoly]; exact hroot i)
    exact ⟨v, hv0, hv⟩
  choose v hv0 hv using hv
  have hGv : ∀ i, G *ᵥ v i = d i • v i := fun i => by
    have := hv i
    rw [sub_mulVec, sub_eq_zero] at this
    rw [← this]
    ext a
    simp [mulVec, dotProduct, diagonal, scalar_apply]
  have hli : LinearIndependent L v :=
    Module.End.eigenvectors_linearIndependent' (toLin' G) d hd v fun i =>
      ⟨Module.End.mem_eigenspace_iff.2 (by simpa using hGv i), hv0 i⟩
  let P : Matrix n n L := (of v)ᵀ
  have hP : IsUnit P := by
    rw [← linearIndependent_cols_iff_isUnit]
    simpa [P] using hli
  have hGP : G * P = P * diagonal d := by
    ext a i
    have := congrFun (hGv i) a
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [mul_diagonal]
    simp [P, mul_apply, this, mul_comm]
  obtain ⟨U, hU⟩ := hP
  refine ⟨U, d, hd, ?_⟩
  rw [mul_assoc, hU, hGP, ← mul_assoc, ← hU, Units.inv_mul, one_mul]

/-- In the eigenbasis of `G`, a matrix commuting with `G` is diagonal. -/
theorem conj_eq_diagonal_of_commute {G : Matrix n n L} {U : (Matrix n n L)ˣ} {d : n → L}
    (hd : Function.Injective d) (hU : (U⁻¹).val * G * U = diagonal d) {w : Matrix n n L}
    (hw : w * G = G * w) :
    (U⁻¹).val * w * U = diagonal ((U⁻¹).val * w * U).diag := by
  apply eq_diagonal_of_commute_diagonal hd
  rw [← hU]
  simp only [mul_assoc, Units.mul_inv_cancel_left]
  rw [← mul_assoc w G, hw, mul_assoc]

theorem eq_of_conj_eq {U : (Matrix n n L)ˣ} {a b : Matrix n n L}
    (h : (U⁻¹).val * a * U = (U⁻¹).val * b * U) : a = b := by
  have := congrArg (fun x => U.val * x * (U⁻¹).val) h
  simpa [mul_assoc] using this

/-- Two matrices commuting with a matrix with distinct eigenvalues commute. -/
theorem commute_of_commute_conj_diagonal {G : Matrix n n L} {U : (Matrix n n L)ˣ} {d : n → L}
    (hd : Function.Injective d) (hU : (U⁻¹).val * G * U = diagonal d) {a b : Matrix n n L}
    (ha : a * G = G * a) (hb : b * G = G * b) : a * b = b * a := by
  apply eq_of_conj_eq (U := U)
  have e : ∀ x y : Matrix n n L, (U⁻¹).val * (x * y) * U =
      ((U⁻¹).val * x * U) * ((U⁻¹).val * y * U) := fun x y => by
    simp only [mul_assoc, Units.mul_inv_cancel_left]
  rw [e, e, conj_eq_diagonal_of_commute hd hU ha, conj_eq_diagonal_of_commute hd hU hb]
  exact (commute_diagonal _ _).eq

end Diagonal

section RegSS

variable {F : Type} [Field F]

/-- A regular semisimple matrix over `F` is diagonalisable over an algebraic closure of `F`, with
distinct eigenvalues. -/
theorem exists_units_conj_diagonal_of_isRegSS {g : Matrix n n F} (hg : IsRegSS g) :
    ∃ (U : (Matrix n n (AlgebraicClosure F))ˣ) (d : n → AlgebraicClosure F),
      Function.Injective d ∧
      (U⁻¹).val * g.map (algebraMap F (AlgebraicClosure F)) * U = diagonal d := by
  apply exists_units_conj_diagonal
  · exact IsAlgClosed.splits _
  · rw [charpoly_map]
    exact nodup_roots (Polynomial.Separable.map hg)

omit [DecidableEq n] in
theorem map_commute {g y : Matrix n n F} (h : y * g = g * y) :
    y.map (algebraMap F (AlgebraicClosure F)) * g.map (algebraMap F (AlgebraicClosure F)) =
      g.map (algebraMap F (AlgebraicClosure F)) * y.map (algebraMap F (AlgebraicClosure F)) := by
  rw [← Matrix.map_mul, h, Matrix.map_mul]

/-- **Lemma A(b), commutativity.** Two matrices commuting with a regular semisimple matrix
commute with each other. -/
theorem commute_of_commute_isRegSS {g y z : Matrix n n F} (hg : IsRegSS g)
    (hy : y * g = g * y) (hz : z * g = g * z) : y * z = z * y := by
  obtain ⟨U, d, hd, hU⟩ := exists_units_conj_diagonal_of_isRegSS hg
  apply Matrix.map_injective (algebraMap F (AlgebraicClosure F)).injective
  dsimp only
  rw [Matrix.map_mul, Matrix.map_mul]
  exact commute_of_commute_conj_diagonal hd hU (map_commute hy) (map_commute hz)

/-- **Lemma A(c).** At most `n ^ n` matrices commuting with a regular semisimple matrix have a
given characteristic polynomial: such a matrix is diagonal in an eigenbasis of `g`, and each of its
diagonal entries is a root of the characteristic polynomial. -/
theorem ncard_commute_charpoly_le [Finite F] {g : Matrix n n F} (hg : IsRegSS g)
    (χ : Polynomial F) :
    {y : Matrix n n F | y * g = g * y ∧ y.charpoly = χ}.ncard ≤
      Fintype.card n ^ Fintype.card n := by
  classical
  set S := {y : Matrix n n F | y * g = g * y ∧ y.charpoly = χ}
  rcases S.eq_empty_or_nonempty with hS | ⟨y₀, hy₀⟩
  · simp [hS]
  set f := algebraMap F (AlgebraicClosure F)
  obtain ⟨U, d, hd, hU⟩ := exists_units_conj_diagonal_of_isRegSS hg
  set R := (χ.map f).roots.toFinset
  let φ : Matrix n n F → n → AlgebraicClosure F := fun y => ((U⁻¹).val * y.map f * U).diag
  have hχ0 : χ.map f ≠ 0 := by
    rw [← hy₀.2, ← charpoly_map]; exact (charpoly_monic _).ne_zero
  have hmaps : ∀ y ∈ S, φ y ∈ (Fintype.piFinset fun _ : n => R : Set (n → AlgebraicClosure F)) := by
    rintro y ⟨hy, hyχ⟩
    simp only [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    have hconj := conj_eq_diagonal_of_commute hd hU (map_commute hy)
    have hc : ((U⁻¹).val * y.map f * U).charpoly = (y.map f).charpoly := by
      rw [Matrix.coe_units_inv]; exact charpoly_units_conj' U _
    have hcp : (χ.map f) = ∏ j, (X - C (φ y j)) := by
      rw [← hyχ, ← charpoly_map, ← hc, hconj, charpoly_diagonal]
    rw [Multiset.mem_toFinset, mem_roots hχ0, IsRoot.def, hcp, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hinj : Set.InjOn φ S := by
    rintro y ⟨hy, -⟩ z ⟨hz, -⟩ hyz
    have h1 := conj_eq_diagonal_of_commute hd hU (map_commute hy)
    have h2 := conj_eq_diagonal_of_commute hd hU (map_commute hz)
    apply Matrix.map_injective f.injective
    apply eq_of_conj_eq (U := U)
    rw [h1, h2]
    exact congrArg diagonal hyz
  refine (Set.ncard_le_ncard_of_injOn φ hmaps hinj).trans ?_
  rw [Set.ncard_coe_finset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ]
  apply Nat.pow_le_pow_left
  calc R.card ≤ (χ.map f).roots.card := Multiset.toFinset_card_le _
    _ ≤ (χ.map f).natDegree := card_roots' _
    _ = Fintype.card n := by
      rw [← hy₀.2, ← charpoly_map, charpoly_natDegree_eq_dim]

/-- **Lemma A(b), dimension.** The centraliser of a regular semisimple matrix in `Mat_n(F)` has
dimension at most `n`. -/
theorem finrank_centralizer_le {g : Matrix n n F} (hg : IsRegSS g) :
    Module.finrank F (Subalgebra.centralizer F ({g} : Set (Matrix n n F))) ≤ Fintype.card n := by
  classical
  set L := AlgebraicClosure F
  set f := algebraMap F L
  set C := Subalgebra.centralizer F ({g} : Set (Matrix n n F))
  obtain ⟨U, d, hd, hU⟩ := exists_units_conj_diagonal_of_isRegSS hg
  let b := Module.finBasis F C
  have hcomm : ∀ j, (b j : Matrix n n F) * g = g * b j := fun j =>
    ((Subalgebra.mem_centralizer_iff F).1 (b j).2 g rfl).symm
  -- the entries of the basis vectors, as vectors indexed by `n × n`
  let v : Fin (Module.finrank F C) → n × n → F := fun j p => (b j : Matrix n n F) p.1 p.2
  have hv : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have : ∑ j, c j • b j = 0 := by
      ext i k
      have := congrFun hc (i, k)
      simpa [v, Matrix.sum_apply] using this
    exact (Fintype.linearIndependent_iff.1 b.linearIndependent) c this
  have hvL := (linearIndependent_algebraMap_comp_iff (S := L)).2 hv
  let φ : Matrix n n L →ₗ[L] n → L :=
    diagLinearMap n L L ∘ₗ LinearMap.mulLeft L (U⁻¹).val ∘ₗ LinearMap.mulRight L U.val
  have hφ : LinearIndependent L fun j => φ ((b j : Matrix n n F).map f) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    set W := ∑ j, c j • (b j : Matrix n n F).map f
    have hW : W * g.map f = g.map f * W := by
      simp only [W, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
      exact Finset.sum_congr rfl fun j _ => congrArg _ (map_commute (hcomm j))
    have hφW : φ W = 0 := by simpa [W, map_sum, map_smul] using hc
    have hW0 : W = 0 := by
      apply eq_of_conj_eq (U := U)
      rw [conj_eq_diagonal_of_commute hd hU hW]
      have : ((U⁻¹).val * W * U).diag = 0 := by
        rw [mul_assoc]; exact hφW
      rw [this]
      simp
    apply (Fintype.linearIndependent_iff.1 hvL) c
    ext p
    have := congrFun (congrFun hW0 p.1) p.2
    simpa [W, v, f, Matrix.sum_apply] using this
  simpa using hφ.fintype_card_le_finrank

/-- The centraliser of a regular semisimple matrix in `Mat_n(F_q)` has at most `q ^ n` elements. -/
theorem card_centralizer_le [Finite F] {g : Matrix n n F} (hg : IsRegSS g) :
    Nat.card (Subalgebra.centralizer F ({g} : Set (Matrix n n F))) ≤
      Nat.card F ^ Fintype.card n := by
  rw [Module.natCard_eq_pow_finrank (K := F)]
  exact Nat.pow_le_pow_right Nat.card_pos (finrank_centralizer_le hg)

end RegSS

section Torus

variable {F : Type} [Field F]

theorem mem_torus_iff {g x : SpecialLinearGroup n F} : x ∈ torus g ↔ x.val * g.val = g.val * x.val := by
  rw [torus, Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h; exact congrArg Subtype.val h
  · intro h; exact Subtype.ext h

/-- A regular semisimple element of the centraliser of a regular semisimple `g` has the same
centraliser (BDH, proof of Theorem 5.6: a regular semisimple element lies in a unique maximal torus). -/
theorem torus_eq_of_mem_of_isRegSS {g x : SpecialLinearGroup n F} (hg : IsRegSS g.val)
    (hx : x ∈ torus g) (hxr : IsRegSS x.val) : torus x = torus g := by
  rw [mem_torus_iff] at hx
  ext y
  rw [mem_torus_iff, mem_torus_iff]
  constructor
  · intro hy
    exact commute_of_commute_isRegSS hxr hy hx.symm
  · intro hy
    exact commute_of_commute_isRegSS hg hy hx

/-- In the centraliser of a regular semisimple element there are at most `n ^ n` elements with a
given characteristic polynomial. -/
theorem ncard_torus_inter_charpolyFibre_le [Finite F] {g : SpecialLinearGroup n F}
    (hg : IsRegSS g.val) (χ : Polynomial F) :
    ((torus g : Set (SpecialLinearGroup n F)) ∩ charpolyFibre χ).ncard ≤
      Fintype.card n ^ Fintype.card n := by
  refine le_trans ?_ (ncard_commute_charpoly_le hg χ)
  refine Set.ncard_le_ncard_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  rintro x ⟨hx, hxχ⟩
  exact ⟨mem_torus_iff.1 hx, hxχ⟩

/-- **Lemma C** (torus size), for `n ≥ 1`: `|C(g)| (q - 1) ≤ n (q ^ n - 1)`. The map
`(x, a) ↦ a x` from `C(g) × F_q^×` to the nonzero elements of the centraliser of `g` in
`Mat_n(F_q)` has fibres of size at most `n`, since `a ^ n = det (a x)`. -/
theorem card_torus_mul_le_of_pos [Finite F] (hn : 0 < Fintype.card n)
    {g : SpecialLinearGroup n F} (hg : IsRegSS g.val) :
    Nat.card (torus g) * (Nat.card F - 1) ≤
      Fintype.card n * (Nat.card F ^ Fintype.card n - 1) := by
  classical
  have := Fintype.ofFinite F
  have : Nonempty n := Fintype.card_pos_iff.1 hn
  set N := Fintype.card n
  let p : Matrix n n F → Prop := fun M => M * g.val = g.val * M
  have hC : (Finset.univ.filter p).card ≤ Nat.card F ^ N := by
    refine le_trans (le_of_eq ?_) (card_centralizer_le hg)
    rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight fun M => by
      rw [Subalgebra.mem_centralizer_iff]; simp [eq_comm]
  let t := (Finset.univ.filter p).erase 0
  have ht : t.card ≤ Nat.card F ^ N - 1 := by
    rw [Finset.card_erase_of_mem (by simp [p])]
    exact Nat.sub_le_sub_right hC 1
  let π : torus g × Fˣ → Matrix n n F := fun x => (x.2 : F) • (x.1 : SpecialLinearGroup n F).val
  have hmaps : ∀ x ∈ (Finset.univ : Finset (torus g × Fˣ)), π x ∈ t := by
    rintro ⟨⟨x, hx⟩, a⟩ -
    rw [mem_torus_iff] at hx
    simp only [t, π, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, p]
    refine ⟨?_, ?_⟩
    · rw [Ne, smul_eq_zero, not_or]
      refine ⟨a.ne_zero, fun h0 => ?_⟩
      have := x.prop
      rw [h0, det_zero] at this
      exact zero_ne_one this
    · rw [Matrix.smul_mul, Matrix.mul_smul, hx]
  have hfib : ∀ M ∈ t,
      ((Finset.univ : Finset (torus g × Fˣ)).filter fun x => π x = M).card ≤ N := by
    intro M _
    refine le_trans (Finset.card_le_card_of_injOn (fun x => (x.2 : F))
      (t := (nthRoots N M.det).toFinset) ?_ ?_) ?_
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        Finset.mem_coe] at hx ⊢
      rw [Multiset.mem_toFinset, mem_nthRoots hn, ← hx]
      simp [π, N]
    · rintro ⟨⟨x, hx⟩, a⟩ hxa ⟨⟨y, hy⟩, b⟩ hyb hab
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hxa hyb hab
      have hab' : a = b := Units.ext hab
      subst hab'
      have hxy : x.val = y.val := by
        have := hxa.trans hyb.symm
        exact smul_right_injective _ a.ne_zero this
      have : x = y := Subtype.ext hxy
      subst this
      rfl
    · exact (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)
  have key := Finset.card_le_mul_card_image_of_maps_to hmaps N hfib
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_units] at key
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  calc Fintype.card (torus g) * (Fintype.card F - 1) ≤ N * t.card := key
    _ ≤ N * (Nat.card F ^ N - 1) := Nat.mul_le_mul_left _ ht
    _ = N * (Fintype.card F ^ N - 1) := by rw [Nat.card_eq_fintype_card]

end Torus

end BDH
