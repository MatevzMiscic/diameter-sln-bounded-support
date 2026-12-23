import DiameterSLn.External.BoundedRank.DimEst.Stair
import DiameterSLn.External.BoundedRank.DimEst.Constants

/-!
# The dimensional estimate for `SL_n(F_q)` (BDH Theorem 4.5)

Inputs: Proposition 4.4', the constants `BDH.C1` with (4.13), (4.14), `SLIrredDimThm`, and the
elementary facts on components (reduction to irreducible `V`).

The proof is carried out for `A ⊆ SL_n(F)` finite, `F` any field and the varieties over any
algebraically closed `L ⊇ F` (`ncard_ptsIn_pow_le_of_finite`; used with `F = L = k` by
`Cited.BajpaiDona`); the finite-field statements are its case `L = AlgebraicClosure F`.
-/

open scoped Pointwise

open MvPolynomial

namespace BDH

/-- A nonempty closed subset of `SL_n` has degree at least `1` (via Heintz: a set of degree `0`
is cut out by constants, so it is empty or everything). -/
lemma one_le_of_subset_SLvar (hH : HeintzThm) {n : Type} [Fintype n] [DecidableEq n]
    [Nonempty n] {K : Type} [Field K] [IsAlgClosed K] {V : Set (n × n → K)}
    (hVc : IsZariskiClosed V) (hVG : V ⊆ SLvar n K) (hne : V.Nonempty) {D : ℕ}
    (hD : varietyDegree V ≤ D) : 1 ≤ D := by
  by_contra h0
  have hD0 : D = 0 := by omega
  subst hD0
  have hx : (0 : n × n → K) ∉ V := by
    intro h
    have h' : (toMat (0 : n × n → K)).det = 1 := hVG h
    have h0 : toMat (0 : n × n → K) = 0 := by ext i j; rfl
    rw [h0, Matrix.det_zero] at h'
    exact zero_ne_one h'
  obtain ⟨f, hfdeg, hfV, hf0⟩ := MvPolynomial.exists_eval_ne_zero_of_varietyDegree_le hH hVc
    (B := 0) (by simpa using hD) hx
  obtain ⟨y, hy⟩ := hne
  have hfC : f = C (f.coeff 0) := totalDegree_eq_zero_iff_eq_C.1 (by omega)
  have h1 := hfV y hy
  rw [hfC, eval_C] at h1 hf0
  exact hf0 h1

private lemma sum_C1_le {δ d : ℕ} (hd : d ≤ δ) {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, C1 δ d (f i) ≤ C1 δ d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Nat.add_le_add_left ih _).trans (C1_add_le hd)

lemma slDim_ge_three {n : Type} [Fintype n] (hn : 2 ≤ Fintype.card n) :
    3 ≤ slDim n := by
  have : 4 ≤ Fintype.card n ^ 2 := by nlinarith
  simp only [slDim]; omega

private lemma finite_pow {G : Type*} [Monoid G] {A : Set G} (hA : A.Finite) (k : ℕ) :
    (A ^ k).Finite := by
  induction k with
  | zero => rw [pow_zero]; exact Set.finite_one
  | succ k ih => rw [pow_succ]; exact ih.mul hA

lemma one_le_ncard_pow {G : Type*} [Monoid G] {A : Set G} (hAf : A.Finite) (h1 : 1 ∈ A)
    (k : ℕ) : (1 : ℝ) ≤ ((A ^ k).ncard : ℝ) := by
  have : 0 < (A ^ k).ncard := (Set.ncard_pos (finite_pow hAf k)).2 ⟨1, Set.one_mem_pow h1⟩
  exact_mod_cast this

private lemma ncard_ptsIn_le_ncard_pow {n : Type} [Fintype n] [DecidableEq n] {F L : Type}
    [Field F] [Field L] [Algebra F L] {A : Set (Matrix.SpecialLinearGroup n F)}
    (hAf : A.Finite) (h1 : 1 ∈ A) {m k : ℕ} (hmk : m ≤ k) (W : Set (n × n → L)) :
    ((ptsIn L (A ^ m) W).ncard : ℝ) ≤ ((A ^ k).ncard : ℝ) := by
  exact_mod_cast (Set.ncard_le_ncard (Set.sep_subset _ _) (finite_pow hAf m)).trans
    (Set.ncard_le_ncard (Set.pow_subset_pow_right h1 hmk) (finite_pow hAf k))

private lemma ncard_ptsIn_mono {n : Type} [Fintype n] [DecidableEq n] {F L : Type}
    [Field F] [Field L] [Algebra F L] {S : Set (Matrix.SpecialLinearGroup n F)} (hS : S.Finite)
    {W W' : Set (n × n → L)} (h : W ⊆ W') : (ptsIn L S W).ncard ≤ (ptsIn L S W').ncard :=
  Set.ncard_le_ncard (fun _ hg => ⟨hg.1, h hg.2⟩) (hS.subset (Set.sep_subset _ _))

private lemma C1_rpow_mono {δ d₁ d₂ D : ℕ} {N : ℝ} (hN1 : 1 ≤ N) (hδ : 1 ≤ δ) (h12 : d₁ ≤ d₂)
    (h2 : d₂ ≤ δ) (hD1 : 1 ≤ D) :
    (C1 δ d₁ D : ℝ) * N ^ ((d₁ : ℝ) / δ) ≤ (C1 δ d₂ D : ℝ) * N ^ ((d₂ : ℝ) / δ) :=
  mul_le_mul (by exact_mod_cast C1_mono_d hD1 hδ h12 h2)
    (Real.rpow_le_rpow_of_exponent_le hN1
      (div_le_div_of_nonneg_right (by exact_mod_cast h12) (Nat.cast_nonneg _)))
    (Real.rpow_nonneg (by linarith) _) (Nat.cast_nonneg _)

/-- The arithmetic of the two cases of the induction step (BDH), given (4.13) and (4.14). Here `X
= |A^m ∩ V|`, `N = |A^{C₂(m)}|`, `cW = C₁(d - 1, deg (V ∩ E))`. -/
private lemma two_cases {δ d ℓ : ℕ} {X N cW Pc C : ℝ} (hdlt : d < δ)
    (hℓ2 : 2 ≤ ℓ) (hX0 : 0 ≤ X) (hN1 : 1 ≤ N) (hXN : X ≤ N) (hcW : 0 ≤ cW) (hC0 : 0 ≤ C)
    (hmain : X ^ ℓ ≤ Pc * N ^ ((ℓ : ℝ) * d / δ) +
      ℓ * (cW * N ^ (((d : ℝ) - 1) / δ)) * X ^ (ℓ - 1))
    (h413 : 2 * Pc ≤ C ^ ℓ)
    (h414 : (2 * ℓ * cW) ^ (((δ : ℝ) - d) / ((δ : ℝ) - d + 1)) ≤ C) :
    X ≤ C * N ^ ((d : ℝ) / δ) := by
  have hN0 : 0 < N := by linarith
  have hdR : (d : ℝ) < δ := by exact_mod_cast hdlt
  set Y := cW * N ^ (((d : ℝ) - 1) / δ) with hYdef
  have hY0 : 0 ≤ Y := mul_nonneg hcW (Real.rpow_nonneg hN0.le _)
  have h2ℓ : (0 : ℝ) ≤ 2 * ℓ := by positivity
  rcases le_or_gt (2 * ℓ * Y) X with hcase | hcase
  · -- Case 1.
    have hXl : X ^ ℓ = X ^ (ℓ - 1) * X := by
      rw [← pow_succ]; congr 1; omega
    have h2 : 2 * (ℓ * Y * X ^ (ℓ - 1)) ≤ X ^ ℓ := by
      rw [hXl]
      calc 2 * (ℓ * Y * X ^ (ℓ - 1)) = X ^ (ℓ - 1) * (2 * ℓ * Y) := by ring
        _ ≤ X ^ (ℓ - 1) * X := mul_le_mul_of_nonneg_left hcase (pow_nonneg hX0 _)
    have hP := Real.rpow_nonneg hN0.le ((ℓ : ℝ) * d / δ)
    have h4 := mul_le_mul_of_nonneg_right h413 hP
    have h3 : X ^ ℓ ≤ (C * N ^ ((d : ℝ) / δ)) ^ ℓ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hN0.le, show (d : ℝ) / δ * ℓ = ℓ * d / δ by ring]
      linarith
    exact (pow_le_pow_iff_left₀ hX0 (mul_nonneg hC0 (Real.rpow_nonneg hN0.le _))
      (by omega)).1 h3
  · -- Case 2, with `r = ρ = (δ - d) / (δ - d + 1)`.
    set ρ : ℝ := ((δ : ℝ) - d) / ((δ : ℝ) - d + 1) with hρ
    have hρ0 : 0 ≤ ρ := div_nonneg (by linarith) (by linarith)
    have hρ1 : 0 ≤ 1 - ρ := by
      rw [sub_nonneg, hρ, div_le_one (by linarith)]; linarith
    have hexp2 : ((d : ℝ) - 1) / δ * ρ + (1 - ρ) = (d : ℝ) / δ := by
      rw [hρ]
      have h1' : (δ : ℝ) - d + 1 ≠ 0 := by linarith
      have h2' : (δ : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    have e1 : (2 * ℓ * Y) ^ ρ = (2 * ℓ * cW) ^ ρ * N ^ (((d : ℝ) - 1) / δ * ρ) := by
      rw [hYdef, ← mul_assoc (2 * (ℓ : ℝ)) cW, Real.mul_rpow (mul_nonneg h2ℓ hcW)
        (Real.rpow_nonneg hN0.le _), ← Real.rpow_mul hN0.le]
    calc X = X ^ ρ * X ^ (1 - ρ) := by
          rw [← Real.rpow_add' hX0 (by simp), add_sub_cancel, Real.rpow_one]
      _ ≤ (2 * ℓ * Y) ^ ρ * N ^ (1 - ρ) :=
          mul_le_mul (Real.rpow_le_rpow hX0 hcase.le hρ0) (Real.rpow_le_rpow hX0 hXN hρ1)
            (Real.rpow_nonneg hX0 _) (Real.rpow_nonneg (mul_nonneg h2ℓ hY0) _)
      _ = (2 * ℓ * cW) ^ ρ * N ^ ((d : ℝ) / δ) := by
          rw [e1, mul_assoc ((2 * ℓ * cW) ^ ρ), ← Real.rpow_add hN0, hexp2]
      _ ≤ _ := mul_le_mul_of_nonneg_right h414 (Real.rpow_nonneg hN0.le _)

/-- The induction step of Theorem 4.5' for irreducible `W` with `0 < dim W < δ`, given the
bound for all closed subsets of `SL_n` of smaller dimension. -/
private lemma irred_step (hT : TextbookFacts) (hH : HeintzThm) {n : Type} [Fintype n]
    [DecidableEq n] (hn : 2 ≤ Fintype.card n) {F L : Type} [Field F] [Field L] [IsAlgClosed L]
    [Algebra F L]
    {A : Set (Matrix.SpecialLinearGroup n F)} (hAfin : A.Finite) (h1 : 1 ∈ A)
    (hA : AdIrred (slMap n F L ''
      (Submonoid.closure A : Set (Matrix.SpecialLinearGroup n F)))) {m : ℕ} (hm : 1 ≤ m) {d : ℕ}
    (hd0 : 0 < d)
    (hdlt : d < slDim n)
    (IH : ∀ d' < d, ∀ V : Set (n × n → L), IsZariskiClosed V →
      V ⊆ SLvar n L → vdim V = d' → ∀ D : ℕ, varietyDegree V ≤ D →
      ((ptsIn L (A ^ m) V).ncard : ℝ) ≤ (C1 (slDim n) d' D : ℝ) *
        ((A ^ (slDim n * (m + slDim n - 1))).ncard : ℝ) ^ ((d' : ℝ) / (slDim n : ℝ)))
    {W : Set (n × n → L)} (hW : IsIrreducibleVariety W)
    (hWG : W ⊆ SLvar n L) (hWd : vdim W = d) {D0 : ℕ}
    (hD0 : varietyDegree W = D0) :
    ((ptsIn L (A ^ m) W).ncard : ℝ) ≤ (C1 (slDim n) d D0 : ℝ) *
      ((A ^ (slDim n * (m + slDim n - 1))).ncard : ℝ) ^ ((d : ℝ) / (slDim n : ℝ)) := by
  classical
  have hDegHyp : DegreeHypersurfaceThm := hT.2.2.2.1
  have hδ3 := slDim_ge_three hn
  have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  have hD01 : 1 ≤ D0 :=
    one_le_of_subset_SLvar hH hW.1 hWG (IsIrreducibleVariety.nonempty hW) hD0.le
  obtain ⟨ℓ, hℓ2, hℓd, Fs, u, E, hFs, hu, hEc, hWE, hEdeg, hstair⟩ :=
    exists_stair_of_adIrred (L := L) hT hH hn hAfin h1 hA hW hWG hWd
      hd0 hdlt hD0 hm
  set δ := slDim n with hδdef
  set N : ℝ := ((A ^ (δ * (m + δ - 1))).ncard : ℝ) with hN
  have hN1 : 1 ≤ N := one_le_ncard_pow hAfin h1 _
  have hN0 : 0 < N := by linarith
  have hδR : (0 : ℝ) < δ := by exact_mod_cast (show 0 < δ by omega)
  have hℓδ : ℓ ≤ δ := by omega
  -- The sets `F_j` (induction hypothesis in dimension `u_j < d`).
  have hFj : ∀ j ∈ Finset.Icc 1 (ℓ - 1),
      ((ptsIn L (A ^ m) (Fs j)).ncard : ℝ) ≤
        (C1 δ (d - 1) (2 ^ δ * ℓ ^ (δ - 1) * D0 ^ (j + 1)) : ℝ) * N ^ ((u j : ℝ) / δ) := by
    intro j hj
    obtain ⟨hFc, hFW, hFne, hFd, hFdeg⟩ := hFs j hj
    have hlt : u j < d := by
      have := vdim_lt_of_ssubset hW hFc hFW hFne
      rw [hFd, hWd] at this
      exact_mod_cast this
    have hDj1 : 1 ≤ 2 ^ δ * ℓ ^ (δ - 1) * D0 ^ (j + 1) :=
      Nat.one_le_iff_ne_zero.2 (by positivity)
    refine (IH (u j) hlt (Fs j) hFc (hFW.trans hWG) hFd _ hFdeg.le).trans ?_
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast C1_mono_d hDj1 (by omega) (by omega) (by omega))
      (Real.rpow_nonneg hN0.le _)
  -- The set `W ∩ E`, enlarged to the hypersurface section `W ∩ {f = 0}` (via Heintz), which
  -- is a proper closed subset of `W` of degree `≤ D0 · deg f ≤ (2ℓ)^δ D0^(ℓ+1)`.
  obtain ⟨x, hxW, hxE⟩ := Set.not_subset.1 hWE
  obtain ⟨f, hfdeg, hfE, hfx⟩ := MvPolynomial.exists_eval_ne_zero_of_varietyDegree_le hH
    hEc (B := 2 ^ δ * ℓ ^ δ * D0 ^ ℓ) hEdeg.le hxE
  have hZc : IsZariskiClosed (W ∩ zeroSet f) :=
    isZariskiClosed_inter hW.1 (isZariskiClosed_zeroSet f)
  have hEZ : W ∩ E ⊆ W ∩ zeroSet f := fun y hy => ⟨hy.1, hfE y hy.2⟩
  have hZne : W ∩ zeroSet f ≠ W := fun h => by
    have : x ∈ W ∩ zeroSet f := by rw [h]; exact hxW
    exact hfx this.2
  have hZlt : vdim (W ∩ zeroSet f) < d :=
    hWd ▸ vdim_lt_of_ssubset hW hZc Set.inter_subset_left hZne
  have hB1 : 1 ≤ 2 ^ δ * ℓ ^ δ * D0 ^ ℓ := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hDW1 : 1 ≤ (2 * ℓ) ^ δ * D0 ^ (ℓ + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hZdeg : varietyDegree (W ∩ zeroSet f) ≤ ((2 * ℓ) ^ δ * D0 ^ (ℓ + 1) : ℕ) := by
    refine (hDegHyp L (n × n) W f hW.1).trans ?_
    rw [hD0]
    have h2 : D0 * max 1 f.totalDegree ≤ (2 * ℓ) ^ δ * D0 ^ (ℓ + 1) :=
      calc _ ≤ D0 * (2 ^ δ * ℓ ^ δ * D0 ^ ℓ) := Nat.mul_le_mul_left _ (max_le hB1 hfdeg)
        _ = _ := by rw [mul_pow]; ring
    exact_mod_cast h2
  set cW : ℕ := C1 δ (d - 1) ((2 * ℓ) ^ δ * D0 ^ (ℓ + 1)) with hcW
  have hY : ((ptsIn L (A ^ m) (W ∩ E)).ncard : ℝ) ≤
      (cW : ℝ) * N ^ (((d : ℝ) - 1) / δ) := by
    refine (Nat.cast_le.2 (ncard_ptsIn_mono (finite_pow hAfin m) hEZ)).trans ?_
    rcases (W ∩ zeroSet f).eq_empty_or_nonempty with hZe | hZne'
    · rw [hZe]
      have : ptsIn L (A ^ m) (∅ : Set (n × n → L)) = ∅ :=
        Set.eq_empty_of_forall_notMem fun g hg => hg.2
      rw [this, Set.ncard_empty, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hN0.le _)
    obtain ⟨d', -, hd'⟩ := exists_vdim_eq_nat hZne'
    have hd'd : d' < d := by rw [hd'] at hZlt; exact_mod_cast hZlt
    have := (IH d' hd'd _ hZc (Set.inter_subset_left.trans hWG) hd' _ hZdeg).trans
      (C1_rpow_mono (d₂ := d - 1) hN1 (by omega) (by omega) (by omega) hDW1)
    rwa [Nat.cast_pred hd0] at this
  -- The bound of Proposition 4.4', with the bounds above inserted.
  set Pc : ℕ := ∏ j ∈ Finset.Icc 1 (ℓ - 1), C1 δ (d - 1) (2 ^ δ * ℓ ^ (δ - 1) * D0 ^ (j + 1))
    with hPc
  set X : ℝ := ((ptsIn L (A ^ m) W).ncard : ℝ) with hX
  have hX0 : 0 ≤ X := Nat.cast_nonneg _
  have hsR : X ^ ℓ ≤
      ((A ^ (ℓ * m + (ℓ - 1) * (δ - 1))).ncard : ℝ) *
          ∏ j ∈ Finset.Icc 1 (ℓ - 1), ((ptsIn L (A ^ m) (Fs j)).ncard : ℝ) +
        ℓ * ((ptsIn L (A ^ m) (W ∩ E)).ncard : ℝ) * X ^ (ℓ - 1) := by
    rw [hX]; exact_mod_cast hstair
  have hM : ((A ^ (ℓ * m + (ℓ - 1) * (δ - 1))).ncard : ℝ) ≤ N := by
    rw [hN]
    refine Nat.cast_le.2 (Set.ncard_le_ncard (Set.pow_subset_pow_right h1 ?_) (finite_pow hAfin _))
    obtain ⟨a, rfl⟩ : ∃ a, ℓ = a + 1 := ⟨ℓ - 1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, δ = b + 1 := ⟨δ - 1, by omega⟩
    rw [hb, Nat.add_sub_cancel, Nat.add_sub_cancel, show m + (b + 1) - 1 = m + b by omega]
    have hab : a ≤ b := by omega
    nlinarith
  have hprod : ∏ j ∈ Finset.Icc 1 (ℓ - 1),
        ((ptsIn L (A ^ m) (Fs j)).ncard : ℝ) ≤
      (Pc : ℝ) * N ^ ((∑ j ∈ Finset.Icc 1 (ℓ - 1), (u j : ℝ)) / δ) := by
    refine (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) hFj).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.sum_div, Real.rpow_sum_of_pos hN0, hPc]
    push_cast
    rfl
  have huR : (∑ j ∈ Finset.Icc 1 (ℓ - 1), (u j : ℝ)) + δ = ℓ * d := by
    exact_mod_cast hu
  have hexp : N * N ^ ((∑ j ∈ Finset.Icc 1 (ℓ - 1), (u j : ℝ)) / δ) =
      N ^ ((ℓ : ℝ) * d / δ) := by
    rw [← huR, add_div, div_self hδR.ne', Real.rpow_add hN0, Real.rpow_one, mul_comm]
  have hmain : X ^ ℓ ≤ (Pc : ℝ) * N ^ ((ℓ : ℝ) * d / δ) +
      ℓ * ((cW : ℝ) * N ^ (((d : ℝ) - 1) / δ)) * X ^ (ℓ - 1) := by
    refine hsR.trans (add_le_add ?_ ?_)
    · calc _ ≤ N * ((Pc : ℝ) * N ^ ((∑ j ∈ Finset.Icc 1 (ℓ - 1), (u j : ℝ)) / δ)) :=
            mul_le_mul hM hprod (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) hN0.le
        _ = _ := by rw [← hexp]; ring
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY (Nat.cast_nonneg _))
        (pow_nonneg hX0 _)
  -- (4.13) and (4.14).
  have h413 : ((2 * Pc : ℕ) : ℝ) ≤ ((C1 δ d D0 ^ ℓ : ℕ) : ℝ) :=
    Nat.cast_le.2 (C1_case_one hδ3 hd0 (by omega) hℓ2 hℓd hD01)
  push_cast at h413
  have h414 : ((2 * ℓ * cW : ℕ) : ℝ) ^ (((δ : ℝ) - d) / ((δ : ℝ) - d + 1)) ≤ (C1 δ d D0 : ℝ) :=
    C1_case_two hδ3 hd0 (by omega) hℓ2 hℓd hD01
  push_cast at h414
  exact two_cases hdlt hℓ2 hX0 hN1
    (ncard_ptsIn_le_ncard_pow hAfin h1
      ((show m ≤ m + δ - 1 by omega).trans (Nat.le_mul_of_pos_left _ (by omega))) W)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hmain h413 h414

/-- **Theorem 4.5' for a finite set over any algebraically closed field** (§3.7 and §4; `F` an
arbitrary field, `L ⊇ F` an arbitrary algebraically closed field, `A` finite). For `A ⊆
SL_n(F)` finite with `1 ∈ A` and `AdIrred` of the image in `SL_n(L)` of the monoid generated
by `A`, every closed `V ⊆ SL_n(L)` of dimension `d` and degree at most `D`, and every `m ≥ 1`:
`|A^m ∩ V| ≤ C₁(d, D) |A^(δ(m + δ - 1))|^(d/δ)`. -/
theorem ncard_ptsIn_pow_le_of_finite (hT : TextbookFacts) (hH : HeintzThm) {n : Type} [Fintype n]
    [DecidableEq n] (hn : 2 ≤ Fintype.card n) {F L : Type} [Field F] [Field L] [IsAlgClosed L]
    [Algebra F L]
    {A : Set (Matrix.SpecialLinearGroup n F)} (hAfin : A.Finite) (h1 : 1 ∈ A)
    (hA : AdIrred (slMap n F L ''
      (Submonoid.closure A : Set (Matrix.SpecialLinearGroup n F)))) {V : Set (n × n → L)}
    (hVc : IsZariskiClosed V) (hVG : V ⊆ SLvar n L) {d D : ℕ}
    (hd : vdim V = d) (hD : varietyDegree V ≤ D) {m : ℕ} (hm : 1 ≤ m) :
    ((ptsIn L (A ^ m) V).ncard : ℝ) ≤
      (C1 (slDim n) d D : ℝ) *
        ((A ^ (slDim n * (m + slDim n - 1))).ncard : ℝ) ^ ((d : ℝ) / (slDim n : ℝ)) := by
  classical
  have hSL : SLIrredDimThm := hT.2.2.2.2.2.2.2.2.2.1
  have hδ3 := slDim_ge_three hn
  have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  set δ := slDim n with hδdef
  set N : ℝ := ((A ^ (δ * (m + δ - 1))).ncard : ℝ) with hN
  have hN1 : 1 ≤ N := one_le_ncard_pow hAfin h1 _
  have hN0 : 0 < N := by linarith
  have hδR : (0 : ℝ) < δ := by exact_mod_cast (show 0 < δ by omega)
  have hmC₂ : m ≤ δ * (m + δ - 1) :=
    (show m ≤ m + δ - 1 by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  have key : ∀ d : ℕ, ∀ V : Set (n × n → L), IsZariskiClosed V →
      V ⊆ SLvar n L → vdim V = d → ∀ D : ℕ, varietyDegree V ≤ D →
      ((ptsIn L (A ^ m) V).ncard : ℝ) ≤
        (C1 δ d D : ℝ) * N ^ ((d : ℝ) / δ) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d IH =>
    intro V hVc hVG hd D hD
    have hVne : V.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      rintro rfl
      rw [vdim_eq_bot_iff.2 rfl] at hd
      exact WithBot.bot_ne_coe hd
    have hD1 : 1 ≤ D := one_le_of_subset_SLvar hH hVc hVG hVne hD
    have hdδ : d ≤ δ := by
      have := vdim_mono hVG
      rw [hd, (hSL L n).2] at this
      exact_mod_cast this
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · -- `d = 0`: `V` is a finite set of at most `D` points.
      have hfin : V.Finite := finite_of_vdim_le_zero hVc (by rw [hd]; simp)
      have h1' : (ptsIn L (A ^ m) V).ncard ≤ V.ncard :=
        Set.ncard_le_ncard_of_injOn (slPt L) (fun g hg => hg.2)
          slPt_injective.injOn hfin
      have h2 : V.ncard ≤ D := by
        have := varietyDegree_of_finite hfin
        rw [this, ← hfin.cast_ncard_eq] at hD
        exact_mod_cast hD
      simp only [C1, ↓reduceIte, CharP.cast_eq_zero, zero_div, Real.rpow_zero, mul_one]
      exact_mod_cast h1'.trans h2
    rcases eq_or_lt_of_le hdδ with rfl | hdlt
    · -- `d = δ`: the trivial bound `|A^m ∩ V| ≤ |A^m| ≤ |A^{C₂(m)}|`.
      have hC : (1 : ℝ) ≤ C1 δ δ D := by
        have := C1_mono_d (δ := δ) (d := 0) (d' := δ) hD1 (by omega) (by omega) le_rfl
        simp only [C1, ↓reduceIte] at this
        exact_mod_cast hD1.trans this
      rw [div_self hδR.ne', Real.rpow_one]
      calc _ ≤ N := ncard_ptsIn_le_ncard_pow hAfin h1 hmC₂ V
        _ = 1 * N := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hC hN0.le
    -- `0 < d < δ`: reduction to the irreducible components of `V`.
    have hSfin := finite_setOf_isIrredComponent hVc
    have hVeq := eq_sUnion_isIrredComponent hVc
    have hdegV := varietyDegree_eq_sum_components hVc
    rw [finsum_mem_eq_finite_toFinset_sum _ hSfin] at hdegV
    set T := hSfin.toFinset with hTdef
    have hcomp : ∀ C ∈ T, IsIrredComponent C V := fun C hC => hSfin.mem_toFinset.1 hC
    have hCfin : ∀ C ∈ T, varietyDegree C ≠ ⊤ := fun C hC =>
      ne_top_of_le_ne_top (ENat.natCast_ne_top D) <| le_trans
        (show varietyDegree C ≤ varietyDegree V by
          rw [hdegV]; exact Finset.single_le_sum (fun _ _ => zero_le) hC) hD
    let DC : Set (n × n → L) → ℕ := fun C => (varietyDegree C).toNat
    have hsumD : ∑ C ∈ T, DC C ≤ D := by
      have h1' : ((∑ C ∈ T, DC C : ℕ) : ℕ∞) = ∑ C ∈ T, varietyDegree C := by
        push_cast
        exact Finset.sum_congr rfl fun C hC => ENat.natCast_toNat (hCfin C hC)
      have : ((∑ C ∈ T, DC C : ℕ) : ℕ∞) ≤ D := by rw [h1', ← hdegV]; exact hD
      exact_mod_cast this
    have hbound : ∀ C ∈ T, ((ptsIn L (A ^ m) C).ncard : ℝ) ≤
        (C1 δ d (DC C) : ℝ) * N ^ ((d : ℝ) / δ) := by
      intro C hC
      obtain ⟨hCirr, hCV, -⟩ := hcomp C hC
      have hCne := IsIrreducibleVariety.nonempty hCirr
      obtain ⟨dC, -, hdC⟩ := exists_vdim_eq_nat hCne
      have hdCd : dC ≤ d := by
        have := vdim_mono hCV
        rw [hdC, hd] at this
        exact_mod_cast this
      have hCdeg : varietyDegree C = (DC C : ℕ∞) := (ENat.natCast_toNat (hCfin C hC)).symm
      have hDC1 : 1 ≤ DC C := one_le_of_subset_SLvar hH hCirr.1 (hCV.trans hVG) hCne hCdeg.le
      rcases lt_or_eq_of_le hdCd with hlt | rfl
      · exact (IH dC hlt C hCirr.1 (hCV.trans hVG) hdC _ hCdeg.le).trans
          (C1_rpow_mono hN1 (by omega) hdCd hdδ hDC1)
      · exact irred_step hT hH hn hAfin h1 hA hm hd0 hdlt IH hCirr (hCV.trans hVG) hdC hCdeg
    have hsub : ptsIn L (A ^ m) V ⊆
        ⋃ C ∈ T, ptsIn L (A ^ m) C := by
      intro g hg
      obtain ⟨C, hCS, hgC⟩ := hVeq.subset hg.2
      exact Set.mem_biUnion (hSfin.mem_toFinset.2 hCS) ⟨hg.1, hgC⟩
    calc ((ptsIn L (A ^ m) V).ncard : ℝ)
        ≤ ((⋃ C ∈ T, ptsIn L (A ^ m) C).ncard : ℝ) := by
          exact_mod_cast Set.ncard_le_ncard hsub
            (Set.Finite.biUnion T.finite_toSet fun C _ => (finite_pow hAfin m).subset
              (Set.sep_subset _ _))
      _ ≤ ∑ C ∈ T, ((ptsIn L (A ^ m) C).ncard : ℝ) := by
          exact_mod_cast Finset.set_ncard_biUnion_le T _
      _ ≤ ∑ C ∈ T, (C1 δ d (DC C) : ℝ) * N ^ ((d : ℝ) / δ) := Finset.sum_le_sum hbound
      _ = ((∑ C ∈ T, C1 δ d (DC C) : ℕ) : ℝ) * N ^ ((d : ℝ) / δ) := by
          rw [← Finset.sum_mul]; push_cast; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (sum_C1_le hdδ T DC).trans (C1_mono_D hsumD))
          (Real.rpow_nonneg hN0.le _)
  exact key d V hVc hVG hd D hD

/-- **Theorem 4.5' for an `AdIrred` hypothesis**: as `BDH.ncard_ptsIn_pow_le`, for any finite
field `F`, with "`A` generates `SL_n(F)`, `q ≥ 3`" replaced by `AdIrred` of the image of the
monoid generated by `A`. (§3.7 and §4). Let `n ≥ 2`, `δ = n² - 1`, `F` a finite field with `q
≥ 3` elements, and `A ⊆ SL_n(F)` with `1 ∈ A` generating `SL_n(F)` as a monoid. For every
closed `V ⊆ SL_n(F̄)` of dimension `d` and degree at most `D`, and every `m ≥ 1`, `|A^m ∩ V| ≤
C₁(d, D) |A^(δ(m + δ - 1))|^(d/δ)`, with `C₁ = BDH.C1 δ` (`C₁(0, D) = D`, `C₁(d, D) =
(2δ)^(δ^d) D^(δ(δ-1)⋯(δ-d+1))`). The case `L = AlgebraicClosure F` of
`ncard_ptsIn_pow_le_of_finite`. -/
theorem ncard_ptsIn_pow_le_of_adIrred (hT : TextbookFacts) (hH : HeintzThm) {n : Type} [Fintype n]
    [DecidableEq n] (hn : 2 ≤ Fintype.card n) {F : Type} [Field F] [Finite F]
    {A : Set (Matrix.SpecialLinearGroup n F)} (h1 : 1 ∈ A)
    (hA : AdIrred (slMap n F (AlgebraicClosure F) ''
      (Submonoid.closure A : Set (Matrix.SpecialLinearGroup n F)))) {V : Set (n × n → AlgebraicClosure F)}
    (hVc : IsZariskiClosed V) (hVG : V ⊆ SLvar n (AlgebraicClosure F)) {d D : ℕ}
    (hd : vdim V = d) (hD : varietyDegree V ≤ D) {m : ℕ} (hm : 1 ≤ m) :
    ((ptsIn (AlgebraicClosure F) (A ^ m) V).ncard : ℝ) ≤
      (C1 (slDim n) d D : ℝ) *
        ((A ^ (slDim n * (m + slDim n - 1))).ncard : ℝ) ^ ((d : ℝ) / (slDim n : ℝ)) :=
  ncard_ptsIn_pow_le_of_finite hT hH hn (Set.toFinite A) h1 hA hVc hVG hd hD hm


/-- **Theorem 4.5'** (§3.7 and §4). Let `n ≥ 2`, `δ = n² - 1`, `F` a finite field with `q ≥ 3`
elements, and `A ⊆ SL_n(F)` with `1 ∈ A` generating `SL_n(F)` as a monoid. For every closed `V
⊆ SL_n(F̄)` of dimension `d` and degree at most `D`, and every `m ≥ 1`, `|A^m ∩ V| ≤ C₁(d, D)
|A^(δ(m + δ - 1))|^(d/δ)`, with `C₁ = BDH.C1 δ` (`C₁(0, D) = D`, `C₁(d, D) = (2δ)^(δ^d)
D^(δ(δ-1)⋯(δ-d+1))`). -/
theorem ncard_ptsIn_pow_le (hT : TextbookFacts) (hH : HeintzThm) {n : Type} [Fintype n]
    [DecidableEq n] (hn : 2 ≤ Fintype.card n) {F : Type} [Field F] [Finite F]
    (hF : 3 ≤ Nat.card F) {A : Set (Matrix.SpecialLinearGroup n F)} (h1 : 1 ∈ A)
    (hA : Submonoid.closure A = ⊤) {V : Set (n × n → AlgebraicClosure F)}
    (hVc : IsZariskiClosed V) (hVG : V ⊆ SLvar n (AlgebraicClosure F)) {d D : ℕ}
    (hd : vdim V = d) (hD : varietyDegree V ≤ D) {m : ℕ} (hm : 1 ≤ m) :
    ((ptsIn (AlgebraicClosure F) (A ^ m) V).ncard : ℝ) ≤
      (C1 (slDim n) d D : ℝ) *
        ((A ^ (slDim n * (m + slDim n - 1))).ncard : ℝ) ^ ((d : ℝ) / (slDim n : ℝ)) := by
  have hF' : 3 ≤ ENat.card F := by
    rw [ENat.card_eq_coe_natCard]; exact_mod_cast hF
  exact ncard_ptsIn_pow_le_of_adIrred hT hH hn h1 (adIrred_image_closure_of_eq_top hn hF' hA) hVc
    hVG hd hD hm

end BDH
