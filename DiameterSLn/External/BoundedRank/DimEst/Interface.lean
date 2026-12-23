import DiameterSLn.External.BoundedRank.DimEst.DimEst
import DiameterSLn.External.BoundedRank.DimEst.VarDeg

/-!
# The interface: `DimEstimateSL` from the textbook facts

`DimEstimateSL` (`External/BoundedRank/Growth/Defs.lean`) is the input of the growth theorem. It
follows from Theorem 4.5' (`BDH.ncard_ptsIn_pow_le`) applied to the two varieties of Proposition 5.4
(`BDH.charpolyVar_spec`, `BDH.torusNonRegSSVar_spec`), with `Q₀ = 2`, `a = δ`, `b = δ(δ - 1)`, `C₁ =
C1 δ (n² - n) n!` and `C₁' = C1 δ (n - 2) (n · n(2n - 1))`, after transporting the counts from
`SL_n(F)` to its image in `SL_n(F̄)` (`ptsIn` is a subset of `SL_n(F)`; regular semisimplicity and
characteristic polynomials are preserved by `algebraMap F F̄`). `c₀ = 5`.
-/

open scoped Pointwise

open MvPolynomial Matrix

namespace BDH

/-! ### Transport from `SL_n(F)` to `SL_n(L)` -/

section Transport

variable {n : Type} [Fintype n] [DecidableEq n] {F : Type} [Field F] {L : Type} [Field L]
  [Algebra F L]

private lemma toMat_slPt' (g : SpecialLinearGroup n F) :
    toMat (slPt L g) = (g : Matrix n n F).map (algebraMap F L) := by
  ext i j; rfl

private lemma slPt_mem_SLvar' (g : SpecialLinearGroup n F) : slPt L g ∈ SLvar n L := by
  change (toMat (slPt L g)).det = 1
  exact (slMap n F L g).prop

private lemma isRegSS_map_iff (M : Matrix n n F) :
    IsRegSS (M.map (algebraMap F L)) ↔ IsRegSS M := by
  unfold IsRegSS
  rw [Matrix.charpoly_map, Polynomial.separable_map]

private lemma inter_charpolyFibre_subset (S : Set (SpecialLinearGroup n F)) (χ : Polynomial F) :
    S ∩ charpolyFibre χ ⊆ ptsIn L S (charpolyVar n (χ.map (algebraMap F L))) := by
  rintro x ⟨hxS, hx⟩
  refine ⟨hxS, slPt_mem_SLvar' x, ?_⟩
  rw [toMat_slPt', Matrix.charpoly_map]
  exact congrArg _ hx

private lemma inter_torusNonRegSS_subset (S : Set (SpecialLinearGroup n F))
    (g : SpecialLinearGroup n F) :
    S ∩ torusNonRegSS g ⊆
      ptsIn L S (torusNonRegSSVar ((g : Matrix n n F).map (algebraMap F L))) := by
  rintro x ⟨hxS, hxT, hxR⟩
  refine ⟨hxS, slPt_mem_SLvar' x, ?_, ?_⟩
  · rw [toMat_slPt', ← Matrix.map_mul, ← Matrix.map_mul]
    have hc : g * x = x * g := Subgroup.mem_centralizer_iff.mp hxT g rfl
    exact congrArg (fun M : Matrix n n F => M.map (algebraMap F L))
      (congrArg Subtype.val hc).symm
  · rw [toMat_slPt', isRegSS_map_iff]
    exact hxR

end Transport

/-! ### Theorem 4.5' for a variety of dimension at most `e` -/

private lemma ncard_ptsIn_pow_le_of_vdim_le (hT : TextbookFacts) (hH : HeintzThm) {n : Type}
    [Fintype n] [DecidableEq n] (hn : 2 ≤ Fintype.card n) {F : Type} [Field F] [Finite F]
    {A : Set (SpecialLinearGroup n F)} (h1 : 1 ∈ A)
    (hA : AdIrred (slMap n F (AlgebraicClosure F) ''
      (Submonoid.closure A : Set (SpecialLinearGroup n F)))) {V : Set (n × n → AlgebraicClosure F)}
    (hVc : IsZariskiClosed V) (hVG : V ⊆ SLvar n (AlgebraicClosure F)) {e D : ℕ}
    (he : vdim V ≤ (e : WithBot ℕ∞)) (heδ : e ≤ slDim n) (hD1 : 1 ≤ D)
    (hD : varietyDegree V ≤ D) {m : ℕ} (hm : 1 ≤ m) :
    ((ptsIn (AlgebraicClosure F) (A ^ m) V).ncard : ℝ) ≤
      (C1 (slDim n) e D : ℝ) *
        ((A ^ (slDim n * (m + slDim n - 1))).ncard : ℝ) ^ ((e : ℝ) / (slDim n : ℝ)) := by
  have hδ : 3 ≤ slDim n := by
    unfold slDim
    have : 4 ≤ Fintype.card n ^ 2 := by nlinarith
    omega
  rcases V.eq_empty_or_nonempty with hV | hV
  · have : ptsIn (AlgebraicClosure F) (A ^ m) V = ∅ := by
      ext x; simp [ptsIn, hV]
    rw [this, Set.ncard_empty, Nat.cast_zero]
    positivity
  obtain ⟨d, -, hd⟩ := exists_vdim_eq_nat hV
  have hde : d ≤ e := by
    rw [hd] at he
    exact_mod_cast he
  refine (ncard_ptsIn_pow_le_of_adIrred hT hH hn h1 hA hVc hVG hd hD hm).trans ?_
  have hx : (1 : ℝ) ≤ ((A ^ (slDim n * (m + slDim n - 1))).ncard : ℝ) := by
    have h1' : (1 : SpecialLinearGroup n F) ∈ A ^ (slDim n * (m + slDim n - 1)) :=
      Set.one_mem_pow h1
    have := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, h1'⟩
    exact_mod_cast this
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · exact_mod_cast C1_mono_d hD1 (by omega) hde heδ
  · refine Real.rpow_le_rpow_of_exponent_le hx ?_
    gcongr

/-! ### Sizes of the constants -/

private lemma C1_le_two_pow {N d D : ℕ} (hN : 2 ≤ N) (hd : d ≤ N ^ 2 - 1) (hD : D ≤ N ^ (N + 4)) :
    C1 (N ^ 2 - 1) d D ≤ 2 ^ (N ^ (5 * N ^ 2)) := by
  set δ := N ^ 2 - 1 with hδdef
  have hN2 : 4 ≤ N ^ 2 := by nlinarith
  have hδ1 : 1 ≤ δ := by omega
  have hδN : δ ≤ N ^ 2 := by omega
  have hpow : δ ^ d ≤ δ ^ δ := Nat.pow_le_pow_right hδ1 hd
  have hfac : Nat.descFactorial δ d ≤ δ ^ δ := (Nat.descFactorial_le_pow _ _).trans hpow
  have hD0 : D ≤ 2 ^ D := (Nat.lt_two_pow_self).le
  have hstep1 : C1 δ d D ≤ (2 * δ * D) ^ (δ ^ δ) := by
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · subst h0
      unfold C1
      split_ifs with hd0
      · exact Nat.zero_le _
      · rw [zero_pow (by rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega)]; simp
    calc C1 δ d D ≤ (2 * δ) ^ (δ ^ d) * D ^ Nat.descFactorial δ d := C1_le_pow hδ1
      _ ≤ (2 * δ) ^ (δ ^ δ) * D ^ (δ ^ δ) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hpow) (Nat.pow_le_pow_right h0 hfac)
      _ = (2 * δ * D) ^ (δ ^ δ) := (mul_pow (2 * δ) D _).symm
  have hstep2 : 2 * δ * D ≤ 2 ^ (2 * δ * D) := (Nat.lt_two_pow_self).le
  have hexp : 2 * δ * D * δ ^ δ ≤ N ^ (5 * N ^ 2) := by
    have h2δ : 2 * δ ≤ N ^ 3 := by
      have : 2 * N ^ 2 ≤ N ^ 3 :=
        (Nat.mul_le_mul_right (N ^ 2) hN).trans_eq (by ring)
      omega
    have hδδ : δ ^ δ ≤ N ^ (2 * N ^ 2) := by
      calc δ ^ δ ≤ (N ^ 2) ^ (N ^ 2) :=
            (Nat.pow_le_pow_left hδN _).trans (Nat.pow_le_pow_right (by positivity) hδN)
        _ = N ^ (2 * N ^ 2) := by rw [← pow_mul]
    calc 2 * δ * D * δ ^ δ ≤ N ^ 3 * N ^ (N + 4) * N ^ (2 * N ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul h2δ hD) hδδ
      _ = N ^ (3 + (N + 4) + 2 * N ^ 2) := by simp only [← pow_add]
      _ ≤ N ^ (5 * N ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
  calc C1 δ d D ≤ (2 * δ * D) ^ (δ ^ δ) := hstep1
    _ ≤ (2 ^ (2 * δ * D)) ^ (δ ^ δ) := Nat.pow_le_pow_left hstep2 _
    _ = 2 ^ (2 * δ * D * δ ^ δ) := by rw [← pow_mul]
    _ ≤ 2 ^ (N ^ (5 * N ^ 2)) := Nat.pow_le_pow_right (by norm_num) hexp

private lemma le_dexp_of_le_two_pow {N x : ℕ} (hN : 2 ≤ N) (hx : x ≤ 2 ^ (N ^ (5 * N ^ 2))) :
    (x : ℝ) ≤ dexp 5 N := by
  have hN' : (0 : ℝ) < N := by positivity
  have hin : (2 : ℝ) ^ ((5 : ℝ) * ((N : ℝ) ^ 2 * Real.logb 2 N)) =
      ((N ^ (5 * N ^ 2) : ℕ) : ℝ) := by
    rw [show (5 : ℝ) * ((N : ℝ) ^ 2 * Real.logb 2 N) =
        Real.logb 2 N * ((5 * N ^ 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hN',
      Real.rpow_natCast]
    push_cast; ring
  unfold dexp
  rw [hin, Real.rpow_natCast]
  exact_mod_cast hx

/-- **The two estimates of §5 for an `AdIrred` hypothesis**: for any finite field `F`, any `A ⊆
SL_n(F)` with `1 ∈ A` such that the image in `SL_n(F̄)` of the monoid generated by `A`
satisfies `AdIrred`, and every `m ≥ 1`, the bounds of `DimEstimateSL` hold with the constants
`C₁ = C1 δ (N² - N) N!`, `C₁' = C1 δ (N - 2) (N · N(2N - 1))`, `a = δ`, `b = δ(δ - 1)` (`N =
|n|`, `δ = N² - 1`). -/
theorem dimEstimates_of_adIrred (h : TextbookFacts) (hH : HeintzThm) {n : Type} [Fintype n]
    [DecidableEq n] (hn : 2 ≤ Fintype.card n) {F : Type} [Field F] [Finite F]
    {A : Set (SpecialLinearGroup n F)} (h1 : 1 ∈ A)
    (hA : AdIrred (slMap n F (AlgebraicClosure F) ''
      (Submonoid.closure A : Set (SpecialLinearGroup n F)))) {m : ℕ} (hm : 1 ≤ m) :
    (∀ χ : Polynomial F, χ.Separable →
      ((A ^ m ∩ charpolyFibre χ).ncard : ℝ) ≤
        (C1 (Fintype.card n ^ 2 - 1) (Fintype.card n ^ 2 - Fintype.card n)
          (Fintype.card n).factorial : ℝ) *
        ((A ^ ((Fintype.card n ^ 2 - 1) * m +
          (Fintype.card n ^ 2 - 1) * (Fintype.card n ^ 2 - 1 - 1))).ncard : ℝ) ^
          ((Fintype.card n : ℝ) / (Fintype.card n + 1))) ∧
    (∀ g : SpecialLinearGroup n F, IsRegSS g.val →
      ((A ^ m ∩ torusNonRegSS g).ncard : ℝ) ≤
        (C1 (Fintype.card n ^ 2 - 1) (Fintype.card n - 2)
          (Fintype.card n * (Fintype.card n * (2 * Fintype.card n - 1))) : ℝ) *
        ((A ^ ((Fintype.card n ^ 2 - 1) * m +
          (Fintype.card n ^ 2 - 1) * (Fintype.card n ^ 2 - 1 - 1))).ncard : ℝ) ^
          (((Fintype.card n : ℝ) - 2) / ((Fintype.card n : ℝ) ^ 2 - 1))) := by
  set N := Fintype.card n with hNdef
  have hN2 : 4 ≤ N ^ 2 := by nlinarith
  have hδ : slDim n = N ^ 2 - 1 := rfl
  have hpow : (N ^ 2 - 1) * m + (N ^ 2 - 1) * (N ^ 2 - 1 - 1) =
      slDim n * (m + slDim n - 1) := by
    rw [hδ, ← mul_add]; congr 1; omega
  simp only [hpow]
  refine ⟨fun χ hχ => ?_, fun g hg => ?_⟩
  · have hχ' : (χ.map (algebraMap F (AlgebraicClosure F))).Separable := hχ.map
    obtain ⟨hc, hdim, hdeg⟩ := charpolyVar_spec n h hn hχ'
    rw [← hNdef] at hdim hdeg
    have hNN : N ≤ N ^ 2 := by nlinarith
    have key := ncard_ptsIn_pow_le_of_vdim_le h hH hn h1 hA hc
      (fun x hx => hx.1) hdim (by rw [hδ]; omega)
      (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)) (by exact_mod_cast hdeg) hm
    have hexp : ((N ^ 2 - N : ℕ) : ℝ) / (slDim n : ℝ) = (N : ℝ) / (N + 1) := by
      rw [hδ]
      have h1 : N ≤ N ^ 2 := by nlinarith
      have h2 : 1 ≤ N ^ 2 := by omega
      have hN1 : ((N : ℝ) - 1) ≠ 0 := by
        have : (2 : ℝ) ≤ N := by exact_mod_cast hn
        linarith
      push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
      rw [div_eq_div_iff (by
        have : (2 : ℝ) ≤ N := by exact_mod_cast hn
        nlinarith) (by positivity)]
      ring
    rw [hexp] at key
    refine le_trans ?_ key
    exact_mod_cast Set.ncard_le_ncard (inter_charpolyFibre_subset _ χ) (Set.toFinite _)
  · have hg' : IsRegSS ((g : Matrix n n F).map (algebraMap F (AlgebraicClosure F))) :=
      (isRegSS_map_iff _).mpr hg
    obtain ⟨hc, hdim, hdeg⟩ := torusNonRegSSVar_spec n h hn hg'
    rw [← hNdef] at hdim hdeg
    have hNN : N ≤ N ^ 2 := by nlinarith
    have key := ncard_ptsIn_pow_le_of_vdim_le (D := N * (N * (2 * N - 1))) h hH hn
      h1 hA hc (fun x hx => hx.1) hdim (by rw [hδ]; omega)
      (by
        have : 1 ≤ 2 * N - 1 := by omega
        have : 1 ≤ N * (2 * N - 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
        exact Nat.one_le_iff_ne_zero.mpr (by positivity)) (by exact_mod_cast hdeg) hm
    have hexp : ((N - 2 : ℕ) : ℝ) / (slDim n : ℝ) = ((N : ℝ) - 2) / ((N : ℝ) ^ 2 - 1) := by
      rw [hδ]
      have h2 : 1 ≤ N ^ 2 := by omega
      push_cast [Nat.cast_sub hn, Nat.cast_sub h2]
      rfl
    rw [hexp] at key
    refine le_trans ?_ key
    exact_mod_cast Set.ncard_le_ncard (inter_torusNonRegSS_subset _ g) (Set.toFinite _)


/-- **The dimensional estimate for `SL_n(F_q)`**, from the textbook facts and Heintz's
Proposition 3. -/
theorem dimEstimateSL_of_textbook (h : TextbookFacts) (hH : HeintzThm) : DimEstimateSL := by
  refine ⟨5, fun N => C1 (N ^ 2 - 1) (N ^ 2 - N) N.factorial,
    fun N => C1 (N ^ 2 - 1) (N - 2) (N * (N * (2 * N - 1))), fun N => N ^ 2 - 1,
    fun N => (N ^ 2 - 1) * (N ^ 2 - 1 - 1), fun _ => 2, ?_, ?_⟩
  · intro N hN
    have hN2 : 4 ≤ N ^ 2 := by nlinarith
    have hfac : N.factorial ≤ N ^ (N + 4) :=
      (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hD' : N * (N * (2 * N - 1)) ≤ N ^ (N + 4) := by
      have h1 : 2 * N - 1 ≤ N * N := by
        have : 2 * N ≤ N * N + 1 := by nlinarith
        omega
      calc N * (N * (2 * N - 1)) ≤ N * (N * (N * N)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
        _ = N ^ 4 := by ring
        _ ≤ N ^ (N + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    have hNN : N ≤ N ^ 2 := by nlinarith
    have hbig : N ^ 4 ≤ N ^ (5 * N ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := one_le_C1 (δ := N ^ 2 - 1) (d := N ^ 2 - N) (by omega)
        (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N))
      exact_mod_cast this
    · exact le_dexp_of_le_two_pow hN (C1_le_two_pow hN (by omega) hfac)
    · have h1 : 1 ≤ 2 * N - 1 := by omega
      have h2 : 1 ≤ N * (N * (2 * N - 1)) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have := one_le_C1 (δ := N ^ 2 - 1) (d := N - 2) (by omega) h2
      exact_mod_cast this
    · exact le_dexp_of_le_two_pow hN (C1_le_two_pow hN (by omega) hD')
    · omega
    · rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have : N ^ 2 - 1 ≤ N ^ 5 :=
        (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
      exact_mod_cast this
    · refine le_dexp_of_le_two_pow hN ((Nat.lt_two_pow_self).le.trans
        (Nat.pow_le_pow_right (by norm_num) ?_))
      calc (N ^ 2 - 1) * (N ^ 2 - 1 - 1) ≤ N ^ 2 * N ^ 2 :=
            Nat.mul_le_mul (Nat.sub_le _ _) (by omega)
        _ = N ^ 4 := by ring
        _ ≤ _ := hbig
    · refine le_dexp_of_le_two_pow hN ?_
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_iff_ne_zero.mpr (by positivity))
  · intro n _ _ hn F _ _ hF A hA m hm
    have hF3 : 3 ≤ ENat.card F := by
      simp only at hF
      rw [ENat.card_eq_coe_natCard]; exact_mod_cast (show 3 ≤ Nat.card F by omega)
    have hcl : Submonoid.closure A = ⊤ := by
      have h0 : (Subgroup.closure A).toSubmonoid = ⊤ := by rw [hA.closure_eq]; rfl
      rwa [Subgroup.closure_toSubmonoid, hA.inv_eq, Set.union_self] at h0
    exact dimEstimates_of_adIrred h hH hn hA.one_mem
      (adIrred_image_closure_of_eq_top hn hF3 hcl) hm

end BDH
