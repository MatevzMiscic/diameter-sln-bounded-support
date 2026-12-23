import DiameterSLn.External.BoundedRank.DimEst.DimEst
import DiameterSLn.External.BoundedRankPrime.Textbook
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.Heintz

/-!
# Bajpai–Dona, type A: the dimensional estimate over `k`

**A0.** The dimensional estimate `BDH.ncard_ptsIn_pow_le_of_adIrred` is stated for
`A ⊆ SL_n(F)`, `F` finite, and varieties over `AlgebraicClosure F`. Its proof uses only that `A` is
finite and that the field of the varieties is algebraically closed; it is carried out in that
generality as `BDH.ncard_ptsIn_pow_le_of_finite` (no transport along field isomorphisms is
needed), and is specialised here to a finite subgroup
`Δ ≤ SL_N(k)`, `k` any algebraically closed field, with `F = L = k`, `m = 1`
(`ncard_ptsIn_le_of_adIrred`). The textbook facts and Heintz's theorem are discharged by
`BDH21.textbookFacts` and `BDH.heintzThm`: nothing in this file has a hypothesis beyond the
mathematical ones.

For `X ⊆ n × n → k` the count is `(ptsIn k (Δ : Set _) X).ncard`, i.e. `|{g ∈ Δ | matPt g ∈ X}|`
(`mem_ptsIn_self`). `q Δ = |Δ|^(1/δ)` (`qOf`).

* `ncard_ptsIn_le_of_adIrred` (A0): `X` closed, `X ⊆ SL_n`, `dim X ≤ d ≤ δ`, `deg X ≤ D`:
  `|Δ ∩ X| ≤ C1 δ d D · |Δ|^(d/δ)`.
* `C1_le_Cstar`: `C1 (N²-1) d D ≤ Cstar N` for `d ≤ N² - 1`, `D ≤ Dstar N`, with
  `Dstar N = (2N)^(2N⁴)`, `Cstar N = (2δ)^(δ^δ) · Dstar N^(δ!)`; `C1 δ 1 1 = Cone N = (2δ)^δ`.
* `ncard_ptsIn_le_Cstar` (D1): `dim X ≤ d ≤ δ`, `deg X ≤ Dstar N`: `|Δ ∩ X| ≤ Cstar N · q^d`.
* `ncard_ptsIn_le_Cone` (D1, the line `V`): `dim X ≤ 1`, `deg X ≤ 1`: `|Δ ∩ X| ≤ Cone N · q`.
* `exists_not_mem_of_C1_pow_lt`, `exists_not_mem_of_Cstar_pow_lt` (G3, escape): if
  `C^δ < |Δ|` (with `C ≥ C1 δ (δ-1) D`, resp. `C = Cstar N` and `D = Dstar N`), then for
  every closed `X ⊊ SL_n` of degree `≤ D` some `g ∈ Δ` has `matPt g ∉ X`.
  `Cstar_pow_lt_iff` restates the hypothesis as `Cstar N < q` (requirement R1).
-/

open scoped Pointwise

open MvPolynomial BDH

namespace Cited.BajpaiDona

/-! ### A0 for a finite subgroup of `SL_n(k)` -/

section Subgroup

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k]

lemma slMap_self_apply (g : Matrix.SpecialLinearGroup n k) : slMap n k k g = g := by
  ext i j; rfl

lemma slPt_self (g : Matrix.SpecialLinearGroup n k) :
    slPt k g = matPt (g : Matrix n n k) := by
  rw [slPt, slMap_self_apply]

/-- Over `F = L = k`, `ptsIn k S X` is `{g ∈ S | matPt g ∈ X}`, i.e. `S ∩ X`. -/
lemma mem_ptsIn_self {S : Set (Matrix.SpecialLinearGroup n k)} {X : Set (n × n → k)}
    {g : Matrix.SpecialLinearGroup n k} :
    g ∈ ptsIn k S X ↔ g ∈ S ∧ matPt (g : Matrix n n k) ∈ X := by
  rw [ptsIn, Set.mem_sep_iff, slPt_self]

private lemma pow_subset_subgroup {G : Type*} [Group G] (Δ : Subgroup G) (j : ℕ) :
    (Δ : Set G) ^ j ⊆ Δ := by
  induction j with
  | zero => rw [pow_zero]; exact Set.singleton_subset_iff.2 Δ.one_mem
  | succ j ih =>
    rw [pow_succ]
    exact Set.mul_subset_iff.2 fun a ha b hb => Δ.mul_mem (ih ha) hb

variable (n) in
/-- `q = |Δ|^(1/δ)`, `δ = N² - 1`. -/
noncomputable def qOf {G : Type*} [Group G] (Δ : Subgroup G) : ℝ :=
  (Nat.card Δ : ℝ) ^ ((1 : ℝ) / (slDim n : ℝ))

omit [DecidableEq n] in
lemma qOf_pow {G : Type*} [Group G] (Δ : Subgroup G) (d : ℕ) :
    qOf n Δ ^ d = (Nat.card Δ : ℝ) ^ ((d : ℝ) / (slDim n : ℝ)) := by
  rw [qOf, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1; ring

omit [DecidableEq n] in
/-- `q^δ = |Γ|`. -/
theorem qOf_pow_slDim (hn : 2 ≤ Fintype.card n) {G : Type*} [Group G] (Γ : Subgroup G) :
    qOf n Γ ^ slDim n = (Nat.card Γ : ℝ) := by
  have h4 : 4 ≤ Fintype.card n ^ 2 := by nlinarith
  have hδR : (0 : ℝ) < slDim n := by
    exact_mod_cast (show 0 < slDim n by unfold slDim; omega)
  rw [qOf_pow, div_self hδR.ne', Real.rpow_one]

lemma one_le_qOf (Δ : Subgroup (Matrix.SpecialLinearGroup n k)) [Finite Δ] : 1 ≤ qOf n Δ :=
  Real.one_le_rpow (by exact_mod_cast Nat.one_le_iff_ne_zero.2 Nat.card_pos.ne') (by positivity)

variable [IsAlgClosed k]

/-- **The dimensional estimate for a finite subgroup of `SL_N(k)`** (§4 A0). Let `k` be
algebraically closed, `N = |n| ≥ 2`, `δ = N² - 1`, `Δ ≤ SL_N(k)` finite with `AdIrred Δ`. For
every closed `X ⊆ SL_N(k)` with `dim X ≤ d ≤ δ` and `deg X ≤ D`: `|Δ ∩ X| ≤ C1(δ, d, D)
|Δ|^(d/δ)`. -/
theorem ncard_ptsIn_le_of_adIrred (hn : 2 ≤ Fintype.card n)
    (Δ : Subgroup (Matrix.SpecialLinearGroup n k)) [Finite Δ]
    (hΔ : AdIrred (Δ : Set (Matrix.SpecialLinearGroup n k))) {X : Set (n × n → k)}
    (hXc : IsZariskiClosed X) (hXG : X ⊆ SLvar n k) {d D : ℕ} (hd : vdim X ≤ d)
    (hdδ : d ≤ slDim n) (hD : varietyDegree X ≤ D) :
    ((ptsIn k (Δ : Set (Matrix.SpecialLinearGroup n k)) X).ncard : ℝ) ≤
      (C1 (slDim n) d D : ℝ) * (Nat.card Δ : ℝ) ^ ((d : ℝ) / (slDim n : ℝ)) := by
  have hδ3 := slDim_ge_three hn
  have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  have hfin : (Δ : Set (Matrix.SpecialLinearGroup n k)).Finite := Set.toFinite _
  have h1 : (1 : Matrix.SpecialLinearGroup n k) ∈ (Δ : Set _) := Δ.one_mem
  have hcard1 : (1 : ℝ) ≤ (Nat.card Δ : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 Nat.card_pos.ne'
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · have : ptsIn k (Δ : Set (Matrix.SpecialLinearGroup n k)) (∅ : Set (n × n → k)) = ∅ :=
      Set.eq_empty_of_forall_notMem fun g hg => hg.2
    rw [this, Set.ncard_empty, Nat.cast_zero]
    positivity
  obtain ⟨d', -, hd'⟩ := exists_vdim_eq_nat hXne
  have hd'd : d' ≤ d := by rw [hd'] at hd; exact_mod_cast hd
  have hD1 : 1 ≤ D := one_le_of_subset_SLvar heintzThm hXc hXG hXne hD
  have hcl : (Submonoid.closure (Δ : Set (Matrix.SpecialLinearGroup n k)) :
      Set (Matrix.SpecialLinearGroup n k)) = Δ := by
    have := Submonoid.closure_eq Δ.toSubmonoid
    exact congrArg (fun M : Submonoid _ => (M : Set (Matrix.SpecialLinearGroup n k))) this
  have hA : AdIrred (slMap n k k ''
      (Submonoid.closure (Δ : Set (Matrix.SpecialLinearGroup n k)) :
        Set (Matrix.SpecialLinearGroup n k))) := by
    rw [hcl]
    have : slMap n k k '' (Δ : Set (Matrix.SpecialLinearGroup n k)) = Δ := by
      conv_rhs => rw [← Set.image_id (Δ : Set (Matrix.SpecialLinearGroup n k))]
      exact Set.image_congr fun g _ => slMap_self_apply g
    rwa [this]
  have key := ncard_ptsIn_pow_le_of_finite BDH21.textbookFacts heintzThm hn hfin h1 hA hXc hXG
    hd' hD le_rfl
  rw [pow_one] at key
  have hpow : ((((Δ : Set (Matrix.SpecialLinearGroup n k)) ^
      (slDim n * (1 + slDim n - 1))).ncard : ℕ) : ℝ) ≤ (Nat.card Δ : ℝ) := by
    have hc : Nat.card Δ = (Δ : Set (Matrix.SpecialLinearGroup n k)).ncard :=
      Nat.card_coe_set_eq _
    rw [hc]
    exact_mod_cast Set.ncard_le_ncard (pow_subset_subgroup Δ _) hfin
  refine key.trans ?_
  refine mul_le_mul (by exact_mod_cast C1_mono_d hD1 (by omega) hd'd hdδ) ?_ (by positivity)
    (Nat.cast_nonneg _)
  have hN1 : (1 : ℝ) ≤ ((((Δ : Set (Matrix.SpecialLinearGroup n k)) ^
      (slDim n * (1 + slDim n - 1))).ncard : ℕ) : ℝ) := one_le_ncard_pow hfin h1 _
  calc _ ≤ (Nat.card Δ : ℝ) ^ ((d' : ℝ) / (slDim n : ℝ)) :=
        Real.rpow_le_rpow (by linarith) hpow (by positivity)
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hcard1 (by gcongr)

end Subgroup

/-! ### The constants `D_*`, `C_*`, `C_1` -/

/-- `D_* = (2N)^(2N⁴)`, the common bound for the degrees of the varieties. -/
def Dstar (N : ℕ) : ℕ := (2 * N) ^ (2 * N ^ 4)

/-- `C_* = (2δ)^(δ^δ) D_*^(δ!)`, `δ = N² - 1`; it bounds `C1 δ d D` for `d ≤ δ`, `D ≤ D_*`. -/
def Cstar (N : ℕ) : ℕ :=
  (2 * (N ^ 2 - 1)) ^ ((N ^ 2 - 1) ^ (N ^ 2 - 1)) * Dstar N ^ (N ^ 2 - 1).factorial

/-- `C_1 = C1 δ 1 1 = (2δ)^δ`, the constant for the line `V = {1 + t E_1N}`. -/
def Cone (N : ℕ) : ℕ := (2 * (N ^ 2 - 1)) ^ (N ^ 2 - 1)

lemma C1_one_one (N : ℕ) : C1 (N ^ 2 - 1) 1 1 = Cone N := by
  simp [C1, Cone]

lemma one_le_Dstar {N : ℕ} (hN : 1 ≤ N) : 1 ≤ Dstar N :=
  Nat.one_le_iff_ne_zero.2 (by unfold Dstar; positivity)

lemma C1_le_Cstar {N d D : ℕ} (hN : 2 ≤ N) (hd : d ≤ N ^ 2 - 1) (hD : D ≤ Dstar N) :
    C1 (N ^ 2 - 1) d D ≤ Cstar N := by
  have hN2 : 4 ≤ N ^ 2 := by nlinarith
  set δ := N ^ 2 - 1 with hδ
  have hδ1 : 1 ≤ δ := by omega
  have hDs := one_le_Dstar (N := N) (by omega)
  have hA1 : 1 ≤ (2 * δ) ^ (δ ^ δ) := Nat.one_le_iff_ne_zero.2 (by positivity)
  unfold C1 Cstar
  split_ifs with hd0
  · calc D ≤ Dstar N := hD
      _ ≤ Dstar N ^ δ.factorial := Nat.le_self_pow (Nat.factorial_ne_zero _) _
      _ ≤ _ := Nat.le_mul_of_pos_left _ hA1
  · refine Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right hδ1 hd)) ?_
    rcases Nat.eq_zero_or_pos D with rfl | hD0
    · rw [zero_pow (by rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega)]; exact Nat.zero_le _
    exact (Nat.pow_le_pow_left hD _).trans
      (Nat.pow_le_pow_right hDs ((Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans_eq
        (Nat.factorial_mul_descFactorial hd)))

lemma one_le_Cstar {N : ℕ} (hN : 2 ≤ N) : 1 ≤ Cstar N :=
  (one_le_Dstar (N := N) (by omega)).trans (by
    have := C1_le_Cstar (d := 0) hN (Nat.zero_le _) le_rfl
    simpa [C1] using this)

/-! ### D1: the corollaries with `C_*` and `C_1` -/

section D1

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] [IsAlgClosed k]

/-- . `Δ ≤ SL_N(k)` finite, `AdIrred`, `X ⊆ SL_N(k)` closed with `dim X ≤ d ≤ δ` and `deg X ≤
D_*`: `|Δ ∩ X| ≤ C_* q^d`, `q = |Δ|^(1/δ)`. -/
theorem ncard_ptsIn_le_Cstar (hn : 2 ≤ Fintype.card n)
    (Δ : Subgroup (Matrix.SpecialLinearGroup n k)) [Finite Δ]
    (hΔ : AdIrred (Δ : Set (Matrix.SpecialLinearGroup n k))) {X : Set (n × n → k)}
    (hXc : IsZariskiClosed X) (hXG : X ⊆ SLvar n k) {d : ℕ} (hd : vdim X ≤ d)
    (hdδ : d ≤ slDim n) (hD : varietyDegree X ≤ Dstar (Fintype.card n)) :
    ((ptsIn k (Δ : Set (Matrix.SpecialLinearGroup n k)) X).ncard : ℝ) ≤
      (Cstar (Fintype.card n) : ℝ) * qOf n Δ ^ d := by
  rw [qOf_pow]
  refine (ncard_ptsIn_le_of_adIrred hn Δ hΔ hXc hXG hd hdδ hD).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast C1_le_Cstar hn hdδ le_rfl)
    (by positivity)

/-- **the line `V`: **. `X ⊆ SL_N(k)` closed with `dim X ≤ 1` and `deg X ≤ 1`: `|Δ ∩ X| ≤ C_1 q`,
`C_1 = (2δ)^δ`. -/
theorem ncard_ptsIn_le_Cone (hn : 2 ≤ Fintype.card n)
    (Δ : Subgroup (Matrix.SpecialLinearGroup n k)) [Finite Δ]
    (hΔ : AdIrred (Δ : Set (Matrix.SpecialLinearGroup n k))) {X : Set (n × n → k)}
    (hXc : IsZariskiClosed X) (hXG : X ⊆ SLvar n k) (hd : vdim X ≤ 1)
    (hD : varietyDegree X ≤ 1) :
    ((ptsIn k (Δ : Set (Matrix.SpecialLinearGroup n k)) X).ncard : ℝ) ≤
      (Cone (Fintype.card n) : ℝ) * qOf n Δ := by
  have hδ3 := slDim_ge_three hn
  have := ncard_ptsIn_le_of_adIrred hn Δ hΔ hXc hXG (d := 1) (by exact_mod_cast hd) (by omega)
    (D := 1) (by exact_mod_cast hD)
  rwa [← qOf_pow, pow_one, show slDim n = Fintype.card n ^ 2 - 1 from rfl, C1_one_one] at this

end D1

/-! ### G3: escape -/

section G3

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] [IsAlgClosed k]

/-- **general degree: **. If `Δ ≤ SL_N(k)` is finite and `AdIrred`, `X ⊊ SL_N(k)` is closed of
degree `≤ D`, and `C^δ < |Δ|` for some `C ≥ C1(δ, δ - 1, D)`, then some `g ∈ Δ` lies outside
`X`. -/
theorem exists_not_mem_of_C1_pow_lt (hn : 2 ≤ Fintype.card n)
    (Δ : Subgroup (Matrix.SpecialLinearGroup n k)) [Finite Δ]
    (hΔ : AdIrred (Δ : Set (Matrix.SpecialLinearGroup n k))) {X : Set (n × n → k)}
    (hXc : IsZariskiClosed X) (hXG : X ⊆ SLvar n k) (hXne : X ≠ SLvar n k) {D C : ℕ}
    (hD : varietyDegree X ≤ D) (hC : C1 (slDim n) (slDim n - 1) D ≤ C)
    (hcard : C ^ slDim n < Nat.card Δ) :
    ∃ g ∈ Δ, matPt (g : Matrix n n k) ∉ X := by
  by_contra hall
  push Not at hall
  have hδ3 := slDim_ge_three hn
  set δ := slDim n with hδdef
  have hSL := (BDH21.textbookFacts.2.2.2.2.2.2.2.2.2.1 : SLIrredDimThm) k n
  have hlt : vdim X < (δ : WithBot ℕ∞) := hSL.2 ▸ vdim_lt_of_ssubset hSL.1 hXc hXG hXne
  have hXne' : X.Nonempty := ⟨_, hall 1 Δ.one_mem⟩
  obtain ⟨d', -, hd'⟩ := exists_vdim_eq_nat hXne'
  have hd'δ : d' < δ := by rw [hd'] at hlt; exact_mod_cast hlt
  have hpts : ptsIn k (Δ : Set (Matrix.SpecialLinearGroup n k)) X = Δ :=
    Set.eq_of_subset_of_subset (fun g hg => hg.1) fun g hg => mem_ptsIn_self.2 ⟨hg, hall g hg⟩
  have key := ncard_ptsIn_le_of_adIrred hn Δ hΔ hXc hXG (d := δ - 1)
    (by rw [hd']; exact_mod_cast (show d' ≤ δ - 1 by omega)) (by omega) hD
  rw [hpts, ← Nat.card_coe_set_eq] at key
  set c : ℝ := (Nat.card Δ : ℝ) with hc
  have hc1 : (1 : ℝ) ≤ c := by
    rw [hc]; exact_mod_cast Nat.one_le_iff_ne_zero.2 Nat.card_pos.ne'
  have hc0 : (0 : ℝ) < c := by linarith
  have hδR : (0 : ℝ) < δ := by exact_mod_cast (show 0 < δ by omega)
  have key' : c ≤ (C : ℝ) * c ^ (((δ - 1 : ℕ) : ℝ) / δ) :=
    key.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (by positivity))
  have hsplit : c = c ^ (((δ - 1 : ℕ) : ℝ) / δ) * c ^ ((1 : ℝ) / δ) := by
    rw [← Real.rpow_add hc0, Nat.cast_sub (by omega), Nat.cast_one,
      show ((δ : ℝ) - 1) / δ + 1 / δ = 1 by field_simp; ring, Real.rpow_one]
  have hroot : c ^ ((1 : ℝ) / δ) ≤ C := by
    have hpos : 0 < c ^ (((δ - 1 : ℕ) : ℝ) / δ) := Real.rpow_pos_of_pos hc0 _
    have k2 : c ^ (((δ - 1 : ℕ) : ℝ) / δ) * c ^ ((1 : ℝ) / δ) ≤
        c ^ (((δ - 1 : ℕ) : ℝ) / δ) * C := by
      rw [← hsplit, mul_comm]; exact key'
    exact le_of_mul_le_mul_left k2 hpos
  have hcC : c ≤ (C : ℝ) ^ δ := by
    calc c = (c ^ ((1 : ℝ) / δ)) ^ δ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le, one_div_mul_cancel hδR.ne',
            Real.rpow_one]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hroot _
  have hcard' : ((C ^ δ : ℕ) : ℝ) < (Nat.card Δ : ℝ) := by exact_mod_cast hcard
  push_cast at hcard'
  linarith

/-- (requirement R1). If `Δ ≤ SL_N(k)` is finite and `AdIrred` with `|Δ| > C_*^δ`, then `Δ` is
contained in no proper closed `X ⊊ SL_N(k)` of degree `≤ D_*`. -/
theorem exists_not_mem_of_Cstar_pow_lt (hn : 2 ≤ Fintype.card n)
    (Δ : Subgroup (Matrix.SpecialLinearGroup n k)) [Finite Δ]
    (hΔ : AdIrred (Δ : Set (Matrix.SpecialLinearGroup n k))) {X : Set (n × n → k)}
    (hXc : IsZariskiClosed X) (hXG : X ⊆ SLvar n k) (hXne : X ≠ SLvar n k)
    (hD : varietyDegree X ≤ Dstar (Fintype.card n))
    (hcard : Cstar (Fintype.card n) ^ slDim n < Nat.card Δ) :
    ∃ g ∈ Δ, matPt (g : Matrix n n k) ∉ X :=
  exists_not_mem_of_C1_pow_lt hn Δ hΔ hXc hXG hXne hD
    (C1_le_Cstar hn (by unfold slDim; omega) le_rfl) hcard

omit [IsAlgClosed k] in
/-- The hypothesis of G3 in terms of `q`: `|Δ| > C_*^δ ↔ q > C_*`. -/
theorem Cstar_pow_lt_iff (hn : 2 ≤ Fintype.card n)
    (Δ : Subgroup (Matrix.SpecialLinearGroup n k)) :
    Cstar (Fintype.card n) ^ slDim n < Nat.card Δ ↔ (Cstar (Fintype.card n) : ℝ) < qOf n Δ := by
  have hδ3 := slDim_ge_three hn
  have hδR : (0 : ℝ) < slDim n := by exact_mod_cast (show 0 < slDim n by omega)
  have hq : qOf n Δ ^ slDim n = (Nat.card Δ : ℝ) := by
    rw [qOf_pow, div_self hδR.ne', Real.rpow_one]
  rw [← @Nat.cast_lt ℝ, Nat.cast_pow, ← hq]
  exact pow_lt_pow_iff_left₀ (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (show slDim n ≠ 0 by omega)

end G3

/-! ### (1) A finite defining family -/

section FiniteFamily

variable {K ι : Type} [Field K] [IsAlgClosed K] [Fintype ι]

/-- **E1 (1).** A Zariski closed `X ⊆ K^ι` of degree `≤ D` is the common zero set of finitely many
polynomials of total degree `≤ D`. -/
theorem exists_finite_defining_family {X : Set (ι → K)} (hX : IsZariskiClosed X) {D : ℕ}
    (hD : varietyDegree X ≤ D) :
    ∃ (r : ℕ) (P : Fin r → MvPolynomial ι K), (∀ j, (P j).totalDegree ≤ D) ∧
      ∀ x, x ∈ X ↔ ∀ j, eval x (P j) = 0 := by
  classical
  let W : Submodule K (MvPolynomial ι K) :=
    restrictTotalDegree ι K D ⊓ (vanishingIdeal K X).restrictScalars K
  have : FiniteDimensional K W := Submodule.finiteDimensional_of_le inf_le_left
  let b := Module.finBasis K W
  refine ⟨Module.finrank K W, fun j => (b j : MvPolynomial ι K), fun j => ?_, fun x => ?_⟩
  · exact (mem_restrictTotalDegree _ _ _).1 (b j).2.1
  constructor
  · intro hx j
    have := (mem_vanishingIdeal_iff.1 (b j).2.2) x hx
    rwa [aeval_eq_eval] at this
  · intro h
    by_contra hx
    obtain ⟨f, hfdeg, hfX, hfx⟩ :=
      exists_eval_ne_zero_of_varietyDegree_le heintzThm hX hD hx
    have hfW : f ∈ W := ⟨(mem_restrictTotalDegree _ _ _).2 hfdeg,
      mem_vanishingIdeal_iff.2 fun y hy => by rw [aeval_eq_eval]; exact hfX y hy⟩
    let ℓ : W →ₗ[K] K := (aeval x : MvPolynomial ι K →ₐ[K] K).toLinearMap.comp W.subtype
    have hℓ : ℓ = 0 := b.ext fun j => by
      simp only [ℓ, LinearMap.comp_apply, Submodule.subtype_apply, AlgHom.toLinearMap_apply,
        aeval_eq_eval, LinearMap.zero_apply]
      exact h j
    have := LinearMap.congr_fun hℓ ⟨f, hfW⟩
    simp only [ℓ, LinearMap.comp_apply, Submodule.subtype_apply, AlgHom.toLinearMap_apply,
      aeval_eq_eval, LinearMap.zero_apply] at this
    exact hfx this

end FiniteFamily

/-! ### Degrees of substitutions -/

section Subst

variable {K : Type*} [Field K] {ι κ : Type*}

/-- Substituting polynomials of degree `≤ d` into `P` gives degree `≤ deg P · d`. -/
theorem totalDegree_bind₁_le (φ : κ → MvPolynomial ι K) {d : ℕ}
    (hφ : ∀ i, (φ i).totalDegree ≤ d) (P : MvPolynomial κ K) :
    (bind₁ φ P).totalDegree ≤ P.totalDegree * d := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ m.support, (φ i ^ m i).totalDegree ≤ ∑ i ∈ m.support, m i * d :=
        Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hφ i))
    _ = (∑ i ∈ m.support, m i) * d := by rw [Finset.sum_mul]
    _ ≤ P.totalDegree * d := Nat.mul_le_mul_right _ (le_totalDegree hm)

end Subst

/-! ### F1: conjugation invariance -/

section F1

open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

/-- `AdIrred` is invariant under conjugation in `SL_N`. -/
theorem adIrred_map_conj {L : Type} [Field L] {H : Subgroup (SpecialLinearGroup n L)}
    (hH : AdIrred (H : Set (SpecialLinearGroup n L))) (c : SpecialLinearGroup n L) :
    AdIrred ((H.map (MulAut.conj c).toMonoidHom : Subgroup (SpecialLinearGroup n L)) :
      Set (SpecialLinearGroup n L)) := by
  intro W hW
  have hc1 : (c : Matrix n n L) * ((c⁻¹ : SpecialLinearGroup n L) : Matrix n n L) = 1 := by
    rw [← _root_.Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      _root_.Matrix.SpecialLinearGroup.coe_one]
  have hc2 : ((c⁻¹ : SpecialLinearGroup n L) : Matrix n n L) * (c : Matrix n n L) = 1 := by
    rw [← _root_.Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      _root_.Matrix.SpecialLinearGroup.coe_one]
  let φ : Matrix n n L →ₗ[L] Matrix n n L :=
    { toFun := fun Z => (c : Matrix n n L) * Z * ((c⁻¹ : SpecialLinearGroup n L) : Matrix n n L)
      map_add' := fun Z Z' => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun a Z => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
  have hφ : ∀ Z, φ Z = (c : Matrix n n L) * Z * ((c⁻¹ : SpecialLinearGroup n L) : Matrix n n L) :=
    fun _ => rfl
  have hinv : ∀ Z, φ (((c⁻¹ : SpecialLinearGroup n L) : Matrix n n L) * Z * (c : Matrix n n L)) =
      Z := fun Z => by
    rw [hφ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc1, Matrix.one_mul, Matrix.mul_assoc, hc1,
      Matrix.mul_one]
  rcases hH (W.comap φ) (fun γ hγ Z hZ => by
      rw [Submodule.mem_comap] at hZ ⊢
      have := hW (c * γ * c⁻¹) ⟨γ, hγ, rfl⟩ (φ Z) hZ
      convert this using 1
      have hc2' : ∀ X : Matrix n n L,
          ((c⁻¹ : SpecialLinearGroup n L) : Matrix n n L) * ((c : Matrix n n L) * X) = X :=
        fun X => by rw [← Matrix.mul_assoc, hc2, Matrix.one_mul]
      simp only [hφ, _root_.Matrix.SpecialLinearGroup.coe_mul, _root_.mul_inv_rev, inv_inv,
        Matrix.mul_assoc, hc2']) with h | h
  · left
    intro Z hZ
    obtain ⟨a, ha⟩ := h (((c⁻¹ : SpecialLinearGroup n L) : Matrix n n L) * Z * (c : Matrix n n L))
      (by rw [Submodule.mem_comap, hinv]; exact hZ)
    refine ⟨a, ?_⟩
    rw [← hinv Z, ha, hφ, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hc1]
  · right
    intro Z hZ
    have := h (((c⁻¹ : SpecialLinearGroup n L) : Matrix n n L) * Z * (c : Matrix n n L))
      (by rw [Matrix.trace_mul_cycle, hc1, Matrix.one_mul]; exact hZ)
    rw [Submodule.mem_comap, hinv] at this
    exact this

end F1

end Cited.BajpaiDona
