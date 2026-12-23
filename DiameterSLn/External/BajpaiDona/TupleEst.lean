import DiameterSLn.External.BajpaiDona.DimEst
import DiameterSLn.External.BoundedRank.DimEst.SingProj
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.GenericEmpty
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.Cut

/-!
# Bajpai–Dona, type A: the `r`-tuple dimensional estimate

**Coordinates.** `SL_N^r` is `powSet r (SLvar n k) ⊆ (Fin r × (n × n) → k)`: the `i`-th factor of
`x` is `fun a => x (i, a)` (the convention of `BDH.powSet`). `tupSet S r` is the set of points
all of whose factors lie in `slSet S`, i.e. `S^r`. `initMap r` (forget the last factor),
`lastMap r` (the last factor) and `snocPt y g` (the point `(y, g)`) give the fibration
`SL_N^(r+1) → SL_N^r`; `fibSet X y = {g : (y, g) ∈ X}` is the slice of `X` over `y`.

**Main results.**
* `exists_finite_defining_family` (FF), `ncard_components_le` and
  `varietyDegree_le_of_isIrredComponent` (CC): a closed set of degree `≤ D` is cut out by finitely
  many polynomials of degree `≤ D`, has `≤ deg W` components, each of degree `≤ deg W`.
* `Ctup δ r e D`: the recursion of D2; `one_le_Ctup`, `Ctup_mono` (monotone in `e` and `D`).
* `Ctup_le_explicit`: `Ctup(r+1, e, D) ≤ ((e+1)(2δ)^(δ^δ))^(r+1) · D^((r+1)(e+1+δ!)((e+1)!)^r)`,
  the "Unrolling" bound.
* `CtupN N = max{C_*, max_{1 ≤ r ≤ N-1} Ctup(r, δ, N^(δ+1))}` (`C_tup`); `Cstar_le_CtupN`
  (`C_tup ≥ C_*`, for R2'), `Ctup_le_CtupN`, and `CtupN_le`: `C_tup ≤ 2^(N^(2N³+6))`, so
  `log C_tup ≤ N^(2N³+6) log 2 ≤ N^(2N³+8)` as §2.2 item 2 requires.
* `ncard_inter_tupSet_le` (**D2**): `Δ ≤ SL_N(k)` finite with `AdIrred Δ`, `W ⊆ SL_N^(r+1)`
  closed, `dim W ≤ e`, `deg W ≤ D`: `|Δ^(r+1) ∩ W| ≤ Ctup(r+1, e, D) q^e`, `q = |Δ|^(1/δ)`.
  `ncard_inter_tupSet_le_CtupN` is the form with `C_tup` used by D3, and `ncard_tuples_eq`
  rewrites the count as a count of tuples `g ∈ Δ^(r+1)`.

The textbook facts and Heintz's theorem are discharged by `BDH21.textbookFacts` and
`BDH.heintzThm`; nothing here has a hypothesis beyond the mathematical ones.
-/

open MvPolynomial BDH

namespace Cited.BajpaiDona

/-! ### The constant `Ctup` -/

/-- The recursion. -/
def Ctup (δ : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, D => D
  | 1, e, D => C1 δ (min e δ) D
  | _ + 2, 0, D => D
  | r + 2, e + 1, D =>
      D * (Ctup δ (r + 1) (e + 1) D * C1 δ (min (e + 1) δ) D + Ctup δ (r + 2) e (D ^ (e + 2)))
termination_by r e => (r, e)

section Ctup

variable {δ : ℕ}

lemma Ctup_zero (e D : ℕ) : Ctup δ 0 e D = D := by rw [Ctup]

lemma Ctup_one (e D : ℕ) : Ctup δ 1 e D = C1 δ (min e δ) D := by rw [Ctup]

lemma Ctup_add_two_zero (r D : ℕ) : Ctup δ (r + 2) 0 D = D := by rw [Ctup]

lemma Ctup_add_two_succ (r e D : ℕ) : Ctup δ (r + 2) (e + 1) D =
    D * (Ctup δ (r + 1) (e + 1) D * C1 δ (min (e + 1) δ) D + Ctup δ (r + 2) e (D ^ (e + 2))) := by
  rw [Ctup]

lemma one_le_Ctup (hδ : 1 ≤ δ) : ∀ (r e : ℕ) {D : ℕ}, 1 ≤ D → 1 ≤ Ctup δ r e D
  | 0, e, D, hD => by rw [Ctup_zero]; exact hD
  | 1, e, D, hD => by rw [Ctup_one]; exact one_le_C1 hδ hD
  | r + 2, 0, D, hD => by rw [Ctup_add_two_zero]; exact hD
  | r + 2, e + 1, D, hD => by
      rw [Ctup_add_two_succ]
      have h1 := one_le_Ctup hδ (r + 1) (e + 1) hD
      have h2 := one_le_C1 (d := min (e + 1) δ) hδ hD
      have h3 : 1 ≤ D * (Ctup δ (r + 1) (e + 1) D * C1 δ (min (e + 1) δ) D) :=
        Nat.one_le_iff_ne_zero.2 (by positivity)
      exact h3.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
termination_by r e => (r, e)

lemma Ctup_mono_D : ∀ (r e : ℕ) {D D' : ℕ}, D ≤ D' → Ctup δ r e D ≤ Ctup δ r e D'
  | 0, e, D, D', h => by rw [Ctup_zero, Ctup_zero]; exact h
  | 1, e, D, D', h => by rw [Ctup_one, Ctup_one]; exact C1_mono_D h
  | r + 2, 0, D, D', h => by rw [Ctup_add_two_zero, Ctup_add_two_zero]; exact h
  | r + 2, e + 1, D, D', h => by
      rw [Ctup_add_two_succ, Ctup_add_two_succ]
      have h1 := Ctup_mono_D (r + 1) (e + 1) h
      have h2 := Ctup_mono_D (r + 2) e (Nat.pow_le_pow_left h (e + 2))
      have h3 : C1 δ (min (e + 1) δ) D ≤ C1 δ (min (e + 1) δ) D' := C1_mono_D h
      gcongr
termination_by r e => (r, e)

lemma Ctup_le_Ctup_succ (hδ : 1 ≤ δ) : ∀ (r e : ℕ) {D : ℕ}, 1 ≤ D →
    Ctup δ r e D ≤ Ctup δ r (e + 1) D
  | 0, e, D, _ => by rw [Ctup_zero, Ctup_zero]
  | 1, e, D, hD => by
      rw [Ctup_one, Ctup_one]
      exact C1_mono_d hD hδ (min_le_min_right _ (Nat.le_succ e)) (min_le_right _ _)
  | r + 2, 0, D, hD => by
      rw [Ctup_add_two_zero, Ctup_add_two_succ]
      have h1 := one_le_Ctup hδ (r + 1) 1 hD
      have h2 := one_le_C1 (d := min (0 + 1) δ) hδ hD
      have h3 : 1 ≤ Ctup δ (r + 1) (0 + 1) D * C1 δ (min (0 + 1) δ) D :=
        Nat.one_le_iff_ne_zero.2 (by positivity)
      calc D = D * 1 := (mul_one D).symm
        _ ≤ _ := Nat.mul_le_mul_left _ (h3.trans (Nat.le_add_right _ _))
  | r + 2, e + 1, D, hD => by
      rw [Ctup_add_two_succ, Ctup_add_two_succ (e := e + 1)]
      have h1 := Ctup_le_Ctup_succ hδ (r + 1) (e + 1) hD
      have h2 : C1 δ (min (e + 1) δ) D ≤ C1 δ (min (e + 1 + 1) δ) D :=
        C1_mono_d hD hδ (min_le_min_right _ (Nat.le_succ _)) (min_le_right _ _)
      have hD2 : 1 ≤ D ^ (e + 2) := Nat.one_le_pow _ _ hD
      have h3 := Ctup_le_Ctup_succ hδ (r + 2) e hD2
      have h4 : Ctup δ (r + 2) (e + 1) (D ^ (e + 2)) ≤ Ctup δ (r + 2) (e + 1) (D ^ (e + 1 + 2)) :=
        Ctup_mono_D _ _ (Nat.pow_le_pow_right hD (by omega))
      gcongr
      exact h3.trans h4
termination_by r e => (r, e)

lemma Ctup_mono_e (hδ : 1 ≤ δ) (r : ℕ) {D : ℕ} (hD : 1 ≤ D) {e e' : ℕ} (h : e ≤ e') :
    Ctup δ r e D ≤ Ctup δ r e' D :=
  monotone_nat_of_le_succ (fun e => Ctup_le_Ctup_succ hδ r e hD) h

lemma Ctup_mono (hδ : 1 ≤ δ) (r : ℕ) {e e' D D' : ℕ} (hD : 1 ≤ D) (he : e ≤ e') (hDD : D ≤ D') :
    Ctup δ r e D ≤ Ctup δ r e' D' :=
  (Ctup_mono_e hδ r hD he).trans (Ctup_mono_D r e' hDD)

/-- One step of the unrolling in `e`: with `E = D^((e+1)!)`,
`Ctup(r+2, e, D) ≤ (e+1) E^(e+1) C1(δ,δ,E) Ctup(r+1, e, E)`. -/
lemma Ctup_add_two_le (hδ : 1 ≤ δ) (r : ℕ) : ∀ (e : ℕ) {D : ℕ}, 1 ≤ D →
    Ctup δ (r + 2) e D ≤ (e + 1) * (D ^ (e + 1).factorial) ^ (e + 1) *
      C1 δ δ (D ^ (e + 1).factorial) * Ctup δ (r + 1) e (D ^ (e + 1).factorial)
  | 0, D, hD => by
      rw [Ctup_add_two_zero]
      simp only [zero_add, Nat.factorial_one, pow_one, one_mul]
      have h1 := one_le_C1 (d := δ) hδ hD
      have h2 := one_le_Ctup hδ (r + 1) 0 hD
      calc D = D * 1 * 1 := by ring
        _ ≤ D * C1 δ δ D * Ctup δ (r + 1) 0 D := by gcongr
  | e + 1, D, hD => by
      rw [Ctup_add_two_succ]
      have hD2 : 1 ≤ D ^ (e + 2) := Nat.one_le_pow _ _ hD
      have IH := Ctup_add_two_le hδ r e hD2
      set E := D ^ (e + 1 + 1).factorial with hE
      have hEq : (D ^ (e + 2)) ^ (e + 1).factorial = E := by
        rw [hE, ← pow_mul, Nat.factorial_succ (e + 1)]
      rw [hEq] at IH
      have hE1 : 1 ≤ E := Nat.one_le_pow _ _ hD
      have hDE : D ≤ E := by
        calc D = D ^ 1 := (pow_one D).symm
          _ ≤ E := Nat.pow_le_pow_right hD (Nat.factorial_pos _)
      set M := C1 δ δ E * Ctup δ (r + 1) (e + 1) E with hM
      have ha : Ctup δ (r + 1) (e + 1) D * C1 δ (min (e + 1) δ) D ≤ M := by
        rw [hM, mul_comm]
        gcongr
        · exact (C1_mono_d hD hδ (min_le_right _ _) le_rfl).trans (C1_mono_D hDE)
        · exact Ctup_mono_D _ _ hDE
      have hb : Ctup δ (r + 2) e (D ^ (e + 2)) ≤ (e + 1) * E ^ (e + 1) * M := by
        refine IH.trans ?_
        rw [hM, mul_assoc _ (C1 δ δ E)]
        gcongr
        exact Ctup_le_Ctup_succ hδ _ _ hE1
      have hE2 : E ^ (e + 1 + 1) = E * E ^ (e + 1) := by ring
      calc D * (Ctup δ (r + 1) (e + 1) D * C1 δ (min (e + 1) δ) D +
            Ctup δ (r + 2) e (D ^ (e + 2)))
          ≤ D * (M + (e + 1) * E ^ (e + 1) * M) := by gcongr
        _ = D * M + (e + 1) * (D * E ^ (e + 1)) * M := by ring
        _ ≤ E ^ (e + 1 + 1) * M + (e + 1) * (E ^ (e + 1 + 1)) * M := by
            gcongr
            · calc D ≤ E := hDE
                _ = E ^ 1 := (pow_one E).symm
                _ ≤ _ := Nat.pow_le_pow_right hE1 (by omega)
            · rw [hE2]; exact Nat.mul_le_mul_right _ hDE
        _ = (e + 1 + 1) * E ^ (e + 1 + 1) * M := by ring
        _ = _ := by rw [hM]; ring

/-- `C1(δ, δ, E) = (2δ)^(δ^δ) E^(δ!)` for `δ ≥ 1`. -/
lemma C1_self {δ : ℕ} (hδ : 1 ≤ δ) (E : ℕ) :
    C1 δ δ E = (2 * δ) ^ (δ ^ δ) * E ^ δ.factorial := by
  unfold C1
  have hδ0 : δ ≠ 0 := by omega
  simp only [hδ0, ↓reduceIte, Nat.descFactorial_self]

/-- **The explicit bound**: for `r ≥ 1`, `D ≥ 1`, `Ctup(r, e, D) ≤ ((e+1)(2δ)^(δ^δ))^r · D^(r
(e+1+δ!) ((e+1)!)^(r-1))`, i.e. `log Ctup ≤ r [log(e+1) + δ^δ log 2δ] + r (e+1+δ!)
((e+1)!)^(r-1) log D`. -/
theorem Ctup_le_explicit (hδ : 1 ≤ δ) (r e : ℕ) {D : ℕ} (hD : 1 ≤ D) :
    Ctup δ (r + 1) e D ≤ ((e + 1) * (2 * δ) ^ (δ ^ δ)) ^ (r + 1) *
      D ^ ((r + 1) * (e + 1 + δ.factorial) * (e + 1).factorial ^ r) := by
  induction r generalizing D with
  | zero =>
      rw [Ctup_one]
      simp only [zero_add, pow_one, one_mul, pow_zero, mul_one]
      refine (C1_mono_d hD hδ (min_le_right _ _) le_rfl).trans ?_
      rw [C1_self hδ, pow_add, mul_comm (e + 1), mul_assoc]
      refine Nat.mul_le_mul_left _ ?_
      have h1 : 1 ≤ D ^ (e + 1) := Nat.one_le_pow _ _ hD
      calc D ^ δ.factorial = 1 * (1 * D ^ δ.factorial) := by ring
        _ ≤ _ := by gcongr; omega
  | succ r ih =>
      set F := (e + 1).factorial with hF
      have hF1 : 1 ≤ F := Nat.factorial_pos _
      have hDF : 1 ≤ D ^ F := Nat.one_le_pow _ _ hD
      refine (Ctup_add_two_le hδ r e hD).trans ?_
      rw [← hF]
      refine (Nat.mul_le_mul_left _ (ih hDF)).trans ?_
      rw [C1_self hδ]
      set A := (2 * δ) ^ (δ ^ δ)
      set c := e + 1 + δ.factorial
      have hexp : F * (e + 1) + F * δ.factorial + F * ((r + 1) * c * F ^ r) ≤
          (r + 1 + 1) * c * F ^ (r + 1) := by
        have h1 : F ≤ F ^ (r + 1) := by
          calc F = F ^ 1 := (pow_one F).symm
            _ ≤ _ := Nat.pow_le_pow_right hF1 (by omega)
        have : F * (e + 1) + F * δ.factorial = F * c := by ring
        rw [this]
        calc F * c + F * ((r + 1) * c * F ^ r) = F * c + (r + 1) * c * F ^ (r + 1) := by ring
          _ ≤ F ^ (r + 1) * c + (r + 1) * c * F ^ (r + 1) := by gcongr
          _ = _ := by ring
      calc (e + 1) * (D ^ F) ^ (e + 1) * (A * (D ^ F) ^ δ.factorial) *
            (((e + 1) * A) ^ (r + 1) * (D ^ F) ^ ((r + 1) * c * F ^ r))
          = ((e + 1) * A) ^ (r + 1 + 1) *
              D ^ (F * (e + 1) + F * δ.factorial + F * ((r + 1) * c * F ^ r)) := by
            simp only [← pow_mul, pow_add]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hD hexp)

end Ctup

/-! ### The constant `C_tup` -/

/-- `C_tup = max{C_*, max_{1 ≤ r ≤ N-1} Ctup(r, δ, N^(δ+1))}`, `δ = N² - 1` (§4 D2). -/
def CtupN (N : ℕ) : ℕ :=
  max (Cstar N) ((Finset.Icc 1 (N - 1)).sup fun r => Ctup (N ^ 2 - 1) r (N ^ 2 - 1) (N ^ N ^ 2))

lemma Cstar_le_CtupN (N : ℕ) : Cstar N ≤ CtupN N := le_max_left _ _

private lemma slDim_pos {N : ℕ} (hN : 2 ≤ N) : 1 ≤ N ^ 2 - 1 := by
  have : 4 ≤ N ^ 2 := by nlinarith
  omega

/-- The form in which D3 uses `C_tup`: `1 ≤ r ≤ N - 1`, `e ≤ δ`, `D ≤ N^(δ+1) = N^(N²)`. -/
lemma Ctup_le_CtupN {N r e D : ℕ} (hN : 2 ≤ N) (hr1 : 1 ≤ r) (hr : r ≤ N - 1)
    (he : e ≤ N ^ 2 - 1) (hD1 : 1 ≤ D) (hD : D ≤ N ^ N ^ 2) :
    Ctup (N ^ 2 - 1) r e D ≤ CtupN N :=
  (Ctup_mono (slDim_pos hN) r hD1 he hD).trans
    ((Finset.le_sup (f := fun r => Ctup (N ^ 2 - 1) r (N ^ 2 - 1) (N ^ N ^ 2))
      (Finset.mem_Icc.2 ⟨hr1, hr⟩)).trans (le_max_right _ _))

private lemma pow_le_pow_N {N a b : ℕ} (hN : 1 ≤ N) (h : a ≤ b) : N ^ a ≤ N ^ b :=
  Nat.pow_le_pow_right hN h

/-- Auxiliary bounds: `(2δ)^(δ^δ) ≤ N^(3X)`, `(δ+1)! ≤ X`, with `X = N^(2N²)`. -/
private lemma aux_bounds {N : ℕ} (hN : 2 ≤ N) :
    (2 * (N ^ 2 - 1)) ^ ((N ^ 2 - 1) ^ (N ^ 2 - 1)) ≤ N ^ (3 * N ^ (2 * N ^ 2)) ∧
      (N ^ 2 - 1 + 1).factorial ≤ N ^ (2 * N ^ 2) := by
  have hN1 : 1 ≤ N := by omega
  have hN2 : 4 ≤ N ^ 2 := by nlinarith
  set δ := N ^ 2 - 1 with hδ
  have hδ1 : δ + 1 = N ^ 2 := by omega
  have hX : (N ^ 2) ^ (N ^ 2) = N ^ (2 * N ^ 2) := by rw [← pow_mul]
  refine ⟨?_, ?_⟩
  · have h2δ : 2 * δ ≤ N ^ 3 := by
      have : N ^ 3 = N * N ^ 2 := by ring
      rw [this]; nlinarith
    have hδδ : δ ^ δ ≤ N ^ (2 * N ^ 2) := by
      rw [← hX]
      exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    calc (2 * δ) ^ δ ^ δ ≤ (N ^ 3) ^ δ ^ δ := Nat.pow_le_pow_left h2δ _
      _ ≤ (N ^ 3) ^ N ^ (2 * N ^ 2) := Nat.pow_le_pow_right (by positivity) hδδ
      _ = _ := by rw [← pow_mul]
  · rw [hδ1, ← hX]; exact Nat.factorial_le_pow _

/-- `C_tup ≤ N^(N^(2N³+5))`. -/
theorem CtupN_le_pow (N : ℕ) (hN : 2 ≤ N) : CtupN N ≤ N ^ N ^ (2 * N ^ 3 + 5) := by
  have hN1 : 1 ≤ N := by omega
  have hN2 : 4 ≤ N ^ 2 := by nlinarith
  have hN3 : 8 ≤ N ^ 3 := by
    have : N ^ 3 = N * N ^ 2 := by ring
    rw [this]; nlinarith
  obtain ⟨hA, hF⟩ := aux_bounds hN
  set δ := N ^ 2 - 1 with hδ
  have hδ1 : δ + 1 = N ^ 2 := by omega
  set X := N ^ (2 * N ^ 2) with hXdef
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have hδf : δ.factorial ≤ X := (Nat.factorial_le (Nat.le_succ δ)).trans hF
  have hexp1 : 2 * N ^ 2 + 7 ≤ 2 * N ^ 3 + 5 := by
    have : N ^ 3 = N * N ^ 2 := by ring
    rw [this]; nlinarith
  have hexp2 : 2 * N ^ 2 + 4 ≤ 2 * N ^ 3 + 4 := by
    have : N ^ 3 = N * N ^ 2 := by ring
    rw [this]; nlinarith
  have hXpow : ∀ j, N ^ (2 * N ^ 2 + j) = X * N ^ j := fun j => by rw [hXdef, pow_add]
  have htwo : 2 * N ^ (2 * N ^ 3 + 4) ≤ N ^ (2 * N ^ 3 + 5) := by
    rw [pow_succ]; exact Nat.mul_le_mul_left _ hN |>.trans_eq' (mul_comm _ _)
  refine max_le ?_ (Finset.sup_le fun r hr => ?_)
  · -- `C_*`
    unfold Cstar Dstar
    rw [← hδ]
    have hD : (2 * N) ^ (2 * N ^ 4) ≤ N ^ (4 * N ^ 4) := by
      calc (2 * N) ^ (2 * N ^ 4) ≤ (N ^ 2) ^ (2 * N ^ 4) :=
            Nat.pow_le_pow_left (by nlinarith) _
        _ = _ := by rw [← pow_mul]; ring_nf
    have h7 : 3 * X + 4 * N ^ 4 * X ≤ X * N ^ 7 := by
      have h3 : 3 * X ≤ 3 * (N ^ 4 * X) := by
        gcongr; exact Nat.le_mul_of_pos_left _ (by positivity)
      calc 3 * X + 4 * N ^ 4 * X ≤ 3 * (N ^ 4 * X) + 4 * (N ^ 4 * X) := by
            rw [← mul_assoc 4]; omega
        _ = 7 * (N ^ 4 * X) := by ring
        _ ≤ N ^ 3 * (N ^ 4 * X) := Nat.mul_le_mul_right _ (by omega)
        _ = X * N ^ 7 := by ring
    calc (2 * δ) ^ δ ^ δ * ((2 * N) ^ (2 * N ^ 4)) ^ δ.factorial
        ≤ N ^ (3 * X) * (N ^ (4 * N ^ 4)) ^ X :=
          Nat.mul_le_mul hA ((Nat.pow_le_pow_left hD _).trans
            (Nat.pow_le_pow_right (by positivity) hδf))
      _ = N ^ (3 * X + 4 * N ^ 4 * X) := by rw [← pow_mul, ← pow_add]
      _ ≤ N ^ N ^ (2 * N ^ 2 + 7) := pow_le_pow_N hN1 (by rw [hXpow]; exact h7)
      _ ≤ _ := pow_le_pow_N hN1 (pow_le_pow_N hN1 hexp1)
  · obtain ⟨hr1, hrN⟩ := Finset.mem_Icc.1 hr
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    have hsN : s + 1 ≤ N := by omega
    have hD1 : 1 ≤ N ^ N ^ 2 := Nat.one_le_pow _ _ hN1
    refine (Ctup_le_explicit (slDim_pos hN) s δ hD1).trans ?_
    rw [hδ1]
    -- the first factor
    have h1 : ((N ^ 2) * (2 * δ) ^ δ ^ δ) ^ (s + 1) ≤ N ^ N ^ (2 * N ^ 3 + 4) := by
      have hb : 2 + 3 * X ≤ N ^ 3 * X := by nlinarith
      calc ((N ^ 2) * (2 * δ) ^ δ ^ δ) ^ (s + 1) ≤ (N ^ 2 * N ^ (3 * X)) ^ N := by
            exact (Nat.pow_le_pow_left (Nat.mul_le_mul le_rfl hA) _).trans
              (Nat.pow_le_pow_right (by positivity) hsN)
      _ = N ^ ((2 + 3 * X) * N) := by rw [← pow_add, ← pow_mul]
      _ ≤ N ^ (X * N ^ 4) := pow_le_pow_N hN1 (by
            calc (2 + 3 * X) * N ≤ N ^ 3 * X * N := Nat.mul_le_mul_right _ hb
              _ = X * N ^ 4 := by ring)
      _ = N ^ N ^ (2 * N ^ 2 + 4) := by rw [hXpow]
      _ ≤ _ := pow_le_pow_N hN1 (pow_le_pow_N hN1 hexp2)
    -- the second factor
    have h2 : (N ^ N ^ 2) ^ ((s + 1) * (N ^ 2 + δ.factorial) * (N ^ 2).factorial ^ s) ≤
        N ^ N ^ (2 * N ^ 3 + 4) := by
      rw [← pow_mul]
      refine pow_le_pow_N hN1 ?_
      rw [hδ1] at hF
      have hc : N ^ 2 + δ.factorial ≤ 2 * X := by
        have : N ^ 2 ≤ (N ^ 2).factorial := Nat.self_le_factorial _
        omega
      have hXN : X ^ N = N ^ (2 * N ^ 3) := by rw [hXdef, ← pow_mul]; ring_nf
      calc N ^ 2 * ((s + 1) * (N ^ 2 + δ.factorial) * (N ^ 2).factorial ^ s)
          ≤ N ^ 2 * (N * (2 * X) * X ^ s) := by gcongr
        _ = 2 * N ^ 3 * X ^ (s + 1) := by ring
        _ ≤ N * N ^ 3 * X ^ N := by
            gcongr
        _ = N ^ (2 * N ^ 3 + 4) := by rw [hXN]; ring
    calc ((N ^ 2) * (2 * δ) ^ δ ^ δ) ^ (s + 1) *
          (N ^ N ^ 2) ^ ((s + 1) * (N ^ 2 + δ.factorial) * (N ^ 2).factorial ^ s)
        ≤ N ^ N ^ (2 * N ^ 3 + 4) * N ^ N ^ (2 * N ^ 3 + 4) := Nat.mul_le_mul h1 h2
      _ = N ^ (2 * N ^ (2 * N ^ 3 + 4)) := by rw [← pow_add]; ring_nf
      _ ≤ _ := pow_le_pow_N hN1 htwo

/-- **The size of `C_tup`** (item 2): `C_tup ≤ 2^(N^(2N³+6))`, so `log C_tup ≤ N^(2N³+6) log 2 ≤
N^(2N³+8)`. -/
theorem CtupN_le (N : ℕ) (hN : 2 ≤ N) : CtupN N ≤ 2 ^ N ^ (2 * N ^ 3 + 6) := by
  refine (CtupN_le_pow N hN).trans ?_
  calc N ^ N ^ (2 * N ^ 3 + 5) ≤ (2 ^ N) ^ N ^ (2 * N ^ 3 + 5) :=
        Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    _ = _ := by rw [← pow_mul, pow_succ' N (2 * N ^ 3 + 5)]

/-! ### Lemmas (FF) and (CC) -/

section FFCC

variable {K ι : Type} [Field K] [IsAlgClosed K] [Fintype ι]

/-- **(CC)** A closed `W` has at most `deg W` irreducible components. -/
theorem ncard_components_le {W : Set (ι → K)} (hW : IsZariskiClosed W) :
    ({C | IsIrredComponent C W}.ncard : ℕ∞) ≤ varietyDegree W := by
  classical
  have hfin := finite_setOf_isIrredComponent hW
  rw [varietyDegree_eq_sum_components hW, finsum_mem_eq_finite_toFinset_sum _ hfin,
    Set.ncard_eq_toFinset_card _ hfin]
  calc (hfin.toFinset.card : ℕ∞) = ∑ C ∈ hfin.toFinset, (1 : ℕ∞) := by simp
    _ ≤ _ := Finset.sum_le_sum fun C hC => by
      have hC' := (Set.Finite.mem_toFinset _).1 hC
      obtain ⟨x, hx⟩ := IsIrreducibleVariety.nonempty hC'.1
      exact one_le_varietyDegree hC'.1.1 ⟨x, hx⟩

/-- **(CC)** Every irreducible component of a closed `W` has degree `≤ deg W`. -/
theorem varietyDegree_le_of_isIrredComponent {W C : Set (ι → K)} (hW : IsZariskiClosed W)
    (hC : IsIrredComponent C W) : varietyDegree C ≤ varietyDegree W := by
  classical
  have hfin := finite_setOf_isIrredComponent hW
  rw [varietyDegree_eq_sum_components hW (W := W), finsum_mem_eq_finite_toFinset_sum _ hfin]
  exact Finset.single_le_sum (f := varietyDegree) (fun _ _ => zero_le)
    ((Set.Finite.mem_toFinset _).2 hC)

/-- A closed set of dimension `≤ 0` has at most `deg W` points. -/
theorem ncard_le_of_vdim_le_zero {W : Set (ι → K)} (hW : IsZariskiClosed W) (h : vdim W ≤ 0)
    {D : ℕ} (hD : varietyDegree W ≤ D) : W.ncard ≤ D := by
  have hfin := finite_of_vdim_le_zero hW h
  rw [varietyDegree_of_finite hfin, ← hfin.cast_ncard_eq] at hD
  exact_mod_cast hD

end FFCC

/-! ### Polynomial maps of degree `≤ 1` -/

section Linear

variable {K : Type} [Field K] {ι κ : Type}

/-- Images under a polynomial map of degree `≤ 1` (closure taken): dimension and degree do not
grow (`vdim_zcl_image_le'`, `DegreeImageThm`). -/
theorem image_bounds [IsAlgClosed K] [Fintype ι] [Fintype κ] {V : Set (ι → K)}
    (hV : IsZariskiClosed V) (f : PolyMap K ι κ)
    (hf : f.mdeg ≤ 1) :
    vdim (zcl (f.eval '' V)) ≤ vdim V ∧ varietyDegree (zcl (f.eval '' V)) ≤ varietyDegree V := by
  refine ⟨vdim_zcl_image_le' hV f, ?_⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ, vdim (zcl (f.eval '' V)) ≤ e := by
    rcases (zcl (f.eval '' V)).eq_empty_or_nonempty with h | h
    · exact ⟨0, by rw [vdim_eq_bot_iff.2 h]; exact bot_le⟩
    · obtain ⟨e, -, he⟩ := exists_vdim_eq_nat h
      exact ⟨e, he.le⟩
  have := BDH21.textbookFacts.2.2.2.2.1 K ι κ V f hV e he
  rwa [max_eq_left hf, Nat.cast_one, one_pow, mul_one] at this

/-- Fibres of a polynomial map of degree `≤ 1` have degree `≤ deg V` (`DegreeFibreThm`). -/
theorem varietyDegree_fib_le [IsAlgClosed K] [Fintype ι] [Fintype κ] {V : Set (ι → K)}
    (hV : IsZariskiClosed V) (f : PolyMap K ι κ)
    (hf : f.mdeg ≤ 1) (y : κ → K) : varietyDegree (fib V f y) ≤ varietyDegree V := by
  obtain ⟨e, he⟩ : ∃ e : ℕ, vdim (zcl (f.eval '' V)) ≤ e := by
    rcases (zcl (f.eval '' V)).eq_empty_or_nonempty with h | h
    · exact ⟨0, by rw [vdim_eq_bot_iff.2 h]; exact bot_le⟩
    · obtain ⟨e, -, he⟩ := exists_vdim_eq_nat h
      exact ⟨e, he.le⟩
  have := BDH21.textbookFacts.2.2.2.2.2.1 K ι κ V f y hV e he
  rwa [max_eq_left hf, Nat.cast_one, one_pow, mul_one] at this

lemma mdeg_le_one_of_X [Fintype κ] (f : PolyMap K ι κ) (hf : ∀ j, ∃ i, f j = X i) : f.mdeg ≤ 1 :=
  Finset.sup_le fun j _ => by
    obtain ⟨i, hi⟩ := hf j
    rw [hi, totalDegree_X]

end Linear

/-! ### Coordinates on `SL_N^r`

A point of `SL_N^r` is a point of `Fin r × (n × n) → k`; its `i`-th factor is
`fun a => x (i, a)` (the convention of `BDH.powSet`), so `SL_N^r = powSet r (SLvar n k)`.
`initMap r` forgets the last factor of `SL_N^(r+1)`, `lastMap r` keeps only the last factor, and
`snocPt y g` is the point with first `r` factors `y` and last factor `g`. -/

section Coordinates

variable {n : Type} {k : Type} [Field k]

variable (n k) in
/-- Forget the last factor: `SL_N^(r+1) → SL_N^r`. -/
noncomputable def initMap (r : ℕ) : PolyMap k (Fin (r + 1) × (n × n)) (Fin r × (n × n)) :=
  fun p => X (p.1.castSucc, p.2)

variable (n k) in
/-- The last factor: `SL_N^(r+1) → SL_N`. -/
noncomputable def lastMap (r : ℕ) : PolyMap k (Fin (r + 1) × (n × n)) (n × n) :=
  fun a => X (Fin.last r, a)

/-- The point `(y, g)` of `SL_N^(r+1)`. -/
def snocPt {k : Type} {r : ℕ} (y : Fin r × (n × n) → k) (g : n × n → k) :
    Fin (r + 1) × (n × n) → k :=
  fun p => Fin.lastCases (motive := fun _ => k) (g p.2) (fun i => y (i, p.2)) p.1

/-- `g ↦ (y, g)` as a polynomial map (of degree `≤ 1`). -/
noncomputable def secMap {r : ℕ} (y : Fin r × (n × n) → k) :
    PolyMap k (n × n) (Fin (r + 1) × (n × n)) :=
  fun p => Fin.lastCases (motive := fun _ => MvPolynomial (n × n) k) (X p.2)
    (fun i => C (y (i, p.2))) p.1

lemma eval_initMap (r : ℕ) (x : Fin (r + 1) × (n × n) → k) :
    (initMap n k r).eval x = fun p => x (p.1.castSucc, p.2) := by
  funext p; simp [PolyMap.eval, initMap]

lemma eval_lastMap (r : ℕ) (x : Fin (r + 1) × (n × n) → k) :
    (lastMap n k r).eval x = fun a => x (Fin.last r, a) := by
  funext p; simp [PolyMap.eval, lastMap]

lemma eval_secMap {r : ℕ} (y : Fin r × (n × n) → k) (g : n × n → k) :
    (secMap y).eval g = snocPt y g := by
  funext ⟨i, a⟩
  induction i using Fin.lastCases <;> simp [PolyMap.eval, secMap, snocPt]

omit [Field k] in
lemma snocPt_last {r : ℕ} (y : Fin r × (n × n) → k) (g : n × n → k) (a : n × n) :
    snocPt y g (Fin.last r, a) = g a := by simp [snocPt]

omit [Field k] in
lemma snocPt_castSucc {r : ℕ} (y : Fin r × (n × n) → k) (g : n × n → k) (i : Fin r)
    (a : n × n) : snocPt y g (i.castSucc, a) = y (i, a) := by simp [snocPt]

lemma initMap_snocPt {r : ℕ} (y : Fin r × (n × n) → k) (g : n × n → k) :
    (initMap n k r).eval (snocPt y g) = y := by
  rw [eval_initMap]; funext p; exact snocPt_castSucc y g p.1 p.2

lemma lastMap_snocPt {r : ℕ} (y : Fin r × (n × n) → k) (g : n × n → k) :
    (lastMap n k r).eval (snocPt y g) = g := by
  rw [eval_lastMap]; funext a; exact snocPt_last y g a

lemma snocPt_init_last {r : ℕ} (x : Fin (r + 1) × (n × n) → k) :
    snocPt ((initMap n k r).eval x) ((lastMap n k r).eval x) = x := by
  funext ⟨i, a⟩
  induction i using Fin.lastCases with
  | last => rw [snocPt_last, eval_lastMap]
  | cast i => rw [snocPt_castSucc, eval_initMap]

lemma mdeg_initMap_le [Fintype n] (r : ℕ) : (initMap n k r).mdeg ≤ 1 :=
  mdeg_le_one_of_X _ fun _ => ⟨_, rfl⟩

lemma mdeg_lastMap_le [Fintype n] (r : ℕ) : (lastMap n k r).mdeg ≤ 1 :=
  mdeg_le_one_of_X _ fun _ => ⟨_, rfl⟩

lemma one_le_mdeg_initMap [Fintype n] [Nonempty n] (r : ℕ) : 1 ≤ (initMap n k (r + 1)).mdeg := by
  obtain ⟨a⟩ := (inferInstance : Nonempty n)
  refine le_trans ?_ (Finset.le_sup (f := fun j => (initMap n k (r + 1) j).totalDegree)
    (Finset.mem_univ ((0 : Fin (r + 1)), (a, a))))
  simp [initMap, totalDegree_X]

/-- The points of `SL_N^r` all of whose factors lie in `S ⊆ SL_N(k)`: `S^r ⊆ SL_N^r`. -/
def tupSet [Fintype n] [DecidableEq n] (S : Set (Matrix.SpecialLinearGroup n k)) (r : ℕ) :
    Set (Fin r × (n × n) → k) :=
  {x | ∀ i, (fun a => x (i, a)) ∈ slSet S}

lemma finite_slSet [Fintype n] [DecidableEq n] {S : Set (Matrix.SpecialLinearGroup n k)}
    (hS : S.Finite) :
    (slSet S).Finite := hS.image _

lemma finite_tupSet [Fintype n] [DecidableEq n] {S : Set (Matrix.SpecialLinearGroup n k)}
    (hS : S.Finite) (r : ℕ) :
    (tupSet S r).Finite := by
  let f : (Fin r × (n × n) → k) → (Fin r → n × n → k) := fun x i a => x (i, a)
  refine Set.Finite.of_finite_image (f := f) ?_ (fun x _ x' _ h => ?_)
  · exact (Set.Finite.pi (t := fun _ : Fin r => slSet S) fun _ => finite_slSet hS).subset
      (by rintro _ ⟨x, hx, rfl⟩ i _; exact hx i)
  · funext ⟨i, a⟩; exact congrFun (congrFun h i) a

end Coordinates

/-! ### Counting over components -/

/-- Summing over the at most `deg W` components (step 6 of D2). -/
theorem ncard_inter_le_of_components {K ι : Type} [Field K] [IsAlgClosed K] [Fintype ι]
    {W : Set (ι → K)} (hW : IsZariskiClosed W) {T : Set (ι → K)} (hT : T.Finite) {D : ℕ}
    (hD : varietyDegree W ≤ D) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ C, IsIrredComponent C W → ((C ∩ T).ncard : ℝ) ≤ B) :
    ((W ∩ T).ncard : ℝ) ≤ D * B := by
  classical
  have hfin := finite_setOf_isIrredComponent hW
  have hcard : (hfin.toFinset.card : ℝ) ≤ D := by
    have := (ncard_components_le hW).trans hD
    rw [Set.ncard_eq_toFinset_card _ hfin] at this
    exact_mod_cast this
  have hsub : W ∩ T ⊆ ⋃ C ∈ hfin.toFinset, C ∩ T := by
    rintro x ⟨hxW, hxT⟩
    rw [eq_sUnion_isIrredComponent hW] at hxW
    obtain ⟨C, hC, hxC⟩ := hxW
    exact Set.mem_biUnion ((Set.Finite.mem_toFinset _).2 hC) ⟨hxC, hxT⟩
  have hUfin : (⋃ C ∈ hfin.toFinset, C ∩ T).Finite :=
    hT.subset (Set.iUnion₂_subset fun _ _ => Set.inter_subset_right)
  calc ((W ∩ T).ncard : ℝ) ≤ ((⋃ C ∈ hfin.toFinset, C ∩ T).ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard hsub hUfin
    _ ≤ ∑ C ∈ hfin.toFinset, ((C ∩ T).ncard : ℝ) := by
        exact_mod_cast Finset.set_ncard_biUnion_le _ _
    _ ≤ ∑ _C ∈ hfin.toFinset, B :=
        Finset.sum_le_sum fun C hC => h C (hfin.mem_toFinset.1 hC)
    _ = hfin.toFinset.card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ D * B := mul_le_mul_of_nonneg_right hcard hB

/-! ### The tuple estimate -/

section D2

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] [IsAlgClosed k]

/-- The slice `F_y = {g : (y, g) ∈ X} ⊆ n × n → k` of `X ⊆ SL_N^(r+1)` over `y ∈ SL_N^r`. -/
def fibSet {r : ℕ} (X : Set (Fin (r + 1) × (n × n) → k)) (y : Fin r × (n × n) → k) :
    Set (n × n → k) :=
  {g | snocPt y g ∈ X}

omit [Fintype n] [DecidableEq n] [IsAlgClosed k] in
lemma isZariskiClosed_fibSet {r : ℕ} {X : Set (Fin (r + 1) × (n × n) → k)}
    (hX : IsZariskiClosed X) (y : Fin r × (n × n) → k) : IsZariskiClosed (fibSet X y) := by
  have h : fibSet X y = {g | (secMap y).eval g ∈ X} := by
    ext g; simp [fibSet, eval_secMap]
  rw [h]
  exact StarAux.isZariskiClosed_preimage (secMap y) hX

omit [IsAlgClosed k] in
lemma fibSet_subset {r : ℕ} {X : Set (Fin (r + 1) × (n × n) → k)}
    (hXG : X ⊆ powSet (r + 1) (SLvar n k)) (y : Fin r × (n × n) → k) :
    fibSet X y ⊆ SLvar n k := fun g hg => by
  have := hXG hg (Fin.last r)
  simpa [snocPt_last] using this

omit [Fintype n] [DecidableEq n] [IsAlgClosed k] in
lemma fibSet_eq {r : ℕ} (X : Set (Fin (r + 1) × (n × n) → k)) (y : Fin r × (n × n) → k) :
    fibSet X y = (lastMap n k r).eval '' fib X (initMap n k r) y := by
  ext g
  constructor
  · intro hg
    exact ⟨snocPt y g, ⟨hg, initMap_snocPt y g⟩, lastMap_snocPt y g⟩
  · rintro ⟨x, ⟨hx, hxy⟩, rfl⟩
    change snocPt y _ ∈ X
    rw [← hxy, snocPt_init_last]
    exact hx

omit [DecidableEq n] in
/-- `dim F_y ≤ dim (X ∩ π⁻¹ y)` and `deg F_y ≤ deg X` (step 4 of D2). -/
lemma fibSet_bounds {r : ℕ} {X : Set (Fin (r + 1) × (n × n) → k)} (hX : IsZariskiClosed X)
    (y : Fin r × (n × n) → k) :
    vdim (fibSet X y) ≤ vdim (fib X (initMap n k r) y) ∧
      varietyDegree (fibSet X y) ≤ varietyDegree X := by
  have hfc := isZariskiClosed_fib hX (initMap n k r) y
  obtain ⟨h1, h2⟩ := image_bounds hfc (lastMap n k r) (mdeg_lastMap_le r)
  rw [← fibSet_eq, zcl_eq_self_iff.2 (isZariskiClosed_fibSet hX y)] at h1 h2
  exact ⟨h1, h2.trans (varietyDegree_fib_le hX _ (mdeg_initMap_le r) y)⟩

omit [IsAlgClosed k] in
/-- The points of `S^(r+1)` on `X` over `y` inject into the points of `S` on `F_y`. -/
lemma ncard_fib_le {S : Set (Matrix.SpecialLinearGroup n k)} (hS : S.Finite) {r : ℕ}
    (X : Set (Fin (r + 1) × (n × n) → k)) (y : Fin r × (n × n) → k) :
    (fib X (initMap n k r) y ∩ tupSet S (r + 1)).ncard ≤ (fibSet X y ∩ slSet S).ncard := by
  refine Set.ncard_le_ncard_of_injOn (lastMap n k r).eval ?_ ?_
    ((finite_slSet hS).subset Set.inter_subset_right)
  · rintro x ⟨⟨hx, hxy⟩, hxT⟩
    refine ⟨?_, ?_⟩
    · change snocPt y _ ∈ X
      rw [← hxy, snocPt_init_last]
      exact hx
    · rw [eval_lastMap]; exact hxT (Fin.last r)
  · rintro x₁ ⟨⟨-, h₁⟩, -⟩ x₂ ⟨⟨-, h₂⟩, -⟩ h
    rw [← snocPt_init_last x₁, ← snocPt_init_last x₂, h₁, h₂, h]

omit [IsAlgClosed k] in
lemma ncard_inter_slSet (S : Set (Matrix.SpecialLinearGroup n k)) (V : Set (n × n → k)) :
    (V ∩ slSet S).ncard = (ptsIn k S V).ncard := by
  have : V ∩ slSet S =
      (fun g : Matrix.SpecialLinearGroup n k => matPt (g : Matrix n n k)) '' ptsIn k S V := by
    ext x
    constructor
    · rintro ⟨hxV, g, hg, rfl⟩
      exact ⟨g, mem_ptsIn_self.2 ⟨hg, hxV⟩, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      rw [mem_ptsIn_self] at hg
      exact ⟨hg.2, g, hg.1, rfl⟩
  rw [this]
  refine Set.ncard_image_of_injective _ fun g h hgh => Subtype.ext ?_
  ext i j
  exact congrFun hgh (i, j)

omit [DecidableEq n] [Field k] [IsAlgClosed k] in
private lemma one_le_slDim (hn : 2 ≤ Fintype.card n) : 1 ≤ slDim n := by
  unfold slDim
  have : 4 ≤ Fintype.card n ^ 2 := by nlinarith
  omega

/-- A0 in the form used by D2: `V ⊆ SL_N` closed, `dim V ≤ e`, `deg V ≤ D`:
`|Δ ∩ V| ≤ C1(δ, min(e, δ), D) q^e`. -/
theorem ncard_inter_slSet_le (hn : 2 ≤ Fintype.card n)
    (Δ : Subgroup (Matrix.SpecialLinearGroup n k)) [Finite Δ]
    (hΔ : AdIrred (Δ : Set (Matrix.SpecialLinearGroup n k))) {V : Set (n × n → k)}
    (hVc : IsZariskiClosed V) (hVG : V ⊆ SLvar n k) {e D : ℕ} (he : vdim V ≤ e)
    (hD : varietyDegree V ≤ D) :
    ((V ∩ slSet (Δ : Set (Matrix.SpecialLinearGroup n k))).ncard : ℝ) ≤
      (C1 (slDim n) (min e (slDim n)) D : ℝ) * qOf n Δ ^ e := by
  rw [ncard_inter_slSet]
  have hVδ : vdim V ≤ (slDim n : WithBot ℕ∞) :=
    (vdim_mono hVG).trans (BDH21.textbookFacts.2.2.2.2.2.2.2.2.2.1 k n).2.le
  have hmin : vdim V ≤ ((min e (slDim n) : ℕ) : WithBot ℕ∞) := by
    rcases le_total e (slDim n) with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  refine (ncard_ptsIn_le_of_adIrred hn Δ hΔ hVc hVG hmin (min_le_right _ _) hD).trans ?_
  rw [← qOf_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_qOf Δ) (min_le_left _ _))
    (Nat.cast_nonneg _)

/-- **D2, steps 3–5, for one component** `X` of `W ⊆ SL_N^(r+2)`, `dim X ≤ e + 1`, `deg X ≤ D`,
given the statement for `r + 1` factors (`ihr`) and for dimension `≤ e` (`ihe`):
`|Δ^(r+2) ∩ X| ≤ (Ctup(r+1, e+1, D) C1(δ, min(e+1,δ), D) + Ctup(r+2, e, D^(e+2))) q^(e+1)`. -/
theorem ncard_component_le (hn : 2 ≤ Fintype.card n)
    (Δ : Subgroup (Matrix.SpecialLinearGroup n k)) [Finite Δ]
    (hΔ : AdIrred (Δ : Set (Matrix.SpecialLinearGroup n k))) {r e D : ℕ}
    (ihr : ∀ (e D : ℕ) (W : Set (Fin (r + 1) × (n × n) → k)), IsZariskiClosed W →
      W ⊆ powSet (r + 1) (SLvar n k) → vdim W ≤ e → varietyDegree W ≤ D →
      ((W ∩ tupSet (Δ : Set (Matrix.SpecialLinearGroup n k)) (r + 1)).ncard : ℝ) ≤
        (Ctup (slDim n) (r + 1) e D : ℝ) * qOf n Δ ^ e)
    (ihe : ∀ (D : ℕ) (W : Set (Fin (r + 1 + 1) × (n × n) → k)), IsZariskiClosed W →
      W ⊆ powSet (r + 1 + 1) (SLvar n k) → vdim W ≤ e → varietyDegree W ≤ D →
      ((W ∩ tupSet (Δ : Set (Matrix.SpecialLinearGroup n k)) (r + 1 + 1)).ncard : ℝ) ≤
        (Ctup (slDim n) (r + 1 + 1) e D : ℝ) * qOf n Δ ^ e)
    {X : Set (Fin (r + 1 + 1) × (n × n) → k)} (hX : IsIrreducibleVariety X)
    (hXG : X ⊆ powSet (r + 1 + 1) (SLvar n k)) (he : vdim X ≤ ((e + 1 : ℕ) : WithBot ℕ∞))
    (hD : varietyDegree X ≤ D) :
    ((X ∩ tupSet (Δ : Set (Matrix.SpecialLinearGroup n k)) (r + 1 + 1)).ncard : ℝ) ≤
      ((Ctup (slDim n) (r + 1) (e + 1) D * C1 (slDim n) (min (e + 1) (slDim n)) D +
        Ctup (slDim n) (r + 1 + 1) e (D ^ (e + 2)) : ℕ) : ℝ) * qOf n Δ ^ (e + 1) := by
  classical
  set δ := slDim n with hδdef
  set q := qOf n Δ with hqdef
  have hq1 : 1 ≤ q := one_le_qOf Δ
  have hδ1 : 1 ≤ δ := one_le_slDim hn
  have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  have hΔfin : (Δ : Set (Matrix.SpecialLinearGroup n k)).Finite := Set.toFinite _
  obtain ⟨x0, hx0⟩ := IsIrreducibleVariety.nonempty hX
  obtain ⟨dX, -, hdX⟩ := exists_vdim_eq_nat ⟨x0, hx0⟩
  have hdXe : dX ≤ e + 1 := by rw [hdX] at he; exact_mod_cast he
  have hD1 : 1 ≤ D := by
    have := (one_le_varietyDegree hX.1 ⟨x0, hx0⟩).trans hD
    exact_mod_cast this
  -- the projection `π` forgetting the last factor, and `Y = zcl π(X)`
  set π := initMap n k (r + 1) with hπ
  set Y := zcl (π.eval '' X) with hYdef
  have hYne : Y.Nonempty := ⟨_, subset_zcl _ ⟨x0, hx0, rfl⟩⟩
  obtain ⟨e', -, he'⟩ := exists_vdim_eq_nat hYne
  obtain ⟨hYdim, hYdeg⟩ := image_bounds hX.1 π (mdeg_initMap_le _)
  have he'dX : e' ≤ dX := by rw [he', hdX] at hYdim; exact_mod_cast hYdim
  have hYc : IsZariskiClosed Y := isZariskiClosed_zcl _
  have hYG : Y ⊆ powSet (r + 1) (SLvar n k) := by
    refine zcl_subset_of_subset (isZariskiClosed_powSet isZariskiClosed_SLvar _) ?_
    rintro _ ⟨x, hx, rfl⟩ i
    rw [eval_initMap]
    exact hXG hx i.castSucc
  have hmdeg : π.mdeg = 1 := le_antisymm (mdeg_initMap_le _) (one_le_mdeg_initMap r)
  -- Proposition 3.2'
  obtain ⟨Z, hZc, -, hZdim, hZdeg, hZspec⟩ :=
    exists_singular_locus BDH21.textbookFacts hX π hmdeg.ge hdX he'
  have hZD : varietyDegree Z ≤ D := by
    rw [hmdeg, Nat.cast_one, one_pow, one_mul] at hZdeg
    exact hZdeg.trans hD
  set T := tupSet (Δ : Set (Matrix.SpecialLinearGroup n k)) (r + 1 + 1) with hT
  have hTfin : T.Finite := finite_tupSet hΔfin _
  set G := {x ∈ X ∩ T | π.eval x ∉ Z} with hG
  set B := {x ∈ X | π.eval x ∈ Z} with hB
  have hsplit : X ∩ T ⊆ G ∪ (B ∩ T) := by
    rintro x ⟨hxX, hxT⟩
    by_cases h : π.eval x ∈ Z
    · exact Or.inr ⟨⟨hxX, h⟩, hxT⟩
    · exact Or.inl ⟨⟨hxX, hxT⟩, h⟩
  have hcount : ((X ∩ T).ncard : ℝ) ≤ G.ncard + (B ∩ T).ncard := by
    exact_mod_cast (Set.ncard_le_ncard hsplit
      ((hTfin.subset fun x hx => hx.1.2).union (hTfin.subset Set.inter_subset_right))).trans
      (Set.ncard_union_le _ _)
  -- step 5: the bad part
  have hbad : ((B ∩ T).ncard : ℝ) ≤ (Ctup δ (r + 1 + 1) e (D ^ (e + 2)) : ℝ) * q ^ (e + 1) := by
    obtain ⟨t, P, hPdeg, hPZ⟩ := exists_finite_defining_family hZc hZD
    let f : PolyMap k (Fin (r + 1 + 1) × (n × n)) (Fin t) := fun j => bind₁ π (P j)
    have hBf : B = fib X f 0 := by
      ext x
      simp only [hB, fib, Set.mem_ofPred_eq, hPZ]
      refine and_congr_right fun _ => ?_
      rw [funext_iff]
      simp [f, PolyMap.eval, StarAux.eval_bind₁']
    have hBc : IsZariskiClosed B := hBf ▸ isZariskiClosed_fib hX.1 f 0
    have hBX : B ⊆ X := fun x hx => hx.1
    have hBne : B ≠ X := by
      intro hBX'
      have hXZ : π.eval '' X ⊆ Z := by
        rintro _ ⟨x, hx, rfl⟩
        rw [← hBX'] at hx
        exact hx.2
      have := vdim_mono (zcl_subset_of_subset hZc hXZ)
      rw [← hYdef, he'] at this
      exact lt_irrefl _ (this.trans_lt hZdim)
    have hBdim : vdim B ≤ ((e : ℕ) : WithBot ℕ∞) := by
      have hlt := vdim_lt_of_ssubset hX hBc hBX hBne
      rw [hdX] at hlt
      rcases B.eq_empty_or_nonempty with h | h
      · rw [vdim_eq_bot_iff.2 h]; exact bot_le
      · obtain ⟨m, -, hm⟩ := exists_vdim_eq_nat h
        rw [hm] at hlt ⊢
        have : m < dX := by exact_mod_cast hlt
        exact_mod_cast (by omega : m ≤ e)
    have hfdeg : f.mdeg ≤ D := Finset.sup_le fun j _ =>
      (totalDegree_bind₁_le π (d := 1) (fun i => by simp [hπ, initMap, totalDegree_X])
        (P j)).trans (by rw [mul_one]; exact hPdeg j)
    have hBdeg : varietyDegree B ≤ ((D ^ (e + 2) : ℕ) : ℕ∞) := by
      have hfimg : vdim (zcl (f.eval '' X)) ≤ ((dX : ℕ) : WithBot ℕ∞) :=
        hdX ▸ vdim_zcl_image_le' hX.1 f
      have := BDH21.textbookFacts.2.2.2.2.2.1 k _ _ X f 0 hX.1 dX hfimg
      rw [← hBf] at this
      refine this.trans ?_
      have hm : max 1 f.mdeg ≤ D := max_le hD1 hfdeg
      calc varietyDegree X * ((max 1 f.mdeg : ℕ) : ℕ∞) ^ dX ≤ (D : ℕ∞) * (D : ℕ∞) ^ dX := by
            gcongr
        _ = ((D ^ (dX + 1) : ℕ) : ℕ∞) := by push_cast; ring
        _ ≤ _ := by exact_mod_cast Nat.pow_le_pow_right hD1 (by omega)
    refine (ihe (D ^ (e + 2)) B hBc (hBX.trans hXG) hBdim hBdeg).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1 (Nat.le_succ e)) (Nat.cast_nonneg _)
  -- step 4: the good part
  have hgood : (G.ncard : ℝ) ≤
      (Ctup δ (r + 1) (e + 1) D : ℝ) * C1 δ (min (e + 1) δ) D * q ^ (e + 1) := by
    set S := (Y ∩ tupSet (Δ : Set (Matrix.SpecialLinearGroup n k)) (r + 1)) \ Z with hS
    have hSfin : S.Finite := (finite_tupSet hΔfin _).subset fun y hy => hy.1.2
    have hGsub : G ⊆ ⋃ y ∈ hSfin.toFinset, (fib X π y ∩ T) := by
      rintro x ⟨⟨hxX, hxT⟩, hxZ⟩
      refine Set.mem_biUnion (x := π.eval x) (hSfin.mem_toFinset.2 ⟨⟨subset_zcl _ ⟨x, hxX, rfl⟩,
        fun i => ?_⟩, hxZ⟩) ⟨⟨hxX, rfl⟩, hxT⟩
      rw [eval_initMap]
      exact hxT i.castSucc
    have hfibb : ∀ y ∈ hSfin.toFinset, ((fib X π y ∩ T).ncard : ℝ) ≤
        (C1 δ (min (dX - e') δ) D : ℝ) * q ^ (dX - e') := by
      intro y hy
      have hyZ : y ∉ Z := (hSfin.mem_toFinset.1 hy).2
      have hfdim : vdim (fib X π y) ≤ ((dX - e' : ℕ) : WithBot ℕ∞) := by
        rcases (fib X π y).eq_empty_or_nonempty with h | h
        · rw [vdim_eq_bot_iff.2 h]; exact bot_le
        · obtain ⟨x, hx, hxy⟩ := h
          obtain ⟨m, -, hm⟩ := exists_vdim_eq_nat (S := fib X π y) ⟨x, hx, hxy⟩
          have hnot : ¬ ((dX : WithBot ℕ∞) < vdim (fib X π (π.eval x)) + e') := fun hlt =>
            hyZ (hxy ▸ hZspec x hx hlt)
          rw [hxy, hm, not_lt] at hnot
          rw [hm]
          have : m + e' ≤ dX := by exact_mod_cast hnot
          exact_mod_cast (by omega : m ≤ dX - e')
      obtain ⟨hFdim, hFdeg⟩ := fibSet_bounds hX.1 y
      refine (Nat.cast_le.2 (ncard_fib_le hΔfin X y)).trans ?_
      exact ncard_inter_slSet_le hn Δ hΔ (isZariskiClosed_fibSet hX.1 y) (fibSet_subset hXG y)
        (hFdim.trans hfdim) (hFdeg.trans hD)
    have hS_le : (hSfin.toFinset.card : ℝ) ≤ (Ctup δ (r + 1) e' D : ℝ) * q ^ e' := by
      rw [← Set.ncard_eq_toFinset_card _ hSfin]
      refine le_trans ?_ (ihr e' D Y hYc hYG he'.le (hYdeg.trans hD))
      exact_mod_cast Set.ncard_le_ncard Set.sdiff_subset
        ((finite_tupSet hΔfin _).subset Set.inter_subset_right)
    have hUfin : (⋃ y ∈ hSfin.toFinset, (fib X π y ∩ T)).Finite :=
      hTfin.subset (Set.iUnion₂_subset fun _ _ => Set.inter_subset_right)
    have hq0 : 0 ≤ q := by linarith
    calc (G.ncard : ℝ) ≤ ((⋃ y ∈ hSfin.toFinset, (fib X π y ∩ T)).ncard : ℝ) := by
          exact_mod_cast Set.ncard_le_ncard hGsub hUfin
      _ ≤ ∑ y ∈ hSfin.toFinset, ((fib X π y ∩ T).ncard : ℝ) := by
          exact_mod_cast Finset.set_ncard_biUnion_le _ _
      _ ≤ ∑ _y ∈ hSfin.toFinset, (C1 δ (min (dX - e') δ) D : ℝ) * q ^ (dX - e') :=
          Finset.sum_le_sum hfibb
      _ = (hSfin.toFinset.card : ℝ) * ((C1 δ (min (dX - e') δ) D : ℝ) * q ^ (dX - e')) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Ctup δ (r + 1) e' D : ℝ) * q ^ e') * ((C1 δ (min (dX - e') δ) D : ℝ) *
            q ^ (dX - e')) := mul_le_mul_of_nonneg_right hS_le (by positivity)
      _ = (Ctup δ (r + 1) e' D : ℝ) * C1 δ (min (dX - e') δ) D * q ^ dX := by
          rw [show dX = e' + (dX - e') by omega, pow_add, Nat.add_sub_cancel_left]; ring
      _ ≤ _ := by
          gcongr
          · exact_mod_cast Ctup_mono_e hδ1 _ hD1 (by omega : e' ≤ e + 1)
          · exact_mod_cast C1_mono_d hD1 hδ1 (min_le_min_right _ (by omega)) (min_le_right _ _)
  push_cast
  linarith

/-- **The `r`-tuple dimensional estimate**. Let `k` be algebraically closed, `N = |n| ≥ 2`, `δ =
N² - 1`, `Δ ≤ SL_N(k)` finite with `AdIrred Δ`, `q = |Δ|^(1/δ)`. For `r + 1 ≥ 1` factors and a
closed `W ⊆ SL_N^(r+1)` (coordinates `Fin (r+1) × (n × n)`, `powSet`) with `dim W ≤ e` and
`deg W ≤ D`: `|Δ^(r+1) ∩ W| ≤ Ctup(r+1, e, D) · q^e`. -/
theorem ncard_inter_tupSet_le (hn : 2 ≤ Fintype.card n)
    (Δ : Subgroup (Matrix.SpecialLinearGroup n k)) [Finite Δ]
    (hΔ : AdIrred (Δ : Set (Matrix.SpecialLinearGroup n k))) :
    ∀ (r e D : ℕ) (W : Set (Fin (r + 1) × (n × n) → k)), IsZariskiClosed W →
      W ⊆ powSet (r + 1) (SLvar n k) → vdim W ≤ e → varietyDegree W ≤ D →
      ((W ∩ tupSet (Δ : Set (Matrix.SpecialLinearGroup n k)) (r + 1)).ncard : ℝ) ≤
        (Ctup (slDim n) (r + 1) e D : ℝ) * qOf n Δ ^ e := by
  have hΔfin : (Δ : Set (Matrix.SpecialLinearGroup n k)).Finite := Set.toFinite _
  have hq1 : 1 ≤ qOf n Δ := one_le_qOf Δ
  intro r
  induction r with
  | zero =>
    -- step 1: `r = 1`
    intro e D W hWc hWG he hD
    let y0 : Fin 0 × (n × n) → k := fun p => p.1.elim0
    have hfib : fib W (initMap n k 0) y0 = W := by
      ext x
      simp only [fib, Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro _
      funext p
      exact p.1.elim0
    have h1 := ncard_fib_le hΔfin W y0
    rw [hfib] at h1
    obtain ⟨hv, hd⟩ := fibSet_bounds hWc y0
    rw [hfib] at hv
    rw [show Ctup (slDim n) (0 + 1) e D = C1 (slDim n) (min e (slDim n)) D from Ctup_one e D]
    exact (Nat.cast_le.2 h1).trans (ncard_inter_slSet_le hn Δ hΔ (isZariskiClosed_fibSet hWc y0)
      (fibSet_subset hWG y0) (hv.trans he) (hd.trans hD))
  | succ r ihr =>
    intro e
    induction e with
    | zero =>
      -- step 2: `e = 0`
      intro D W hWc hWG he hD
      have hWfin := finite_of_vdim_le_zero hWc (by exact_mod_cast he)
      rw [show Ctup (slDim n) (r + 1 + 1) 0 D = D from Ctup_add_two_zero r D, pow_zero, mul_one]
      exact_mod_cast (Set.ncard_inter_le_ncard_left _ _ hWfin).trans
        (ncard_le_of_vdim_le_zero hWc (by exact_mod_cast he) hD)
    | succ e ihe =>
      -- steps 3–6
      intro D W hWc hWG he hD
      refine (ncard_inter_le_of_components hWc (finite_tupSet hΔfin _) hD
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)) fun X hX =>
          ncard_component_le hn Δ hΔ ihr ihe hX.1 (hX.2.1.trans hWG)
            ((vdim_mono hX.2.1).trans he)
            ((varietyDegree_le_of_isIrredComponent hWc hX).trans hD)).trans (le_of_eq ?_)
      rw [show Ctup (slDim n) (r + 1 + 1) (e + 1) D = _ from Ctup_add_two_succ r e D]
      push_cast
      ring

/-- **D2 with the constant `C_tup`** (the form used in D3): `r + 1 ≤ N - 1`, `e ≤ δ`,
`deg W ≤ N^(δ+1) = N^(N²)`: `|Δ^(r+1) ∩ W| ≤ C_tup · q^e`. -/
theorem ncard_inter_tupSet_le_CtupN (hn : 2 ≤ Fintype.card n)
    (Δ : Subgroup (Matrix.SpecialLinearGroup n k)) [Finite Δ]
    (hΔ : AdIrred (Δ : Set (Matrix.SpecialLinearGroup n k))) {r e D : ℕ}
    (hr : r + 1 ≤ Fintype.card n - 1) (he : e ≤ slDim n)
    (hDN : D ≤ Fintype.card n ^ Fintype.card n ^ 2) {W : Set (Fin (r + 1) × (n × n) → k)}
    (hWc : IsZariskiClosed W) (hWG : W ⊆ powSet (r + 1) (SLvar n k)) (hWe : vdim W ≤ e)
    (hWD : varietyDegree W ≤ D) :
    ((W ∩ tupSet (Δ : Set (Matrix.SpecialLinearGroup n k)) (r + 1)).ncard : ℝ) ≤
      (CtupN (Fintype.card n) : ℝ) * qOf n Δ ^ e := by
  rcases W.eq_empty_or_nonempty with rfl | hne
  · rw [Set.empty_inter, Set.ncard_empty, Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith [one_le_qOf Δ]) _)
  have hD1 : 1 ≤ D := by
    have := (one_le_varietyDegree hWc hne).trans hWD
    exact_mod_cast this
  refine (ncard_inter_tupSet_le hn Δ hΔ r e D W hWc hWG hWe hWD).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith [one_le_qOf Δ]) _)
  exact_mod_cast Ctup_le_CtupN hn (by omega) hr he hD1 hDN

omit [IsAlgClosed k] in
/-- **D2 for tuples**: the same count as `ncard_inter_tupSet_le`, phrased with tuples
`g ∈ Δ^(r+1)` (the point of `g` is `tupPt g`, `(i, a, b) ↦ (g i)_{ab}`). -/
lemma ncard_tuples_eq (S : Set (Matrix.SpecialLinearGroup n k)) (r : ℕ)
    (W : Set (Fin r × (n × n) → k)) :
    {g : Fin r → Matrix.SpecialLinearGroup n k | (∀ i, g i ∈ S) ∧
        (fun p : Fin r × (n × n) => (g p.1 : Matrix n n k) p.2.1 p.2.2) ∈ W}.ncard =
      (W ∩ tupSet S r).ncard := by
  let φ : (Fin r → Matrix.SpecialLinearGroup n k) → (Fin r × (n × n) → k) :=
    fun g p => (g p.1 : Matrix n n k) p.2.1 p.2.2
  have himg : φ '' {g | (∀ i, g i ∈ S) ∧ φ g ∈ W} = W ∩ tupSet S r := by
    ext x
    constructor
    · rintro ⟨g, ⟨hgS, hgW⟩, rfl⟩
      exact ⟨hgW, fun i => ⟨g i, hgS i, rfl⟩⟩
    · rintro ⟨hxW, hxT⟩
      choose g hgS hg using hxT
      refine ⟨g, ⟨hgS, ?_⟩, ?_⟩ <;>
      · have : φ g = x := by
          funext ⟨i, a, b⟩
          exact congrFun (hg i) (a, b)
        rw [this]; try exact hxW
  have hinj : Function.Injective φ := fun g h hgh => by
    funext i
    refine Subtype.ext ?_
    ext a b
    exact congrFun hgh (i, a, b)
  rw [← himg, Set.ncard_image_of_injective _ hinj]

end D2

end Cited.BajpaiDona
