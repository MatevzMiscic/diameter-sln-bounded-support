import DiameterSLn.External.BoundedRank.Growth.LargeSets
import DiameterSLn.External.BoundedRank.Growth.MinDegree
import DiameterSLn.External.LandazuriSeitz.SL

/-!
# [BDH21] Proposition 6.3: very large sets

BDH: the Gowers / Nikolov–Pyber bound (`BDH.mem_mul_mul_of_minDegreeGe`: `|G|³ < m |A|³` implies `A³
= G`) and a lower bound for the minimal degree of a nontrivial complex representation of
`SL_N(F_q)`. BDH cite [TZ96] for `(q^r - 1)/2`; here:

* `N ≥ 3`: Landázuri–Seitz in the repository, `Cited.LS.card_pow_sub_one_le_finrank`
  (`≥ q^{N-1} - 1`), turned into `BDH.MinDegreeGe` by `minDegreeGe_SL_landazuriSeitz`;
* `N = 2`: the `BDH.minDegreeGe_specialLinearGroup` (`≥ (q - 1)/2`).

With `|SL_N(F_q)| ≤ q^{N² - 1}` (`BDH.card_SL_le_pow_sub_one`) the threshold
`(4/3) q^{dim G - r/3}`, `r = N - 1`, suffices for `q > 9`.
-/

open scoped Pointwise

namespace BDH21

open BDH Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Landázuri–Seitz as a minimal-degree bound in the form used by the mixing lemma: for `N ≥ 3`,
every nonzero right-invariant space of functions on `SL_N(F_q)` with sum zero has dimension
`≥ q^{N-1} - 1` (the right regular action on it is a nontrivial representation over `ℂ`). -/
theorem minDegreeGe_SL_landazuriSeitz (hn : 3 ≤ Fintype.card n) {F : Type} [Field F]
    [Fintype F] [DecidableEq F] :
    MinDegreeGe (SpecialLinearGroup n F)
      ((Fintype.card F : ℝ) ^ (Fintype.card n - 1) - 1) := by
  intro V hinv hmean hne
  have hV : ∀ h, ∀ f ∈ V, rt h f ∈ V := fun h f hf => by rw [rt_eq]; exact hinv h f hf
  -- the right regular action on `V`
  let ρ : Representation ℂ (SpecialLinearGroup n F) V :=
    { toFun := fun h => (rt h).restrict (hV h)
      map_one' := LinearMap.ext fun f => Subtype.ext (rt_one f.1)
      map_mul' := fun h k => LinearMap.ext fun f => Subtype.ext (rt_rt h k f.1).symm }
  have hρ : ρ ≠ 1 := by
    intro h1
    apply hne
    rw [Submodule.eq_bot_iff]
    intro f hf
    -- `f` is right-invariant, hence constant, hence zero (sum zero)
    have hfix : ∀ x, f x = f 1 := fun x => by
      have := congrArg
        (fun T : Module.End ℂ V => ((T ⟨f, hf⟩ : V) : SpecialLinearGroup n F → ℂ) 1)
        (MonoidHom.ext_iff.1 h1 x)
      simpa [ρ] using this
    have hs := hmean f hf
    simp_rw [hfix, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_eq_zero,
      Nat.cast_eq_zero, Fintype.card_ne_zero, false_or] at hs
    funext x
    rw [hfix, hs]; rfl
  have hp : ((ringChar F : ℕ) : ℂ) ≠ 0 := by
    have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
    exact_mod_cast (Fact.out : (ringChar F).Prime).ne_zero
  have h := Cited.LS.card_pow_sub_one_le_finrank hn (K := ℂ) hp ρ hρ
  rw [Nat.card_eq_fintype_card] at h
  have h1 : 1 ≤ Fintype.card F ^ (Fintype.card n - 1) :=
    Nat.one_le_pow _ _ Fintype.card_pos
  have := (Nat.cast_le (α := ℝ)).2 h
  rw [Nat.cast_sub h1] at this
  exact_mod_cast this

/-- The arithmetic of Prop 6.3: if `|G| ≤ P`, the minimal degree is `≥ m`, `s³ Q = P³` and
`27 Q < 64 m`, then `|A| ≥ (4/3) s` gives `A³ = G` (Gowers / Nikolov–Pyber). -/
theorem pow_three_eq_univ_of_minDegreeGe' {G : Type*} [Group G] [Fintype G] {m P Q s : ℝ}
    (hm : 0 < m) (hmin : MinDegreeGe G m) (hcard : (Fintype.card G : ℝ) ≤ P) (hs : 0 < s)
    (hsQ : s ^ 3 * Q = P ^ 3) (hmQ : 27 * Q < 64 * m) (A : Set G)
    (hA : (4 / 3 : ℝ) * s ≤ (A.ncard : ℝ)) : A ^ 3 = Set.univ := by
  classical
  set X := A.toFinset
  have hX : (A.ncard : ℝ) = X.card := by rw [Set.ncard_eq_toFinset_card']
  rw [hX] at hA
  have hA3 : (64 / 27 : ℝ) * s ^ 3 ≤ (X.card : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by positivity) hA 3
    rw [mul_pow] at this
    linarith
  have hlt : (Fintype.card G : ℝ) ^ 3 < m * X.card * X.card * X.card := by
    have h1 : (Fintype.card G : ℝ) ^ 3 ≤ P ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 3
    have hs3 : 0 < s ^ 3 := by positivity
    have h2 : P ^ 3 < m * ((64 / 27 : ℝ) * s ^ 3) := by
      rw [← hsQ]; nlinarith
    have h3 : m * ((64 / 27 : ℝ) * s ^ 3) ≤ m * (X.card : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left hA3 hm.le
    calc _ ≤ P ^ 3 := h1
      _ < _ := h2
      _ ≤ _ := h3
      _ = _ := by ring
  rw [Set.eq_univ_iff_forall]
  intro x
  have hx := mem_mul_mul_of_minDegreeGe hm hmin X X X hlt x
  have hx' : x ∈ ((X * X * X : Finset G) : Set _) := hx
  rw [Finset.coe_mul, Finset.coe_mul, Set.coe_toFinset] at hx'
  rwa [pow_succ, pow_two]

/-- **Proposition 6.3** (BDH), for `SL_N`, `N ≥ 2`, `q > 9`: if `|A| ≥ (4/3) q^{dim G - r/3}` with
`dim G = N² - 1`, `r = N - 1`, then `A³ = SL_N(F_q)`. -/
theorem pow_three_eq_univ_of_large (hn : 2 ≤ Fintype.card n) {F : Type} [Field F] [Fintype F]
    (hq : 9 < Fintype.card F) (A : Set (SpecialLinearGroup n F))
    (hA : (4 / 3 : ℝ) * (Fintype.card F : ℝ) ^
      ((Fintype.card n : ℝ) ^ 2 - 1 - ((Fintype.card n : ℝ) - 1) / 3) ≤ (A.ncard : ℝ)) :
    A ^ 3 = Set.univ := by
  classical
  have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  set N := Fintype.card n with hNdef
  set q : ℝ := (Fintype.card F : ℝ) with hqdef
  have hq0 : 0 < q := by rw [hqdef]; exact_mod_cast (by omega : 0 < Fintype.card F)
  have hq10 : (10 : ℝ) ≤ q := by rw [hqdef]; exact_mod_cast hq
  -- `|SL_N(F_q)| ≤ q^{N² - 1}`
  have hcard : (Fintype.card (SpecialLinearGroup n F) : ℝ) ≤ q ^ (N ^ 2 - 1) := by
    have := card_SL_le_pow_sub_one (n := n) (F := F)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
    rw [hqdef]; exact_mod_cast this
  -- `s³ q^r = q^{3(N² - 1)}`
  have hsQ : ((q ^ ((N : ℝ) ^ 2 - 1 - ((N : ℝ) - 1) / 3)) ^ 3) * q ^ (N - 1) =
      (q ^ (N ^ 2 - 1)) ^ 3 := by
    rw [← Real.rpow_natCast (q ^ _) 3, ← Real.rpow_mul hq0.le, ← Real.rpow_natCast q (N - 1),
      ← Real.rpow_add hq0, ← pow_mul, ← Real.rpow_natCast q]
    congr 1
    have h1 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ (by omega)
    push_cast [Nat.cast_sub h1, Nat.cast_sub (by omega : 1 ≤ N)]
    ring
  have hs : 0 < q ^ ((N : ℝ) ^ 2 - 1 - ((N : ℝ) - 1) / 3) := Real.rpow_pos_of_pos hq0 _
  rcases (by omega : N = 2 ∨ 3 ≤ N) with hN2 | hN3
  · -- `N = 2`: minimal degree `≥ (q - 1)/2`, `27 q < 32 (q - 1)`
    have hmin := minDegreeGe_specialLinearGroup (n := n) (F := F)
    refine pow_three_eq_univ_of_minDegreeGe' (m := (q - 1) / 2) (by linarith) hmin hcard hs hsQ
      ?_ A hA
    rw [hN2]; norm_num; linarith
  · -- `N ≥ 3`: Landázuri–Seitz, minimal degree `≥ q^r - 1`, `27 q^r < 64 (q^r - 1)`
    have hmin := minDegreeGe_SL_landazuriSeitz (n := n) (F := F) hN3
    have hQ : (100 : ℝ) ≤ q ^ (N - 1) := by
      calc (100 : ℝ) ≤ q ^ 2 := by nlinarith
        _ ≤ q ^ (N - 1) := pow_le_pow_right₀ (by linarith) (by omega)
    refine pow_three_eq_univ_of_minDegreeGe' (m := q ^ (N - 1) - 1) (by linarith) hmin hcard hs
      hsQ (by linarith) A hA

end BDH21
