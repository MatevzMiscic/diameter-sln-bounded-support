import DiameterSLn.External.BoundedRankPrime.Exceptional
import DiameterSLn.External.BoundedRankPrime.EscWeCan
import DiameterSLn.External.BoundedRankPrime.Ariadne
import DiameterSLn.External.BoundedRankPrime.FibreCount

/-!
# [BDH21] Theorem 4.4: the dimensional estimate for conjugacy classes

BDH. `L := AlgebraicClosure F` inside the proof; BDH's `V(K)` is `charpolyFibre χ_g`.
-/

open scoped Pointwise

namespace BDH21

open BDH Matrix MvPolynomial

variable {n : Type} [Fintype n] [DecidableEq n]

/-- `clMap` evaluated: slot `k` is `adj(x_k) x_{k+1}`. -/
private theorem cb_clMap_eval {L : Type} [Field L] (x : Fin (Fintype.card n + 1) × (n × n) → L)
    (k : Fin (Fintype.card n)) (a b : n) :
    (clMap n L).eval x (k, (a, b)) = (adjugate (toMat fun j => x (k.castSucc, j)) *
      toMat fun j => x (k.succ, j)) a b := by
  have hm : ∀ i, (MvPolynomial.eval x).mapMatrix (slotMat (n := n) (L := L) i) =
      toMat fun j => x (i, j) := fun i => by ext a b; simp [slotMat, toMat]
  have h : (MvPolynomial.eval x).mapMatrix (adjugate (slotMat (n := n) (L := L) k.castSucc) *
      slotMat (n := n) (L := L) k.succ) = adjugate (toMat fun j => x (k.castSucc, j)) *
        toMat fun j => x (k.succ, j) := by
    rw [map_mul, RingHom.map_adjugate, hm, hm]
  rw [← h]; rfl

/-- Conjugation preserves the characteristic polynomial. -/
private theorem cb_charpoly_conj {F : Type} [Field F] (a x : SpecialLinearGroup n F) :
    ((a * x * a⁻¹ : SpecialLinearGroup n F) : Matrix n n F).charpoly =
      (x : Matrix n n F).charpoly := by
  rw [Matrix.SpecialLinearGroup.coe_mul, charpoly_mul_comm, ← Matrix.SpecialLinearGroup.coe_mul,
    show a⁻¹ * (a * x) = x by group]

/-- **Theorem 4.4** (BDH), for `SL_N`. Let `q > N⁷`, `A` a symmetric generating set of
`SL_N(F_q)`, `g` regular semisimple. For `t ≥ 1`: `|A^t ∩ Cl(g)(F_q)| ≤ C₁ |A^{4m +
2t}|^{N/(N+1)}` with `m = clM N` and `C₁ = (m + 1) clFib^{1/(N+1)}` (BDH (4.5)); `N/(N+1) =
dim Cl(g) / dim G`. -/
theorem ncard_pow_inter_charpolyFibre_le {F : Type} [Field F] [Fintype F]
    (hn : 2 ≤ Fintype.card n) (hq : qMin (Fintype.card n) < Fintype.card F)
    {A : Set (SpecialLinearGroup n F)} (hA : IsSymmGen A)
    {g : SpecialLinearGroup n F} (hg : IsRegSS (g : Matrix n n F)) {t : ℕ} (ht : 1 ≤ t) :
    ((A ^ t ∩ charpolyFibre (g : Matrix n n F).charpoly).ncard : ℝ) ≤
      clC₁ (Fintype.card n) * ((A ^ (4 * clM (Fintype.card n) + 2 * t)).ncard : ℝ) ^
        ((Fintype.card n : ℝ) / (Fintype.card n + 1)) := by
  classical
  set N := Fintype.card n with hN
  set L := AlgebraicClosure F
  set gL := slMap n F L g
  have hcoe : ∀ h : SpecialLinearGroup n F,
      ((slMap n F L h : SpecialLinearGroup n L) : Matrix n n L) =
        (h : Matrix n n F).map (algebraMap F L) := fun h => rfl
  have hgL : IsRegSS (gL : Matrix n n L) := by
    unfold IsRegSS; rw [hcoe, charpoly_map]; exact hg.map
  obtain ⟨heq, -, -, -⟩ := clVar_spec textbookFacts hn hgL
  -- Lemma 4.2: the exceptional set `E = {P = 0}`
  obtain ⟨P, hPdeg, hPV, hPgood⟩ := exists_exceptional textbookFacts hn hgL
  set E := zeroSet P
  set m := clM N
  have hD : 1 ≤ clDegF N := by
    obtain ⟨r, hr⟩ : ∃ r, N = r + 2 := ⟨N - 2, by omega⟩
    rw [clDegF, hr]
    have : 1 ≤ (r + 2) ^ 2 - 1 := by
      have : 4 ≤ (r + 2) ^ 2 := by nlinarith
      omega
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) (by omega))
  have hEdeg : varietyDegree E ≤ clDegF N :=
    (varietyDegree_zeroSet_le P).trans
      (by exact_mod_cast (max_le hD hPdeg : max 1 P.totalDegree ≤ clDegF N))
  have hd : min (vdim E) ((Fintype.card (n × n) - 1 : ℕ) : WithBot ℕ∞) ≤
      (N ^ 2 - 1 : ℕ) := by
    refine (min_le_right _ _).trans (le_of_eq ?_)
    rw [Fintype.card_prod, ← hN, sq]
  -- Cor 3.5 for `E`, the conjugation action and `s = N + 1`
  obtain ⟨w, hwinj, hwA, hwesc⟩ := ariadne textbookFacts (conjAct (n := n) (L := L) F)
    hA.one_mem hA.closure_eq (s := N + 1) (isZariskiClosed_zeroSet P) hD hd hEdeg
  change ∀ h, Function.Injective (w h) at hwinj
  -- points
  let zpt : (Fin (N + 1) → SpecialLinearGroup n F) → (Fin (N + 1) × (n × n) → L) :=
    fun x p => slPt L (x p.1) p.2
  let zptN : (Fin N → SpecialLinearGroup n F) → (Fin N × (n × n) → L) :=
    fun x p => slPt L (x p.1) p.2
  have hzinj : Function.Injective zpt := fun x x' hxx => funext fun i =>
    slPt_injective (funext fun q => congrFun hxx (i, q))
  have hslot : ∀ a x, slotAct (conjAct (n := n) (L := L) F) a (zpt x) =
      zpt (fun i => a i * x i * (a i)⁻¹) := by
    intro a x
    funext ⟨i, q⟩
    change matPt ((slMap n F L (a i) : Matrix n n L) * toMat (slPt L (x i)) *
      (slMap n F L (a i)⁻¹ : Matrix n n L)) q = slPt L (a i * x i * (a i)⁻¹) q
    rw [slPt, slPt, toMat_matPt, map_mul, map_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul]
  -- Lemma 4.3: every tuple of `Cl(g)(F)^ℓ` can be moved off `E`
  set χ := (g : Matrix n n F).charpoly
  have hesc : ∀ x : Fin (N + 1) → SpecialLinearGroup n F, ∃ h,
      (∀ i, (x i : Matrix n n F).charpoly = χ) → w h (zpt x) ∉ E := by
    intro x
    by_cases hx : ∀ i, (x i : Matrix n n F).charpoly = χ
    · obtain ⟨a, ha⟩ := exists_conj_eval_ne_zero (L := L) hn hq hg hPdeg hPV x hx
      obtain ⟨h, hh⟩ := hwesc (zpt x) ⟨a, ha⟩
      exact ⟨h, fun _ => hh⟩
    · exact ⟨fun _ => 0, fun h => absurd h hx⟩
  choose hs hhs using hesc
  choose aF haA haw using hwA
  -- the conjugated tuple `y⃗ = w₁(x⃗)` and its image `f(y⃗)`
  let y : (Fin (N + 1) → SpecialLinearGroup n F) → Fin (N + 1) → SpecialLinearGroup n F :=
    fun x i => aF (hs x) (zpt x) i * x i * (aF (hs x) (zpt x) i)⁻¹
  let Ψ : (Fin (N + 1) → SpecialLinearGroup n F) → Fin N → SpecialLinearGroup n F :=
    fun x i => (y x i.castSucc)⁻¹ * y x i.succ
  have hwy : ∀ x, w (hs x) (zpt x) = zpt (y x) := fun x => by rw [haw, hslot]
  have hAinv : ∀ k, (A ^ k)⁻¹ = A ^ k := fun k => by rw [← inv_pow, hA.inv_eq]
  have hymem : ∀ x i, x i ∈ A ^ t → y x i ∈ A ^ (2 * m + t) := by
    intro x i hxi
    have h1 := haA (hs x) (zpt x) i
    have h2 : (aF (hs x) (zpt x) i)⁻¹ ∈ A ^ m := by
      rw [← hAinv]; exact Set.inv_mem_inv.2 h1
    rw [show 2 * m + t = m + t + m by ring, pow_add, pow_add]
    exact Set.mul_mem_mul (Set.mul_mem_mul h1 hxi) h2
  have hΨmem : ∀ x, (∀ i, x i ∈ A ^ t) → ∀ i, Ψ x i ∈ A ^ (4 * m + 2 * t) := by
    intro x hx i
    rw [show 4 * m + 2 * t = (2 * m + t) + (2 * m + t) by ring, pow_add]
    refine Set.mul_mem_mul ?_ (hymem x _ (hx _))
    rw [← hAinv]; exact Set.inv_mem_inv.2 (hymem x _ (hx _))
  have hclMap : ∀ x, (clMap n L).eval (zpt (y x)) = zptN (Ψ x) := by
    intro x
    funext ⟨k, a, b⟩
    rw [cb_clMap_eval]
    change _ = slPt L ((y x k.castSucc)⁻¹ * y x k.succ) (a, b)
    have e : ∀ i, (toMat fun j => zpt (y x) (i, j)) =
        ((slMap n F L (y x i) : SpecialLinearGroup n L) : Matrix n n L) := fun i => by
      ext; rfl
    have e2 : ∀ Y Z : SpecialLinearGroup n F,
        ((slMap n F L (Y⁻¹ * Z) : SpecialLinearGroup n L) : Matrix n n L) =
          adjugate ((slMap n F L Y : SpecialLinearGroup n L) : Matrix n n L) *
            ((slMap n F L Z : SpecialLinearGroup n L) : Matrix n n L) := fun Y Z => by
      rw [map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.coe_inv]
    rw [e, e, slPt, e2]
    rfl
  -- `y⃗ ∉ E`, so `y⃗` is an isolated point of its fibre (Lemma 4.2)
  set Cl := A ^ t ∩ charpolyFibre χ
  have hiso : ∀ x, (∀ i, x i ∈ Cl) →
      zpt (y x) ∈ {z | z ∈ fib (powSet (N + 1) (clVar (gL : Matrix n n L))) (clMap n L)
          (zptN (Ψ x)) ∧ ∀ C, IsIrredComponent C (fib (powSet (N + 1)
            (clVar (gL : Matrix n n L))) (clMap n L) (zptN (Ψ x))) → z ∈ C → vdim C = 0} := by
    intro x hx
    have hcp : ∀ i, (x i : Matrix n n F).charpoly = χ := fun i => (hx i).2
    have hmem : zpt (y x) ∈ powSet (N + 1) (clVar (gL : Matrix n n L)) := by
      intro i
      rw [heq]
      refine ⟨?_, ?_⟩
      · change (toMat (matPt ((slMap n F L (y x i) : SpecialLinearGroup n L) :
          Matrix n n L))).det = 1
        rw [toMat_matPt]; exact (slMap n F L (y x i)).2
      · change (toMat (matPt ((slMap n F L (y x i) : SpecialLinearGroup n L) :
          Matrix n n L))).charpoly = (gL : Matrix n n L).charpoly
        rw [toMat_matPt, hcoe, hcoe, charpoly_map, charpoly_map]
        exact congrArg _ ((cb_charpoly_conj _ _).trans (hcp i))
    have hP : eval (zpt (y x)) P ≠ 0 := by
      have := hhs x hcp; rwa [hwy] at this
    obtain ⟨-, hcomp⟩ := hPgood _ hmem hP
    rw [hclMap] at hcomp
    exact ⟨⟨hmem, hclMap x⟩, hcomp⟩
  -- counting
  set S := (Set.toFinite Cl).toFinset
  set B := (Set.toFinite (A ^ (4 * m + 2 * t))).toFinset
  set X := Fintype.piFinset fun _ : Fin (N + 1) => S
  set T := (Fintype.piFinset fun _ : Fin N => B) ×ˢ
    (Finset.univ : Finset (Fin (N + 1) → Fin (escM (N ^ 2 - 1) (clDegF N) + 1)))
  let Φ := fun x => (Ψ x, hs x)
  have hXmem : ∀ x ∈ X, ∀ i, x i ∈ Cl := fun x hx i =>
    (Set.Finite.mem_toFinset _).1 (Fintype.mem_piFinset.1 hx i)
  have hfibre : ∀ b ∈ X.image Φ, (X.filter fun x => Φ x = b).card ≤ clFib N := by
    rintro ⟨ψ, h⟩ -
    obtain ⟨hfin, hcard⟩ := isolated_fib_finite_ncard_le textbookFacts hn hgL (zptN ψ)
    refine le_trans ?_ hcard
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (fun x => zpt (y x)) ?_ ?_ hfin
    · intro x hx
      obtain ⟨hxX, hΦ⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
      have h1 : Ψ x = ψ := congrArg Prod.fst hΦ
      have := hiso x (hXmem x hxX)
      rw [h1] at this
      exact this
    · intro x hx x' hx' hxx
      obtain ⟨-, hΦ⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
      obtain ⟨-, hΦ'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx')
      have e1 := hwy x
      have e2 := hwy x'
      rw [show hs x = h from congrArg Prod.snd hΦ] at e1
      rw [show hs x' = h from congrArg Prod.snd hΦ'] at e2
      exact hzinj (hwinj h (e1.trans (hxx.trans e2.symm)))
  have h1 := Finset.card_le_mul_card_image X (clFib N) hfibre
  have h2 : X.image Φ ⊆ T := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
    refine Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, Finset.mem_univ _⟩
    exact (Set.Finite.mem_toFinset _).2 (hΨmem x (fun j => (hXmem x hx j).1) i)
  have h3 := Finset.card_le_card h2
  have hXc : X.card = S.card ^ (N + 1) := by simp [X, Fintype.card_piFinset]
  have hTc : T.card = B.card ^ N * (m + 1) ^ (N + 1) := by
    rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    rfl
  have hnat : S.card ^ (N + 1) ≤ clFib N * (B.card ^ N * (m + 1) ^ (N + 1)) := by
    rw [← hXc, ← hTc]
    exact h1.trans (Nat.mul_le_mul_left _ h3)
  -- take `(N + 1)`-th roots (BDH (4.5))
  rw [Set.ncard_eq_toFinset_card Cl (Set.toFinite Cl),
    Set.ncard_eq_toFinset_card _ (Set.toFinite (A ^ (4 * m + 2 * t)))]
  change (S.card : ℝ) ≤ clC₁ N * (B.card : ℝ) ^ ((N : ℝ) / (N + 1))
  have hnat' : (S.card : ℝ) ^ (N + 1) ≤
      (clFib N : ℝ) * ((B.card : ℝ) ^ N * ((m : ℝ) + 1) ^ (N + 1)) := by
    exact_mod_cast hnat
  have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
  have hK : (0 : ℝ) ≤ clFib N := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have hroot1 : ((clFib N : ℝ) ^ ((1 : ℝ) / (N + 1))) ^ (N + 1) = clFib N := by
    rw [← Real.rpow_mul_natCast hK, Nat.cast_add, Nat.cast_one, one_div,
      inv_mul_cancel₀ hN1, Real.rpow_one]
  have hroot2 : ((B.card : ℝ) ^ ((N : ℝ) / (N + 1))) ^ (N + 1) = (B.card : ℝ) ^ N := by
    rw [← Real.rpow_mul_natCast hb, Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ hN1,
      Real.rpow_natCast]
  have hRHS : 0 ≤ clC₁ N * (B.card : ℝ) ^ ((N : ℝ) / (N + 1)) := by
    unfold clC₁; positivity
  refine (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) hRHS (Nat.succ_ne_zero N)).1 ?_
  refine hnat'.trans (le_of_eq ?_)
  rw [mul_pow, clC₁, mul_pow, hroot1, hroot2]
  push_cast [m]
  rw [Nat.succ_eq_add_one]
  ring

end BDH21
