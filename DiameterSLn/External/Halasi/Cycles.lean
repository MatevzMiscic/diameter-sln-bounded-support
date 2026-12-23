import DiameterSLn.External.Halasi.Graph

/-!
# Halasi §4: Lemmas 4.5, 4.6 and Corollary 4.7 (a one-way edge in bounded length)

Over a finite field `F`, `n ≥ 3` (Lemma 4.5 and the bridge lemmas: any field).

## Cycles indexed by `ℕ`

For induction on the length it is convenient to index cycles by `ℕ`: `r : ℕ → TvData n F`, of
which `r 0, …, r (k-1)` matter.
* `pr a b = φ_b(v_a)` (so `a.Edge b ↔ pr a b ≠ 0`);
* `IsIndCycle k r`: for `i, j < k`, `(r_i, r_j)` is an edge iff `i, j` are cycle-neighbours
  (`CycAdj`), i.e. a chordless cycle all of whose edges are two-way;
* `nfwd`, `nbwd`, `ncdet k r` (**Eq. 3**).
* Bridge to `Graph.lean` (`k = m + 3`): `isIndCycle_iff_fin` (`IsTwoWayWalk ∧ Chordless ↔
  IsIndCycle`), `cdet_fin_eq_ncdet` (`cdet = ncdet`).

## Statements

* **Lemma 4.5** `lemma_4_5`: `IsIndCycle k r`, `k ≥ 3`, `ncdet k r ≠ 0`, all root elements of
  `r_0, …, r_{k-1}` in `S` ⟹ `k ≤ n + 2` and a one-way edge `(a, b)` of proper data with
  `a^K ⊆ S^3`, `b^K ⊆ S^{2k-5}` (`a = r_1^λ r_0 r_1^{-λ}`, `b = g r_{k-1} g⁻¹`,
  `g = r_2 ⋯ r_{k-2}`). Pieces: `oneWay_of_three` (`k = 3`), `redCycle`, `isIndCycle_redCycle`,
  `ncdet_redCycle` (the reduction `r_{k-2} ↦ r_{k-2} r_{k-1} r_{k-2}⁻¹`, `cdet` unchanged),
  `IsIndCycle.le_card_add_two` (independence of `v_0, …, v_{k-3}`), `lemma_4_5_aux`;
  `Fin`-form `lemma_4_5_fin`.
* **Lemma 4.6** `lemma_4_6`: `Y` of `1` and transvections, `⟨Y⟩ = SL_n(F)`, no one-way edge
  (`hno`) ⟹ a non-singular induced cycle in `Y` of length `k ≥ 3`; `Fin`-form `lemma_4_6_fin`
  (`IsTwoWayWalk`, `Chordless`, `NonSingular`, length `m + 3`).
* **Corollary 4.7** `cor_4_7`: `Y ∋ 1` K-closed, of `1` and transvections, `⟨Y⟩ = SL_n(F)` ⟹
  a one-way edge `(a, b)` of proper data with `a^K, b^K ⊆ Y^{2n-1}`. Set form `cor_4_7_Y2`:
  `Y_2 = Y ∪ a^K ∪ b^K`, `Y ⊆ Y_2 ⊆ Y^{2n-1}`, K-closed, of `1` and transvections, with
  `a.toSL, b.toSL ∈ Y_2` and `Edge a.toSL b.toSL`, `¬ Edge b.toSL a.toSL`. For Halasi's
  `Y_1 = Y1 t X m`: `cor_4_7_Y1` (hypotheses of `closure_Y1_eq_top`).

## API for Lemmas 4.8–4.13 and Theorem 1.5

Use `cor_4_7_Y1` (or `cor_4_7_Y2` for a general `Y`): it returns `Y_2` with all properties
needed downstream (K-closed, `1`/transvections, contains `Y_1`, hence generates `SL_n(F)` and
`reflTransGen_edge_of_Y1_subset` applies), the length `Y_2 ⊆ Y_1^{2n-1}` (compose with
`Y1_subset_pow` by `subset_pow_mul`) and the one-way edge both on data and in `SL_n(F)`.
-/

open Matrix Matrix.SpecialLinearGroup Module
open scoped Pointwise

set_option linter.unusedSectionVars false

namespace Cited.Halasi

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

open TvData

/-! ### Induced cycles indexed by `ℕ` -/

/-- The pairing `B(a, b) = φ_b(v_a)`: `(a, b)` is an edge iff `B(a, b) ≠ 0`. -/
def pr (a b : TvData n F) : F := b.φ ⬝ᵥ a.v

theorem edge_iff_pr {a b : TvData n F} : a.Edge b ↔ pr a b ≠ 0 := Iff.rfl

theorem pr_self (a : TvData n F) : pr a a = 0 := a.hφv

/-- Adjacency in the cycle graph on `0, …, k-1`. -/
def CycAdj (k i j : ℕ) : Prop :=
  i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j + 1 = k) ∨ (j = 0 ∧ i + 1 = k)

/-- `r 0, …, r (k-1)` is an **induced (chordless, two-way) cycle**: for `i, j < k`,
`(r_i, r_j)` is an edge iff `i, j` are neighbours on the cycle. For `k ≥ 3` this is
`IsTwoWayWalk ∧ Chordless` of `Graph.lean` (`isIndCycle_iff_fin`). -/
def IsIndCycle (k : ℕ) (r : ℕ → TvData n F) : Prop :=
  ∀ i < k, ∀ j < k, ((r i).Edge (r j) ↔ CycAdj k i j)

/-- `∏_{i} φ_{i+1}(v_i)` for `r 0, …, r (k-1)` (indices mod `k`). -/
def nfwd (k : ℕ) (r : ℕ → TvData n F) : F :=
  (∏ a ∈ Finset.range (k - 1), pr (r a) (r (a + 1))) * pr (r (k - 1)) (r 0)

/-- `∏_{i} φ_i(v_{i+1})` for `r 0, …, r (k-1)` (indices mod `k`). -/
def nbwd (k : ℕ) (r : ℕ → TvData n F) : F :=
  (∏ a ∈ Finset.range (k - 1), pr (r (a + 1)) (r a)) * pr (r 0) (r (k - 1))

/-- **Eq. 3** for `r 0, …, r (k-1)`: equal to `cdet` of `Graph.lean` (`cdet_fin_eq_ncdet`). -/
def ncdet (k : ℕ) (r : ℕ → TvData n F) : F := nbwd k r + (-1) ^ (k - 1) * nfwd k r

section IndCycle

variable {k : ℕ} {r : ℕ → TvData n F}

theorem IsIndCycle.pr_eq_zero (h : IsIndCycle k r) {i j : ℕ} (hi : i < k) (hj : j < k)
    (hn : ¬ CycAdj k i j) : pr (r i) (r j) = 0 := by
  by_contra h0; exact hn ((h i hi j hj).1 h0)

theorem IsIndCycle.pr_ne_zero (h : IsIndCycle k r) {i j : ℕ} (hi : i < k) (hj : j < k)
    (ha : CycAdj k i j) : pr (r i) (r j) ≠ 0 := (h i hi j hj).2 ha

theorem IsIndCycle.proper (h : IsIndCycle k r) (hk : 3 ≤ k) {i : ℕ} (hi : i < k) :
    (r i).Proper := by
  by_cases h0 : i = 0
  · subst h0
    exact ⟨Edge.v_ne_zero ((h 0 hi 1 (by omega)).2 (by unfold CycAdj; omega)),
      Edge.φ_ne_zero ((h 1 (by omega) 0 hi).2 (by unfold CycAdj; omega))⟩
  · exact ⟨Edge.v_ne_zero ((h i hi (i - 1) (by omega)).2 (by unfold CycAdj; omega)),
      Edge.φ_ne_zero ((h (i - 1) (by omega) i hi).2 (by unfold CycAdj; omega))⟩

end IndCycle

/-! ### The bridge to `Fin`-indexed cycles of `Graph.lean` -/

theorem fin_eq_add_one_iff {m : ℕ} (i j : Fin (m + 3)) :
    j = i + 1 ↔ (j.val = i.val + 1 ∨ (j.val = 0 ∧ i.val = m + 2)) := by
  rw [Fin.ext_iff, Fin.val_add, Fin.val_one]
  have hi := i.2
  have hj := j.2
  rcases Nat.lt_or_ge (i.val + 1) (m + 3) with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [show i.val + 1 = m + 3 by omega, Nat.mod_self]; omega

/-- **Bridge**: for `k = m + 3`, `IsTwoWayWalk ∧ Chordless` of the `Fin`-indexed cycle is
`IsIndCycle`. -/
theorem isIndCycle_iff_fin {m : ℕ} (r : ℕ → TvData n F) :
    (IsTwoWayWalk (fun i : Fin (m + 3) => r i) ∧ Chordless (fun i : Fin (m + 3) => r i)) ↔
      IsIndCycle (m + 3) r := by
  constructor
  · rintro ⟨htw, hch⟩ i hi j hj
    set I : Fin (m + 3) := ⟨i, hi⟩
    set J : Fin (m + 3) := ⟨j, hj⟩
    constructor
    · intro hE
      by_contra hn
      refine hch I J ?_ ?_ hE
      · rw [Ne, fin_eq_add_one_iff]; unfold CycAdj at hn; simp only [I, J]; omega
      · rw [Ne, fin_eq_add_one_iff]; unfold CycAdj at hn; simp only [I, J]; omega
    · intro hc
      by_cases hJI : J = I + 1
      · have := (htw I).1; rw [← hJI] at this; exact this
      · by_cases hIJ : I = J + 1
        · have := (htw J).2; rw [← hIJ] at this; exact this
        · exfalso
          rw [fin_eq_add_one_iff] at hJI hIJ
          unfold CycAdj at hc; simp only [I, J] at hJI hIJ; omega
  · intro h
    refine ⟨fun I => ?_, fun I J hJ hI hE => ?_⟩
    · have h1 := (fin_eq_add_one_iff I (I + 1)).1 rfl
      exact ⟨(h _ I.2 _ (I + 1).2).2 (by unfold CycAdj; omega),
        (h _ (I + 1).2 _ I.2).2 (by unfold CycAdj; omega)⟩
    · have := (h _ I.2 _ J.2).1 hE
      rw [Ne, fin_eq_add_one_iff] at hJ hI
      unfold CycAdj at this; omega

/-- **Bridge**: `cdet` of the `Fin`-indexed cycle is `ncdet`. -/
theorem cdet_fin_eq_ncdet {m : ℕ} (r : ℕ → TvData n F) :
    cdet (fun i : Fin (m + 3) => r i) = ncdet (m + 3) r := by
  have hs : ∀ i : Fin (m + 2), ((i.castSucc + 1 : Fin (m + 3)) : ℕ) = i.val + 1 := by
    intro i
    rw [Fin.val_add_one]; simp [(Fin.castSucc_lt_last i).ne]
  have hl : ((Fin.last (m + 2) + 1 : Fin (m + 3)) : ℕ) = 0 := by
    rw [Fin.val_add_one]; simp
  unfold cdet ncdet fwdProd bwdProd nfwd nbwd
  rw [show m + 3 - 1 = m + 2 by omega, Fin.prod_univ_castSucc (n := m + 2),
    Fin.prod_univ_castSucc (n := m + 2)]
  simp only [hs, hl, Fin.val_castSucc, Fin.val_last]
  rw [← Fin.prod_univ_eq_prod_range, ← Fin.prod_univ_eq_prod_range]
  rfl

/-! ### Lemma 4.5 -/

/-- The reduction step of Lemma 4.5 (0-based: `r'_{k-2} = r_{k-2} r_{k-1} r_{k-2}⁻¹`, `k = m + 4`;
the new cycle has length `m + 3`). -/
def redCycle (m : ℕ) (r : ℕ → TvData n F) : ℕ → TvData n F :=
  Function.update r (m + 2) (conj (r (m + 2)) (r (m + 3)))

theorem pr_conj_left (a b c : TvData n F) : pr (conj b a) c = pr a c + pr a b * pr b c := by
  unfold pr; rw [dotProduct_conj_v]

theorem pr_conj_right (a b c : TvData n F) : pr c (conj b a) = pr c a - pr b a * pr c b := by
  unfold pr; rw [conj_φ_dotProduct]

theorem isIndCycle_redCycle {m : ℕ} {r : ℕ → TvData n F} (h : IsIndCycle (m + 4) r) :
    IsIndCycle (m + 3) (redCycle m r) := by
  have Z : ∀ a b, a < m + 4 → b < m + 4 → ¬ CycAdj (m + 4) a b → pr (r a) (r b) = 0 :=
    fun a b ha hb hn => h.pr_eq_zero ha hb hn
  have NZ : ∀ a b, a < m + 4 → b < m + 4 → CycAdj (m + 4) a b → pr (r a) (r b) ≠ 0 :=
    fun a b ha hb hn => h.pr_ne_zero ha hb hn
  intro i hi j hj
  simp only [redCycle]
  rcases eq_or_ne i (m + 2) with rfl | hi2 <;> rcases eq_or_ne j (m + 2) with rfl | hj2
  · rw [Function.update_self]
    exact iff_of_false (not_edge_self _) (by unfold CycAdj; omega)
  · rw [Function.update_self, Function.update_of_ne hj2, edge_iff_pr, pr_conj_left]
    by_cases hj0 : j = 0
    · subst hj0
      rw [Z (m + 2) 0 (by omega) (by omega) (by unfold CycAdj; omega), mul_zero, add_zero]
      exact iff_of_true (NZ _ _ (by omega) (by omega) (by unfold CycAdj; omega))
        (by unfold CycAdj; omega)
    · by_cases hj1 : j = m + 1
      · subst hj1
        rw [Z (m + 3) (m + 1) (by omega) (by omega) (by unfold CycAdj; omega), zero_add]
        exact iff_of_true (mul_ne_zero (NZ _ _ (by omega) (by omega) (by unfold CycAdj; omega))
          (NZ _ _ (by omega) (by omega) (by unfold CycAdj; omega))) (by unfold CycAdj; omega)
      · rw [Z (m + 3) j (by omega) (by omega) (by unfold CycAdj; omega),
          Z (m + 2) j (by omega) (by omega) (by unfold CycAdj; omega), mul_zero, add_zero]
        exact iff_of_false (fun h => h rfl) (by unfold CycAdj; omega)
  · rw [Function.update_self, Function.update_of_ne hi2, edge_iff_pr, pr_conj_right]
    by_cases hi0 : i = 0
    · subst hi0
      rw [Z 0 (m + 2) (by omega) (by omega) (by unfold CycAdj; omega), mul_zero, sub_zero]
      exact iff_of_true (NZ _ _ (by omega) (by omega) (by unfold CycAdj; omega))
        (by unfold CycAdj; omega)
    · by_cases hi1 : i = m + 1
      · subst hi1
        rw [Z (m + 1) (m + 3) (by omega) (by omega) (by unfold CycAdj; omega), zero_sub,
          neg_ne_zero]
        exact iff_of_true (mul_ne_zero (NZ _ _ (by omega) (by omega) (by unfold CycAdj; omega))
          (NZ _ _ (by omega) (by omega) (by unfold CycAdj; omega))) (by unfold CycAdj; omega)
      · rw [Z i (m + 3) (by omega) (by omega) (by unfold CycAdj; omega),
          Z i (m + 2) (by omega) (by omega) (by unfold CycAdj; omega), mul_zero, sub_zero]
        exact iff_of_false (fun h => h rfl) (by unfold CycAdj; omega)
  · rw [Function.update_of_ne hi2, Function.update_of_ne hj2, h i (by omega) j (by omega)]
    unfold CycAdj; omega

theorem ncdet_redCycle {m : ℕ} {r : ℕ → TvData n F} (h : IsIndCycle (m + 4) r) :
    ncdet (m + 3) (redCycle m r) = ncdet (m + 4) r := by
  have Z : ∀ a b, a < m + 4 → b < m + 4 → ¬ CycAdj (m + 4) a b → pr (r a) (r b) = 0 :=
    fun a b ha hb hn => h.pr_eq_zero ha hb hn
  have e : ∀ a, a ≠ m + 2 → redCycle m r a = r a := fun a ha => Function.update_of_ne ha _ _
  have ew : redCycle m r (m + 2) = conj (r (m + 2)) (r (m + 3)) := Function.update_self _ _ _
  unfold ncdet nfwd nbwd
  rw [show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega,
    Finset.prod_range_succ _ (m + 2), Finset.prod_range_succ _ (m + 2),
    Finset.prod_range_succ _ (m + 1), Finset.prod_range_succ _ (m + 1),
    Finset.prod_range_succ _ (m + 1), Finset.prod_range_succ _ (m + 1),
    show m + 1 + 1 = m + 2 from rfl, show m + 2 + 1 = m + 3 from rfl]
  have hP : ∀ f : TvData n F → TvData n F → F,
      ∏ a ∈ Finset.range (m + 1), f (redCycle m r a) (redCycle m r (a + 1)) =
        ∏ a ∈ Finset.range (m + 1), f (r a) (r (a + 1)) :=
    fun f => Finset.prod_congr rfl fun a ha => by
      rw [Finset.mem_range] at ha; rw [e a (by omega), e (a + 1) (by omega)]
  have hP' : ∀ f : TvData n F → TvData n F → F,
      ∏ a ∈ Finset.range (m + 1), f (redCycle m r (a + 1)) (redCycle m r a) =
        ∏ a ∈ Finset.range (m + 1), f (r (a + 1)) (r a) :=
    fun f => Finset.prod_congr rfl fun a ha => by
      rw [Finset.mem_range] at ha; rw [e a (by omega), e (a + 1) (by omega)]
  rw [hP pr, hP' pr, ew, e 0 (by omega), e (m + 1) (by omega),
    pr_conj_left, pr_conj_left, pr_conj_right, pr_conj_right,
    Z (m + 3) (m + 1) (by omega) (by omega) (by unfold CycAdj; omega),
    Z (m + 1) (m + 3) (by omega) (by omega) (by unfold CycAdj; omega),
    Z 0 (m + 2) (by omega) (by omega) (by unfold CycAdj; omega),
    Z (m + 2) 0 (by omega) (by omega) (by unfold CycAdj; omega)]
  ring

/-- **Lemma 4.5, `k = 3`**: for a non-singular triangle `(r_0, r_1, r_2)` there is `λ` with
`(r_1^λ r_0 r_1^{-λ}, r_2)` a one-way edge. -/
theorem oneWay_of_three {r : ℕ → TvData n F} (h : IsIndCycle 3 r) (hc : ncdet 3 r ≠ 0) :
    ∃ l : F, (conj ((r 1).smul l) (r 0)).OneWay (r 2) := by
  have N : ∀ a b, a < 3 → b < 3 → a ≠ b → pr (r a) (r b) ≠ 0 :=
    fun a b ha hb hab => h.pr_ne_zero ha hb (by unfold CycAdj; omega)
  have h10 := N 1 0 (by omega) (by omega) (by omega)
  have h21 := N 2 1 (by omega) (by omega) (by omega)
  refine ⟨pr (r 2) (r 0) / (pr (r 1) (r 0) * pr (r 2) (r 1)), ?_, ?_⟩
  · rw [edge_iff_pr, pr_conj_left]
    unfold pr at *
    simp only [smul_v, smul_φ, dotProduct_smul, smul_eq_mul]
    unfold ncdet nfwd nbwd pr at hc
    simp only [show 3 - 1 = 2 from rfl, Finset.prod_range_succ, Finset.prod_range_zero,
      one_mul] at hc
    intro h0
    apply hc
    field_simp at h0
    linear_combination h0
  · rw [edge_iff_pr, not_not, pr_conj_right]
    unfold pr at *
    simp only [smul_v, smul_φ, dotProduct_smul, smul_eq_mul]
    field_simp
    ring

/-- Lemma 4.5 by induction on the length, with the lengths of §12.1: the one-way edge
`(a, b)` has `a^K ⊆ S^3` and `b^K ⊆ S^{2m+ℓ}` when the cycle has length `m + 3`, its first
`m + 2` root groups lie in `S` and the last one in `S^ℓ`. -/
theorem lemma_4_5_aux (S : Set (SpecialLinearGroup n F)) :
    ∀ (m ℓ : ℕ) (r : ℕ → TvData n F), IsIndCycle (m + 3) r → ncdet (m + 3) r ≠ 0 →
      (∀ i < m + 2, ∀ c, (r i).rt c ∈ S) → (∀ c, (r (m + 2)).rt c ∈ S ^ ℓ) →
      ∃ a b : TvData n F, a.Proper ∧ b.Proper ∧ a.OneWay b ∧ (∀ c, a.rt c ∈ S ^ 3) ∧
        ∀ c, b.rt c ∈ S ^ (2 * m + ℓ) := by
  intro m
  induction m with
  | zero =>
    intro ℓ r h hc hS hl
    obtain ⟨l, hl'⟩ := oneWay_of_three h hc
    refine ⟨_, _, (h.proper le_rfl (by omega : 0 < 3)).conj _, h.proper le_rfl (by omega),
      hl', fun c => ?_, fun c => by simpa using hl c⟩
    rw [← rt_conj_rt, rt_inv, pow_three']
    exact Set.mul_mem_mul (Set.mul_mem_mul (hS 1 (by omega) l) (hS 0 (by omega) c))
      (hS 1 (by omega) (-l))
  | succ m ih =>
    intro ℓ r h hc hS hl
    have h' := isIndCycle_redCycle h
    have hc' : ncdet (m + 3) (redCycle m r) ≠ 0 := by rw [ncdet_redCycle h]; exact hc
    obtain ⟨a, b, ha, hb, hab, haS, hbS⟩ := ih (ℓ + 2) (redCycle m r) h' hc'
      (fun i hi c => by
        rw [redCycle, Function.update_of_ne (by omega)]; exact hS i (by omega) c)
      (fun c => by
        rw [redCycle, Function.update_self, ← rt_conj, toSL_inv,
          show ℓ + 2 = ℓ + 1 + 1 from rfl, pow_succ, pow_succ']
        exact Set.mul_mem_mul (Set.mul_mem_mul (hS (m + 2) (by omega) 1) (hl c))
          (hS (m + 2) (by omega) (-1)))
    exact ⟨a, b, ha, hb, hab, haS, fun c => by
      rw [show 2 * (m + 1) + ℓ = 2 * m + (ℓ + 2) by ring]; exact hbS c⟩

/-- In a chordless cycle `r_0, …, r_{k-1}` the centres `v_0, …, v_{k-3}` are linearly independent
([H] Lemma 4.5: apply `φ_{k-1}`, then `φ_0, φ_1, …` in turn), so `k ≤ n + 2`. -/
theorem IsIndCycle.le_card_add_two {k : ℕ} {r : ℕ → TvData n F} (hk : 3 ≤ k)
    (h : IsIndCycle k r) : k ≤ Fintype.card n + 2 := by
  have hli : LinearIndependent F (fun i : Fin (k - 2) => (r i).v) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have key : ∀ a (ha : a < k - 2), g ⟨a, ha⟩ = 0 := by
      intro a
      induction a using Nat.strong_induction_on with
      | _ a ih =>
        intro ha
        set ψ : n → F := if a = 0 then (r (k - 1)).φ else (r (a - 1)).φ with hψ
        have hsum := congrArg (fun w => ψ ⬝ᵥ w) hg
        simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct_zero] at hsum
        rw [Finset.sum_eq_single ⟨a, ha⟩] at hsum
        · refine (mul_eq_zero.1 hsum).resolve_right ?_
          by_cases ha0 : a = 0
          · subst ha0
            simp only [hψ, ↓reduceIte]
            exact h.pr_ne_zero (by omega) (by omega) (by unfold CycAdj; omega)
          · simp only [hψ, ha0, ↓reduceIte]
            exact h.pr_ne_zero (by omega) (by omega) (by unfold CycAdj; omega)
        · intro b _ hb
          rcases Nat.lt_or_ge b.val a with hlt | hge
          · rw [ih b.val hlt b.2, zero_mul]
          · have hne : b.val ≠ a := fun h => hb (Fin.ext h)
            have hb2 := b.2
            refine mul_eq_zero_of_right _ ?_
            by_cases ha0 : a = 0
            · simp only [hψ, ha0, ↓reduceIte]
              exact h.pr_eq_zero (by omega) (by omega) (by unfold CycAdj; omega)
            · simp only [hψ, ha0, ↓reduceIte]
              exact h.pr_eq_zero (by omega) (by omega) (by unfold CycAdj; omega)
        · intro hn; exact absurd (Finset.mem_univ _) hn
    intro i
    exact key i.val i.2
  have := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_pi] at this
  omega

/-- **Lemma 4.5** ([H], with the length `(C^K)^{2k-5}` of §12.1): let `r_0, …, r_{k-1}`, `k ≥ 3`,
be a chordless two-way cycle (`IsIndCycle`) which is non-singular (`ncdet ≠ 0`), and let `S`
contain all root elements of the `r_i`. Then `k ≤ n + 2`, and there is a one-way edge `(a, b)`
between proper data with `a^K ⊆ S^3` (`a = r_1^λ r_0 r_1^{-λ}`) and
`b^K ⊆ S^{2k-5}` (`b = g r_{k-1} g⁻¹`, `g = r_2 ⋯ r_{k-2}`). -/
theorem lemma_4_5 {k : ℕ} (hk : 3 ≤ k) {r : ℕ → TvData n F} (hr : IsIndCycle k r)
    (hc : ncdet k r ≠ 0) {S : Set (SpecialLinearGroup n F)} (hS : ∀ i < k, ∀ c, (r i).rt c ∈ S) :
    k ≤ Fintype.card n + 2 ∧ ∃ a b : TvData n F, a.Proper ∧ b.Proper ∧ a.OneWay b ∧
      (∀ c, a.rt c ∈ S ^ 3) ∧ ∀ c, b.rt c ∈ S ^ (2 * k - 5) := by
  refine ⟨hr.le_card_add_two hk, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  obtain ⟨a, b, ha, hb, hab, haS, hbS⟩ := lemma_4_5_aux S m 1 r hr hc
    (fun i hi c => hS i (by omega) c) (fun c => by rw [pow_one]; exact hS (m + 2) (by omega) c)
  exact ⟨a, b, ha, hb, hab, haS, fun c => by
    rw [show 2 * (m + 3) - 5 = 2 * m + 1 by omega]; exact hbS c⟩

/-- **Lemma 4.5** for the `Fin`-indexed cycles of `Graph.lean` (`k = m + 3`). -/
theorem lemma_4_5_fin {m : ℕ} {r : Fin (m + 3) → TvData n F} (htw : IsTwoWayWalk r)
    (hch : Chordless r) (hns : NonSingular r) {S : Set (SpecialLinearGroup n F)}
    (hS : ∀ i c, (r i).rt c ∈ S) :
    m + 3 ≤ Fintype.card n + 2 ∧ ∃ a b : TvData n F, a.Proper ∧ b.Proper ∧ a.OneWay b ∧
      (∀ c, a.rt c ∈ S ^ 3) ∧ ∀ c, b.rt c ∈ S ^ (2 * (m + 3) - 5) := by
  set rn : ℕ → TvData n F := fun i => if h : i < m + 3 then r ⟨i, h⟩ else r 0 with hrn
  have hfun : (fun i : Fin (m + 3) => rn i) = r := by
    funext i; simp only [hrn, i.2, dite_true]
  have h1 := (isIndCycle_iff_fin (m := m) rn).1 (by rw [hfun]; exact ⟨htw, hch⟩)
  have h2 : ncdet (m + 3) rn ≠ 0 := by rw [← cdet_fin_eq_ncdet, hfun]; exact hns
  exact lemma_4_5 (by omega) h1 h2 (fun i hi c => by simp only [hrn, hi, dite_true]; exact hS _ c)

/-! ### Lemma 4.6: potentials as rescalings -/

theorem pr_smul_left (a b : TvData n F) (c : F) : pr (a.smul c) b = c * pr a b := by
  unfold pr; rw [smul_v, dotProduct_smul, smul_eq_mul]

theorem pr_smul_right (a b : TvData n F) (c : F) : pr a (b.smul c) = pr a b := rfl

/-- **The cdet identity of [H] Lemma 4.6 in rescaled form**: if `a, b, y` are pairwise
antisymmetric (`B(x, x') = -B(x', x)`), so is `(b^c a b^{-c}, y)`. -/
theorem pr_conj_antisymm {a b y : TvData n F} (c : F) (hay : pr a y = -pr y a)
    (hby : pr b y = -pr y b) (hab : pr a b = -pr b a) :
    pr (conj (b.smul c) a) y = -pr y (conj (b.smul c) a) := by
  rw [pr_conj_left, pr_conj_right, pr_smul_left, pr_smul_left, pr_smul_right, pr_smul_right]
  linear_combination hay + c * pr b y * hab - c * pr b a * hby

section Core

variable {ι : Type*} (r : ι → TvData n F)

/-- A lazy path `p 0, …, p m` in `s`: consecutive vertices are equal or joined by an edge. -/
def LPath (s : Set ι) (p : ℕ → ι) (m : ℕ) : Prop :=
  (∀ c ≤ m, p c ∈ s) ∧ ∀ c < m, p c = p (c + 1) ∨ (r (p c)).Edge (r (p (c + 1)))

/-- `λ_y = -μ_y B(y, z) / B(z, y)`: the rescaling of `z` making `(z, y)` antisymmetric. -/
def lam (μ : ι → F) (z y : ι) : F := -(μ y * pr (r y) (r z)) / pr (r z) (r y)

variable {r}

theorem LPath.mono {s t : Set ι} {p : ℕ → ι} {m : ℕ} (h : LPath r s p m) (hst : s ⊆ t) :
    LPath r t p m :=
  ⟨fun c hc => hst (h.1 c hc), h.2⟩

theorem LPath.prefix {s : Set ι} {p : ℕ → ι} {m : ℕ} (h : LPath r s p m) {c : ℕ} (hc : c ≤ m) :
    LPath r s p c :=
  ⟨fun i hi => h.1 i (by omega), fun i hi => h.2 i (by omega)⟩

theorem LPath.suffix {s : Set ι} {p : ℕ → ι} {m : ℕ} (h : LPath r s p m) {c : ℕ} (hc : c ≤ m) :
    LPath r s (fun i => p (i + c)) (m - c) :=
  ⟨fun i hi => h.1 _ (by omega), fun i hi => by
    dsimp only; rw [show i + 1 + c = i + c + 1 by ring]; exact h.2 _ (by omega)⟩

/-- Shortcutting a lazy path: skip `p (a+1), …, p (a+d)` if `p a` and `p (a+1+d)` are equal or
adjacent. -/
theorem LPath.skip {s : Set ι} {p : ℕ → ι} {m : ℕ} (h : LPath r s p m) {a d : ℕ}
    (had : a + 1 + d ≤ m) (hla : p a = p (a + 1 + d) ∨ (r (p a)).Edge (r (p (a + 1 + d)))) :
    ∃ q : ℕ → ι, LPath r s q (m - d) ∧ q 0 = p 0 ∧ q (m - d) = p m := by
  refine ⟨fun c => if c ≤ a then p c else p (c + d), ⟨fun c hc => ?_, fun c hc => ?_⟩, ?_, ?_⟩
  · dsimp only; split_ifs
    · exact h.1 c (by omega)
    · exact h.1 _ (by omega)
  · dsimp only
    rcases Nat.lt_or_ge c a with h1 | h1
    · simp only [show c ≤ a by omega, show c + 1 ≤ a by omega, ↓reduceIte]
      exact h.2 c (by omega)
    · rcases eq_or_lt_of_le h1 with rfl | h2
      · simp only [le_refl, show ¬ (a + 1 ≤ a) by omega, ↓reduceIte]
        exact hla
      · simp only [show ¬ c ≤ a by omega, show ¬ c + 1 ≤ a by omega, ↓reduceIte]
        rw [show c + 1 + d = c + d + 1 by ring]; exact h.2 _ (by omega)
  · simp
  · simp only [show ¬ m - d ≤ a by omega, ↓reduceIte, show m - d + d = m by omega]

/-- Telescoping along a path on which the rescaled pairing is antisymmetric. -/
theorem tele_prod {μ : ι → F} {p : ℕ → ι} : ∀ m : ℕ,
    (∀ c < m, μ (p c) * pr (r (p c)) (r (p (c + 1))) =
      -(μ (p (c + 1)) * pr (r (p (c + 1))) (r (p c)))) →
    μ (p 0) * ∏ a ∈ Finset.range m, pr (r (p a)) (r (p (a + 1))) =
      (-1) ^ m * μ (p m) * ∏ a ∈ Finset.range m, pr (r (p (a + 1))) (r (p a)) := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro h
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ← mul_assoc,
      ih (fun c hc => h c (by omega)), pow_succ]
    linear_combination ((-1) ^ m * ∏ a ∈ Finset.range m, pr (r (p (a + 1))) (r (p a))) *
      h m (by omega)

/-- **Core of Lemma 4.6** (the potential argument): let `s` be connected by lazy paths, `μ` an
antisymmetric rescaling on `s` (`μ_i B(i,j) = -μ_j B(j,i)`), no one-way edges, and every induced
cycle singular. Then all neighbours `y` of a vertex `z` in `s` ask for the same rescaling
`λ_y` of `z`. (A minimal counterexample, a shortest path between two neighbours `y, y'` with
`λ_y ≠ λ_{y'}`, closes up with `z` to an induced cycle; its singularity is `λ_y = λ_{y'}`.) -/
theorem lam_consistent (hsym : ∀ i j, (r i).Edge (r j) → (r j).Edge (r i))
    (hcyc : ∀ k, 3 ≤ k → ∀ q : ℕ → ι, IsIndCycle k (fun i => r (q i)) →
      ncdet k (fun i => r (q i)) = 0)
    {s : Set ι} (hconn : ∀ x ∈ s, ∀ y ∈ s, ∃ p m, p 0 = x ∧ p m = y ∧ LPath r s p m)
    {μ : ι → F} 
    (hanti : ∀ i ∈ s, ∀ j ∈ s, μ i * pr (r i) (r j) = -(μ j * pr (r j) (r i)))
    (z : ι) {y y' : ι} (hy : y ∈ s) (hy' : y' ∈ s) (hzy : (r z).Edge (r y))
    (hzy' : (r z).Edge (r y')) : lam r μ z y = lam r μ z y' := by
  classical
  by_contra hne
  let Q : ℕ → Prop := fun m => ∃ y y' : ι, ∃ p : ℕ → ι, (r z).Edge (r y) ∧ (r z).Edge (r y') ∧
    lam r μ z y ≠ lam r μ z y' ∧ p 0 = y ∧ p m = y' ∧ LPath r s p m
  have hQ : ∃ m, Q m := by
    obtain ⟨p, m, h0, hm, hp⟩ := hconn y hy y' hy'
    exact ⟨m, y, y', p, hzy, hzy', hne, h0, hm, hp⟩
  obtain ⟨m, ⟨y, y', p, hzy, hzy', hne, h0, hm, hp⟩, hmin⟩ :
      ∃ m, Q m ∧ ∀ m' < m, ¬ Q m' :=
    ⟨Nat.find hQ, Nat.find_spec hQ, fun m' h => Nat.find_min hQ h⟩
  have short : ∀ (p' : ℕ → ι) (m' : ℕ), m' < m → p' 0 = y → p' m' = y' → LPath r s p' m' →
      False :=
    fun p' m' hlt h0' hm' hp' => hmin m' hlt ⟨y, y', p', hzy, hzy', hne, h0', hm', hp'⟩
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; exact absurd (by rw [← h0, ← hm]) hne
    · exact h
  have hcons : ∀ c < m, (r (p c)).Edge (r (p (c + 1))) := by
    intro c hc
    rcases hp.2 c hc with heq | he
    · exfalso
      by_cases hc1 : c + 1 < m
      · obtain ⟨q, hq, hq0, hqm⟩ := hp.skip (a := c) (d := 1) (by omega) (by
          rcases hp.2 (c + 1) hc1 with h' | h'
          · left; rw [heq, h']
          · right; rw [heq]; exact h')
        exact short q (m - 1) (by omega) (hq0.trans h0) (hqm.trans hm) hq
      · exact short p c (by omega) h0 (by rw [heq, show c + 1 = m by omega, hm])
          (hp.prefix (by omega))
    · exact he
  have hchord : ∀ a b, a + 2 ≤ b → b ≤ m → ¬ (r (p a)).Edge (r (p b)) := by
    intro a b hab hbm he
    obtain ⟨q, hq, hq0, hqm⟩ := hp.skip (a := a) (d := b - a - 1) (by omega)
      (Or.inr (by rwa [show a + 1 + (b - a - 1) = b by omega]))
    exact short q _ (by omega) (hq0.trans h0) (hqm.trans hm) hq
  have hint : ∀ c, 0 < c → c < m → ¬ (r z).Edge (r (p c)) := by
    intro c hc0 hcm hzc
    by_cases hl : lam r μ z (p c) = lam r μ z y
    · exact hmin (m - c) (by omega) ⟨p c, y', fun i => p (i + c), hzc, hzy',
        fun h => hne (hl.symm.trans h), by simp, by
          simp only [Nat.sub_add_cancel hcm.le]; exact hm, hp.suffix hcm.le⟩
    · exact hmin c hcm ⟨y, p c, p, hzy, hzc, fun h => hl h.symm, h0, rfl, hp.prefix hcm.le⟩
  -- the induced cycle `z, p 0, …, p m`
  let q : ℕ → ι := fun i => if i = 0 then z else p (i - 1)
  have hq0 : q 0 = z := by simp [q]
  have hqs : ∀ c, q (c + 1) = p c := fun c => by simp [q]
  have hind : IsIndCycle (m + 2) (fun i => r (q i)) := by
    intro i hi j hj
    dsimp only
    rcases i with _ | a <;> rcases j with _ | b
    · rw [hq0]; exact iff_of_false (not_edge_self _) (by unfold CycAdj; omega)
    · rw [hq0, hqs]
      by_cases hb0 : b = 0
      · subst hb0; rw [h0]; exact iff_of_true hzy (by unfold CycAdj; omega)
      · by_cases hbm : b = m
        · subst hbm; rw [hm]; exact iff_of_true hzy' (by unfold CycAdj; omega)
        · exact iff_of_false (hint b (by omega) (by omega)) (by unfold CycAdj; omega)
    · rw [hq0, hqs]
      by_cases ha0 : a = 0
      · subst ha0; rw [h0]; exact iff_of_true (hsym _ _ hzy) (by unfold CycAdj; omega)
      · by_cases ham : a = m
        · subst ham; rw [hm]; exact iff_of_true (hsym _ _ hzy') (by unfold CycAdj; omega)
        · exact iff_of_false (fun he => hint a (by omega) (by omega) (hsym _ _ he))
            (by unfold CycAdj; omega)
    · rw [hqs, hqs]
      by_cases hb : b = a + 1
      · subst hb; exact iff_of_true (hcons a (by omega)) (by unfold CycAdj; omega)
      · by_cases ha : a = b + 1
        · subst ha; exact iff_of_true (hsym _ _ (hcons b (by omega))) (by unfold CycAdj; omega)
        · by_cases hab : a = b
          · subst hab; exact iff_of_false (not_edge_self _) (by unfold CycAdj; omega)
          · rcases Nat.lt_or_ge a b with hlt | hge
            · exact iff_of_false (hchord a b (by omega) (by omega)) (by unfold CycAdj; omega)
            · exact iff_of_false (fun he => hchord b a (by omega) (by omega) (hsym _ _ he))
                (by unfold CycAdj; omega)
  have hn := hcyc (m + 2) (by omega) q hind
  set Pf := ∏ a ∈ Finset.range m, pr (r (p a)) (r (p (a + 1))) with hPf
  set Pb := ∏ a ∈ Finset.range m, pr (r (p (a + 1))) (r (p a)) with hPb
  have hfwd : nfwd (m + 2) (fun i => r (q i)) = pr (r z) (r y) * Pf * pr (r y') (r z) := by
    unfold nfwd
    rw [show m + 2 - 1 = m + 1 by omega, Finset.prod_range_succ']
    simp only [hqs, hq0]
    rw [h0, hm]; ring
  have hbwd : nbwd (m + 2) (fun i => r (q i)) = Pb * pr (r y) (r z) * pr (r z) (r y') := by
    unfold nbwd
    rw [show m + 2 - 1 = m + 1 by omega, Finset.prod_range_succ']
    simp only [hqs, hq0]
    rw [h0, hm]
  unfold ncdet at hn
  rw [hfwd, hbwd, show m + 2 - 1 = m + 1 by omega] at hn
  have htele := tele_prod (r := r) (μ := μ) (p := p) m (fun c hc =>
    hanti _ (hp.1 c (by omega)) _ (hp.1 (c + 1) (by omega)))
  rw [h0, hm] at htele
  have hPb0 : Pb ≠ 0 := Finset.prod_ne_zero_iff.2 fun a ha =>
    hsym _ _ (hcons a (Finset.mem_range.1 ha))
  have hs : ((-1 : F)) ^ (m + 1) * (-1) ^ m = -1 := by
    rw [← pow_add, show m + 1 + m = 2 * m + 1 by ring, pow_succ, pow_mul]; norm_num
  have hzy0 : pr (r z) (r y) ≠ 0 := hzy
  have hzy0' : pr (r z) (r y') ≠ 0 := hzy'
  apply hne
  unfold lam
  rw [div_eq_div_iff hzy0 hzy0']
  have key : Pb * (μ y * pr (r y) (r z) * pr (r z) (r y') -
      μ y' * pr (r y') (r z) * pr (r z) (r y)) = 0 := by
    linear_combination μ y * hn - (-1) ^ (m + 1) * pr (r z) (r y) * pr (r y') (r z) * htele -
      pr (r z) (r y) * pr (r y') (r z) * μ y' * Pb * hs
  have := (mul_eq_zero.1 key).resolve_left hPb0
  linear_combination -this

/-- **Core of Lemma 4.6**: on a strongly connected finite graph without one-way edges in which
every induced cycle is singular, the pairing can be rescaled to be antisymmetric:
`μ_i B(i, j) = -μ_j B(j, i)` (equivalently, the potential of every closed walk is `(-1)^length`). -/
theorem exists_antisymm [Finite ι] (hsym : ∀ i j, (r i).Edge (r j) → (r j).Edge (r i))
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j => (r i).Edge (r j)) i j)
    (hcyc : ∀ k, 3 ≤ k → ∀ q : ℕ → ι, IsIndCycle k (fun i => r (q i)) →
      ncdet k (fun i => r (q i)) = 0) :
    ∃ μ : ι → F, (∀ i, μ i ≠ 0) ∧ ∀ i j, μ i * pr (r i) (r j) = -(μ j * pr (r j) (r i)) := by
  classical
  have := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i0⟩⟩
  · exact ⟨fun _ => 1, fun _ => one_ne_zero, fun i => isEmptyElim i⟩
  let Good : Finset ι → Prop := fun s =>
    (∀ x ∈ s, ∀ y ∈ s, ∃ p m, p 0 = x ∧ p m = y ∧ LPath r (↑s) p m) ∧
      ∃ μ : ι → F, (∀ i, μ i ≠ 0) ∧ ∀ i ∈ s, ∀ j ∈ s, μ i * pr (r i) (r j) = -(μ j * pr (r j) (r i))
  have step : ∀ s : Finset ι, Good s → i0 ∈ s → s ≠ Finset.univ → ∃ z ∉ s, Good (insert z s) := by
    intro s hg hi0 hsu
    obtain ⟨hcs, μ, hμ, hanti⟩ := hg
    obtain ⟨y, hy⟩ : ∃ y, y ∉ s := by
      by_contra h; push Not at h; exact hsu (Finset.eq_univ_iff_forall.2 h)
    obtain ⟨x0, hx0, z, hz, hxz⟩ : ∃ x ∈ s, ∃ z ∉ s, (r x).Edge (r z) := by
      have key : ∀ b, Relation.ReflTransGen (fun i j => (r i).Edge (r j)) i0 b → b ∉ s →
          ∃ x ∈ s, ∃ z ∉ s, (r x).Edge (r z) := by
        intro b hb
        induction hb with
        | refl => intro h; exact absurd hi0 h
        | @tail b c _ hbc ih =>
          intro hc
          by_cases hb : b ∈ s
          · exact ⟨b, hb, c, hc, hbc⟩
          · exact ih hb
      exact key y (hconn i0 y) hy
    have hzx : (r z).Edge (r x0) := hsym _ _ hxz
    have hsub : (↑s : Set ι) ⊆ ↑(insert z s) := Finset.coe_subset.2 (Finset.subset_insert _ _)
    have hzmem : z ∈ (↑(insert z s) : Set ι) := Finset.mem_coe.2 (Finset.mem_insert_self _ _)
    have hne : ∀ j ∈ s, j ≠ z := fun j hj h => hz (h ▸ hj)
    have key : ∀ j ∈ s, lam r μ z x0 * pr (r z) (r j) = -(μ j * pr (r j) (r z)) := by
      intro j hj
      by_cases hzj : (r z).Edge (r j)
      · rw [lam_consistent hsym hcyc hcs hanti z hx0 hj hzx hzj]
        have : pr (r z) (r j) ≠ 0 := hzj
        unfold lam; field_simp
      · have h1 : pr (r z) (r j) = 0 := not_not.1 hzj
        have h2 : pr (r j) (r z) = 0 := by
          by_contra h; exact hzj (hsym _ _ h)
        rw [h1, h2]; ring
    refine ⟨z, hz, ?_, Function.update μ z (lam r μ z x0), ?_, ?_⟩
    · intro a ha b hb
      rw [Finset.mem_insert] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact ⟨fun _ => z, 0, ha.symm, hb.symm, fun c _ => hzmem, fun c hc => absurd hc (by omega)⟩
      · obtain ⟨p, m, hp0, hpm, hp⟩ := hcs x0 hx0 b hb
        refine ⟨fun c => if c = 0 then z else p (c - 1), m + 1, by simp [ha], by simp [hpm],
          fun c hc => ?_, fun c hc => ?_⟩
        · dsimp only; split_ifs
          · exact hzmem
          · exact hsub (hp.1 _ (by omega))
        · dsimp only
          split_ifs with h1 h2
          · contradiction
          · subst h1; right; simpa [hp0] using hzx
          · contradiction
          · rw [show c + 1 - 1 = c - 1 + 1 by omega]; exact hp.2 _ (by omega)
      · obtain ⟨p, m, hp0, hpm, hp⟩ := hcs a ha x0 hx0
        refine ⟨fun c => if c ≤ m then p c else z, m + 1, by simp [hp0],
          by simp [hb], fun c hc => ?_, fun c hc => ?_⟩
        · dsimp only; split_ifs
          · exact hsub (hp.1 _ (by omega))
          · exact hzmem
        · dsimp only
          split_ifs with h1 h2
          · exact hp.2 c (by omega)
          · rw [show c = m by omega, hpm]; exact Or.inr hxz
          · omega
          · omega
      · obtain ⟨p, m, hp0, hpm, hp⟩ := hcs a ha b hb
        exact ⟨p, m, hp0, hpm, hp.mono hsub⟩
    · intro i
      by_cases hi : i = z
      · subst hi
        rw [Function.update_self]
        exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero (hμ x0) hxz)) hzx
      · rw [Function.update_of_ne hi]; exact hμ i
    · intro i hi j hj
      rw [Finset.mem_insert] at hi hj
      rcases hi with rfl | hi <;> rcases hj with rfl | hj
      · rw [pr_self]; ring
      · rw [Function.update_self, Function.update_of_ne (hne j hj)]; exact key j hj
      · rw [Function.update_self, Function.update_of_ne (hne i hi)]
        linear_combination key i hi
      · rw [Function.update_of_ne (hne i hi), Function.update_of_ne (hne j hj)]
        exact hanti i hi j hj
  have grow : ∀ N, ∀ s : Finset ι, (Finset.univ \ s).card = N → Good s → i0 ∈ s →
      Good Finset.univ := by
    intro N
    induction N with
    | zero =>
      intro s hs hg _
      have : s = Finset.univ := by
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hs
        exact Finset.univ_subset_iff.1 hs
      rwa [← this]
    | succ N ih =>
      intro s hs hg hi0
      by_cases hsu : s = Finset.univ
      · rwa [← hsu]
      obtain ⟨z, hz, hg'⟩ := step s hg hi0 hsu
      refine ih (insert z s) ?_ hg' (Finset.mem_insert_of_mem hi0)
      rw [Finset.sdiff_insert, Finset.card_erase_of_mem (by simp [hz]), hs]; rfl
  have hbase : Good {i0} := by
    refine ⟨fun x hx y hy => ?_, fun _ => 1, fun _ => one_ne_zero, fun i hi j hj => ?_⟩
    · rw [Finset.mem_singleton] at hx hy
      exact ⟨fun _ => i0, 0, hx.symm, hy.symm, fun _ _ => by simp, fun c hc => absurd hc (by omega)⟩
    · rw [Finset.mem_singleton] at hi hj
      subst hi hj
      rw [pr_self]; ring
  obtain ⟨-, μ, hμ, hanti⟩ := grow _ {i0} rfl hbase (Finset.mem_singleton_self _)
  exact ⟨μ, hμ, fun i j => hanti i (Finset.mem_univ _) j (Finset.mem_univ _)⟩

end Core

/-- The stages of the conjugation closure of a set `D` of data:
`D_{j+1} = D_j ∪ {b^c a b^{-c} : a, b ∈ D_j, c ∈ F}`. -/
def conjStage (D : Set (TvData n F)) : ℕ → Set (TvData n F)
  | 0 => D
  | j + 1 => conjStage D j ∪ {x | ∃ a ∈ conjStage D j, ∃ b ∈ conjStage D j, ∃ c : F,
      x = conj (b.smul c) a}

theorem conjStage_mono (D : Set (TvData n F)) : Monotone (conjStage D) :=
  monotone_nat_of_le_succ fun _ => Set.subset_union_left

/-- Antisymmetry survives conjugation (rescaled form). -/
theorem conjStage_antisymm {D : Set (TvData n F)} (hD : ∀ a ∈ D, ∀ b ∈ D, pr a b = -pr b a) :
    ∀ j, ∀ a ∈ conjStage D j, ∀ b ∈ conjStage D j, pr a b = -pr b a := by
  intro j
  induction j with
  | zero => exact hD
  | succ j ih =>
    have sym : ∀ x y : TvData n F, pr x y = -pr y x → pr y x = -pr x y := fun x y h => by
      linear_combination h
    have on : ∀ x ∈ conjStage D (j + 1), ∀ y ∈ conjStage D j, pr x y = -pr y x := by
      rintro x (hx | ⟨a, ha, b, hb, c, rfl⟩) y hy
      · exact ih x hx y hy
      · exact pr_conj_antisymm c (ih a ha y hy) (ih b hb y hy) (ih a ha b hb)
    rintro x hx y (hy | ⟨a, ha, b, hb, c, rfl⟩)
    · exact on x hx y hy
    · exact sym _ _ (pr_conj_antisymm c (sym _ _ (on x hx a ha)) (sym _ _ (on x hx b hb))
        (ih a ha b hb))

/-- **The end of the proof of Lemma 4.6**: there is no antisymmetric set `D` of data whose root
groups generate `SL_n(F)`, `n ≥ 3`, and which contains a proper datum. (The conjugation closure
of `D` stays antisymmetric and, as `⟨D^K⟩ = SL_n(F)` and transvections are conjugate, it
represents every transvection; but `(1 + e_i ⊗ e_l^*, 1 + e_j ⊗ e_i^*)` is a one-way edge.) -/
theorem false_of_antisymm (hn : 3 ≤ Fintype.card n) {D : Set (TvData n F)}
    (hD : ∀ a ∈ D, ∀ b ∈ D, pr a b = -pr b a)
    (hgen : Subgroup.closure {g | ∃ d ∈ D, ∃ c : F, d.rt c = g} = ⊤) {d0 : TvData n F}
    (hd0 : d0 ∈ D) (hp0 : d0.Proper) : False := by
  set S : Set (SpecialLinearGroup n F) :=
    {g | ∃ x, (∃ j, x ∈ conjStage D j) ∧ x.Proper ∧ x.toSL = g} with hS
  have hconjS : ∀ g : SpecialLinearGroup n F, ∀ h ∈ S, g * h * g⁻¹ ∈ S := by
    have gen : ∀ d ∈ D, ∀ c : F, ∀ h ∈ S, d.rt c * h * (d.rt c)⁻¹ ∈ S := by
      rintro d hd c _ ⟨x, ⟨j, hx⟩, hxp, rfl⟩
      refine ⟨conj (d.smul c) x, ⟨j + 1, Or.inr ⟨x, hx, d, conjStage_mono D (Nat.zero_le j) hd,
        c, rfl⟩⟩, hxp.conj _, ?_⟩
      exact (rt_conj_rt x d c 1).symm
    intro g
    have hg : g ∈ Subgroup.closure {g | ∃ d ∈ D, ∃ c : F, d.rt c = g} := hgen ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction'' with
    | mem y hy =>
      obtain ⟨d, hd, c, rfl⟩ := hy
      exact gen d hd c
    | inv_mem y hy =>
      obtain ⟨d, hd, c, rfl⟩ := hy
      intro h hh
      have := gen d hd (-c) h hh
      rw [rt_inv, neg_neg] at this
      rwa [inv_inv, rt_inv]
    | one => intro h hh; simpa using hh
    | mul g h _ _ ihg ihh =>
      intro x hx
      have := ihg _ (ihh x hx)
      convert this using 1; group
  have hall : ∀ t : SpecialLinearGroup n F, t.IsTransvection → t ∈ S := by
    intro t ht
    obtain ⟨g, hg⟩ := exists_conj_of_isTransvection hn (isTransvection_toSL hp0) ht
    rw [← hg]
    exact hconjS g _ ⟨d0, ⟨0, hd0⟩, hp0, rfl⟩
  obtain ⟨i, j, l, hij, hil, hjl⟩ := Fintype.two_lt_card_iff.1 (by omega : 2 < Fintype.card n)
  let ex : TvData n F := ⟨Pi.single i 1, Pi.single l 1, by
    rw [single_dotProduct, Pi.single_eq_of_ne hil.symm, mul_zero]⟩
  let ey : TvData n F := ⟨Pi.single j 1, Pi.single i 1, by
    rw [single_dotProduct, Pi.single_eq_of_ne hij, mul_zero]⟩
  have hex : ex.Proper := ⟨Pi.single_ne_zero_iff.2 one_ne_zero, Pi.single_ne_zero_iff.2 one_ne_zero⟩
  have hey : ey.Proper := ⟨Pi.single_ne_zero_iff.2 one_ne_zero, Pi.single_ne_zero_iff.2 one_ne_zero⟩
  have e1 : ex.Edge ey := by
    show Pi.single i 1 ⬝ᵥ Pi.single i 1 ≠ 0
    rw [single_dotProduct, Pi.single_eq_same, mul_one]; exact one_ne_zero
  have e2 : ¬ ey.Edge ex := by
    rw [not_edge_iff]
    show Pi.single l 1 ⬝ᵥ Pi.single j 1 = 0
    rw [single_dotProduct, Pi.single_eq_of_ne hjl.symm, mul_zero]
  obtain ⟨a, ⟨ja, ha⟩, hap, hae⟩ := hall _ (isTransvection_toSL hex)
  obtain ⟨b, ⟨jb, hb⟩, hbp, hbe⟩ := hall _ (isTransvection_toSL hey)
  have hab : a.Edge b := by
    rw [← edge_toSL_iff_of_proper hap hbp, hae, hbe, edge_toSL_iff_of_proper hex hey]; exact e1
  have hba : ¬ b.Edge a := by
    rw [← edge_toSL_iff_of_proper hbp hap, hae, hbe, edge_toSL_iff_of_proper hey hex]; exact e2
  have := conjStage_antisymm hD (max ja jb) a (conjStage_mono D (le_max_left _ _) ha) b
    (conjStage_mono D (le_max_right _ _) hb)
  apply hab
  show pr a b = 0
  rw [this, show pr b a = 0 from not_not.1 hba, neg_zero]

/-- **Lemma 4.6** ([H], see the module docstring for the form of the argument): over a finite
field, `n ≥ 3`, let `Y` consist of `1` and transvections and generate `SL_n(F)`. If `Γ(Y)` has
no one-way edge, then it contains a non-singular chordless (two-way) cycle `r_0, …, r_{k-1}`,
`k ≥ 3`. -/
theorem lemma_4_6 [Finite F] (hn : 3 ≤ Fintype.card n) {Y : Set (SpecialLinearGroup n F)}
    (hYT : ∀ y ∈ Y, y = 1 ∨ y.IsTransvection) (hY : Subgroup.closure Y = ⊤)
    (hno : ∀ a b : TvData n F, a.Proper → b.Proper → a.toSL ∈ Y → b.toSL ∈ Y →
      a.Edge b → b.Edge a) :
    ∃ k, 3 ≤ k ∧ ∃ r : ℕ → TvData n F, (∀ i < k, (r i).Proper ∧ (r i).toSL ∈ Y) ∧
      IsIndCycle k r ∧ ncdet k r ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  -- `Y` contains a transvection
  obtain ⟨t0, ht0Y, ht0⟩ : ∃ t ∈ Y, t.IsTransvection := by
    by_contra h
    push Not at h
    obtain ⟨i, k, hik⟩ := Fintype.exists_pair_of_one_lt_card (α := n) (by omega)
    have hT := isTransvection_transvection hik (one_ne_zero (α := F))
    have hle : Subgroup.closure Y ≤ ⊥ := (Subgroup.closure_le _).2 fun y hy =>
      ((hYT y hy).resolve_right (h y hy)) ▸ Subgroup.one_mem _
    have hmem : SpecialLinearGroup.transvection hik (1 : F) ∈ (⊥ : Subgroup _) :=
      hle (hY ▸ Subgroup.mem_top _)
    rw [Subgroup.mem_bot] at hmem
    exact Nmat_ne_zero hT (by rw [hmem, Nmat_one])
  let ι := {y : SpecialLinearGroup n F // y ∈ Y ∧ y.IsTransvection}
  choose dat hdat using fun y : ι => exists_of_isTransvection y.2.2
  have hdY : ∀ i : ι, (dat i).toSL ∈ Y := fun i => (hdat i).2 ▸ i.2.1
  have hsym : ∀ i j : ι, (dat i).Edge (dat j) → (dat j).Edge (dat i) := fun i j =>
    hno _ _ (hdat i).1 (hdat j).1 (hdY i) (hdY j)
  have hconn : ∀ i j : ι, Relation.ReflTransGen (fun i j => (dat i).Edge (dat j)) i j := by
    intro i j
    have key : ∀ t, Relation.ReflTransGen (fun x y => x ∈ Y ∧ y ∈ Y ∧ Edge x y) i.val t →
        ∀ ht : t ∈ Y ∧ t.IsTransvection,
          Relation.ReflTransGen (fun i j : ι => (dat i).Edge (dat j)) i ⟨t, ht⟩ := by
      intro t h
      induction h with
      | refl => intro _; exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        intro hc
        have hbT : b.IsTransvection := (hYT b hbc.1).resolve_left (by
          rintro rfl; exact not_edge_one_left _ hbc.2.2)
        refine (ih ⟨hbc.1, hbT⟩).tail ?_
        rw [← edge_toSL_iff_of_proper (hdat _).1 (hdat _).1, (hdat _).2, (hdat _).2]
        exact hbc.2.2
    exact key _ (reflTransGen_edge hYT hY i.2.1 j.2.1 i.2.2 j.2.2) j.2
  have hcyc : ∀ k, 3 ≤ k → ∀ q : ℕ → ι, IsIndCycle k (fun i => dat (q i)) →
      ncdet k (fun i => dat (q i)) = 0 := fun k hk q hq =>
    hcon k hk _ (fun i _ => ⟨(hdat _).1, hdY _⟩) hq
  obtain ⟨μ, hμ, hanti⟩ := exists_antisymm hsym hconn hcyc
  let i0 : ι := ⟨t0, ht0Y, ht0⟩
  refine false_of_antisymm hn (D := Set.range fun i => (dat i).smul (μ i)) ?_ ?_
    ⟨i0, rfl⟩ ((hdat i0).1.smul (hμ i0))
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [pr_smul_left, pr_smul_right, pr_smul_left, pr_smul_right, hanti]
  · refine eq_top_iff.2 (hY ▸ Subgroup.closure_mono fun y hy => ?_)
    rcases hYT y hy with rfl | ht
    · exact ⟨_, ⟨i0, rfl⟩, 0, rt_zero _⟩
    · refine ⟨_, ⟨⟨y, hy, ht⟩, rfl⟩, (μ ⟨y, hy, ht⟩)⁻¹, ?_⟩
      rw [rt_smul, inv_mul_cancel₀ (hμ _)]
      exact (hdat _).2

/-- **Lemma 4.6**, `Fin`-indexed form (`Graph.lean`'s `IsTwoWayWalk`, `Chordless`,
`NonSingular`; the cycle has length `m + 3`). -/
theorem lemma_4_6_fin [Finite F] (hn : 3 ≤ Fintype.card n) {Y : Set (SpecialLinearGroup n F)}
    (hYT : ∀ y ∈ Y, y = 1 ∨ y.IsTransvection) (hY : Subgroup.closure Y = ⊤)
    (hno : ∀ a b : TvData n F, a.Proper → b.Proper → a.toSL ∈ Y → b.toSL ∈ Y →
      a.Edge b → b.Edge a) :
    ∃ m, ∃ r : Fin (m + 3) → TvData n F, (∀ i, (r i).Proper ∧ (r i).toSL ∈ Y) ∧
      IsTwoWayWalk r ∧ Chordless r ∧ NonSingular r := by
  obtain ⟨k, hk, r, hrY, hr, hc⟩ := lemma_4_6 hn hYT hY hno
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  obtain ⟨h1, h2⟩ := (isIndCycle_iff_fin (m := m) r).2 hr
  exact ⟨m, fun i => r i, fun i => hrY i i.2, h1, h2, by
    rw [NonSingular, cdet_fin_eq_ncdet]; exact hc⟩

/-! ### Corollary 4.7 -/

theorem rt_eq_one_or_isTransvection {a : TvData n F} (ha : a.Proper) (c : F) :
    a.rt c = 1 ∨ (a.rt c).IsTransvection := by
  by_cases hc : c = 0
  · left; rw [hc, rt_zero]
  · right; rw [← toSL_smul]; exact isTransvection_toSL (ha.smul hc)

/-- **Corollary 4.7** (with `ℓ_Y(Y_2) ≤ 2n - 1` of §12.1): over a finite field, `n ≥ 3`, let
`Y ∋ 1` be K-closed, consist of `1` and transvections and generate `SL_n(F)`. Then there is a
one-way edge `(a, b)` between proper data whose root groups lie in `Y^{2n-1}`. -/
theorem cor_4_7 [Finite F] (hn : 3 ≤ Fintype.card n) {Y : Set (SpecialLinearGroup n F)}
    (hYT : ∀ y ∈ Y, y = 1 ∨ y.IsTransvection) (hY : Subgroup.closure Y = ⊤) (hK : KClosed Y)
    (h1 : 1 ∈ Y) :
    ∃ a b : TvData n F, a.Proper ∧ b.Proper ∧ a.OneWay b ∧
      a.rootGroup ⊆ Y ^ (2 * Fintype.card n - 1) ∧ b.rootGroup ⊆ Y ^ (2 * Fintype.card n - 1) := by
  by_cases hex : ∃ a b : TvData n F, a.Proper ∧ b.Proper ∧ a.toSL ∈ Y ∧ b.toSL ∈ Y ∧ a.OneWay b
  · obtain ⟨a, b, ha, hb, haY, hbY, hab⟩ := hex
    refine ⟨a, b, ha, hb, hab, ?_, ?_⟩
    · rintro _ ⟨c, rfl⟩
      exact Set.pow_subset_pow_right (m := 1) h1 (by omega) (by rw [pow_one]; exact hK a haY c)
    · rintro _ ⟨c, rfl⟩
      exact Set.pow_subset_pow_right (m := 1) h1 (by omega) (by rw [pow_one]; exact hK b hbY c)
  · push Not at hex
    have hno : ∀ a b : TvData n F, a.Proper → b.Proper → a.toSL ∈ Y → b.toSL ∈ Y →
        a.Edge b → b.Edge a := fun a b ha hb haY hbY he => by
      by_contra h; exact hex a b ha hb haY hbY ⟨he, h⟩
    obtain ⟨k, hk, r, hrY, hr, hc⟩ := lemma_4_6 hn hYT hY hno
    obtain ⟨hkn, a, b, ha, hb, hab, haS, hbS⟩ :=
      lemma_4_5 hk hr hc (S := Y) (fun i hi c => hK _ (hrY i hi).2 c)
    refine ⟨a, b, ha, hb, hab, ?_, ?_⟩
    · rintro _ ⟨c, rfl⟩; exact Set.pow_subset_pow_right (m := 3) h1 (by omega) (haS c)
    · rintro _ ⟨c, rfl⟩; exact Set.pow_subset_pow_right (m := 2 * k - 5) h1 (by omega) (hbS c)

/-- **Corollary 4.7**, set form: `Y_2 := Y ∪ a^K ∪ b^K` is K-closed, consists of `1` and
transvections, `Y ⊆ Y_2 ⊆ Y^{2n-1}`, and `Γ(Y_2)` has the one-way edge `(a, b)` (also on group
elements: `(a, b) ∈ E`, `(b, a) ∉ E`). -/
theorem cor_4_7_Y2 [Finite F] (hn : 3 ≤ Fintype.card n) {Y : Set (SpecialLinearGroup n F)}
    (hYT : ∀ y ∈ Y, y = 1 ∨ y.IsTransvection) (hY : Subgroup.closure Y = ⊤) (hK : KClosed Y)
    (h1 : 1 ∈ Y) :
    ∃ Y2 : Set (SpecialLinearGroup n F), Y ⊆ Y2 ∧ Y2 ⊆ Y ^ (2 * Fintype.card n - 1) ∧
      KClosed Y2 ∧ (∀ y ∈ Y2, y = 1 ∨ y.IsTransvection) ∧
      ∃ a b : TvData n F, a.Proper ∧ b.Proper ∧ a.OneWay b ∧ a.toSL ∈ Y2 ∧ b.toSL ∈ Y2 ∧
        Edge a.toSL b.toSL ∧ ¬ Edge b.toSL a.toSL := by
  obtain ⟨a, b, ha, hb, hab, haS, hbS⟩ := cor_4_7 hn hYT hY hK h1
  refine ⟨Y ∪ a.rootGroup ∪ b.rootGroup, fun y hy => Or.inl (Or.inl hy), ?_,
    (hK.union (kClosed_rootGroup a)).union (kClosed_rootGroup b), ?_, a, b, ha, hb, hab,
    Or.inl (Or.inr ⟨1, rfl⟩), Or.inr ⟨1, rfl⟩, ?_, ?_⟩
  · rintro y ((hy | hy) | hy)
    · exact Set.pow_subset_pow_right (m := 1) h1 (by omega) (by rw [pow_one]; exact hy)
    · exact haS hy
    · exact hbS hy
  · rintro y ((hy | ⟨c, rfl⟩) | ⟨c, rfl⟩)
    · exact hYT y hy
    · exact rt_eq_one_or_isTransvection ha c
    · exact rt_eq_one_or_isTransvection hb c
  · rw [edge_toSL_iff_of_proper ha hb]; exact hab.1
  · rw [edge_toSL_iff_of_proper hb ha]; exact hab.2

/-- **Corollary 4.7 for Halasi's `Y_1 = C(t^K, X, m)`** (finite field, `n ≥ 3`,
`q^{n²} ≤ 2^m`, `X` generating): `Y_2 ⊇ Y_1` with `Y_2 ⊆ Y_1^{2n-1}` as in `cor_4_7_Y2`. With
`Y1_subset_pow` and `subset_pow_mul` this gives `Y_2 ⊆ X^{≤ (2m+1)(2n-1)}`. -/
theorem cor_4_7_Y1 [Fintype F] (hn : 3 ≤ Fintype.card n) {X : Set (SpecialLinearGroup n F)}
    (hX : Submonoid.closure X = ⊤) {t : TvData n F} (ht : t.Proper) {m : ℕ}
    (hm : Fintype.card F ^ (Fintype.card n * Fintype.card n) ≤ 2 ^ m) :
    ∃ Y2 : Set (SpecialLinearGroup n F), Y1 t X m ⊆ Y2 ∧
      Y2 ⊆ Y1 t X m ^ (2 * Fintype.card n - 1) ∧
      KClosed Y2 ∧ (∀ y ∈ Y2, y = 1 ∨ y.IsTransvection) ∧
      ∃ a b : TvData n F, a.Proper ∧ b.Proper ∧ a.OneWay b ∧ a.toSL ∈ Y2 ∧ b.toSL ∈ Y2 ∧
        Edge a.toSL b.toSL ∧ ¬ Edge b.toSL a.toSL :=
  cor_4_7_Y2 hn (Y1_isTransvection ht) (closure_Y1_eq_top hn hX ht hm) kClosed_Y1
    (subset_conjByPow _ _ _ ⟨0, rt_zero t⟩)

end Cited.Halasi
