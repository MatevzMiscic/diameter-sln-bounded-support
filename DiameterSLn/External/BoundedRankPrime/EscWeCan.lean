import DiameterSLn.External.BoundedRankPrime.ClVar
import DiameterSLn.External.BoundedRankPrime.SLPoints
import DiameterSLn.External.BoundedRankPrime.Constants
import DiameterSLn.External.BoundedRankPrime.Textbook
import DiameterSLn.External.BoundedRank.Growth.EscapeRegSS

/-!
# [BDH21] Lemma 4.3: escaping from `E` is possible, orbit by orbit

BDH. Stated per orbit of `SL_N(F)^ℓ`, which is what Thm 4.4 uses through Cor 3.5(3). Proof:
`z_i` and `g` are conjugate over `L` (Prop 2.6), so `y ↦ P(y z adj y)` (slotwise) is not identically
zero on `SL_N(L)^ℓ`; its slot degree is `≤ (N + 1) · clDegF N` (BDH: `N · clDegF N`; we bound the
entries of `adj y` crudely by `N`, which `q > N⁷` still absorbs); Cor 2.10'.
-/

namespace BDH21

open BDH MvPolynomial Matrix StarAux

variable {n : Type} [Fintype n] [DecidableEq n] {L : Type} [Field L]

private theorem ewc_totalDegree_bind₁_le {σ τ : Type} (c : σ → MvPolynomial τ L) {D : ℕ}
    (hc : ∀ p, (c p).totalDegree ≤ D) (P : MvPolynomial σ L) :
    (bind₁ c P).totalDegree ≤ D * P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun d hd => ?_
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ p ∈ d.support, (c p ^ d p).totalDegree ≤ ∑ p ∈ d.support, D * d p :=
        Finset.sum_le_sum fun p _ => (totalDegree_pow _ _).trans
          (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (hc p))
    _ = D * (d.sum fun _ e => e) := by rw [Finsupp.sum, Finset.mul_sum]
    _ ≤ D * P.totalDegree := Nat.mul_le_mul_left _ (le_totalDegree hd)

private theorem ewc_slotDegree_le_totalDegree {κ ι : Type} [Finite κ] [Fintype ι] (i : κ)
    (f : MvPolynomial (κ × ι) L) : slotDegree i f ≤ f.totalDegree := by
  classical
  cases nonempty_fintype κ
  refine slotDegree_le_iff.2 fun d hd => le_trans ?_ (le_totalDegree hd)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_prod_type]
  exact Finset.single_le_sum (f := fun k => ∑ j, d (k, j)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)

/-- `(y, z) ↦ y z adj(y)` in slot `i`, `z` a constant matrix. -/
private noncomputable def ewcConj (Z : Fin (Fintype.card n + 1) → Matrix n n L) :
    PolyMap L (Fin (Fintype.card n + 1) × (n × n)) (Fin (Fintype.card n + 1) × (n × n)) :=
  fun p => (slotMat (n := n) (L := L) p.1 * (Z p.1).map C * adjugate (slotMat p.1) :
    Matrix n n (MvPolynomial (Fin (Fintype.card n + 1) × (n × n)) L)) p.2.1 p.2.2

private theorem ewc_eval_conj (Z : Fin (Fintype.card n + 1) → Matrix n n L)
    (y : Fin (Fintype.card n + 1) × (n × n) → L) :
    (ewcConj Z).eval y = fun p => ((toMat fun j => y (p.1, j)) * Z p.1 *
      adjugate (toMat fun j => y (p.1, j))) p.2.1 p.2.2 := by
  funext p
  have hs : (eval y).mapMatrix (slotMat (n := n) (L := L) p.1) = toMat fun j => y (p.1, j) := by
    ext a b; simp [slotMat, toMat]
  have hZ : (eval y).mapMatrix ((Z p.1).map C) = Z p.1 := by ext a b; simp
  have h : (eval y).mapMatrix (slotMat (n := n) (L := L) p.1 * (Z p.1).map C *
      adjugate (slotMat p.1)) = (toMat fun j => y (p.1, j)) * Z p.1 *
        adjugate (toMat fun j => y (p.1, j)) := by
    rw [map_mul, map_mul, RingHom.map_adjugate, hs, hZ]
  rw [← h]; rfl

private theorem ewc_totalDegree_conj (Z : Fin (Fintype.card n + 1) → Matrix n n L)
    (p : Fin (Fintype.card n + 1) × (n × n)) :
    (ewcConj Z p).totalDegree ≤ Fintype.card n + 1 := by
  have hX : ∀ (i : Fin (Fintype.card n + 1)) (a b : n),
      (slotMat (n := n) (L := L) i a b).totalDegree ≤ 1 := fun i a b => by
    simp only [slotMat, of_apply]; rw [totalDegree_X]
  have hadj : ∀ (i : Fin (Fintype.card n + 1)) (a b : n),
      (adjugate (slotMat (n := n) (L := L) i) a b).totalDegree ≤ Fintype.card n := fun i a b => by
    rw [adjugate_apply]
    refine (totalDegree_det_le _ 1 fun r c => ?_).trans (by rw [mul_one])
    rw [updateRow_apply]
    split_ifs
    · rcases eq_or_ne c a with h | h
      · subst h; rw [Pi.single_eq_same, totalDegree_one]; exact zero_le_one
      · rw [Pi.single_eq_of_ne h, totalDegree_zero]; exact zero_le_one
    · exact hX _ _ _
  have hC : ∀ d c, (((Z p.1).map C : Matrix n n (MvPolynomial
      (Fin (Fintype.card n + 1) × (n × n)) L)) d c).totalDegree = 0 := fun d c => by
    rw [map_apply, totalDegree_C]
  unfold ewcConj
  rw [mul_apply]
  refine totalDegree_finsetSum_le fun c _ => (totalDegree_mul _ _).trans ?_
  rw [mul_apply]
  have h1 : (∑ d, slotMat (n := n) (L := L) p.1 p.2.1 d * ((Z p.1).map C) d c).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun d _ => (totalDegree_mul _ _).trans (by
      rw [hC, add_zero]; exact hX _ _ _)
  have := hadj p.1 c p.2.2
  omega

/-- **Lemma 4.3** (BDH). Let `q > N⁷`, `g ∈ SL_N(F)` regular semisimple and `P` a polynomial of
degree `≤ clDegF N` not vanishing on `Cl(g)^ℓ`. For every `z⃗ ∈ SL_N(F)^ℓ` with `χ_{z_i} =
χ_g`, some `a⃗ ∈ SL_N(F)^ℓ` has `P(a⃗ · z⃗) ≠ 0` (conjugation slotwise). -/
theorem exists_conj_eval_ne_zero [IsAlgClosed L] {F : Type} [Field F] [Fintype F]
    [Algebra F L] (hn : 2 ≤ Fintype.card n) (hq : qMin (Fintype.card n) < Fintype.card F)
    {g : SpecialLinearGroup n F} (hg : IsRegSS (g : Matrix n n F))
    {P : MvPolynomial (Fin (Fintype.card n + 1) × (n × n)) L}
    (hP : P.totalDegree ≤ clDegF (Fintype.card n))
    (hPV : ∃ x ∈ powSet (Fintype.card n + 1) (clVar (slMap n F L g : Matrix n n L)),
      eval x P ≠ 0)
    (z : Fin (Fintype.card n + 1) → SpecialLinearGroup n F)
    (hz : ∀ i, (z i : Matrix n n F).charpoly = (g : Matrix n n F).charpoly) :
    ∃ a : Fin (Fintype.card n + 1) → SpecialLinearGroup n F,
      eval (slotAct (conjAct F) a (fun p => slPt L (z p.1) p.2)) P ≠ 0 := by
  set gL := slMap n F L g
  have hcoe : ∀ h : SpecialLinearGroup n F,
      ((slMap n F L h : SpecialLinearGroup n L) : Matrix n n L) =
        (h : Matrix n n F).map (algebraMap F L) := fun h => rfl
  have hgL : IsRegSS (gL : Matrix n n L) := by
    unfold IsRegSS; rw [hcoe, charpoly_map]; exact hg.map
  obtain ⟨heq, -, -, -⟩ := clVar_spec textbookFacts hn hgL
  -- `z_i = s_i g s_i⁻¹` over `L` (Prop 2.6)
  have hs : ∀ i, ∃ s : SpecialLinearGroup n L, slMap n F L (z i) = s * gL * s⁻¹ := by
    intro i
    have hmem : matPt ((slMap n F L (z i) : SpecialLinearGroup n L) : Matrix n n L) ∈
        clVar (gL : Matrix n n L) := by
      rw [heq]
      refine ⟨?_, ?_⟩
      · change (toMat (matPt _)).det = 1
        rw [toMat_matPt']; exact (slMap n F L (z i)).2
      · rw [toMat_matPt', hcoe, hcoe, charpoly_map, charpoly_map, hz]
    obtain ⟨s, hs⟩ := hmem
    refine ⟨s, Subtype.ext ?_⟩
    simpa only [Matrix.SpecialLinearGroup.coe_mul] using matPt_injective hs
  choose s hs using hs
  -- the point of `Cl(g)^ℓ` where `P ≠ 0`
  obtain ⟨x, hx, hPx⟩ := hPV
  have hy' : ∀ i, ∃ y : SpecialLinearGroup n L,
      (fun j => x (i, j)) = matPt ((y * gL * y⁻¹ : SpecialLinearGroup n L) : Matrix n n L) := by
    intro i
    obtain ⟨y, hy⟩ := hx i
    exact ⟨y, by simpa only [Matrix.SpecialLinearGroup.coe_mul] using hy⟩
  choose y' hy' using hy'
  set Z : Fin (Fintype.card n + 1) → Matrix n n L := fun i => (slMap n F L (z i) : Matrix n n L)
  set Q := bind₁ (ewcConj Z) P
  have hconj : ∀ (w : SpecialLinearGroup n L) (i : Fin (Fintype.card n + 1)),
      (w : Matrix n n L) * Z i * adjugate (w : Matrix n n L) =
        ((w * slMap n F L (z i) * w⁻¹ : SpecialLinearGroup n L) : Matrix n n L) := by
    intro w i
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv]
  -- `Q ≠ 0` on `SL_N(L)^ℓ`
  have hQL : ∃ w : Fin (Fintype.card n + 1) → SpecialLinearGroup n L,
      eval (fun p => (w p.1 : Matrix n n L) p.2.1 p.2.2) Q ≠ 0 := by
    refine ⟨fun i => y' i * (s i)⁻¹, ?_⟩
    rw [eval_bind₁', ewc_eval_conj]
    convert hPx using 3
    funext ⟨i, a, b⟩
    have e1 : (toMat fun j => ((y' i * (s i)⁻¹ : SpecialLinearGroup n L) : Matrix n n L) j.1 j.2)
        = ((y' i * (s i)⁻¹ : SpecialLinearGroup n L) : Matrix n n L) := by ext; rfl
    simp only
    rw [e1, hconj, hs i, show y' i * (s i)⁻¹ * (s i * gL * (s i)⁻¹) * (y' i * (s i)⁻¹)⁻¹ =
      y' i * gL * (y' i)⁻¹ by group]
    exact (congrFun (hy' i) (a, b)).symm
  -- degrees
  have hD : ∀ i, slotDegree i Q ≤ (Fintype.card n + 1) * clDegF (Fintype.card n) := fun i =>
    (ewc_slotDegree_le_totalDegree i Q).trans ((ewc_totalDegree_bind₁_le _
      (ewc_totalDegree_conj Z) P).trans (Nat.mul_le_mul_left _ hP))
  have hq' : (Fintype.card n + 1) * ((Fintype.card n + 1) * clDegF (Fintype.card n)) +
      Fintype.card n < Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    refine lt_of_le_of_lt ?_ hq
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card n = m + 2 := ⟨Fintype.card n - 2, by omega⟩
    rw [qMin, clDegF, hm]
    have h : (m + 2) ^ 2 - 1 = m ^ 2 + 4 * m + 3 := by
      rw [Nat.sub_eq_of_eq_add]; ring
    rw [h]
    ring_nf
    nlinarith [Nat.zero_le m, pow_pos (show 0 < m + 1 by omega) 2, Nat.zero_le (m ^ 3),
      Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5), Nat.zero_le (m ^ 6), Nat.zero_le (m ^ 7)]
  obtain ⟨a, ha⟩ := exists_sl_eval_ne_zero Q hD hq' hQL
  refine ⟨a, ?_⟩
  rw [eval_bind₁', ewc_eval_conj] at ha
  convert ha using 3
  funext ⟨i, b, c⟩
  have e1 : (toMat fun j => algebraMap F L ((a i : Matrix n n F) j.1 j.2)) =
      ((slMap n F L (a i) : SpecialLinearGroup n L) : Matrix n n L) := by ext; rfl
  simp only
  rw [e1, hconj, ← map_inv, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul]
  rfl

end BDH21
