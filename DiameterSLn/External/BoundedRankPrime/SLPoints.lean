import DiameterSLn.External.BoundedRankPrime.Defs
import DiameterSLn.Paper.Descent

/-!
# [BDH21] Corollary 2.10': `F_q`-points of `SL_N^κ` off a hypersurface
-/

namespace BDH21

open BDH MvPolynomial Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

section ClearDet

variable {K : Type} [Field K]

/-- The matrix `M` with column `a₀` multiplied by `det M⁻¹`; it lies in `SL_N` if `det M ≠ 0`. -/
noncomputable def scaleCol (a₀ : n) (M : Matrix n n K) : Matrix n n K :=
  M * diagonal fun b => if b = a₀ then M.det⁻¹ else 1

theorem det_scaleCol (a₀ : n) {M : Matrix n n K} (h : M.det ≠ 0) : (scaleCol a₀ M).det = 1 := by
  simp [scaleCol, det_mul, det_diagonal, h]

theorem scaleCol_of_det_eq_one (a₀ : n) {M : Matrix n n K} (h : M.det = 1) :
    scaleCol a₀ M = M := by
  simp [scaleCol, h]

theorem map_scaleCol {K' : Type} [Field K'] (f : K →+* K') (a₀ : n) (M : Matrix n n K) :
    (scaleCol a₀ M).map f = scaleCol a₀ (M.map f) := by
  have hd : (M.map f).det = f M.det := by rw [RingHom.map_det, RingHom.mapMatrix_apply]
  rw [scaleCol, scaleCol, Matrix.map_mul, diagonal_map (map_zero f), hd]
  congr 2
  funext b
  split_ifs <;> simp [map_inv₀]

variable {κ : Type} [Fintype κ]

/-- Clearing the denominators of `P ∘ scaleCol`: the monomial `m` of `P` is multiplied by
`∏ i det(Y i) ^ (D + 1 - c_i(m))`, `c_i(m)` the degree of `m` in column `a₀` of slot `i`. -/
noncomputable def detClear (a₀ : n) (D : ℕ) (P : MvPolynomial (κ × (n × n)) K) :
    MvPolynomial (κ × (n × n)) K :=
  ∑ m ∈ P.support, C (P.coeff m) *
    ((∏ i, (slotMat (n := n) (L := K) i).det ^ (D + 1 - ∑ a, m (i, (a, a₀)))) *
      ∏ p, X p ^ m p)

omit [DecidableEq n] [Fintype κ] in
theorem colDeg_le (a₀ : n) {D : ℕ} {P : MvPolynomial (κ × (n × n)) K}
    (hD : ∀ i, slotDegree i P ≤ D) {m} (hm : m ∈ P.support) (i : κ) :
    ∑ a, m (i, (a, a₀)) ≤ D := by
  refine le_trans ?_ (slotDegree_le_iff.1 (hD i) m hm)
  rw [Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun a _ => Finset.single_le_sum (f := fun b => m (i, (a, b)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ a₀)

theorem eval_detClear (a₀ : n) {D : ℕ} {P : MvPolynomial (κ × (n × n)) K}
    (hD : ∀ i, slotDegree i P ≤ D) (M : κ → Matrix n n K) :
    eval (fun p => M p.1 p.2.1 p.2.2) (detClear a₀ D P) =
      (∏ i, (M i).det ^ (D + 1)) * eval (fun p => scaleCol a₀ (M p.1) p.2.1 p.2.2) P := by
  classical
  have hdet : ∀ i, eval (fun p => M p.1 p.2.1 p.2.2) (slotMat (n := n) (L := K) i).det =
      (M i).det := fun i => by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1
    ext a b
    simp [slotMat]
  rw [detClear, map_sum, eval_eq' _ P, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hs : ∏ p : κ × (n × n), (if p.2.2 = a₀ then (M p.1).det⁻¹ else 1) ^ m p =
      ∏ i, (M i).det⁻¹ ^ (∑ a, m (i, (a, a₀))) := by
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.prod_prod_type, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun a _ => ?_
    simp [ite_pow]
  have hpow : ∀ i, (M i).det ^ (D + 1 - ∑ a, m (i, (a, a₀))) =
      (M i).det ^ (D + 1) * (M i).det⁻¹ ^ (∑ a, m (i, (a, a₀))) := fun i => by
    have hc := colDeg_le a₀ hD hm i
    by_cases h0 : (M i).det = 0
    · rw [h0, zero_pow (by omega), zero_pow (by omega), zero_mul]
    · rw [inv_pow, pow_sub₀ _ h0 (by omega)]
  simp only [map_mul, map_prod, map_pow, eval_C, eval_X, hdet, hpow, Finset.prod_mul_distrib]
  simp only [scaleCol, mul_diagonal, mul_pow, Finset.prod_mul_distrib, hs]
  ring

theorem slotDegree_detClear (a₀ : n) {D : ℕ} {P : MvPolynomial (κ × (n × n)) K}
    (hD : ∀ i, slotDegree i P ≤ D) (i : κ) :
    slotDegree i (detClear a₀ D P) ≤ (Fintype.card n + 1) * D + Fintype.card n := by
  classical
  set N := Fintype.card n
  refine slotDegree_sum fun m hm => ?_
  set e : κ → ℕ := fun j => if j = i then 1 else 0 with he
  have hdet : ∀ j, slotDegree i (slotMat (n := n) (L := K) j).det ≤ N * e j := fun j =>
    slotDegree_det fun a b => slotDegree_X i (j, (a, b))
  have h1 : slotDegree i (∏ j, (slotMat (n := n) (L := K) j).det ^
      (D + 1 - ∑ a, m (j, (a, a₀)))) ≤ ∑ j, (D + 1 - ∑ a, m (j, (a, a₀))) * (N * e j) :=
    slotDegree_prod fun j _ => slotDegree_pow (hdet j) _
  have h2 : slotDegree i (∏ p : κ × (n × n), (X p : MvPolynomial _ K) ^ m p) ≤
      ∑ p : κ × (n × n), m p * (if p.1 = i then 1 else 0) :=
    slotDegree_prod fun p _ => slotDegree_pow (slotDegree_X i p) _
  refine (slotDegree_mul (slotDegree_C i _) (slotDegree_mul h1 h2)).trans ?_
  have h3 : ∑ p : κ × (n × n), m p * (if p.1 = i then 1 else 0) = ∑ j, m (i, j) := by
    rw [Fintype.sum_prod_type]
    simp
  have h4 : ∑ j, (D + 1 - ∑ a, m (j, (a, a₀))) * (N * e j) =
      (D + 1 - ∑ a, m (i, (a, a₀))) * N := by
    simp [he]
  rw [h3, h4]
  have h5 := slotDegree_le_iff.1 (hD i) m hm
  have h6 : (D + 1 - ∑ a, m (i, (a, a₀))) * N ≤ (D + 1) * N :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  nlinarith

end ClearDet

/-- **Corollary 2.10'**. A polynomial on `Mat_N(L)^κ` of degree at most `D` in each slot, nonzero
at some point of `SL_N(L)^κ`, is nonzero at some point of `SL_N(F)^κ` as soon as `(N + 1) D +
N < q`. -/
theorem exists_sl_eval_ne_zero {κ : Type} [Finite κ] {F L : Type} [Field F] [Finite F]
    [Field L] [Algebra F L] (P : MvPolynomial (κ × (n × n)) L) {D : ℕ}
    (hD : ∀ i, slotDegree i P ≤ D)
    (hq : (Fintype.card n + 1) * D + Fintype.card n < Nat.card F)
    (h : ∃ y : κ → SpecialLinearGroup n L,
      eval (fun p => (y p.1 : Matrix n n L) p.2.1 p.2.2) P ≠ 0) :
    ∃ x : κ → SpecialLinearGroup n F,
      eval (fun p => algebraMap F L ((x p.1 : Matrix n n F) p.2.1 p.2.2)) P ≠ 0 := by
  classical
  cases nonempty_fintype κ
  obtain ⟨y, hy⟩ := h
  cases isEmpty_or_nonempty n with
  | inl hn =>
    refine ⟨fun _ => 1, ?_⟩
    convert hy using 3
    funext p
    exact (IsEmpty.false p.2.1).elim
  | inr hn =>
  obtain ⟨a₀⟩ := hn
  set Q := detClear a₀ D P
  have hQ : Q ≠ 0 := by
    intro h0
    have h1 : ∀ i, scaleCol a₀ (y i : Matrix n n L) = y i := fun i =>
      scaleCol_of_det_eq_one a₀ (y i).2
    have := eval_detClear (P := P) a₀ hD fun i => (y i : Matrix n n L)
    have h2 : ∀ i, (y i : Matrix n n L).det = 1 := fun i => (y i).2
    simp only [h1, h2, one_pow, Finset.prod_const_one, one_mul] at this
    rw [show detClear a₀ D P = 0 from h0, map_zero] at this
    exact hy this.symm
  obtain ⟨x, hx⟩ := exists_eval_map_ne_zero (F := F) hQ fun i =>
    (slotDegree_detClear a₀ hD i).trans_lt hq
  set M : κ → Matrix n n L := fun i => (x i).map (algebraMap F L)
  have hx' := hx
  change eval (fun p => M p.1 p.2.1 p.2.2) Q ≠ 0 at hx'
  rw [eval_detClear a₀ hD] at hx'
  have hdet : ∀ i, (x i).det ≠ 0 := fun i h0 => by
    have : (M i).det = 0 := by
      have h2 : (M i).det = algebraMap F L (x i).det := by rw [RingHom.map_det]; rfl
      rw [h2, h0, map_zero]
    exact hx' (by rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [this]; simp), zero_mul])
  refine ⟨fun i => ⟨scaleCol a₀ (x i), det_scaleCol a₀ (hdet i)⟩, ?_⟩
  refine right_ne_zero_of_mul (a := ∏ i, (M i).det ^ (D + 1)) ?_
  convert hx' using 4
  funext p
  change (algebraMap F L) (scaleCol a₀ (x p.1) p.2.1 p.2.2) = _
  rw [← Matrix.map_apply (f := algebraMap F L), map_scaleCol]

end BDH21
