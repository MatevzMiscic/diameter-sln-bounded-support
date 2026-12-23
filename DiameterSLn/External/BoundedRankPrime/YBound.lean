import DiameterSLn.External.BoundedRankPrime.TorusConj
import DiameterSLn.External.BoundedRankPrime.Constants
import DiameterSLn.Paper.Certificate

/-!
# [BDH21] Proposition 5.4: the minor `F` and the non-singularity of `φ_{g⃗}`

BDH: `X̃ = {F = 0}` with all slots variable and the left normalisation `ψ(g⃗, t⃗)_k = t₀ c₁
⋯ c_{k-1} g_k` (`psiTuple`), for which `Dφ_{g⃗}|_{t⃗}(t⃗ · d⃗) = (d₀ + Σ_k Ad_{ψ_k}(d_k))
φ_{g⃗}(t⃗)`. Of BDH's (i)–(vi) only (i), (ii), (iv), (v) are kept; (iii), (vi) and the sets `Ỹ`, `Y`
are not used.

## The argument (as formalised)

Notation: `N = |n|`, `ℓ = N + 1`, `T' = subtorus b a c`, `c_k = g_k t_k g_k⁻¹`,
`φ(t⃗) = t₀ c₁ ⋯ c_ℓ`, `ψ_k = t₀ c₁ ⋯ c_{k-1} g_k`. (In Lean the slots are shifted: `gs k` is
`g_{k+1}`, `ts` has slots `0, …, ℓ`.)

0. *A basis of `𝔱'`.* `𝔱' = b · {diag σ : Σ σ = 0, σ_a = σ_c} · b⁻¹` has the basis
   `D_i = b · diag(e_i - N⁻¹ 𝟙) · b⁻¹`, `i ∈ n \ {a, c}` (`N - 2` elements; uses `N ≠ 0` in
   `L`): `σ = Σ_i (σ_i - σ_a)(e_i - N⁻¹ 𝟙)`, and the coordinates `i` and `a` give independence.

1. *Tangent vectors of `T'^{ℓ+1}`* (`slot_mem_tangentSpace`, `subtorus_tangent`). Composing with
   the slot projections, every slot `u_j` of a tangent vector at `t⃗` is tangent to `T'` at `t_j`.
   For `t ∈ T'`, `b⁻¹ t b = diag s` with `Π s = 1`. The polynomials `(b⁻¹ X b)_{pq}` (`p ≠ q`),
   `(b⁻¹ X b)_{aa} - (b⁻¹ X b)_{cc}` and `Π_i (b⁻¹ X b)_{ii} - 1` vanish on `T'`, so
   `b⁻¹ u b = diag μ` with `μ_a = μ_c` and `Σ_i μ_i / s_i = 0`: `u = d t` with
   `d = b · diag(μ / s) · b⁻¹ ∈ 𝔱'`. Only this inclusion `T_t T' ⊆ 𝔱' t` is needed; it holds over
   every field, since the Zariski tangent space of the point set is cut out by at least these
   equations.

2. *The derivative* (`dMat_phi`). By the Leibniz rule
   `Dφ(u⃗) = u₀ c₁ ⋯ c_ℓ + Σ_k t₀ c₁ ⋯ c_{k-1} (g_k u_k g_k⁻¹) c_{k+1} ⋯ c_ℓ`. With `u_j = d_j t_j`,
   `g_k d_k t_k g_k⁻¹ = (g_k d_k g_k⁻¹) c_k` and `t₀ c₁ ⋯ c_{k-1} = ψ_k g_k⁻¹`, so the `k`-th term
   is `ψ_k d_k ψ_k⁻¹ · φ(t⃗)` and
   `Dφ(u⃗) = (d₀ + Σ_k Ad_{ψ_k} d_k) · φ(t⃗)`.
   Since `φ(t⃗) ∈ SL_N`, `Dφ(u⃗) = 0` forces `d₀ + Σ_k Ad_{ψ_k} d_k = 0`.

3. *The minor* (`Mpoly`, `exists_rows_det_ne_zero`). For `Y ∈ Mat_N^ℓ` let `M(Y)` be the
   `N² × (ℓ+1)(N-2)` matrix of `λ ↦ d₀ + Σ_k Y_k d_k adj(Y_k)`, `d_j = Σ_i λ_{j,i} D_i`. By
   Cor 5.2 there is `y ∈ SL_N(L)^ℓ` for which this map is injective on `𝔱'^{ℓ+1}` (on `SL_N`,
   `adj = inverse`), so `M(y)` has full column rank and some maximal minor `F` (rows `r`) has
   `F(y) ≠ 0`: this is (i). The columns of slot `k` (`N - 2` of them) have entries of degree
   `≤ 1 + (N - 1) = N` in `Y_k` and `0` in the other slots, the columns of `d₀` are constant, so
   `F` has degree `≤ (N - 2) N = toDegF N` in every slot: (v). All slots of `Y` are
   variable.

4. *(ii).* If `F(ψ(g⃗, t⃗)) ≠ 0` then `M(ψ)` is injective. Let `u⃗` be tangent with
   `Dφ(u⃗) = 0`; write `u_j = d_j t_j`, `d_j = Σ_i λ_{j,i} D_i` (steps 0, 1). As `ψ_k ∈ SL_N`,
   step 2 gives `M(ψ) λ = 0`, so `λ = 0`, `d⃗ = 0` and `u⃗ = 0`.

5. *(iv).* `ψ(g⃗, 1⃗)_k = g_k` since all `c_j = g_j g_j⁻¹ = 1`.
-/

namespace BDH21

open BDH BDH.StarAux MvPolynomial Matrix

namespace TorusMinor

section Degree

variable {K κ ι m : Type*} [Field K] [Fintype ι] [Fintype m] [DecidableEq m]

/-- Row-weighted degree bound for a determinant. -/
theorem slotDegree_det_rows {i : κ} {A : Matrix m m (MvPolynomial (κ × ι) K)} {w : m → ℕ}
    (hA : ∀ a b, slotDegree i (A a b) ≤ w a) : slotDegree i A.det ≤ ∑ a, w a := by
  rw [Matrix.det_apply']
  refine slotDegree_sum fun σ _ => ?_
  have h1 : slotDegree i (((σ.sign : ℤ) : MvPolynomial (κ × ι) K)) ≤ 0 := by
    have : (((σ.sign : ℤ) : MvPolynomial (κ × ι) K)) = C ((σ.sign : ℤ) : K) := by simp
    rw [this]
    exact slotDegree_C i _
  refine (slotDegree_mul h1 (slotDegree_prod fun a _ => hA (σ a) a)).trans ?_
  rw [zero_add, Equiv.sum_comp σ w]

/-- Column-weighted degree bound for a determinant. -/
theorem slotDegree_det_cols {i : κ} {A : Matrix m m (MvPolynomial (κ × ι) K)} {w : m → ℕ}
    (hA : ∀ a b, slotDegree i (A a b) ≤ w b) : slotDegree i A.det ≤ ∑ b, w b := by
  rw [← Matrix.det_transpose]
  exact slotDegree_det_rows fun a b => hA b a

/-- The entries of the adjugate have degree `≤ (card m - 1) e`. -/
theorem slotDegree_adjugate {i : κ} {A : Matrix m m (MvPolynomial (κ × ι) K)} {e : ℕ}
    (hA : ∀ a b, slotDegree i (A a b) ≤ e) (p q : m) :
    slotDegree i (adjugate A p q) ≤ (Fintype.card m - 1) * e := by
  rw [adjugate_apply]
  refine (slotDegree_det_rows (w := fun a => if a = q then 0 else e) fun a b => ?_).trans
    (le_of_eq ?_)
  · by_cases ha : a = q
    · subst ha
      simp only [updateRow_self, ite_true]
      by_cases hb : b = p
      · subst hb; simp only [Pi.single_eq_same]; rw [← C_1]; exact slotDegree_C i 1
      · rw [Pi.single_eq_of_ne hb, ← C_0]; exact slotDegree_C i 0
    · simp only [updateRow_ne ha, ha, ite_false]
      exact hA a b
  · rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul,
      Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ]

end Degree

section Differential

variable {L : Type} [Field L] {ι : Type} [Fintype ι]

theorem differential_sub' (f g : MvPolynomial ι L) (p v : ι → L) :
    differential (f - g) p v = differential f p v - differential g p v := by
  simp [differential_apply', sub_mul, Finset.sum_sub_distrib]

theorem differential_prod' {α : Type*} [DecidableEq α] (s : Finset α) (f : α → MvPolynomial ι L)
    (p v : ι → L) :
    differential (∏ a ∈ s, f a) p v =
      ∑ a ∈ s, (∏ b ∈ s.erase a, eval p (f b)) * differential (f a) p v := by
  induction s using Finset.induction_on with
  | empty => simp [differential_apply']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, differential_mul', ih, Finset.sum_insert ha, Finset.erase_insert ha,
      map_prod, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun b hb => ?_
    have hab : a ≠ b := fun h => ha (h ▸ hb)
    rw [Finset.erase_insert_of_ne hab, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    ring

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The entrywise differential of a polynomial matrix. -/
noncomputable def dMat (A : Matrix n n (MvPolynomial ι L)) (x v : ι → L) : Matrix n n L :=
  Matrix.of fun p q => differential (A p q) x v

omit [DecidableEq n] in
theorem dMat_mul (A B : Matrix n n (MvPolynomial ι L)) (x v : ι → L) :
    dMat (A * B) x v = A.map (eval x) * dMat B x v + dMat A x v * B.map (eval x) := by
  ext p q
  simp only [dMat, of_apply, Matrix.mul_apply, differential_sum', differential_mul',
    Matrix.add_apply, Finset.sum_add_distrib, Matrix.map_apply]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [Fintype n] [DecidableEq n] in
theorem dMat_C (M : Matrix n n L) (x v : ι → L) : dMat (M.map C) x v = 0 := by
  ext p q
  simp [dMat, differential_C']

omit [Fintype n] in
theorem dMat_one (x v : ι → L) : dMat (1 : Matrix n n (MvPolynomial ι L)) x v = 0 := by
  rw [← Matrix.map_one C (map_zero C) (map_one C)]
  exact dMat_C 1 x v

omit [Fintype ι] in
theorem map_prod_ofFn {m : ℕ} (A : Fin m → Matrix n n (MvPolynomial ι L)) (x : ι → L) :
    (List.ofFn A).prod.map (eval x) = (List.ofFn fun j => (A j).map (eval x)).prod := by
  have := map_list_prod (eval x).mapMatrix (List.ofFn A)
  rw [List.map_ofFn] at this
  exact this

/-- Leibniz rule for a product of polynomial matrices. -/
theorem dMat_prod_ofFn {m : ℕ} (A : Fin m → Matrix n n (MvPolynomial ι L)) (x v : ι → L) :
    dMat (List.ofFn A).prod x v = ∑ i : Fin m,
      ((List.ofFn fun j => (A j).map (eval x)).take i).prod * dMat (A i) x v *
        ((List.ofFn fun j => (A j).map (eval x)).drop (i + 1)).prod := by
  induction m with
  | zero => simp [dMat_one]
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, dMat_mul, ih, Fin.sum_univ_succ, map_prod_ofFn,
      List.ofFn_succ]
    simp only [Fin.val_zero, List.take_zero, List.prod_nil, Matrix.one_mul, zero_add,
      List.drop_succ_cons, List.drop_zero, Fin.val_succ, List.take_succ_cons, List.prod_cons,
      Finset.mul_sum, Matrix.mul_assoc]
    rw [add_comm]

end Differential

section Tangent

variable {L : Type} [Field L]

/-- A tangent vector to `X^m` has its slots tangent to `X`. -/
theorem slot_mem_tangentSpace {ι : Type} [Fintype ι] {m : ℕ} {V : Set (ι → L)}
    {x v : Fin m × ι → L} (hv : v ∈ tangentSpace (powSet m V) x) (j : Fin m) :
    (fun q => v (j, q)) ∈ tangentSpace V (fun q => x (j, q)) := by
  simp only [tangentSpace, Submodule.mem_iInf, LinearMap.mem_ker] at hv ⊢
  intro f hf
  let c : PolyMap L (Fin m × ι) ι := fun q => X (j, q)
  have hc : ∀ y, c.eval y = fun q => y (j, q) := fun y => by
    funext q; simp [PolyMap.eval, c]
  have hf' : bind₁ c f ∈ vanishingIdeal L (powSet m V) := mem_vanishingIdeal'.2 fun y hy => by
    rw [eval_bind₁', hc]
    exact mem_vanishingIdeal'.1 hf _ (hy j)
  have := hv _ hf'
  rw [differential_bind₁', hc] at this
  simpa [c, differential_X'] using this

variable {n : Type} [Fintype n] [DecidableEq n]

theorem conj_conj_inv {b : Matrix n n L} (hb : IsUnit b) (M : Matrix n n L) :
    b * (b⁻¹ * M * b) * b⁻¹ = M := by
  have hbd : IsUnit b.det := (Matrix.isUnit_iff_isUnit_det b).mp hb
  calc b * (b⁻¹ * M * b) * b⁻¹ = (b * b⁻¹) * M * (b * b⁻¹) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [mul_nonsing_inv _ hbd, Matrix.one_mul, Matrix.mul_one]

/-- A point of the subtorus is `b · diag s · b⁻¹` with `∏ s = 1`. -/
theorem subtorus_diag {b : Matrix n n L} (hb : IsUnit b) {a c : n} {y : n × n → L}
    (hy : y ∈ subtorus b a c) :
    b⁻¹ * toMat y * b = diagonal (fun i => (b⁻¹ * toMat y * b) i i) ∧
      ∏ i, (b⁻¹ * toMat y * b) i i = 1 := by
  obtain ⟨hdet, hoff, -⟩ := hy
  have h1 : b⁻¹ * toMat y * b = diagonal (fun i => (b⁻¹ * toMat y * b) i i) := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · rw [diagonal_apply_ne _ h, hoff i j h]
  refine ⟨h1, ?_⟩
  rw [← det_diagonal, ← h1, det_conj' hb]
  exact hdet

/-- The tangent space of the subtorus at `x` lies in `𝔱' · x`. -/
theorem subtorus_tangent {b : Matrix n n L} (hb : IsUnit b) {a c : n} {x u : n × n → L}
    (hx : x ∈ subtorus b a c) (hu : u ∈ tangentSpace (subtorus b a c) x) :
    ∃ d ∈ subtorusLie b a c, toMat u = d * toMat x := by
  simp only [tangentSpace, Submodule.mem_iInf, LinearMap.mem_ker] at hu
  set P : PolyMap L (n × n) (n × n) := conjPM b⁻¹ b with hP
  have hPe : ∀ y i j, eval y (P (i, j)) = (b⁻¹ * toMat y * b) i j := fun y i j =>
    congrFun (conjPM_eval b⁻¹ b y) (i, j)
  have hPd : ∀ i j, differential (P (i, j)) x u = (b⁻¹ * toMat u * b) i j := fun i j =>
    congrFun (differential_conjPM b⁻¹ b x u) (i, j)
  set s : n → L := fun i => (b⁻¹ * toMat x * b) i i with hs
  set μ := b⁻¹ * toMat u * b with hμ
  obtain ⟨hxd, hxp⟩ := subtorus_diag hb hx
  have hs0 : ∀ i, s i ≠ 0 := fun i h => by
    have := hxp
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h] at this
    exact zero_ne_one this
  -- off-diagonal entries of `μ`
  have hoff : ∀ i j, i ≠ j → μ i j = 0 := fun i j hij => by
    rw [← hPd]
    exact hu _ (mem_vanishingIdeal'.2 fun y hy => by rw [hPe]; exact hy.2.1 i j hij)
  have hμac : μ a a = μ c c := by
    have := hu (P (a, a) - P (c, c)) (mem_vanishingIdeal'.2 fun y hy => by
      rw [map_sub, hPe, hPe, hy.2.2, sub_self])
    rwa [differential_sub', hPd, hPd, sub_eq_zero] at this
  have hsum : ∑ i, (s i)⁻¹ * μ i i = 0 := by
    have := hu ((∏ i, P (i, i)) - 1) (mem_vanishingIdeal'.2 fun y hy => by
      rw [map_sub, map_prod, map_one]
      simp only [hPe]
      rw [(subtorus_diag hb hy).2, sub_self])
    rw [differential_sub', differential_prod', ← C_1, differential_C', sub_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hPd]
    congr 1
    simp only [hPe]
    exact (eq_inv_of_mul_eq_one_right ((Finset.mul_prod_erase _ _ (Finset.mem_univ i)).trans
      hxp)).symm
  refine ⟨b * diagonal (fun i => (s i)⁻¹ * μ i i) * b⁻¹,
    ⟨_, hsum, by simp only [hs]; rw [hx.2.2, hμac], rfl⟩, ?_⟩
  have hμd : μ = diagonal fun i => μ i i := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · rw [diagonal_apply_ne _ h, hoff i j h]
  have hxd' : toMat x = b * diagonal s * b⁻¹ := by
    rw [← hxd]; exact (conj_conj_inv hb _).symm
  calc toMat u = b * μ * b⁻¹ := (conj_conj_inv hb _).symm
    _ = b * (diagonal (fun i => (s i)⁻¹ * μ i i) * diagonal s) * b⁻¹ := by
        rw [diagonal_mul_diagonal, hμd]
        congr 3
        funext i
        rw [diagonal_apply_eq, mul_right_comm, inv_mul_cancel₀ (hs0 i), one_mul]
    _ = _ := by
        rw [hxd']
        have hbd : IsUnit b.det := (Matrix.isUnit_iff_isUnit_det b).mp hb
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc b⁻¹ b, nonsing_inv_mul _ hbd, Matrix.one_mul]

end Tangent

section Basis

variable {L : Type} [Field L] {n : Type} [Fintype n] [DecidableEq n]

/-- The index set `n \ {a, c}` of the basis of `𝔱'`. -/
abbrev Idx (a c : n) := {i : n // i ≠ a ∧ i ≠ c}

/-- `β_i = e_i - N⁻¹ 𝟙`. -/
noncomputable def betaVec (i : n) : n → L := Pi.single i 1 - fun _ => ((Fintype.card n : L))⁻¹

/-- `Σ_i λ_i β_i`. -/
noncomputable def gam {a c : n} (lam : Idx a c → L) : n → L := ∑ i, lam i • betaVec (L := L) i.1

theorem gam_apply {a c : n} (lam : Idx a c → L) (k : n) :
    gam lam k = (if h : k ≠ a ∧ k ≠ c then lam ⟨k, h⟩ else 0) -
      (Fintype.card n : L)⁻¹ * ∑ i, lam i := by
  simp only [gam, Finset.sum_apply, Pi.smul_apply, betaVec, Pi.sub_apply, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨k, h⟩]
      · simp
      · intro j _ hj
        rw [Pi.single_eq_of_ne, mul_zero]
        intro e
        exact hj (Subtype.ext e.symm)
      · simp
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [Pi.single_eq_of_ne, mul_zero]
      intro e
      exact h (e ▸ i.2)
  · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem sum_betaVec (hchar : (Fintype.card n : L) ≠ 0) (i : n) : ∑ k, betaVec (L := L) i k = 0 := by
  simp only [betaVec, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single',
    Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_inv_cancel₀ hchar, sub_self]

theorem gam_sum (hchar : (Fintype.card n : L) ≠ 0) {a c : n} (lam : Idx a c → L) :
    ∑ k, gam lam k = 0 := by
  simp only [gam, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.mul_sum, sum_betaVec hchar, mul_zero]

theorem gam_ac {a c : n} (lam : Idx a c → L) : gam lam a = gam lam c := by
  rw [gam_apply, gam_apply, dite_eq_right (fun h => h.1 rfl), dite_eq_right (fun h => h.2 rfl)]

theorem gam_span (hchar : (Fintype.card n : L) ≠ 0) {a c : n} {σ : n → L} (hs : ∑ i, σ i = 0)
    (hac : σ a = σ c) : gam (a := a) (c := c) (fun i => σ i - σ a) = σ := by
  have hsub : ∑ i : Idx a c, (σ i - σ a) = -((Fintype.card n : L) * σ a) := by
    have := Fintype.sum_subtype_add_sum_subtype (fun k => k ≠ a ∧ k ≠ c) (fun k => σ k - σ a)
    rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun k : {k // ¬(k ≠ a ∧ k ≠ c)} =>
      σ k - σ a) fun k _ => ?_, add_zero] at this
    · rw [this, Finset.sum_sub_distrib, hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        zero_sub]
    · have := k.2
      by_cases h : (k : n) = a
      · rw [h, sub_self]
      · have : (k : n) = c := by tauto
        rw [this, hac, sub_self]
  funext k
  rw [gam_apply, hsub, mul_neg, ← mul_assoc, inv_mul_cancel₀ hchar, one_mul, sub_neg_eq_add]
  split_ifs with h
  · ring
  · by_cases hk : k = a
    · rw [hk, zero_add]
    · have : k = c := by tauto
      rw [this, zero_add, hac]

theorem gam_indep (hchar : (Fintype.card n : L) ≠ 0) {a c : n} {lam : Idx a c → L}
    (h : gam lam = 0) : lam = 0 := by
  have hs : ∑ i, lam i = 0 := by
    have := congrFun h a
    rw [gam_apply, dite_eq_right (fun h => h.1 rfl), zero_sub, Pi.zero_apply, neg_eq_zero,
      mul_eq_zero] at this
    exact this.resolve_left (inv_ne_zero hchar)
  funext i
  have := congrFun h i
  rw [gam_apply, dite_eq_left i.2, hs, mul_zero, sub_zero] at this
  exact this

/-- The basis `b · diag β_i · b⁻¹` of `𝔱'`. -/
noncomputable def Dbas (b : Matrix n n L) (i : n) : Matrix n n L :=
  b * diagonal (betaVec i) * b⁻¹

theorem sum_Dbas (b : Matrix n n L) {a c : n} (lam : Idx a c → L) :
    ∑ i, lam i • Dbas b i.1 = b * diagonal (gam lam) * b⁻¹ := by
  have hd : diagonal (gam lam) = ∑ i, lam i • diagonal (betaVec (L := L) i.1) := by
    simp only [gam, ← diagonal_smul]
    exact map_sum (diagonalAddMonoidHom n L) _ _
  rw [hd, Finset.mul_sum, Finset.sum_mul]
  simp only [Dbas, Matrix.mul_smul, Matrix.smul_mul]

theorem sum_Dbas_mem (hchar : (Fintype.card n : L) ≠ 0) (b : Matrix n n L) {a c : n}
    (lam : Idx a c → L) : ∑ i, lam i • Dbas b i.1 ∈ subtorusLie b a c :=
  ⟨gam lam, gam_sum hchar lam, gam_ac lam, sum_Dbas b lam⟩

theorem exists_sum_Dbas (hchar : (Fintype.card n : L) ≠ 0) {b : Matrix n n L} {a c : n}
    {d : Matrix n n L} (hd : d ∈ subtorusLie b a c) :
    ∃ lam : Idx a c → L, d = ∑ i, lam i • Dbas b i.1 := by
  obtain ⟨σ, hs, hac, rfl⟩ := hd
  exact ⟨fun i => σ i - σ a, by rw [sum_Dbas, gam_span hchar hs hac]⟩

theorem sum_Dbas_eq_zero (hchar : (Fintype.card n : L) ≠ 0) {b : Matrix n n L} (hb : IsUnit b)
    {a c : n} {lam : Idx a c → L} (h : ∑ i, lam i • Dbas b i.1 = 0) : lam = 0 := by
  rw [sum_Dbas] at h
  refine gam_indep hchar (diagonal_injective ?_)
  have hbd : IsUnit b.det := (Matrix.isUnit_iff_isUnit_det b).mp hb
  calc diagonal (gam lam) = b⁻¹ * (b * diagonal (gam lam) * b⁻¹) * b := by
        simp only [← Matrix.mul_assoc, nonsing_inv_mul _ hbd, Matrix.one_mul]
        rw [Matrix.mul_assoc, nonsing_inv_mul _ hbd, Matrix.mul_one]
    _ = diagonal 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]; exact diagonal_zero.symm

end Basis

section Minor

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Column `j` of the map `d⃗ ↦ d₀ + Σ_k Y_k d_{k+1} adj(Y_k)`. -/
noncomputable def colMat {R : Type*} [CommRing R] (Y : Fin (Fintype.card n + 1) → Matrix n n R)
    (D : Matrix n n R) (j : Fin (Fintype.card n + 2)) : Matrix n n R :=
  Fin.cases D (fun k => Y k * D * adjugate (Y k)) j

theorem colMat_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (Y : Fin (Fintype.card n + 1) → Matrix n n R) (D : Matrix n n R)
    (j : Fin (Fintype.card n + 2)) :
    (colMat Y D j).map f = colMat (fun k => (Y k).map f) (D.map f) j := by
  cases j using Fin.cases with
  | zero => rfl
  | succ k =>
    simp only [colMat, Fin.cases_succ, Matrix.map_mul]
    have := RingHom.map_adjugate f (Y k)
    simp only [RingHom.mapMatrix_apply] at this
    rw [this]

theorem sum_colMat {R : Type*} [CommRing R] (Y : Fin (Fintype.card n + 1) → Matrix n n R)
    (d : Fin (Fintype.card n + 2) → Matrix n n R) :
    ∑ j, colMat Y (d j) j = d 0 + ∑ k, Y k * d k.succ * adjugate (Y k) := by
  rw [Fin.sum_univ_succ]
  rfl

variable {L : Type} [Field L]

theorem colMat_sum {ι : Type*} [Fintype ι] (Y : Fin (Fintype.card n + 1) → Matrix n n L)
    (lam : ι → L) (B : ι → Matrix n n L) (j : Fin (Fintype.card n + 2)) :
    colMat Y (∑ i, lam i • B i) j = ∑ i, lam i • colMat Y (B i) j := by
  cases j using Fin.cases with
  | zero => rfl
  | succ k =>
    simp only [colMat, Fin.cases_succ, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul]

/-- The matrix of `λ ↦ Σ_j colMat Y (Σ_i λ_{j,i} B_i) j`, rows `n × n`. -/
noncomputable def Mmat {R : Type*} [CommRing R] {ι : Type*}
    (Y : Fin (Fintype.card n + 1) → Matrix n n R) (B : ι → Matrix n n R) :
    Matrix (n × n) (Fin (Fintype.card n + 2) × ι) R :=
  Matrix.of fun pq ji => colMat Y (B ji.2) ji.1 pq.1 pq.2

theorem Mmat_mulVec {ι : Type*} [Fintype ι] (Y : Fin (Fintype.card n + 1) → Matrix n n L)
    (B : ι → Matrix n n L) (lam : Fin (Fintype.card n + 2) × ι → L) :
    Mmat Y B *ᵥ lam = matPt (∑ j, colMat Y (∑ i, lam (j, i) • B i) j) := by
  funext pq
  simp only [mulVec, dotProduct, Mmat, of_apply, Fintype.sum_prod_type, colMat_sum, matPt,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- A matrix with injective `mulVec` has an invertible square submatrix on some rows. -/
theorem exists_rows_det_ne_zero {σ κ : Type} [Finite σ] [Fintype κ] [DecidableEq κ]
    (M : Matrix σ κ L) (hM : ∀ v, M *ᵥ v = 0 → v = 0) :
    ∃ r : κ → σ, (M.submatrix r id).det ≠ 0 := by
  obtain ⟨κ₁, f, hf, hsp, hli⟩ := exists_linearIndependent' L M.row
  have : Finite κ₁ := Finite.of_injective f hf
  have := Fintype.ofFinite κ₁
  have hker : LinearMap.ker M.mulVecLin = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun v hv => hM v hv
  have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [hker, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card] at h1
  have hrank : M.rank = Fintype.card κ := h1
  rw [M.rank_eq_finrank_span_row, ← hsp, finrank_span_eq_card hli] at hrank
  let e : κ ≃ κ₁ := (Fintype.equivOfCardEq hrank).symm
  refine ⟨f ∘ e, fun h0 => ?_⟩
  have hli' : LinearIndependent L (M.submatrix (f ∘ e) id).row :=
    hli.comp e e.injective
  have hu := (Matrix.linearIndependent_rows_iff_isUnit).1 hli'
  rw [Matrix.isUnit_iff_isUnit_det, h0] at hu
  exact not_isUnit_zero hu

end Minor

section Phi

variable {n : Type} [Fintype n] [DecidableEq n] {L : Type} [Field L]

omit [Fintype n] [DecidableEq n] in
theorem map_slotMat {κ : Type} (j : κ) (x : κ × (n × n) → L) :
    (slotMat (n := n) (L := L) j).map (eval x) = toMat fun q => x (j, q) := by
  ext p q; simp [slotMat, toMat]

omit [DecidableEq n] in
theorem dMat_slotMat {κ : Type} [Fintype κ] (j : κ) (x v : κ × (n × n) → L) :
    dMat (slotMat (n := n) (L := L) j) x v = toMat fun q => v (j, q) := by
  ext p q; simp [dMat, slotMat, toMat, differential_X']

omit [Fintype n] [DecidableEq n] in
theorem map_C_eval {ι : Type} (M : Matrix n n L) (x : ι → L) : (M.map C).map (eval x) = M := by
  ext p q; simp

theorem det_list_prod_eq_one (l : List (Matrix n n L)) (h : ∀ x ∈ l, x.det = 1) :
    l.prod.det = 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.prod_cons, det_mul, h x List.mem_cons_self,
      ih fun y hy => h y (List.mem_cons_of_mem x hy), one_mul]

/-- A ring identity: the `k`-th term of the derivative of `φ_{g⃗}`. -/
theorem term_eq {R : Type*} [Ring R] {t0 Q g gi c D d t A : R} (hc : c = g * t * gi)
    (hggi : g * gi = 1) (hgig : gi * g = 1) (hA : A * (t0 * Q * g) = 1) :
    t0 * (Q * (g * (d * t) * gi) * D) = t0 * Q * g * d * A * (t0 * (Q * c * D)) := by
  have e1 : t0 * (Q * c * D) = t0 * Q * g * (gi * c * D) := by
    rw [show t0 * Q * g * (gi * c * D) = t0 * Q * (g * gi) * c * D by simp only [mul_assoc],
      hggi, mul_one]
    simp only [mul_assoc]
  rw [e1, show t0 * Q * g * d * A * (t0 * Q * g * (gi * c * D)) =
    t0 * Q * g * d * (A * (t0 * Q * g)) * (gi * c * D) by simp only [mul_assoc], hA, mul_one, hc,
    show gi * (g * t * gi) * D = (gi * g) * t * gi * D by simp only [mul_assoc], hgig, one_mul]
  simp only [mul_assoc]

/-- **The derivative of `φ_{g⃗}`** at `t⃗` in a direction `(d_j t_j)_j`:
`Dφ = (d₀ + Σ_k Ad_{ψ_k} d_{k+1}) · φ(t⃗)` with `ψ = psiTuple g⃗ t⃗`. -/
theorem dMat_phi (gs : Fin (Fintype.card n + 1) → Matrix n n L) (hg : ∀ k, (gs k).det = 1)
    (ts v : Fin (Fintype.card n + 2) × (n × n) → L)
    (ht : ∀ j, (toMat fun q => ts (j, q)).det = 1) (d : Fin (Fintype.card n + 2) → Matrix n n L)
    (hU : ∀ j, (toMat fun q => v (j, q)) = d j * toMat fun q => ts (j, q)) :
    dMat (slotMat 0 * (List.ofFn fun k => conjFactor gs k).prod) ts v =
      (d 0 + ∑ k, psiTuple gs (fun j => toMat fun q => ts (j, q)) k * d k.succ *
        adjugate (psiTuple gs (fun j => toMat fun q => ts (j, q)) k)) *
      (toMat (fun q => ts (0, q)) * (List.ofFn fun j => gs j * (toMat fun q => ts (j.succ, q)) *
        (gs j)⁻¹).prod) := by
  set t : Fin (Fintype.card n + 2) → Matrix n n L := fun j => toMat fun q => ts (j, q) with htdef
  have hgu : ∀ k, IsUnit (gs k).det := fun k => by rw [hg k]; exact isUnit_one
  have hcf : ∀ k, (conjFactor gs k).map (eval ts) = gs k * t k.succ * (gs k)⁻¹ := fun k => by
    simp only [conjFactor, Matrix.map_mul, map_C_eval, map_slotMat, htdef]
  have hdcf : ∀ k, dMat (conjFactor gs k) ts v = gs k * (d k.succ * t k.succ) * (gs k)⁻¹ :=
    fun k => by
      simp only [conjFactor, dMat_mul, dMat_C, dMat_slotMat, Matrix.map_mul, map_C_eval,
        Matrix.mul_zero, add_zero, zero_add, Matrix.zero_mul, hU, htdef]
  set c : Fin (Fintype.card n + 1) → Matrix n n L := fun k => gs k * t k.succ * (gs k)⁻¹ with hc
  have hcdet : ∀ k, (c k).det = 1 := fun k => by
    change (gs k * t k.succ * (gs k)⁻¹).det = 1
    rw [det_mul, det_mul, det_nonsing_inv, hg k, Ring.inverse_one, ht k.succ, mul_one, mul_one]
  rw [dMat_mul, dMat_prod_ofFn, map_slotMat, map_prod_ofFn, dMat_slotMat, hU 0]
  simp only [hcf, hdcf]
  change t 0 * ∑ k : Fin (Fintype.card n + 1), ((List.ofFn c).take k).prod *
        (gs k * (d k.succ * t k.succ) * (gs k)⁻¹) * ((List.ofFn c).drop (k + 1)).prod +
      d 0 * t 0 * (List.ofFn c).prod =
    (d 0 + ∑ k, psiTuple gs t k * d k.succ * adjugate (psiTuple gs t k)) *
      (t 0 * (List.ofFn c).prod)
  rw [add_comm, Matrix.add_mul, Matrix.mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hlen : (k : ℕ) < (List.ofFn c).length := by rw [List.length_ofFn]; exact k.2
  have hsplit : (List.ofFn c).prod =
      ((List.ofFn c).take k).prod * c k * ((List.ofFn c).drop (k + 1)).prod := by
    rw [← List.prod_take_mul_prod_drop (List.ofFn c) k, List.drop_eq_getElem_cons hlen,
      List.prod_cons, List.getElem_ofFn, Fin.eta, ← Matrix.mul_assoc]
  have hpsi : psiTuple gs t k = t 0 * ((List.ofFn c).take k).prod * gs k := rfl
  have hpdet : (psiTuple gs t k).det = 1 := by
    rw [hpsi, det_mul, det_mul, ht, hg, det_list_prod_eq_one _ fun x hx => ?_, one_mul, one_mul]
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_take hx)
    exact hcdet j
  rw [hsplit, hpsi]
  refine term_eq rfl (mul_nonsing_inv _ (hgu k)) (nonsing_inv_mul _ (hgu k)) ?_
  rw [← hpsi, adjugate_mul, hpdet, one_smul]

end Phi

section Main

variable {n : Type} [Fintype n] [DecidableEq n] {L : Type} [Field L]

/-- The polynomial matrix of the minor: `Mmat` at the generic tuple, with the basis of `𝔱'`. -/
noncomputable def Mpoly (b : Matrix n n L) (a c : n) :
    Matrix (n × n) (Fin (Fintype.card n + 2) × Idx a c)
      (MvPolynomial (Fin (Fintype.card n + 1) × (n × n)) L) :=
  Mmat (fun k => slotMat (n := n) (L := L) k) fun i : Idx a c => (Dbas b i.1).map C

theorem Mpoly_eval (b : Matrix n n L) (a c : n) (y : Fin (Fintype.card n + 1) × (n × n) → L) :
    (Mpoly b a c).map (eval y) =
      Mmat (fun k => toMat fun q => y (k, q)) fun i : Idx a c => Dbas b i.1 := by
  ext pq ji
  have := congrFun₂ (colMat_map (eval y) (fun k => slotMat (n := n) (L := L) k)
    ((Dbas b ji.2.1).map C) ji.1) pq.1 pq.2
  simp only [map_slotMat, map_C_eval, Matrix.map_apply] at this
  exact this

theorem card_Idx_le (a c : n) (hac : a ≠ c) : Fintype.card (Idx a c) ≤ Fintype.card n - 2 := by
  rw [Fintype.card_subtype]
  have hsub : Finset.univ.filter (fun i : n => i ≠ a ∧ i ≠ c) ⊆ (Finset.univ.erase a).erase c :=
    fun i hi => by
      simp only [Finset.mem_filter] at hi
      simp [hi.2.1, hi.2.2]
  refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
  rw [Finset.card_erase_of_mem (by simp [Ne.symm hac]), Finset.card_erase_of_mem (by simp),
    Finset.card_univ]
  omega

theorem slotDegree_Mpoly (b : Matrix n n L) (a c : n) (k : Fin (Fintype.card n + 1))
    (pq : n × n) (ji : Fin (Fintype.card n + 2) × Idx a c) :
    slotDegree k (Mpoly b a c pq ji) ≤ if ji.1 = k.succ then Fintype.card n else 0 := by
  obtain ⟨j, i⟩ := ji
  cases j using Fin.cases with
  | zero =>
    simp only [Mpoly, Mmat, of_apply, colMat, Fin.cases_zero, Matrix.map_apply]
    exact (slotDegree_C k _).trans (Nat.zero_le _)
  | succ k' =>
    simp only [Mpoly, Mmat, of_apply, colMat, Fin.cases_succ, (Fin.succ_injective _).eq_iff]
    have hX : ∀ p q, slotDegree k (slotMat (n := n) (L := L) k' p q) ≤
        if k' = k then 1 else 0 := fun p q => slotDegree_X k (k', p, q)
    have hC : ∀ p q, slotDegree k (((Dbas b i.1).map C : Matrix n n
        (MvPolynomial (Fin (Fintype.card n + 1) × (n × n)) L)) p q) ≤ 0 := fun p q =>
      slotDegree_C k _
    have h := slotDegree_matrix_mul (slotDegree_matrix_mul hX hC) (slotDegree_adjugate hX)
      pq.1 pq.2
    refine h.trans (le_of_eq ?_)
    split_ifs with hk
    · have : 1 ≤ Fintype.card n := by
        have := Fintype.card_pos_iff.2 ⟨pq.1⟩; omega
      omega
    · simp

end Main

end TorusMinor

open TorusMinor

variable {n : Type} [Fintype n] [DecidableEq n] {L : Type} [Field L]

/-- **Proposition 5.4** (BDH). For `N ≠ 0` in `L`, `b` invertible, `a ≠ c` and `T' = subtorus b a
c`, there is `F` on `Mat_N^{N+1}` with (v) slot degrees `≤ N (N - 2)`; (i) `F` does not vanish
on `SL_N(L)^{N+1}`; (ii) for `g⃗ ∈ SL_N(L)^{N+1}` and `t⃗ ∈ T'^{N+2}`, `F(ψ(g⃗, t⃗)) ≠ 0`
implies that `φ_{g⃗}` has non-singular derivative at `t⃗` on `T'^{N+2}`; (iv) `ψ(g⃗, 1⃗) =
g⃗`. -/
theorem exists_torus_minor (hchar : (Fintype.card n : L) ≠ 0) {b : Matrix n n L}
    (hb : IsUnit b) {a c : n} (hac : a ≠ c) :
    ∃ F : MvPolynomial (Fin (Fintype.card n + 1) × (n × n)) L,
      (∀ i, slotDegree i F ≤ toDegF (Fintype.card n)) ∧
      (∃ y : Fin (Fintype.card n + 1) → SpecialLinearGroup n L,
        eval (fun p => (y p.1 : Matrix n n L) p.2.1 p.2.2) F ≠ 0) ∧
      (∀ (gs : Fin (Fintype.card n + 1) → SpecialLinearGroup n L)
        (ts : Fin (Fintype.card n + 2) × (n × n) → L),
        ts ∈ powSet (Fintype.card n + 2) (subtorus b a c) →
        eval (fun p => psiTuple (fun k => (gs k : Matrix n n L))
          (fun j => toMat fun q => ts (j, q)) p.1 p.2.1 p.2.2) F ≠ 0 →
        IsNonsingAt (powSet (Fintype.card n + 2) (subtorus b a c))
          (phiMap fun k => (gs k : Matrix n n L)) ts) ∧
      ∀ gs : Fin (Fintype.card n + 1) → SpecialLinearGroup n L,
        psiTuple (fun k => (gs k : Matrix n n L)) (fun _ => 1) =
          fun k => (gs k : Matrix n n L) := by
  set B : Idx a c → Matrix n n L := fun i => Dbas b i.1 with hB
  -- injectivity of `λ ↦ M(Y) λ` from injectivity on `𝔱'^{N+2}`
  have hinj : ∀ Y : Fin (Fintype.card n + 1) → Matrix n n L,
      (∀ d : Fin (Fintype.card n + 2) → Matrix n n L, (∀ j, d j ∈ subtorusLie b a c) →
        d 0 + ∑ k, Y k * d k.succ * adjugate (Y k) = 0 → d = 0) →
      ∀ lam, Mmat Y B *ᵥ lam = 0 → lam = 0 := by
    intro Y hY lam h
    rw [Mmat_mulVec, sum_colMat] at h
    have h0 := hY (fun j => ∑ i, lam (j, i) • B i) (fun j => sum_Dbas_mem hchar b _)
      (matPt_injective (h.trans (by funext; rfl)))
    funext ⟨j, i⟩
    have := sum_Dbas_eq_zero hchar hb (lam := fun i => lam (j, i)) (congrFun h0 j)
    exact congrFun this i
  -- the point of Cor 5.2 and the rows of the minor
  obtain ⟨y₀, hy₀⟩ := exists_transverse_conj hchar hb hac
  have hinj₀ := hinj (fun k => (y₀ k : Matrix n n L)) fun d hd h => by
    refine hy₀ d hd ?_
    simpa only [Matrix.SpecialLinearGroup.coe_inv] using h
  obtain ⟨r, hr⟩ := exists_rows_det_ne_zero _ hinj₀
  have hFeval : ∀ y : Fin (Fintype.card n + 1) × (n × n) → L,
      eval y ((Mpoly b a c).submatrix r id).det =
        ((Mmat (fun k => toMat fun q => y (k, q)) B).submatrix r id).det := fun y => by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, Mpoly_eval]
  refine ⟨((Mpoly b a c).submatrix r id).det, fun k => ?_, ⟨y₀, ?_⟩, ?_, ?_⟩
  · -- (v) slot degrees
    refine (slotDegree_det_cols (w := fun ji => if ji.1 = k.succ then Fintype.card n else 0)
      fun α β => slotDegree_Mpoly b a c k _ _).trans ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, toDegF]
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (card_Idx_le a c hac)
  · -- (i) `F` does not vanish at `y₀`
    rw [hFeval]
    exact hr
  · -- (ii) non-singularity
    intro gs ts hts hF v hv hd
    have hg : ∀ k, (gs k : Matrix n n L).det = 1 := fun k => (gs k).2
    have ht : ∀ j, (toMat fun q => ts (j, q)).det = 1 := fun j => (hts j).1
    choose d hdmem hU using fun j =>
      subtorus_tangent hb (hts j) (slot_mem_tangentSpace hv j)
    choose lam hlam using fun j => exists_sum_Dbas hchar (hdmem j)
    set ψ := psiTuple (fun k => (gs k : Matrix n n L)) (fun j => toMat fun q => ts (j, q))
    have hD := dMat_phi (fun k => (gs k : Matrix n n L)) hg ts v ht d hU
    have hD0 : dMat (slotMat 0 * (List.ofFn fun k =>
        conjFactor (fun k => (gs k : Matrix n n L)) k).prod) ts v = 0 := by
      ext p q
      exact hd (p, q)
    rw [hD0] at hD
    have key : ∀ S P : Matrix n n L, P.det = 1 → 0 = S * P → S = 0 := fun S P hP h => by
      have : 0 * adjugate P = S * P * adjugate P := congrArg (· * adjugate P) h
      rwa [Matrix.zero_mul, Matrix.mul_assoc, mul_adjugate, hP, one_smul, Matrix.mul_one,
        eq_comm] at this
    have hS := key _ _ ?_ hD
    swap
    · rw [det_mul, ht, one_mul]
      refine det_list_prod_eq_one _ fun x hx => ?_
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
      rw [det_mul, det_mul, det_nonsing_inv, hg j, Ring.inverse_one, ht j.succ, mul_one, mul_one]
    have hlam0 : (fun ji : Fin (Fintype.card n + 2) × Idx a c => lam ji.1 ji.2) = 0 := by
      have hM : Mmat ψ B *ᵥ (fun ji => lam ji.1 ji.2) = 0 := by
        rw [Mmat_mulVec, sum_colMat]
        simp only [hB, ← hlam]
        exact (congrArg matPt hS).trans rfl
      rw [hFeval] at hF
      refine eq_zero_of_mulVec_eq_zero hF ?_
      funext α
      exact congrFun hM (r α)
    have hd0 : ∀ j, d j = 0 := fun j => by
      rw [hlam j]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [show lam j i = 0 from congrFun hlam0 (j, i), zero_smul]
    funext ⟨j, q⟩
    have := congrFun₂ (hU j) q.1 q.2
    rw [hd0 j, Matrix.zero_mul] at this
    exact this
  · -- (iv) `ψ(g⃗, 1) = g⃗`
    intro gs
    funext k
    have hgu : IsUnit (gs k : Matrix n n L).det := by rw [(gs k).2]; exact isUnit_one
    simp only [psiTuple, Matrix.one_mul]
    rw [List.prod_eq_one fun x hx => ?_, Matrix.one_mul]
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_take hx)
    have hgj : IsUnit (gs j : Matrix n n L).det := by rw [(gs j).2]; exact isUnit_one
    rw [Matrix.mul_one, mul_nonsing_inv _ hgj]

end BDH21
