import DiameterSLn.External.BoundedRankPrime.ClVar
import DiameterSLn.External.BoundedRankPrime.Constants

/-!
# [BDH21] helper H6: isolated points of a fibre of `f` (BDH (4.2))

BDH: the fibre `V^ℓ ∩ f⁻¹(y⃗)` is isomorphic (projection to the first slot) to `W(y⃗) = {v ∈ SL_N :
χ_{v y₁⋯y_k} = χ_g, 0 ≤ k ≤ N}`, of degree `≤ ((N-1)!)^{N+1} · N` (Bézout); isolated points number
at most the degree.

Proof. Write `P_k = y₁ ⋯ y_k` and `e(w) = (w P₀, …, w P_N)`. On the fibre `Φ`, `v_{k+1} = v_k y_k`
(`v_k ∈ SL_N`, `adj = inv`), so `v_k = v₁ P_k` and `x = e(x₁)`. If `Φ ≠ ∅`, `det P_k = 1` and
`e` maps `W = {w : c₀(χ_w) = c₀(χ_g), c_j(χ_{w P_k}) = c_j(χ_g), 1 ≤ j ≤ N - 1}` into `Φ`
(`det w = 1` from `c₀`; `c₀(χ_{wP_k})` and `c_N` are then automatic). For an isolated `x ∈ Φ`,
`{x₁}` is a component of `W`: an irreducible `D ∋ x₁` in `W` gives the irreducible `zcl(e(D)) ∋ x`
in `Φ`, inside a component through `x`, which is finite; `e` is injective, so `D` is finite, a
point. The points `w` with `{w}` a component of `W` number `≤ deg W` (as in Lemma 5.3), and
`deg W ≤ N · ((N-1)!)^{N+1}` by Bézout with the `1 + (N+1)(N-1)` hypersurfaces
(degrees `N` and `N - j`).
-/

namespace BDH21

open BDH MvPolynomial Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {L : Type} [Field L]

/-! ### Auxiliary polynomials -/

/-- The entries of `X · P` (`X` the generic matrix), linear forms. -/
private noncomputable def fc_lin (P : Matrix n n L) : n × n → MvPolynomial (n × n) L :=
  fun p => ∑ c, X (p.1, c) * MvPolynomial.C (P c p.2)

/-- `c_j(χ_{X P}) - c_j(χ)`. -/
private noncomputable def fc_q (P : Matrix n n L) (χ : Polynomial L) (j : ℕ) :
    MvPolynomial (n × n) L :=
  eval₂ MvPolynomial.C (fc_lin P) ((charpoly.univ L n).coeff j) - MvPolynomial.C (χ.coeff j)

omit [DecidableEq n] in
private theorem fc_eval_lin (P : Matrix n n L) (w : n × n → L) :
    (fun p => eval w (fc_lin P p)) = matPt (toMat w * P) := by
  ext p
  simp [fc_lin, matPt, toMat, Matrix.mul_apply]

private theorem fc_eval_q (P : Matrix n n L) (χ : Polynomial L) (j : ℕ) (w : n × n → L) :
    eval w (fc_q P χ j) = (toMat w * P).charpoly.coeff j - χ.coeff j := by
  rw [fc_q, map_sub, eval_C]
  congr 1
  have h1 : eval w (eval₂ MvPolynomial.C (fc_lin P) ((charpoly.univ L n).coeff j)) =
      eval (fun p => eval w (fc_lin P p)) ((charpoly.univ L n).coeff j) := by
    rw [eval₂_comp_left]
    have hc : (eval w).comp (MvPolynomial.C : L →+* MvPolynomial (n × n) L) = RingHom.id L :=
      RingHom.ext fun r => eval_C r
    rw [hc]
    rfl
  rw [h1, fc_eval_lin]
  have h2 := charpoly.univ_coeff_eval₂Hom n (RingHom.id L) (matPt (toMat w * P)) j
  rw [coe_eval₂Hom] at h2
  rw [show eval (matPt (toMat w * P)) = eval₂ (RingHom.id L) (matPt (toMat w * P)) from rfl, h2]
  congr 2

private theorem fc_totalDegree_q (P : Matrix n n L) (χ : Polynomial L) {j : ℕ}
    (hj : j < Fintype.card n) :
    max 1 (fc_q P χ j).totalDegree ≤ Fintype.card n - j := by
  refine max_le (by omega) ?_
  refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
  have hhom := (charpoly.univ_coeff_isHomogeneous L n j (Fintype.card n - j) (by omega)).eval₂
    MvPolynomial.C (fc_lin P) (fun r => isHomogeneous_C _ r) (n := 1) fun p =>
      IsHomogeneous.sum _ _ _ fun c _ => by
        simpa using (isHomogeneous_X L (p.1, c)).mul (isHomogeneous_C (n × n) (P c p.2))
  simpa using hhom.totalDegree_le

/-- Iterated Bézout with hypersurfaces. -/
private theorem fc_varietyDegree_iInter_le (hD : DegreeHypersurfaceThm) [IsAlgClosed L]
    {ι : Type} [Fintype ι] {α : Type} (s : Finset α) (p : α → MvPolynomial ι L) :
    IsZariskiClosed (⋂ a ∈ s, zeroSet (p a)) ∧
      varietyDegree (⋂ a ∈ s, zeroSet (p a)) ≤
        ((∏ a ∈ s, max 1 (p a).totalDegree : ℕ) : ℕ∞) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ, Finset.prod_empty,
      Nat.cast_one]
    exact ⟨isZariskiClosed_univ, varietyDegree_univ.le⟩
  | insert b s hb ih =>
    have heq : (⋂ a ∈ insert b s, zeroSet (p a)) = (⋂ a ∈ s, zeroSet (p a)) ∩ zeroSet (p b) := by
      rw [Finset.set_biInter_insert, Set.inter_comm]
    rw [heq, Finset.prod_insert hb]
    refine ⟨isZariskiClosed_inter ih.1 (isZariskiClosed_zeroSet _), ?_⟩
    refine (hD L ι _ (p b) ih.1).trans ?_
    rw [Nat.cast_mul, mul_comm ((max 1 (p b).totalDegree : ℕ) : ℕ∞)]
    exact mul_le_mul_left ih.2 _

private theorem fc_prod_le_factorial (M : ℕ) (f : ℕ → ℕ) (hf : ∀ k < M, f k ≤ M - k) :
    ∏ k ∈ Finset.range M, f k ≤ M.factorial := by
  calc ∏ k ∈ Finset.range M, f k ≤ ∏ k ∈ Finset.range M, (M - k) :=
        Finset.prod_le_prod fun k hk => hf k (Finset.mem_range.1 hk)
    _ = M.factorial := by
      rw [← Finset.prod_range_add_one_eq_factorial, ← Finset.prod_range_reflect]
      refine Finset.prod_congr rfl fun k hk => ?_
      have := Finset.mem_range.1 hk
      omega

/-- Equal determinants and equal coefficients `1, …, N - 1` give equal characteristic
polynomials. -/
private theorem fc_charpoly_eq {M G : Matrix n n L} (hdet : M.det = G.det)
    (hc : ∀ j, 1 ≤ j → j < Fintype.card n → M.charpoly.coeff j = G.charpoly.coeff j) :
    M.charpoly = G.charpoly := by
  ext j
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [det_eq_sign_charpoly_coeff, det_eq_sign_charpoly_coeff G] at hdet
    exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hdet
  rcases lt_trichotomy j (Fintype.card n) with hk | rfl | hk
  · exact hc j hj0 hk
  · have h1 := (charpoly_monic M).coeff_natDegree
    have h2 := (charpoly_monic G).coeff_natDegree
    rw [charpoly_natDegree_eq_dim] at h1 h2
    rw [h1, h2]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rwa [charpoly_natDegree_eq_dim]),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rwa [charpoly_natDegree_eq_dim])]

/-! ### The fibre and `W` -/

/-- Slot `i` of a point of `𝔸^{s × (n × n)}`, as a matrix. -/
private def fc_slot {s : ℕ} (x : Fin s × (n × n) → L) (i : Fin s) : Matrix n n L :=
  toMat fun p => x (i, p)

/-- `P_k = y₁ ⋯ y_k` (`P_k = P_N` for `k > N`). -/
private def fc_P (y : Fin (Fintype.card n) × (n × n) → L) : ℕ → Matrix n n L
  | 0 => 1
  | k + 1 => fc_P y k * if h : k < Fintype.card n then fc_slot y ⟨k, h⟩ else 1

/-- `e(w) = (w P₀, …, w P_N)` as a polynomial map. -/
private noncomputable def fc_E (y : Fin (Fintype.card n) × (n × n) → L) :
    PolyMap L (n × n) (Fin (Fintype.card n + 1) × (n × n)) :=
  fun p => fc_lin (fc_P y p.1) p.2

private theorem fc_slot_E (y : Fin (Fintype.card n) × (n × n) → L) (w : n × n → L)
    (k : Fin (Fintype.card n + 1)) :
    fc_slot ((fc_E y).eval w) k = toMat w * fc_P y k := by
  ext a b
  have := congrFun (fc_eval_lin (fc_P y k) w) (a, b)
  simpa [fc_slot, toMat, PolyMap.eval, fc_E, matPt] using this

private theorem fc_clMap_eval (x : Fin (Fintype.card n + 1) × (n × n) → L)
    (i : Fin (Fintype.card n)) :
    fc_slot ((clMap n L).eval x) i =
      (fc_slot x i.castSucc).adjugate * fc_slot x i.succ := by
  have hs : ∀ j, (slotMat (n := n) (L := L) j).map (eval x) = fc_slot x j := fun j => by
    ext a b; simp [slotMat, fc_slot, toMat]
  have hadj := RingHom.map_adjugate (eval x) (slotMat (n := n) (L := L) i.castSucc)
  simp only [RingHom.mapMatrix_apply] at hadj
  rw [← hs, ← hs, ← hadj, ← Matrix.map_mul]
  ext a b
  simp [fc_slot, toMat, PolyMap.eval, clMap]

/-- The equations of `W`: `c₀(χ_X) = c₀(χ_g)` and `c_{j+1}(χ_{X P_k}) = c_{j+1}(χ_g)`. -/
private noncomputable def fc_eqs (y : Fin (Fintype.card n) × (n × n) → L) (χ : Polynomial L) :
    Option (Fin (Fintype.card n + 1) × Fin (Fintype.card n - 1)) → MvPolynomial (n × n) L
  | none => fc_q 1 χ 0
  | some (k, j) => fc_q (fc_P y k) χ (j + 1)

private theorem fc_mem_W {y : Fin (Fintype.card n) × (n × n) → L} {χ : Polynomial L}
    {w : n × n → L} :
    w ∈ (⋂ a ∈ (Finset.univ : Finset (Option (Fin (Fintype.card n + 1) ×
        Fin (Fintype.card n - 1)))), zeroSet (fc_eqs y χ a)) ↔
      (toMat w).charpoly.coeff 0 = χ.coeff 0 ∧
        ∀ (k : Fin (Fintype.card n + 1)) (j : Fin (Fintype.card n - 1)),
          (toMat w * fc_P y k).charpoly.coeff (j + 1) = χ.coeff (j + 1) := by
  simp only [Set.mem_iInter, Finset.mem_univ, true_implies]
  constructor
  · intro h
    refine ⟨?_, fun k j => ?_⟩
    · have h0 : eval w (fc_q 1 χ 0) = 0 := h none
      rwa [fc_eval_q, Matrix.mul_one, sub_eq_zero] at h0
    · have h1 : eval w (fc_q (fc_P y k) χ (j + 1)) = 0 := h (some (k, j))
      rwa [fc_eval_q, sub_eq_zero] at h1
  · rintro ⟨h0, h⟩ (_ | ⟨k, j⟩)
    · change eval w (fc_q 1 χ 0) = 0
      rw [fc_eval_q, Matrix.mul_one, sub_eq_zero, h0]
    · change eval w (fc_q (fc_P y k) χ (j + 1)) = 0
      rw [fc_eval_q, sub_eq_zero, h k j]

private theorem fc_degree_W (hT : TextbookFacts) [IsAlgClosed L] (hn : 2 ≤ Fintype.card n)
    (y : Fin (Fintype.card n) × (n × n) → L) (χ : Polynomial L) :
    IsZariskiClosed (⋂ a ∈ (Finset.univ : Finset (Option (Fin (Fintype.card n + 1) ×
        Fin (Fintype.card n - 1)))), zeroSet (fc_eqs y χ a)) ∧
      varietyDegree (⋂ a ∈ (Finset.univ : Finset (Option (Fin (Fintype.card n + 1) ×
        Fin (Fintype.card n - 1)))), zeroSet (fc_eqs y χ a)) ≤ clFib (Fintype.card n) := by
  obtain ⟨hcl, hdeg⟩ := fc_varietyDegree_iInter_le hT.2.2.2.1 Finset.univ (fc_eqs y χ)
  refine ⟨hcl, hdeg.trans ?_⟩
  have hle : ∏ a, max 1 (fc_eqs y χ a).totalDegree ≤ clFib (Fintype.card n) := by
    rw [Fintype.prod_option, Fintype.prod_prod_type, clFib]
    refine Nat.mul_le_mul ?_ ?_
    · exact (fc_totalDegree_q (1 : Matrix n n L) χ (j := 0) (by omega)).trans (by omega)
    · calc ∏ k : Fin (Fintype.card n + 1), ∏ j : Fin (Fintype.card n - 1),
              max 1 (fc_eqs y χ (some (k, j))).totalDegree
            ≤ ∏ _k : Fin (Fintype.card n + 1), (Fintype.card n - 1).factorial := by
              refine Finset.prod_le_prod fun k _ => ?_
              refine (Fin.prod_univ_eq_prod_range
                (fun j => max 1 (fc_q (fc_P y k) χ (j + 1)).totalDegree) _).trans_le ?_
              refine fc_prod_le_factorial _ _ fun j hj => ?_
              have := fc_totalDegree_q (fc_P y k) χ (j := j + 1) (by omega)
              omega
        _ = (Fintype.card n - 1).factorial ^ (Fintype.card n + 1) := by simp
  exact_mod_cast hle

/-! ### The main argument -/

private theorem fc_isIrreducibleVariety_singleton {ι : Type} (w : ι → L) :
    IsIrreducibleVariety ({w} : Set (ι → L)) :=
  ⟨isZariskiClosed_of_finite (Set.finite_singleton w), inferInstance⟩

/-- The points `w` of a closed `W` with `{w}` a component number at most `deg W`. -/
private theorem fc_card_isolated_le [IsAlgClosed L] {ι : Type} [Fintype ι] {W : Set (ι → L)}
    (hW : IsZariskiClosed W) :
    {w | IsIrredComponent {w} W}.Finite ∧
      ({w | IsIrredComponent {w} W}.ncard : ℕ∞) ≤ varietyDegree W := by
  set T := {w | IsIrredComponent {w} W}
  have hTfin : T.Finite :=
    (finite_setOf_isIrredComponent hW).preimage Set.singleton_injective.injOn
  refine ⟨hTfin, ?_⟩
  have hTcl : IsZariskiClosed T := isZariskiClosed_of_finite hTfin
  have hsub : {D | IsIrredComponent D T} ⊆ {D | IsIrredComponent D W} := fun D hD => by
    obtain ⟨w, hw⟩ := IsIrreducibleVariety.nonempty hD.1
    have : D = {w} := (StarAux.subsingleton_of_finite hD.1
      (hTfin.subset hD.2.1)).eq_singleton_of_mem hw
    subst this
    exact hD.2.1 hw
  have hfW := finite_setOf_isIrredComponent hW
  rw [hTfin.cast_ncard_eq, ← varietyDegree_of_finite hTfin,
    varietyDegree_eq_sum_components hTcl, varietyDegree_eq_sum_components hW,
    finsum_mem_eq_finite_toFinset_sum _ (hfW.subset hsub),
    finsum_mem_eq_finite_toFinset_sum _ hfW]
  exact Finset.sum_le_sum_of_subset (Set.Finite.toFinset_subset_toFinset.2 hsub)

/-- **H6** (BDH (4.2)). In a fibre of `f` on `Cl(g)^ℓ`, the points `x` all of whose components
through `x` have dimension `0` (BDH's `S_x`) form a finite set of at most `clFib N = N
((N-1)!)^{N+1}` points. -/
theorem isolated_fib_finite_ncard_le (hT : TextbookFacts) [IsAlgClosed L]
    (hn : 2 ≤ Fintype.card n) {g : SpecialLinearGroup n L} (hg : IsRegSS (g : Matrix n n L))
    (y : Fin (Fintype.card n) × (n × n) → L) :
    {x | x ∈ fib (powSet (Fintype.card n + 1) (clVar (g : Matrix n n L))) (clMap n L) y ∧
        ∀ C, IsIrredComponent C
          (fib (powSet (Fintype.card n + 1) (clVar (g : Matrix n n L))) (clMap n L) y) →
          x ∈ C → vdim C = 0}.Finite ∧
    {x | x ∈ fib (powSet (Fintype.card n + 1) (clVar (g : Matrix n n L))) (clMap n L) y ∧
        ∀ C, IsIrredComponent C
          (fib (powSet (Fintype.card n + 1) (clVar (g : Matrix n n L))) (clMap n L) y) →
          x ∈ C → vdim C = 0}.ncard ≤ clFib (Fintype.card n) := by
  set G : Matrix n n L := (g : Matrix n n L) with hGdef
  set Φ := fib (powSet (Fintype.card n + 1) (clVar G)) (clMap n L) y with hΦdef
  set S := {x | x ∈ Φ ∧ ∀ C, IsIrredComponent C Φ → x ∈ C → vdim C = 0} with hSdef
  obtain ⟨heq, -, -, -⟩ := clVar_spec hT hn hg
  have hGdet : G.det = 1 := g.2
  have hmemCl : ∀ v : n × n → L, v ∈ clVar G ↔ (toMat v).det = 1 ∧ (toMat v).charpoly =
      G.charpoly := fun v => by rw [heq]; rfl
  have hΦcl : IsZariskiClosed Φ := by
    refine isZariskiClosed_fib (isZariskiClosed_powSet ?_ _) _ _
    rw [heq]; exact (charpolyVar_spec n hT hn hg).1
  -- on the fibre, `v_k = v₀ P_k`
  have hfib : ∀ x ∈ Φ, ∀ k : Fin (Fintype.card n + 1), fc_slot x k = fc_slot x 0 * fc_P y k := by
    intro x hx
    have hdet : ∀ i, (fc_slot x i).det = 1 := fun i => ((hmemCl _).1 (hx.1 i)).1
    have hstep : ∀ i : Fin (Fintype.card n),
        fc_slot x i.succ = fc_slot x i.castSucc * fc_slot y i := fun i => by
      have h := fc_clMap_eval x i
      rw [hx.2] at h
      rw [h, ← Matrix.mul_assoc, mul_adjugate, hdet, one_smul, Matrix.one_mul]
    suffices ∀ m (hm : m < Fintype.card n + 1), fc_slot x ⟨m, hm⟩ = fc_slot x 0 * fc_P y m from
      fun k => this k.1 k.2
    intro m
    induction m with
    | zero => intro hm; rw [fc_P, Matrix.mul_one]; rfl
    | succ m ih =>
      intro hm
      calc fc_slot x ⟨m + 1, hm⟩ = fc_slot x (Fin.castSucc ⟨m, by omega⟩) *
            fc_slot y ⟨m, by omega⟩ := hstep ⟨m, by omega⟩
        _ = fc_slot x 0 * fc_P y m * fc_slot y ⟨m, by omega⟩ := by
            rw [show (Fin.castSucc ⟨m, by omega⟩ : Fin (Fintype.card n + 1)) = ⟨m, by omega⟩
              from rfl, ih (by omega)]
        _ = fc_slot x 0 * fc_P y (m + 1) := by
            rw [fc_P, dite_eq_left (by omega), Matrix.mul_assoc]
  set W := ⋂ a ∈ (Finset.univ : Finset (Option (Fin (Fintype.card n + 1) ×
    Fin (Fintype.card n - 1)))), zeroSet (fc_eqs y G.charpoly a) with hWdef
  obtain ⟨hWcl, hWdeg⟩ := fc_degree_W hT hn y G.charpoly
  -- the first slot of a fibre point lies in `W`
  have hA : ∀ x ∈ Φ, (fun p => x (0, p)) ∈ W := fun x hx => by
    rw [hWdef, fc_mem_W]
    refine ⟨congrArg (fun p => p.coeff 0) ((hmemCl _).1 (hx.1 0)).2, fun k j => ?_⟩
    change (fc_slot x 0 * fc_P y k).charpoly.coeff (j + 1) = _
    rw [← hfib x hx k]
    exact congrArg (fun p => p.coeff (j + 1)) ((hmemCl _).1 (hx.1 k)).2
  -- `e` maps `W` into the fibre
  have hB : Φ.Nonempty → ∀ w ∈ W, (fc_E y).eval w ∈ Φ := by
    rintro ⟨x0, hx0⟩ w hw
    rw [hWdef, fc_mem_W] at hw
    obtain ⟨h0, hc⟩ := hw
    have hPdet : ∀ k : Fin (Fintype.card n + 1), (fc_P y k).det = 1 := fun k => by
      have h := congrArg Matrix.det (hfib x0 hx0 k)
      have e1 : (fc_slot x0 k).det = 1 := ((hmemCl _).1 (hx0.1 k)).1
      have e0 : (fc_slot x0 0).det = 1 := ((hmemCl _).1 (hx0.1 0)).1
      rw [det_mul, e1, e0, one_mul] at h
      exact h.symm
    have hwdet : (toMat w).det = 1 := by
      rw [det_eq_sign_charpoly_coeff, h0, ← det_eq_sign_charpoly_coeff, hGdet]
    have hdetk : ∀ k : Fin (Fintype.card n + 1), (toMat w * fc_P y k).det = 1 := fun k => by
      rw [det_mul, hwdet, hPdet, one_mul]
    refine ⟨fun k => ?_, ?_⟩
    · rw [hmemCl]
      change (fc_slot _ k).det = 1 ∧ (fc_slot _ k).charpoly = _
      rw [fc_slot_E]
      refine ⟨hdetk k, fc_charpoly_eq (by rw [hdetk, hGdet]) fun j hj1 hjN => ?_⟩
      have := hc k ⟨j - 1, by omega⟩
      rwa [Nat.sub_add_cancel hj1] at this
    · have key : ∀ i : Fin (Fintype.card n),
          fc_slot ((clMap n L).eval ((fc_E y).eval w)) i = fc_slot y i := fun i => by
        rw [fc_clMap_eval, fc_slot_E, fc_slot_E]
        have hP : fc_P y (i.succ : ℕ) = fc_P y (i.castSucc : ℕ) * fc_slot y i := by
          rw [Fin.val_succ, Fin.val_castSucc, fc_P, dite_eq_left i.2]
        rw [hP, ← Matrix.mul_assoc (toMat w), ← Matrix.mul_assoc, adjugate_mul, hdetk, one_smul,
          Matrix.one_mul]
      funext ⟨i, a, b⟩
      exact congrArg (fun M => M a b) (key i)
  -- `e` inverts the first projection on the fibre and is injective
  have hC : ∀ x ∈ Φ, (fc_E y).eval (fun p => x (0, p)) = x := fun x hx => by
    funext ⟨k, a, b⟩
    exact congrArg (fun M => M a b) ((fc_slot_E y _ k).trans (hfib x hx k).symm)
  have hinj : Function.Injective (fc_E y).eval := fun w w' h => by
    funext p
    have h1 := congrArg (fun z => fc_slot z 0 p.1 p.2) h
    simp only [fc_slot_E, Fin.val_zero, fc_P, Matrix.mul_one] at h1
    exact h1
  rcases Set.eq_empty_or_nonempty Φ with hΦ | hne
  · have hS : S = ∅ := Set.eq_empty_of_subset_empty fun x hx => hΦ ▸ hx.1
    rw [hS]
    exact ⟨Set.finite_empty, by simp⟩
  set T := {w | IsIrredComponent {w} W} with hTdef
  obtain ⟨hTfin, hTcard⟩ := fc_card_isolated_le hWcl
  have hST : S ⊆ (fc_E y).eval '' T := by
    rintro x ⟨hx, hiso⟩
    refine ⟨fun p => x (0, p), ⟨fc_isIrreducibleVariety_singleton _,
      Set.singleton_subset_iff.2 (hA x hx), fun D hD hwD hDW => ?_⟩, hC x hx⟩
    have hwD' := Set.singleton_subset_iff.1 hwD
    have hD'Φ : zcl ((fc_E y).eval '' D) ⊆ Φ := zcl_subset_of_subset hΦcl
      (Set.image_subset_iff.2 fun v hv => hB hne v (hDW hv))
    obtain ⟨C', hC', hsub⟩ :=
      exists_isIrredComponent_superset (isIrreducibleVariety_zcl_image hD (fc_E y)) hD'Φ
    have hxC' : x ∈ C' := hsub (subset_zcl _ ⟨_, hwD', hC x hx⟩)
    have hC'fin : C'.Finite := finite_of_vdim_le_zero hC'.1.1 (hiso C' hC' hxC').le
    have hDfin : D.Finite :=
      (hC'fin.subset ((subset_zcl _).trans hsub)).of_finite_image hinj.injOn
    exact (StarAux.subsingleton_of_finite hD hDfin).eq_singleton_of_mem hwD'
  refine ⟨(hTfin.image _).subset hST, ?_⟩
  have h1 : S.ncard ≤ T.ncard :=
    (Set.ncard_le_ncard hST (hTfin.image _)).trans (Set.ncard_image_le hTfin)
  have h2 : (T.ncard : ℕ∞) ≤ clFib (Fintype.card n) := hTcard.trans hWdeg
  exact h1.trans (by exact_mod_cast h2)

end BDH21
