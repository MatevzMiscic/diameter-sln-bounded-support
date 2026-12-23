import DiameterSLn.External.BoundedRankPrime.ClMap
import DiameterSLn.External.BoundedRankPrime.Constants

/-!
# [BDH21] Lemma 4.2: the exceptional hypersurface `E`

BDH. `F` is BDH's minor of the matrix of the `w⃗_{i,j}(g⃗)` (entries of degree `N` with `v⁻¹ = adj
v`); the base point is the explicit tuple of Prop 4.1; irreducible components are used.

**The matrix.** Write `X_i` for slot `i` of a point of `𝔸^{ℓ × (n × n)}`. At the base point `x₀`
of Prop 4.1 choose, for each slot `i`, matrices `W_{i,1}, …, W_{i,N²-N}` whose commutators
`W_{i,j} X_i - X_i W_{i,j}` are linearly independent (possible: the centraliser of a regular
semisimple matrix has dimension `≤ N`). Put `Φ_{i,j}(X) = (W_{i,j} X_i - X_i W_{i,j}) adj(X_i)`
(entries of degree `N`; on `SL_N` this is BDH's `[w_{i,j}, x_i] x_i⁻¹`) and let the row `(i, j)`
of `M(X)` be `Φ_{i,j}` placed in the coordinates `i - 1` (sign `+`) and `i` (sign `-`) of
`Mat_N^{ℓ-1}`. This is BDH's `w⃗_{i,j}(g⃗)` up to the invertible factors `x_{i}⁻¹`, `x_{i+1}` on
each coordinate. `M` has `ℓ (N² - N) = N (N² - 1) = (ℓ - 1) dim G` rows.

* At `x₀` the rows are independent: this is the linear algebra of Prop 4.1 (trace form and the
  spanning centralisers of the explicit tuple).
* `F` is a maximal minor of `M` non-vanishing at `x₀`; `deg F ≤ N · N (N² - 1) = clDegF N`.
* If `F(x) ≠ 0` (`x ∈ Cl(g)^ℓ`) the rows of `M(x)` are independent; then in each slot the
  `[W_{i,j}, x_i]` are independent, hence (as `dim [gl_N, x_i] ≤ N² - N`) span `T_{x_i} Cl(g)`
  (H5); a tangent vector `v` with `Df(v) = 0` satisfies `v_k x_k⁻¹ = v_{k+1} x_{k+1}⁻¹`
  (BDH's `t_i = t_j`), i.e. its coefficients give a relation between the rows, so `v = 0`.
* A non-singular derivative at `x` makes every component of the fibre through `x` of dimension
  `0` (H1).
-/

namespace BDH21

open BDH MvPolynomial Matrix StarAux

variable {n : Type} [Fintype n] [DecidableEq n] {L : Type} [Field L]

/-! ### Material copied from the proof of Prop 4.1 (`ClMap.lean`, private there) -/

/-- A tangent vector to `V^ℓ` is slotwise tangent to `V`. -/
private theorem exc_tangent_slot {ι : Type} [Fintype ι] {ℓ : ℕ} {V : Set (ι → L)}
    {x v : Fin ℓ × ι → L} (hv : v ∈ tangentSpace (powSet ℓ V) x) (i : Fin ℓ) :
    (fun j => v (i, j)) ∈ tangentSpace V (fun j => x (i, j)) := by
  simp only [tangentSpace, Submodule.mem_iInf, LinearMap.mem_ker] at hv ⊢
  intro f hf
  let c : PolyMap L (Fin ℓ × ι) ι := fun j => X (i, j)
  have hc : ∀ z : Fin ℓ × ι → L, c.eval z = fun j => z (i, j) := fun z =>
    funext fun j => by simp [c, PolyMap.eval]
  have hmem : bind₁ c f ∈ vanishingIdeal L (powSet ℓ V) := mem_vanishingIdeal'.2 fun z hz => by
    rw [eval_bind₁', hc]; exact mem_vanishingIdeal'.1 hf _ (hz i)
  have h := hv _ hmem
  rw [differential_bind₁', hc] at h
  simpa [c, differential_X'] using h

private theorem exc_mapMatrix_slotMat {κ : Type} (z : κ × (n × n) → L) (i : κ) :
    (eval z).mapMatrix (slotMat (n := n) (L := L) i) = toMat fun j => z (i, j) := by
  ext a b; simp [slotMat, toMat]

private theorem exc_eval_det {κ : Type} (z : κ × (n × n) → L) (i : κ) :
    eval z (slotMat (n := n) (L := L) i).det = (toMat fun j => z (i, j)).det := by
  rw [RingHom.map_det, exc_mapMatrix_slotMat]

/-- `d det(X_i) = 0` on `V^ℓ` for `V ⊆ SL_N`. -/
private theorem exc_ddet {ℓ : ℕ} {V : Set (n × n → L)} (hV : V ⊆ SLvar n L)
    {x v : Fin ℓ × (n × n) → L} (hv : v ∈ tangentSpace (powSet ℓ V) x) (i : Fin ℓ) :
    differential (slotMat (n := n) (L := L) i).det x v = 0 := by
  simp only [tangentSpace, Submodule.mem_iInf, LinearMap.mem_ker] at hv
  have hmem : (slotMat (n := n) (L := L) i).det + C (-1) ∈ vanishingIdeal L (powSet ℓ V) :=
    mem_vanishingIdeal'.2 fun z hz => by
      have h1 : (toMat fun j => z (i, j)).det = 1 := hV (hz i)
      rw [map_add, exc_eval_det, h1, eval_C]; ring
  have h := hv _ hmem
  rwa [differential_add', differential_C', add_zero] at h

private theorem exc_eval (x : Fin (Fintype.card n + 1) × (n × n) → L) (k : Fin (Fintype.card n))
    (a b : n) :
    (clMap n L).eval x (k, (a, b)) = (adjugate (toMat fun j => x (k.castSucc, j)) *
      toMat fun j => x (k.succ, j)) a b := by
  have h : (eval x).mapMatrix (adjugate (slotMat (n := n) (L := L) k.castSucc) *
      slotMat (n := n) (L := L) k.succ) = adjugate (toMat fun j => x (k.castSucc, j)) *
        toMat fun j => x (k.succ, j) := by
    rw [map_mul, RingHom.map_adjugate, exc_mapMatrix_slotMat, exc_mapMatrix_slotMat]
  rw [← h]; rfl

/-- `Df(v) = 0` gives `v_k x_k⁻¹ x_{k+1} = v_{k+1}`: differentiate
`X_k · adj(X_k) X_{k+1} = det(X_k) X_{k+1}`. -/
private theorem exc_rel {V : Set (n × n → L)} (hV : V ⊆ SLvar n L)
    {x v : Fin (Fintype.card n + 1) × (n × n) → L} (hx : x ∈ powSet _ V)
    (hv : v ∈ tangentSpace (powSet _ V) x) (h0 : ∀ j, differential (clMap n L j) x v = 0)
    (k : Fin (Fintype.card n)) :
    (toMat fun j => v (k.castSucc, j)) * (adjugate (toMat fun j => x (k.castSucc, j)) *
      toMat fun j => x (k.succ, j)) = toMat fun j => v (k.succ, j) := by
  ext a c
  have hid : ∑ b, X (k.castSucc, (a, b)) * clMap n L (k, (b, c)) =
      (slotMat (n := n) (L := L) k.castSucc).det * X (k.succ, (a, c)) := by
    have h : slotMat (n := n) (L := L) k.castSucc * (adjugate (slotMat k.castSucc) *
        slotMat k.succ) = (slotMat (n := n) (L := L) k.castSucc).det • slotMat k.succ := by
      rw [← Matrix.mul_assoc, mul_adjugate, smul_mul, Matrix.one_mul]
    have h' := congrFun (congrFun h a) c
    rw [mul_apply, Matrix.smul_apply, smul_eq_mul] at h'
    exact h'
  have h := congrArg (fun P => differential P x v) hid
  simp only [differential_sum', differential_mul', differential_X', h0, exc_ddet hV hv,
    mul_zero, zero_add, add_zero, eval_X, exc_eval_det] at h
  have h1 : (toMat fun j => x (k.castSucc, j)).det = 1 := hV (hx _)
  rw [h1, one_mul] at h
  change _ = v (k.succ, (a, c))
  rw [mul_apply, ← h]
  refine Finset.sum_congr rfl fun b _ => ?_
  have := exc_eval x k b c
  simp only [PolyMap.eval] at this
  rw [this, mul_comm]; rfl


/-- The linear algebra of BDH with the trace form: if `v_i = Y_i x_i - x_i Y_i` satisfy `v_k x_k⁻¹
x_{k+1} = v_{k+1}`, then `w = v_i x_i⁻¹` does not depend on `i` and is trace-orthogonal to every
centraliser `C(x_i)`; if these span `gl_N`, `v = 0`. -/
private theorem exc_linalg {m : ℕ} (Xs Ys : Fin (m + 1) → Matrix n n L)
    (hdet : ∀ i, (Xs i).det = 1)
    (hrel : ∀ k : Fin m, (Ys k.castSucc * Xs k.castSucc - Xs k.castSucc * Ys k.castSucc) *
      (adjugate (Xs k.castSucc) * Xs k.succ) = Ys k.succ * Xs k.succ - Xs k.succ * Ys k.succ)
    (hspan : ∀ W : Matrix n n L,
      (∀ i Z, Z * Xs i = Xs i * Z → trace (Z * W) = 0) → W = 0) (i : Fin (m + 1)) :
    Ys i * Xs i - Xs i * Ys i = 0 := by
  set V := fun i => Ys i * Xs i - Xs i * Ys i with hVdef
  set W := fun i => V i * adjugate (Xs i) with hWdef
  have hXA : ∀ i, Xs i * adjugate (Xs i) = 1 := fun i => by
    rw [mul_adjugate, hdet, one_smul]
  have hAX : ∀ i, adjugate (Xs i) * Xs i = 1 := fun i => by
    rw [adjugate_mul, hdet, one_smul]
  have hW : ∀ k : Fin m, W k.succ = W k.castSucc := fun k => by
    have h := hrel k
    change V k.castSucc * _ = V k.succ at h
    change V k.succ * _ = V k.castSucc * _
    rw [← h]
    simp only [Matrix.mul_assoc, hXA, Matrix.mul_one]
  have hconst : ∀ j (hj : j < m + 1), W ⟨j, hj⟩ = W 0 := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have := hW ⟨j, by omega⟩
      simp only [Fin.succ_mk, Fin.castSucc_mk] at this
      rw [this, ih]
  have htr : ∀ i Z, Z * Xs i = Xs i * Z → trace (Z * W i) = 0 := by
    intro i Z hZ
    have e : W i = Ys i - Xs i * Ys i * adjugate (Xs i) := by
      simp only [hWdef, hVdef, Matrix.sub_mul, Matrix.mul_assoc, hXA, Matrix.mul_one]
    rw [e, Matrix.mul_sub, trace_sub, sub_eq_zero]
    have : Z * (Xs i * Ys i * adjugate (Xs i)) = (Xs i * Z * Ys i) * adjugate (Xs i) := by
      rw [← hZ]; simp only [Matrix.mul_assoc]
    rw [this, trace_mul_comm (Xs i * Z * Ys i), show adjugate (Xs i) * (Xs i * Z * Ys i) =
      Z * Ys i by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hAX, Matrix.one_mul]]
  have h0 : W 0 = 0 := hspan _ fun i Z hZ => by
    rw [← hconst i.1 i.2]; exact htr i Z hZ
  have hi : V i = W i * Xs i := by
    simp only [hWdef, Matrix.mul_assoc, hAX, Matrix.mul_one]
  change V i = 0
  have hi0 : W i = W 0 := hconst i.1 i.2
  rw [hi, hi0, h0, Matrix.zero_mul]


private theorem exc_sandwich {A B H H' : Matrix n n L} (hH : H' * H = 1) :
    H * A * H' * (H * B * H') = H * (A * B) * H' := by
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc H' H, hH, Matrix.one_mul]

/-- **The base point** (D4): `x₀ = g`, `x_{r} = h_r g h_r⁻¹` with `h_r = b u_r b⁻¹`, `u_r = 1 +
Σ_{j ≠ r} E_{rj}`, `b⁻¹ g b` diagonal. The centralisers of the `x_i` span `gl_N` (H4), so a
matrix trace-orthogonal to all of them is `0`. -/
private theorem exc_point [IsAlgClosed L] {g : SpecialLinearGroup n L}
    (hg : IsRegSS (g : Matrix n n L)) :
    ∃ xs : Fin (Fintype.card n + 1) → Matrix n n L,
      (∀ i, matPt (xs i) ∈ clVar (g : Matrix n n L)) ∧
      ∀ W : Matrix n n L, (∀ i Z, Z * xs i = xs i * Z → trace (Z * W) = 0) → W = 0 := by
  obtain ⟨U, d, -, hU⟩ :=
    exists_units_conj_diagonal (IsAlgClosed.splits _) (Polynomial.nodup_roots hg)
  set b : Matrix n n L := U.val
  set b' : Matrix n n L := (U⁻¹).val
  have hbb : b * b' = 1 := Units.mul_inv U
  have hb'b : b' * b = 1 := Units.inv_mul U
  have hg' : (g : Matrix n n L) = b * diagonal d * b' := by
    rw [← hU]; simp only [b, b', Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  have hu : ∀ r : n, IsUnit (1 + rowNil r : Matrix n n L).det := fun r => by
    rw [det_one_add_rowNil]; exact isUnit_one
  set H : n → Matrix n n L := fun r => b * (1 + rowNil r) * b'
  set H' : n → Matrix n n L := fun r => b * (1 + rowNil r)⁻¹ * b'
  have hHH' : ∀ r, H r * H' r = 1 := fun r => by
    simp only [H, H']
    rw [exc_sandwich hb'b, mul_nonsing_inv _ (hu r), Matrix.mul_one, hbb]
  have hH'H : ∀ r, H' r * H r = 1 := fun r => by
    simp only [H, H']
    rw [exc_sandwich hb'b, nonsing_inv_mul _ (hu r), Matrix.mul_one, hbb]
  have hHdet : ∀ r, (H r).det = 1 := fun r => by
    simp only [H]
    rw [det_mul, det_mul, det_one_add_rowNil, mul_one, ← det_mul, hbb, det_one]
  have hadj : ∀ r, adjugate (H r) = H' r := fun r => by
    calc adjugate (H r) = adjugate (H r) * (H r * H' r) := by rw [hHH', Matrix.mul_one]
      _ = H' r := by rw [← Matrix.mul_assoc, adjugate_mul, hHdet, one_smul, Matrix.one_mul]
  set e := Fintype.equivFin n
  refine ⟨Fin.cases (g : Matrix n n L) fun i => H (e.symm i) * g * H' (e.symm i), ?_, ?_⟩
  · intro i
    refine Fin.cases ⟨1, by simp⟩ (fun i => ⟨⟨H (e.symm i), hHdet _⟩, ?_⟩) i
    change matPt (H (e.symm i) * (g : Matrix n n L) * H' (e.symm i)) =
      matPt (H (e.symm i) * (g : Matrix n n L) * adjugate (H (e.symm i)))
    rw [hadj]
  · intro W hW
    have comm0 : ∀ σ : n → L, b * diagonal σ * b' * g = g * (b * diagonal σ * b') := by
      intro σ
      rw [hg', exc_sandwich hb'b, exc_sandwich hb'b, diagonal_mul_diagonal,
        diagonal_mul_diagonal]
      rw [show (fun i => σ i * d i) = fun i => d i * σ i from funext fun i => mul_comm _ _]
    have hall : ∀ M : Matrix n n L, trace (M * W) = 0 := by
      intro M
      obtain ⟨d₀, dd, hM⟩ := (rowUnip_spec (K := L)).2 (b' * M * b)
      have key : b * (b' * M * b) * b' = M := by
        simp only [Matrix.mul_assoc, hbb, Matrix.mul_one]
        rw [← Matrix.mul_assoc, hbb, Matrix.one_mul]
      have hlin : ∀ A B : Matrix n n L, b * (A + B) * b' * W = b * A * b' * W + b * B * b' * W :=
        fun A B => by simp only [Matrix.mul_add, Matrix.add_mul]
      have hsum : ∀ f : n → Matrix n n L, b * (∑ r, f r) * b' * W = ∑ r, b * f r * b' * W :=
        fun f => by simp only [Finset.mul_sum, Finset.sum_mul]
      rw [← key, hM, hlin, hsum, trace_add, trace_sum]
      rw [hW 0 _ (by simpa using comm0 d₀), zero_add]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hr : b * ((1 + rowNil r) * diagonal (dd r) * (1 + rowNil r)⁻¹) * b' =
          H r * (b * diagonal (dd r) * b') * H' r := by
        simp only [H, H', Matrix.mul_assoc]
        rw [← Matrix.mul_assoc b' b, hb'b, Matrix.one_mul, ← Matrix.mul_assoc b' b, hb'b,
          Matrix.one_mul]
      rw [hr]
      refine hW (Fin.succ (e r)) _ ?_
      simp only [Fin.cases_succ, Equiv.symm_apply_apply]
      have := exc_sandwich (A := b * diagonal (dd r) * b') (B := (g : Matrix n n L)) (hH'H r)
      have h2 := exc_sandwich (A := (g : Matrix n n L)) (B := b * diagonal (dd r) * b') (hH'H r)
      rw [this, h2, comm0]
    ext a c
    simpa [trace_single_mul] using hall (single c a 1)


/-- A non-singular point has a zero tangent space to its fibre. -/
private theorem exc_tangent_fib {ι κ : Type} [Fintype ι] {P : Set (ι → L)} {f : PolyMap L ι κ}
    {x : ι → L} (hns : IsNonsingAt P f x) : tangentSpace (fib P f (f.eval x)) x = ⊥ := by
  refine eq_bot_iff.2 fun v hv => ?_
  simp only [tangentSpace, Submodule.mem_iInf, LinearMap.mem_ker] at hv
  refine (Submodule.mem_bot L).2 (hns v ?_ fun j => ?_)
  · simp only [tangentSpace, Submodule.mem_iInf, LinearMap.mem_ker]
    intro p hp
    exact hv p (vanishingIdeal_anti_mono (fun z hz => hz.1) hp)
  · have hmem : f j + C (-(f.eval x j)) ∈ vanishingIdeal L (fib P f (f.eval x)) :=
      mem_vanishingIdeal'.2 fun z hz => by
        rw [map_add, eval_C, ← hz.2]; simp [PolyMap.eval]
    have h := hv _ hmem
    rwa [differential_add', differential_C', add_zero] at h


/-! ### Degrees -/

/-- A determinant whose row `r` has entries of degree `≤ e r` has degree `≤ ∑ e r`. -/
private theorem exc_totalDegree_det_le {k σ : Type} [Fintype k] [DecidableEq k]
    (M : Matrix k k (MvPolynomial σ L)) (e : k → ℕ) (h : ∀ r c, (M r c).totalDegree ≤ e r) :
    M.det.totalDegree ≤ ∑ r, e r := by
  rw [det_apply']
  refine totalDegree_finsetSum_le fun τ _ => (totalDegree_mul _ _).trans ?_
  have h1 : (((Equiv.Perm.sign τ : ℤ) : MvPolynomial σ L)).totalDegree = 0 := by
    rw [show ((Equiv.Perm.sign τ : ℤ) : MvPolynomial σ L) =
      C ((Equiv.Perm.sign τ : ℤ) : L) from (map_intCast _ _).symm]
    exact totalDegree_C _
  rw [h1, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i, (M (τ i) i).totalDegree ≤ ∑ i, e (τ i) := Finset.sum_le_sum fun i _ => h _ _
    _ = ∑ r, e r := Equiv.sum_comp τ e

omit [Fintype n] [DecidableEq n] in
private theorem exc_totalDegree_slotMat {κ : Type} (i : κ) (a b : n) :
    (slotMat (n := n) (L := L) i a b).totalDegree ≤ 1 := by
  simp only [slotMat, of_apply]; rw [totalDegree_X]

/-- The entries of `adj(X_i)` have degree `≤ N - 1`. -/
private theorem exc_totalDegree_adjugate {κ : Type} (i : κ) (a b : n) :
    (adjugate (slotMat (n := n) (L := L) i) a b).totalDegree ≤ Fintype.card n - 1 := by
  rw [adjugate_apply]
  refine (exc_totalDegree_det_le _ (fun r => if r = b then 0 else 1) fun r c => ?_).trans
    (le_of_eq ?_)
  · rw [updateRow_apply]
    split_ifs with h
    · rcases eq_or_ne c a with h' | h'
      · subst h'; rw [Pi.single_eq_same, totalDegree_one]
      · rw [Pi.single_eq_of_ne h', totalDegree_zero]
    · exact exc_totalDegree_slotMat _ _ _
  · rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

/-- `Φ(W) = (W X_i - X_i W) adj(X_i)` (BDH's `[w, x_i] x_i⁻¹` on `SL_N`). -/
private noncomputable def excPhi (i : Fin (Fintype.card n + 1)) (W : Matrix n n L) :
    Matrix n n (MvPolynomial (Fin (Fintype.card n + 1) × (n × n)) L) :=
  (W.map C * slotMat i - slotMat i * W.map C) * adjugate (slotMat i)

private theorem exc_totalDegree_phi (hn : 1 ≤ Fintype.card n) (i : Fin (Fintype.card n + 1))
    (W : Matrix n n L) (a b : n) : (excPhi i W a b).totalDegree ≤ Fintype.card n := by
  have hC : ∀ c d, ((W.map C : Matrix n n (MvPolynomial
      (Fin (Fintype.card n + 1) × (n × n)) L)) c d).totalDegree = 0 := fun c d => by
    rw [map_apply, totalDegree_C]
  have h1 : ∀ c, ((W.map C * slotMat i - slotMat i * W.map C :
      Matrix n n (MvPolynomial (Fin (Fintype.card n + 1) × (n × n)) L)) a c).totalDegree ≤ 1 := by
    intro c
    rw [Matrix.sub_apply, mul_apply, mul_apply]
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;>
      refine totalDegree_finsetSum_le fun d _ => (totalDegree_mul _ _).trans ?_
    · rw [hC, zero_add]; exact exc_totalDegree_slotMat _ _ _
    · rw [hC, add_zero]; exact exc_totalDegree_slotMat _ _ _
  unfold excPhi
  rw [mul_apply]
  refine totalDegree_finsetSum_le fun c _ => (totalDegree_mul _ _).trans ?_
  have := exc_totalDegree_adjugate (L := L) i c b
  have := h1 c
  omega

private theorem exc_eval_phi (x : Fin (Fintype.card n + 1) × (n × n) → L)
    (i : Fin (Fintype.card n + 1)) (W : Matrix n n L) :
    (eval x).mapMatrix (excPhi i W) = (W * toMat (fun j => x (i, j)) -
      toMat (fun j => x (i, j)) * W) * adjugate (toMat fun j => x (i, j)) := by
  have hZ : (eval x).mapMatrix (W.map C) = W := by ext a b; simp
  rw [excPhi, map_mul, map_sub, map_mul, map_mul, RingHom.map_adjugate, exc_mapMatrix_slotMat, hZ]

/-! ### The rows -/

/-- The row of `Φ ∈ Mat_N` placed in slot `i`: `Φ` in coordinate `i - 1`, `-Φ` in coordinate
`i` of `Mat_N^{ℓ - 1}`. -/
private def excRow {R : Type} [CommRing R] (i : Fin (Fintype.card n + 1)) (Φ : Matrix n n R) :
    Fin (Fintype.card n) × (n × n) → R :=
  fun col => (if col.1.succ = i then Φ col.2.1 col.2.2 else 0) -
    (if col.1.castSucc = i then Φ col.2.1 col.2.2 else 0)

omit [DecidableEq n] in
/-- A relation between the rows is a tuple `U_i = ∑_j c_{ij} Φ_{ij}` constant in `i`. -/
private theorem exc_sum_rows {m : ℕ} (Φ : Fin (Fintype.card n + 1) × Fin m → Matrix n n L)
    (c : Fin (Fintype.card n + 1) × Fin m → L) :
    ∑ r, c r • excRow r.1 (Φ r) = fun col =>
      (∑ j, c (col.1.succ, j) • Φ (col.1.succ, j)) col.2.1 col.2.2 -
      (∑ j, c (col.1.castSucc, j) • Φ (col.1.castSucc, j)) col.2.1 col.2.2 := by
  funext col
  simp only [excRow, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
    mul_ite, mul_zero, Fintype.sum_prod_type, Matrix.sum_apply, Matrix.smul_apply]
  congr 1 <;> rw [Finset.sum_comm] <;> simp

omit [DecidableEq n] in
/-- Linear independence of the rows. -/
private theorem exc_indep_iff {m : ℕ} (Φ : Fin (Fintype.card n + 1) × Fin m → Matrix n n L) :
    LinearIndependent L (fun r => excRow r.1 (Φ r)) ↔
      ∀ c : Fin (Fintype.card n + 1) × Fin m → L,
        (∀ k : Fin (Fintype.card n), ∑ j, c (k.succ, j) • Φ (k.succ, j) =
          ∑ j, c (k.castSucc, j) • Φ (k.castSucc, j)) → c = 0 := by
  rw [Fintype.linearIndependent_iff]
  refine forall_congr' fun c => ?_
  rw [exc_sum_rows, funext_iff]
  constructor
  · intro h hc
    funext r
    refine h (fun col => ?_) r
    rw [hc col.1, sub_self]; rfl
  · intro h hc r
    refine congrFun (h fun k => ?_) r
    ext a b
    have := hc (k, (a, b))
    exact sub_eq_zero.1 this

/-! ### `Y ↦ Y X - X Y` -/

/-- `Y ↦ Y X - X Y`. -/
private def excAd (X : Matrix n n L) : Matrix n n L →ₗ[L] Matrix n n L where
  toFun Y := Y * X - X * Y
  map_add' A B := by simp only [Matrix.add_mul, Matrix.mul_add]; abel
  map_smul' c A := by simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub, RingHom.id_apply]

/-- `dim [gl_N, X] ≥ N² - N` for `X` regular semisimple. -/
private theorem exc_finrank_range_ge {X : Matrix n n L} (hX : IsRegSS X) :
    Fintype.card n ^ 2 - Fintype.card n ≤ Module.finrank L (LinearMap.range (excAd X)) := by
  have hker : Module.finrank L (LinearMap.ker (excAd X)) ≤ Fintype.card n := by
    refine le_trans ?_ (finrank_centralizer_le hX)
    rw [← Subalgebra.finrank_toSubmodule]
    refine Submodule.finrank_mono fun Y hY => ?_
    rw [LinearMap.mem_ker] at hY
    change Y ∈ Subalgebra.centralizer L _
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ rfl
    exact (sub_eq_zero.1 hY).symm
  have hrn := LinearMap.finrank_range_add_finrank_ker (excAd X)
  simp only [Module.finrank_matrix, Module.finrank_self, mul_one] at hrn
  rw [sq]
  omega

/-- `dim [gl_N, X] ≤ N² - N` for `X ∈ Cl(g)`: the centraliser contains a conjugate of the
diagonal matrices. -/
private theorem exc_finrank_range_le [IsAlgClosed L] {g : SpecialLinearGroup n L}
    (hg : IsRegSS (g : Matrix n n L)) {X : Matrix n n L}
    (hX : matPt X ∈ clVar (g : Matrix n n L)) :
    Module.finrank L (LinearMap.range (excAd X)) ≤ Fintype.card n ^ 2 - Fintype.card n := by
  obtain ⟨y, hy⟩ := hX
  have hy' : X = (y : Matrix n n L) * g * ((y⁻¹ : SpecialLinearGroup n L) : Matrix n n L) :=
    matPt_injective hy
  obtain ⟨U, d, -, hU⟩ :=
    exists_units_conj_diagonal (IsAlgClosed.splits _) (Polynomial.nodup_roots hg)
  set A : Matrix n n L := (y : Matrix n n L) * U.val
  set A' : Matrix n n L := (U⁻¹).val * ((y⁻¹ : SpecialLinearGroup n L) : Matrix n n L)
  have hyy : ((y⁻¹ : SpecialLinearGroup n L) : Matrix n n L) * (y : Matrix n n L) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hAA : A' * A = 1 := by
    simp only [A, A', Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _ (y : Matrix n n L), hyy, Matrix.one_mul, Units.inv_mul]
  have hXA : X = A * diagonal d * A' := by
    rw [hy', ← hU]
    simp only [A, A', Matrix.mul_assoc, Units.mul_inv_cancel_left]
  let φ : (n → L) →ₗ[L] Matrix n n L :=
    { toFun := fun σ => A * diagonal σ * A'
      map_add' := fun σ τ => by
        rw [show diagonal (σ + τ) = diagonal σ + diagonal τ from (diagonal_add σ τ).symm,
          Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c σ => by
        rw [diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl }
  have key : ∀ σ, A' * (A * diagonal σ * A') * A = diagonal σ := by
    intro σ
    simp only [Matrix.mul_assoc]
    rw [hAA, Matrix.mul_one, ← Matrix.mul_assoc A', hAA, Matrix.one_mul]
  have hinj : Function.Injective φ := fun σ τ h => by
    have h' : A' * (A * diagonal σ * A') * A = A' * (A * diagonal τ * A') * A := by
      change A' * φ σ * A = A' * φ τ * A; rw [h]
    rw [key, key] at h'
    exact diagonal_injective h'
  have hle : LinearMap.range φ ≤ LinearMap.ker (excAd X) := by
    rintro _ ⟨σ, rfl⟩
    rw [LinearMap.mem_ker]
    change A * diagonal σ * A' * X - X * (A * diagonal σ * A') = 0
    rw [hXA, sub_eq_zero]
    have e : ∀ D D' : Matrix n n L, A * D * A' * (A * D' * A') = A * (D * D') * A' := by
      intro D D'
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc A' A, hAA, Matrix.one_mul]
    rw [e, e, diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [mul_comm]
  have hker : Fintype.card n ≤ Module.finrank L (LinearMap.ker (excAd X)) := by
    have h1 := LinearMap.finrank_range_of_inj hinj
    rw [Module.finrank_fintype_fun_eq_card] at h1
    rw [← h1]
    exact Submodule.finrank_mono hle
  have hrn := LinearMap.finrank_range_add_finrank_ker (excAd X)
  simp only [Module.finrank_matrix, Module.finrank_self, mul_one] at hrn
  rw [sq]
  omega

omit [DecidableEq n] in
/-- `m` matrices with independent commutators with `X`. -/
private theorem exc_exists_W (X : Matrix n n L) {m : ℕ}
    (hm : m ≤ Module.finrank L (LinearMap.range (excAd X))) :
    ∃ W : Fin m → Matrix n n L, LinearIndependent L fun j => excAd X (W j) := by
  set R := LinearMap.range (excAd X)
  let b := Module.finBasis L R
  have hli : LinearIndependent L fun j : Fin m => (b (Fin.castLE hm j) : Matrix n n L) :=
    (b.linearIndependent.comp _ (Fin.castLE_injective hm)).map' R.subtype (Submodule.ker_subtype _)
  choose W hW using fun j : Fin m => (b (Fin.castLE hm j)).2
  refine ⟨W, ?_⟩
  convert hli using 1
  funext j
  exact hW j

/-! ### Minors (copied from `TangentDim.lean`, private there) -/

section Minor

open Module

open Matrix

variable {K : Type*} [Field K] {σ ι : Type*} [Finite σ] [Fintype ι]

/-- A square matrix over a field of full rank has nonzero determinant. -/
private theorem exc_det_ne_zero_of_rank_eq {m : Type*} [Fintype m] [DecidableEq m]
    {Q : Matrix m m K} (h : Q.rank = Fintype.card m) : Q.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have h1 := LinearMap.finrank_range_add_finrank_ker Q.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h1
  change Q.rank + _ = _ at h1
  have h2 : finrank K (LinearMap.ker Q.mulVecLin) = 0 := by omega
  rw [Submodule.finrank_eq_zero] at h2
  exact hv0 ((Submodule.eq_bot_iff _).1 h2 v hv)

/-- **Minors.** A matrix of rank `r` over a field has an `r × r` submatrix with nonzero
determinant. -/
private theorem exc_exists_submatrix_det_ne_zero (M : Matrix σ ι K) :
    ∃ (f : Fin M.rank → σ) (g : Fin M.rank → ι), (M.submatrix f g).det ≠ 0 := by
  classical
  have := Fintype.ofFinite σ
  obtain ⟨κ₁, f, hf, hsp₁, hli₁⟩ := exists_linearIndependent' K M.row
  have : Finite κ₁ := Finite.of_injective f hf
  have := Fintype.ofFinite κ₁
  have hc₁ : Fintype.card κ₁ = M.rank := by
    rw [M.rank_eq_finrank_span_row, ← hsp₁, finrank_span_eq_card hli₁]
  set N := M.submatrix f id with hN
  have hNrow : N.row = M.row ∘ f := rfl
  have hNr : N.rank = Fintype.card κ₁ := (hNrow ▸ hli₁).rank_matrix
  obtain ⟨κ₂, g, hg, hsp₂, hli₂⟩ := exists_linearIndependent' K (Nᵀ).row
  have : Finite κ₂ := Finite.of_injective g hg
  have := Fintype.ofFinite κ₂
  have hc₂ : Fintype.card κ₂ = M.rank := by
    rw [← hc₁, ← hNr, ← N.rank_transpose, (Nᵀ).rank_eq_finrank_span_row, ← hsp₂,
      finrank_span_eq_card hli₂]
  set P := M.submatrix f g with hP
  have hProw : (Pᵀ).row = (Nᵀ).row ∘ g := rfl
  have hPr : (Pᵀ).rank = Fintype.card κ₂ := (hProw ▸ hli₂).rank_matrix
  let e₁ : Fin M.rank ≃ κ₁ := (Fintype.equivFinOfCardEq hc₁).symm
  let e₂ : Fin M.rank ≃ κ₂ := (Fintype.equivFinOfCardEq hc₂).symm
  refine ⟨f ∘ e₁, g ∘ e₂, exc_det_ne_zero_of_rank_eq ?_⟩
  have : M.submatrix (f ∘ e₁) (g ∘ e₂) = P.submatrix e₁ e₂ := rfl
  rw [this, Matrix.rank_submatrix, ← P.rank_transpose, hPr, hc₂, Fintype.card_fin]

end Minor


/-! ### The two halves of the argument -/

omit [DecidableEq n] in
private theorem exc_sum_phi {m : ℕ} (X : Matrix n n L) (W : Fin m → Matrix n n L) (c : Fin m → L)
    (B : Matrix n n L) :
    ∑ j, c j • ((W j * X - X * W j) * B) = excAd X (∑ j, c j • W j) * B := by
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Matrix.smul_mul]; rfl

/-- At the base point of Prop 4.1 the rows are independent (BDH, with the linear algebra of Prop
4.1). -/
private theorem exc_indep_base {xs : Fin (Fintype.card n + 1) → Matrix n n L}
    (hdet : ∀ i, (xs i).det = 1)
    (hspan : ∀ W : Matrix n n L, (∀ i Z, Z * xs i = xs i * Z → trace (Z * W) = 0) → W = 0)
    {m : ℕ} (W : Fin (Fintype.card n + 1) → Fin m → Matrix n n L)
    (hW : ∀ i, LinearIndependent L fun j => excAd (xs i) (W i j)) :
    LinearIndependent L fun r : Fin (Fintype.card n + 1) × Fin m =>
      excRow r.1 ((W r.1 r.2 * xs r.1 - xs r.1 * W r.1 r.2) * adjugate (xs r.1)) := by
  rw [exc_indep_iff]
  intro c hc
  set Ys : Fin (Fintype.card n + 1) → Matrix n n L := fun i => ∑ j, c (i, j) • W i j
  have hU : ∀ i, ∑ j, c (i, j) • ((W i j * xs i - xs i * W i j) * adjugate (xs i)) =
      excAd (xs i) (Ys i) * adjugate (xs i) := fun i => exc_sum_phi _ _ _ _
  have hAX : ∀ i, adjugate (xs i) * xs i = 1 := fun i => by
    rw [adjugate_mul, hdet, one_smul]
  have hrel : ∀ k : Fin (Fintype.card n),
      (Ys k.castSucc * xs k.castSucc - xs k.castSucc * Ys k.castSucc) *
        (adjugate (xs k.castSucc) * xs k.succ) = Ys k.succ * xs k.succ - xs k.succ * Ys k.succ := by
    intro k
    have h := hc k
    rw [hU, hU] at h
    change (Ys k.castSucc * xs k.castSucc - xs k.castSucc * Ys k.castSucc) * _ =
      Ys k.succ * xs k.succ - xs k.succ * Ys k.succ
    rw [← Matrix.mul_assoc]
    change excAd _ _ * _ * _ = excAd (xs k.succ) (Ys k.succ)
    rw [← h, Matrix.mul_assoc, hAX, Matrix.mul_one]
  have hzero := exc_linalg xs Ys hdet hrel hspan
  funext ⟨i, j⟩
  have h0 : ∑ j, c (i, j) • excAd (xs i) (W i j) = 0 := by
    rw [← hzero i]
    change _ = excAd (xs i) (Ys i)
    rw [map_sum]
    simp only [map_smul]
  exact Fintype.linearIndependent_iff.1 (hW i) (fun j => c (i, j)) h0 j

/-- If the rows are independent at `x ∈ Cl(g)^ℓ`, the derivative of `f` is non-singular there. -/
private theorem exc_nonsing (hT : TextbookFacts) [IsAlgClosed L] (hn : 2 ≤ Fintype.card n)
    {g : SpecialLinearGroup n L} (hg : IsRegSS (g : Matrix n n L))
    (W : Fin (Fintype.card n + 1) → Fin (Fintype.card n ^ 2 - Fintype.card n) → Matrix n n L)
    {x : Fin (Fintype.card n + 1) × (n × n) → L}
    (hx : x ∈ powSet (Fintype.card n + 1) (clVar (g : Matrix n n L)))
    (hind : LinearIndependent L fun r : Fin (Fintype.card n + 1) ×
        Fin (Fintype.card n ^ 2 - Fintype.card n) =>
      excRow r.1 ((W r.1 r.2 * toMat (fun j => x (r.1, j)) - toMat (fun j => x (r.1, j)) *
        W r.1 r.2) * adjugate (toMat fun j => x (r.1, j)))) :
    IsNonsingAt (powSet (Fintype.card n + 1) (clVar (g : Matrix n n L))) (clMap n L) x := by
  set Xs : Fin (Fintype.card n + 1) → Matrix n n L := fun i => toMat fun j => x (i, j) with hXs
  have hClSL : clVar (g : Matrix n n L) ⊆ SLvar n L := by
    rintro _ ⟨y, rfl⟩
    change (toMat (matPt _)).det = 1
    rw [toMat_matPt', det_mul, det_mul, y.2, g.2, (y⁻¹).2, one_mul, one_mul]
  have hdet : ∀ i, (Xs i).det = 1 := fun i => hClSL (hx i)
  have hAX : ∀ i, adjugate (Xs i) * Xs i = 1 := fun i => by
    rw [adjugate_mul, hdet, one_smul]
  have hXA : ∀ i, Xs i * adjugate (Xs i) = 1 := fun i => by
    rw [mul_adjugate, hdet, one_smul]
  rw [exc_indep_iff] at hind
  have hind' : ∀ c : Fin (Fintype.card n + 1) × Fin (Fintype.card n ^ 2 - Fintype.card n) → L,
      (∀ k : Fin (Fintype.card n),
        ∑ j, c (k.succ, j) • ((W k.succ j * Xs k.succ - Xs k.succ * W k.succ j) *
          adjugate (Xs k.succ)) =
        ∑ j, c (k.castSucc, j) • ((W k.castSucc j * Xs k.castSucc - Xs k.castSucc *
          W k.castSucc j) * adjugate (Xs k.castSucc))) → c = 0 := hind
  clear hind
  -- in each slot the commutators `[W_{i,j}, x_i]` are independent
  have hslot : ∀ i, LinearIndependent L fun j => excAd (Xs i) (W i j) := by
    intro i
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h0 : ∀ i', ∑ j, (fun r : Fin (Fintype.card n + 1) ×
        Fin (Fintype.card n ^ 2 - Fintype.card n) => if r.1 = i then c r.2 else 0) (i', j) •
        ((W i' j * Xs i' - Xs i' * W i' j) * adjugate (Xs i')) = 0 := by
      intro i'
      by_cases h : i' = i
      · subst h
        simp only [ite_true]
        rw [exc_sum_phi]
        rw [show excAd (Xs i') (∑ j, c j • W i' j) = ∑ j, c j • excAd (Xs i') (W i' j) by
          rw [map_sum]; simp only [map_smul], hc, Matrix.zero_mul]
      · simp [h]
    have := hind' (fun r => if r.1 = i then c r.2 else 0) fun k => by rw [h0, h0]
    simpa using congrFun this (i, j)
  -- so they span `[gl_N, x_i]`
  have hspan : ∀ i, Submodule.span L (Set.range fun j => excAd (Xs i) (W i j)) =
      LinearMap.range (excAd (Xs i)) := by
    intro i
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨W i j, rfl⟩
    · rw [finrank_span_eq_card (hslot i), Fintype.card_fin]
      exact exc_finrank_range_le hg (hx i)
  intro v hv h0
  set Vs : Fin (Fintype.card n + 1) → Matrix n n L := fun i => toMat fun j => v (i, j) with hVs
  have hV : ∀ i, Vs i ∈ LinearMap.range (excAd (Xs i)) := by
    intro i
    obtain ⟨Y, hY⟩ := (tangentSpace_clVar hT hn hg (hx i) _).1 (exc_tangent_slot hv i)
    refine ⟨Y, ?_⟩
    change Y * Xs i - Xs i * Y = toMat fun j => v (i, j)
    rw [hY, toMat_matPt']
  have hc : ∀ i, ∃ c : Fin (Fintype.card n ^ 2 - Fintype.card n) → L,
      ∑ j, c j • excAd (Xs i) (W i j) = Vs i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun L).1 ((hspan i).symm ▸ hV i)
  choose c hc using hc
  have hrel : ∀ k : Fin (Fintype.card n),
      Vs k.castSucc * (adjugate (Xs k.castSucc) * Xs k.succ) = Vs k.succ :=
    exc_rel hClSL hx hv h0
  have hsum : ∀ i, ∑ j, c i j • ((W i j * Xs i - Xs i * W i j) * adjugate (Xs i)) =
      Vs i * adjugate (Xs i) := by
    intro i
    rw [exc_sum_phi, ← hc i, map_sum]
    simp only [map_smul]
  have hzero := hind' (fun r => c r.1 r.2) fun k => by
    simp only
    rw [hsum, hsum, ← hrel k, Matrix.mul_assoc, Matrix.mul_assoc, hXA, Matrix.mul_one]
  funext ⟨i, a, b⟩
  have hVi : Vs i = 0 := by
    rw [← hc i]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := congrFun hzero (i, j)
    simp only [Pi.zero_apply] at this
    rw [this, zero_smul]
  have := congrFun (congrFun hVi a) b
  exact this

/-- **Lemma 4.2** (BDH). There is a polynomial `F` of degree `≤ clDegF N = N² (N² - 1)` not
vanishing on `V^ℓ` such that at every `x ∈ V^ℓ` with `F(x) ≠ 0` the derivative of `f` is
non-singular and every irreducible component of the fibre `f⁻¹(f(x))` through `x` has
dimension `0` (so `E = {F = 0} ⊇ E'`). -/
theorem exists_exceptional (hT : TextbookFacts) [IsAlgClosed L] (hn : 2 ≤ Fintype.card n)
    {g : SpecialLinearGroup n L} (hg : IsRegSS (g : Matrix n n L)) :
    ∃ F : MvPolynomial (Fin (Fintype.card n + 1) × (n × n)) L,
      F.totalDegree ≤ clDegF (Fintype.card n) ∧
      (∃ x ∈ powSet (Fintype.card n + 1) (clVar (g : Matrix n n L)), eval x F ≠ 0) ∧
      ∀ x ∈ powSet (Fintype.card n + 1) (clVar (g : Matrix n n L)), eval x F ≠ 0 →
        IsNonsingAt (powSet (Fintype.card n + 1) (clVar (g : Matrix n n L))) (clMap n L) x ∧
        ∀ C, IsIrredComponent C (fib (powSet (Fintype.card n + 1) (clVar (g : Matrix n n L)))
          (clMap n L) ((clMap n L).eval x)) → x ∈ C → vdim C = 0 := by
  have hn1 : 1 ≤ Fintype.card n := by omega
  obtain ⟨xs, hxs, hspan⟩ := exc_point hg
  obtain ⟨heq, -, -, -⟩ := clVar_spec hT hn hg
  have hdet : ∀ i, (xs i).det = 1 := fun i => by
    have := (heq ▸ hxs i : matPt (xs i) ∈ charpolyVar n (g : Matrix n n L).charpoly).1
    rwa [SLvar, Set.mem_ofPred_eq, toMat_matPt'] at this
  have hreg : ∀ i, IsRegSS (xs i) := fun i => by
    have := (heq ▸ hxs i : matPt (xs i) ∈ charpolyVar n (g : Matrix n n L).charpoly).2
    rw [toMat_matPt'] at this
    unfold IsRegSS; rw [this]; exact hg
  choose W hW using fun i => exc_exists_W (xs i) (exc_finrank_range_ge (hreg i))
  -- the polynomial matrix `M`
  let Mp : Matrix (Fin (Fintype.card n + 1) × Fin (Fintype.card n ^ 2 - Fintype.card n))
      (Fin (Fintype.card n) × (n × n)) (MvPolynomial (Fin (Fintype.card n + 1) × (n × n)) L) :=
    Matrix.of fun r => excRow (n := n) r.1 (excPhi r.1 (W r.1 r.2))
  have hMp : ∀ x, Mp.map (eval x) = Matrix.of fun r : Fin (Fintype.card n + 1) ×
      Fin (Fintype.card n ^ 2 - Fintype.card n) => excRow (n := n) r.1
      ((W r.1 r.2 * toMat (fun j => x (r.1, j)) - toMat (fun j => x (r.1, j)) * W r.1 r.2) *
        adjugate (toMat fun j => x (r.1, j))) := by
    intro x
    ext r col
    simp only [Mp, map_apply, of_apply, excRow, map_sub, apply_ite (eval x), map_zero,
      ← exc_eval_phi, RingHom.mapMatrix_apply]
  have hdegMp : ∀ r col, (Mp r col).totalDegree ≤ Fintype.card n := by
    intro r col
    simp only [Mp, of_apply, excRow]
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;> split_ifs <;>
      first | exact exc_totalDegree_phi hn1 _ _ _ _ | simp
  -- the base point
  let x₀ : Fin (Fintype.card n + 1) × (n × n) → L := fun p => xs p.1 p.2.1 p.2.2
  have hx₀ : ∀ i, (toMat fun j => x₀ (i, j)) = xs i := fun i => by ext; rfl
  have hx₀V : x₀ ∈ powSet (Fintype.card n + 1) (clVar (g : Matrix n n L)) := fun i => hxs i
  set M₀ := Mp.map (eval x₀) with hM₀
  have hind₀ : LinearIndependent L M₀.row := by
    have h := exc_indep_base hdet hspan W hW
    convert h using 1
    funext r
    rw [hM₀, hMp]
    simp only [hx₀]
    rfl
  have hrank₀ := hind₀.rank_matrix
  obtain ⟨f, f', hff'⟩ := exc_exists_submatrix_det_ne_zero M₀
  refine ⟨(Mp.submatrix f f').det, ?_, ⟨x₀, hx₀V, ?_⟩, fun x hx hFx => ?_⟩
  · -- the degree
    refine (exc_totalDegree_det_le _ (fun _ => Fintype.card n) fun r c => hdegMp _ _).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hrank₀,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, clDegF]
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card n = m + 2 := ⟨Fintype.card n - 2, by omega⟩
    rw [hm, Nat.sub_eq_of_eq_add (show (m + 2) ^ 2 = (m + 2) * (m + 1) + (m + 2) by ring),
      Nat.sub_eq_of_eq_add (show (m + 2) ^ 2 = (m + 3) * (m + 1) + 1 by ring)]
    exact le_of_eq (by ring)
  · -- `F(x₀) ≠ 0`
    rw [RingHom.map_det]
    exact hff'
  -- at `x` with `F(x) ≠ 0`: the rows are independent
  rw [RingHom.map_det] at hFx
  set Mx := Mp.map (eval x) with hMx
  change (Mx.submatrix f f').det ≠ 0 at hFx
  have hrk : Mx.rank = Fintype.card (Fin (Fintype.card n + 1) ×
      Fin (Fintype.card n ^ 2 - Fintype.card n)) := by
    refine le_antisymm (Matrix.rank_le_card_height _) ?_
    have h1 : (Mx.submatrix f f').rank = M₀.rank := by
      rw [Matrix.rank_of_det_ne_zero hFx, Fintype.card_fin]
    rw [← hrank₀, ← h1]
    exact Matrix.rank_submatrix_le _ _ _
  have hind : LinearIndependent L Mx.row := by
    rw [linearIndependent_iff_card_eq_finrank_span, ← hrk, Matrix.rank_eq_finrank_span_row]
    rfl
  have hns : IsNonsingAt (powSet (Fintype.card n + 1) (clVar (g : Matrix n n L)))
      (clMap n L) x := by
    refine exc_nonsing hT hn hg W hx ?_
    convert hind using 1
    funext r
    rw [hMx, hMp]
    rfl
  refine ⟨hns, fun C hC hxC => ?_⟩
  have hCdim := vdim_component_le_finrank_tangentSpace hC hxC
  rw [exc_tangent_fib hns, finrank_bot, Nat.cast_zero] at hCdim
  obtain ⟨d, -, hd⟩ := exists_vdim_eq_nat ⟨x, hxC⟩
  rw [hd] at hCdim ⊢
  have : d ≤ 0 := by exact_mod_cast hCdim
  rw [Nat.le_zero.1 this]; rfl

end BDH21
