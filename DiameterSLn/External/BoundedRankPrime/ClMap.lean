import DiameterSLn.External.BoundedRankPrime.ClTangent
import DiameterSLn.External.BoundedRankPrime.RowUnip

/-!
# [BDH21] Proposition 4.1: the map `f` is dominant

BDH. The trace form on `gl_N` replaces the Killing form (D4); the tuple is explicit: `x_r = h_r g
h_r⁻¹` with `h_r = b u_r b⁻¹` (H4), `x_{N+1} = g`.

**Base point.** Write `b⁻¹ g b = diag(d)` (`g` regular semisimple) and `u_r = 1 + Σ_{j≠r} E_{rj}`
(H4). The point is `x₀ = g`, `x_{r} = h_r g h_r⁻¹` with `h_r = b u_r b⁻¹ ∈ SL_N` (one slot for
each `r`, `N + 1` slots in all). The centraliser of `x₀` contains `b 𝔡 b⁻¹`, that of `x_r`
contains `b Ad_{u_r}(𝔡) b⁻¹`, and by H4 these span `gl_N`.

**The argument (BDH).** Let `v` be tangent to `Cl(g)^{N+1}` at `x` with `Df(v) = 0`.
* Each slot `v_i` is tangent to `Cl(g)` at `x_i`, so by H5 (smoothness of
  `Cl(g)`, proved in all characteristics) `v_i = Y_i x_i - x_i Y_i`.
* `Df(v) = 0`, differentiated through the polynomial identity `X_k · adj(X_k) X_{k+1} =
  det(X_k) X_{k+1}` (no derivative of the adjugate is needed; `d det = 0` on `SL_N`), gives
  `v_k x_k⁻¹ x_{k+1} = v_{k+1}`, i.e. `w := v_i x_i⁻¹ = Y_i - Ad_{x_i} Y_i` is independent of `i`
  (BDH's `t_i = t_j`).
* Trace form (D4): `tr(Z w) = 0` for `Z` commuting with some `x_i`; these `Z` span `gl_N`, so
  `w = 0` and `v = 0`. The trace form is non-degenerate in every characteristic.
* Dominance: `FibreDimLowerThm` at `x`; the component of the fibre through `x` has dimension `≤
  dim T_x(fibre) = 0` (H1), and `(N + 1)(N² - N) = N(N² - 1)`.
The explicit point given here serves as the generic nonsingular point of Lemma 4.2.
-/

namespace BDH21

open BDH MvPolynomial Matrix StarAux

/-! ### Cartesian powers: irreducibility and dimension -/

section Pow

variable {K : Type} [Field K] [IsAlgClosed K] {ι : Type} [Fintype ι]

private theorem clm_univ_irred {σ : Type} :
    IsIrreducibleVariety (Set.univ : Set (σ → K)) := by
  refine ⟨isZariskiClosed_univ, ?_⟩
  have : vanishingIdeal K (Set.univ : Set (σ → K)) = ⊥ := by
    ext p
    simp only [mem_vanishingIdeal_iff, Set.mem_univ, true_implies, Submodule.mem_bot]
    constructor
    · intro h
      exact MvPolynomial.funext fun x => by simpa [aeval_eq_eval] using h x
    · rintro rfl x; simp
  rw [this]; exact Ideal.isPrime_bot

/-- `(z, w) ↦ (z₀, …, z_{j-1}, w)`. -/
private noncomputable def clmSnoc (j : ℕ) : PolyMap K (Fin j × ι ⊕ ι) (Fin (j + 1) × ι) :=
  fun q => if h : (q.1 : ℕ) < j then X (Sum.inl (⟨q.1, h⟩, q.2)) else X (Sum.inr q.2)

/-- `(z₀, …, z_j) ↦ ((z₀, …, z_{j-1}), z_j)`. -/
private noncomputable def clmSplit (j : ℕ) : PolyMap K (Fin (j + 1) × ι) (Fin j × ι ⊕ ι) :=
  Sum.elim (fun q => X (Fin.castSucc q.1, q.2)) (fun p => X (Fin.last j, p))

omit [IsAlgClosed K] [Fintype ι] in
private theorem clm_snoc_image (j : ℕ) (V : Set (ι → K)) :
    (clmSnoc (K := K) j).eval '' prodSet (powSet j V) V = powSet (j + 1) V := by
  ext z
  constructor
  · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩ i
    by_cases h : (i : ℕ) < j
    · have : (fun p => (clmSnoc (K := K) j).eval w (i, p)) = fun p => w (Sum.inl (⟨i, h⟩, p)) := by
        funext p; simp [clmSnoc, PolyMap.eval, h]
      rw [this]; exact hw1 ⟨i, h⟩
    · have : (fun p => (clmSnoc (K := K) j).eval w (i, p)) = fun p => w (Sum.inr p) := by
        funext p; simp [clmSnoc, PolyMap.eval, h]
      rw [this]; exact hw2
  · intro hz
    refine ⟨Sum.elim (fun q => z (Fin.castSucc q.1, q.2)) (fun p => z (Fin.last j, p)),
      ⟨fun i => by simpa using hz (Fin.castSucc i), by simpa using hz (Fin.last j)⟩, ?_⟩
    funext ⟨t, p⟩
    by_cases h : (t : ℕ) < j
    · simp [clmSnoc, PolyMap.eval, h]
    · have : t = Fin.last j := Fin.ext (by have := t.2; simp; omega)
      subst this
      simp [clmSnoc, PolyMap.eval]

omit [IsAlgClosed K] [Fintype ι] in
private theorem clm_split_image (j : ℕ) (V : Set (ι → K)) :
    prodSet (powSet j V) V ⊆ (clmSplit (K := K) j).eval '' powSet (j + 1) V := by
  intro w hw
  rw [← clm_snoc_image]
  refine ⟨(clmSnoc (K := K) j).eval w, ⟨w, hw, rfl⟩, ?_⟩
  funext q
  rcases q with ⟨t, p⟩ | p
  · simp [clmSplit, clmSnoc, PolyMap.eval]
  · simp [clmSplit, clmSnoc, PolyMap.eval]

/-- `V^j` is irreducible of dimension `j · dim V`. -/
private theorem clm_powSet_spec (hT : TextbookFacts) {V : Set (ι → K)}
    (hV : IsIrreducibleVariety V) {d : ℕ} (hd : vdim V = d) :
    ∀ j, IsIrreducibleVariety (powSet j V) ∧ vdim (powSet j V) = ((j * d : ℕ) : WithBot ℕ∞)
  | 0 => by
    have h : powSet 0 V = Set.univ := by ext z; simp [powSet]
    rw [h, vdim_univ]
    exact ⟨clm_univ_irred, by simp⟩
  | j + 1 => by
    obtain ⟨ih1, ih2⟩ := clm_powSet_spec hT hV hd j
    obtain ⟨-, hGF, -, -, -, -, -, hDimP, hIP, -⟩ := hT
    have hP := hIP K _ _ _ _ ih1 hV
    have hcl : zcl ((clmSnoc (K := K) j).eval '' prodSet (powSet j V) V) = powSet (j + 1) V := by
      rw [clm_snoc_image]; exact zcl_eq_of_closed (isZariskiClosed_powSet hV.1 _)
    have hirr : IsIrreducibleVariety (powSet (j + 1) V) := by
      rw [← hcl]; exact isIrreducibleVariety_zcl_image hP _
    refine ⟨hirr, le_antisymm ?_ ?_⟩
    · have h1 := vdim_zcl_image_le hGF hP (clmSnoc (K := K) j)
      rw [hcl, hDimP K _ _ _ _ ih1.1 hV.1, ih2, hd] at h1
      refine h1.trans (le_of_eq ?_)
      push_cast; ring
    · have h1 := vdim_zcl_image_le hGF hirr (clmSplit (K := K) j)
      have h2 := (vdim_mono (clm_split_image (K := K) j V)).trans
        ((vdim_mono (subset_zcl' _)).trans h1)
      rw [hDimP K _ _ _ _ ih1.1 hV.1, ih2, hd] at h2
      refine le_trans (le_of_eq ?_) h2
      push_cast; ring

end Pow

/-! ### The differential of `f` on `Cl(g)^{N+1}` -/

section Main

variable {n : Type} [Fintype n] [DecidableEq n] {L : Type} [Field L]

/-- A tangent vector to `V^ℓ` is slotwise tangent to `V`. -/
private theorem clm_tangent_slot {ι : Type} [Fintype ι] {ℓ : ℕ} {V : Set (ι → L)}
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

private theorem clm_mapMatrix_slotMat {κ : Type} (z : κ × (n × n) → L) (i : κ) :
    (eval z).mapMatrix (slotMat (n := n) (L := L) i) = toMat fun j => z (i, j) := by
  ext a b; simp [slotMat, toMat]

private theorem clm_eval_det {κ : Type} (z : κ × (n × n) → L) (i : κ) :
    eval z (slotMat (n := n) (L := L) i).det = (toMat fun j => z (i, j)).det := by
  rw [RingHom.map_det, clm_mapMatrix_slotMat]

/-- `d det(X_i) = 0` on `V^ℓ` for `V ⊆ SL_N`. -/
private theorem clm_ddet {ℓ : ℕ} {V : Set (n × n → L)} (hV : V ⊆ SLvar n L)
    {x v : Fin ℓ × (n × n) → L} (hv : v ∈ tangentSpace (powSet ℓ V) x) (i : Fin ℓ) :
    differential (slotMat (n := n) (L := L) i).det x v = 0 := by
  simp only [tangentSpace, Submodule.mem_iInf, LinearMap.mem_ker] at hv
  have hmem : (slotMat (n := n) (L := L) i).det + C (-1) ∈ vanishingIdeal L (powSet ℓ V) :=
    mem_vanishingIdeal'.2 fun z hz => by
      have h1 : (toMat fun j => z (i, j)).det = 1 := hV (hz i)
      rw [map_add, clm_eval_det, h1, eval_C]; ring
  have h := hv _ hmem
  rwa [differential_add', differential_C', add_zero] at h

private theorem clm_eval (x : Fin (Fintype.card n + 1) × (n × n) → L) (k : Fin (Fintype.card n))
    (a b : n) :
    (clMap n L).eval x (k, (a, b)) = (adjugate (toMat fun j => x (k.castSucc, j)) *
      toMat fun j => x (k.succ, j)) a b := by
  have h : (eval x).mapMatrix (adjugate (slotMat (n := n) (L := L) k.castSucc) *
      slotMat (n := n) (L := L) k.succ) = adjugate (toMat fun j => x (k.castSucc, j)) *
        toMat fun j => x (k.succ, j) := by
    rw [map_mul, RingHom.map_adjugate, clm_mapMatrix_slotMat, clm_mapMatrix_slotMat]
  rw [← h]; rfl

/-- `Df(v) = 0` gives `v_k x_k⁻¹ x_{k+1} = v_{k+1}`: differentiate
`X_k · adj(X_k) X_{k+1} = det(X_k) X_{k+1}`. -/
private theorem clm_rel {V : Set (n × n → L)} (hV : V ⊆ SLvar n L)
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
  simp only [differential_sum', differential_mul', differential_X', h0, clm_ddet hV hv,
    mul_zero, zero_add, add_zero, eval_X, clm_eval_det] at h
  have h1 : (toMat fun j => x (k.castSucc, j)).det = 1 := hV (hx _)
  rw [h1, one_mul] at h
  change _ = v (k.succ, (a, c))
  rw [mul_apply, ← h]
  refine Finset.sum_congr rfl fun b _ => ?_
  have := clm_eval x k b c
  simp only [PolyMap.eval] at this
  rw [this, mul_comm]; rfl


/-- The linear algebra of BDH with the trace form: if `v_i = Y_i x_i - x_i Y_i` satisfy `v_k x_k⁻¹
x_{k+1} = v_{k+1}`, then `w = v_i x_i⁻¹` does not depend on `i` and is trace-orthogonal to every
centraliser `C(x_i)`; if these span `gl_N`, `v = 0`. -/
private theorem clm_linalg {m : ℕ} (Xs Ys : Fin (m + 1) → Matrix n n L)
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


private theorem clm_sandwich {A B H H' : Matrix n n L} (hH : H' * H = 1) :
    H * A * H' * (H * B * H') = H * (A * B) * H' := by
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc H' H, hH, Matrix.one_mul]

/-- **The base point** (D4): `x₀ = g`, `x_{r} = h_r g h_r⁻¹` with `h_r = b u_r b⁻¹`, `u_r = 1 +
Σ_{j ≠ r} E_{rj}`, `b⁻¹ g b` diagonal. The centralisers of the `x_i` span `gl_N` (H4), so a
matrix trace-orthogonal to all of them is `0`. -/
private theorem clm_point [IsAlgClosed L] {g : SpecialLinearGroup n L}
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
    rw [clm_sandwich hb'b, mul_nonsing_inv _ (hu r), Matrix.mul_one, hbb]
  have hH'H : ∀ r, H' r * H r = 1 := fun r => by
    simp only [H, H']
    rw [clm_sandwich hb'b, nonsing_inv_mul _ (hu r), Matrix.mul_one, hbb]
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
      rw [hg', clm_sandwich hb'b, clm_sandwich hb'b, diagonal_mul_diagonal,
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
      have := clm_sandwich (A := b * diagonal (dd r) * b') (B := (g : Matrix n n L)) (hH'H r)
      have h2 := clm_sandwich (A := (g : Matrix n n L)) (B := b * diagonal (dd r) * b') (hH'H r)
      rw [this, h2, comm0]
    ext a c
    simpa [trace_single_mul] using hall (single c a 1)


/-- A non-singular point has a zero tangent space to its fibre. -/
private theorem clm_tangent_fib {ι κ : Type} [Fintype ι] {P : Set (ι → L)} {f : PolyMap L ι κ}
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

/-- **Proposition 4.1** (BDH), for `SL_N`, `ℓ = N + 1`. For `g` regular semisimple and `V = Cl(g)`:
(first part) the derivative of `f` is non-singular at some point of `V^ℓ`; (statement) `f : V^ℓ →
G^{ℓ-1}` is dominant. -/
theorem clMap_spec (hT : TextbookFacts) [IsAlgClosed L] (hn : 2 ≤ Fintype.card n)
    {g : SpecialLinearGroup n L} (hg : IsRegSS (g : Matrix n n L)) :
    (∃ x ∈ powSet (Fintype.card n + 1) (clVar (g : Matrix n n L)),
      IsNonsingAt (powSet (Fintype.card n + 1) (clVar (g : Matrix n n L))) (clMap n L) x) ∧
    zcl ((clMap n L).eval '' powSet (Fintype.card n + 1) (clVar (g : Matrix n n L))) =
      powSet (Fintype.card n) (SLvar n L) := by
  set N := Fintype.card n with hN
  obtain ⟨xs, hxs, hspan⟩ := clm_point hg
  obtain ⟨x, hx⟩ : ∃ x : Fin (N + 1) × (n × n) → L, ∀ i, (fun j => x (i, j)) = matPt (xs i) :=
    ⟨fun p => xs p.1 p.2.1 p.2.2, fun i => rfl⟩
  have hClSL : clVar (g : Matrix n n L) ⊆ SLvar n L := by
    rintro _ ⟨y, rfl⟩
    change (toMat (matPt _)).det = 1
    rw [toMat_matPt', det_mul, det_mul, y.2, g.2, (y⁻¹).2, one_mul, one_mul]
  have hxV : x ∈ powSet (N + 1) (clVar (g : Matrix n n L)) := fun i => by
    rw [hx]; exact hxs i
  have hdet : ∀ i, (xs i).det = 1 := fun i => by
    have := hClSL (hxs i)
    rwa [SLvar, Set.mem_ofPred_eq, toMat_matPt'] at this
  -- the derivative is non-singular at `x`
  have hns : IsNonsingAt (powSet (N + 1) (clVar (g : Matrix n n L))) (clMap n L) x := by
    intro v hv h0
    have hY : ∀ i, ∃ Y : Matrix n n L,
        (fun j => v (i, j)) = matPt (Y * xs i - xs i * Y) := fun i => by
      have h := clm_tangent_slot hv i
      rw [hx] at h
      simpa only [toMat_matPt'] using (tangentSpace_clVar hT hn hg (hxs i) _).1 h
    choose Ys hYs using hY
    have hrel := clm_rel hClSL hxV hv h0
    simp only [hYs, hx, toMat_matPt'] at hrel
    have hzero := clm_linalg xs Ys hdet hrel hspan
    funext ⟨i, p⟩
    have := congrFun (hYs i) p
    rw [this, hzero i]; rfl
  refine ⟨⟨x, hxV, hns⟩, ?_⟩
  -- dominance
  obtain ⟨-, hClirr, hCldim, -⟩ := clVar_spec hT hn hg
  obtain ⟨hPirr, hPdim⟩ := clm_powSet_spec hT hClirr hCldim (N + 1)
  obtain ⟨hSLirr, hSLdim⟩ := hT.2.2.2.2.2.2.2.2.2.1 L n
  obtain ⟨hQirr, hQdim⟩ := clm_powSet_spec hT hSLirr hSLdim N
  set P := powSet (N + 1) (clVar (g : Matrix n n L))
  have hZW : zcl ((clMap n L).eval '' P) ⊆ powSet N (SLvar n L) := by
    refine zcl_subset' (isZariskiClosed_powSet hSLirr.1 _) ?_
    rintro _ ⟨z, hz, rfl⟩ k
    have e : (toMat fun j => (clMap n L).eval z (k, j)) =
        adjugate (toMat fun j => z (k.castSucc, j)) * toMat fun j => z (k.succ, j) := by
      ext a b; exact clm_eval z k a b
    change (toMat fun j => (clMap n L).eval z (k, j)).det = 1
    rw [e, det_mul, det_adjugate, hClSL (hz _), hClSL (hz _), one_pow, one_mul]
  have hfcl := isZariskiClosed_fib hPirr.1 (clMap n L) ((clMap n L).eval x)
  have hxF : x ∈ fib P (clMap n L) ((clMap n L).eval x) := ⟨hxV, rfl⟩
  rw [eq_sUnion_isIrredComponent hfcl] at hxF
  obtain ⟨C, hC, hxC⟩ := hxF
  have hlow := hT.1 L _ _ P (clMap n L) hPirr x hxV C hC
  have hCdim := vdim_component_le_finrank_tangentSpace hC hxC
  rw [clm_tangent_fib hns, finrank_bot, Nat.cast_zero] at hCdim
  have hlow' : vdim P ≤ vdim (zcl ((clMap n L).eval '' P)) :=
    hlow.trans ((add_le_add hCdim le_rfl).trans (by rw [zero_add]))
  by_contra hne
  have hlt := vdim_lt_of_ssubset hQirr (isZariskiClosed_zcl _) hZW hne
  have harith : (N + 1) * (N ^ 2 - N) = N * slDim n := by
    obtain ⟨m, hm⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
    rw [slDim, ← hN, hm, Nat.sub_eq_of_eq_add (show (m + 2) ^ 2 = (m + 2) * (m + 1) + (m + 2) by
      ring), Nat.sub_eq_of_eq_add (show (m + 2) ^ 2 = (m + 3) * (m + 1) + 1 by ring)]
    ring
  rw [hQdim, ← harith, ← hPdim] at hlt
  exact absurd (hlow'.trans_lt hlt) (lt_irrefl _)

end Main

end BDH21
