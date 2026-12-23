import DiameterSLn.External.Gerhardt.LieDense
import DiameterSLn.External.Gerhardt.TorusCurve

/-!
# The torus grading

Coordinates `Fin 3 × r` (blocks `+, −, 0` of size `r`), weights `wt(+, −, 0) = (1, −1, 0)`
(`wtZ`). For mutually inverse `S, S'` put

* `d(t) = S · diag(t^{wt}) · S'` (`torusD`), the torus `D`;
* `h_D = S · diag(wt) · S'` (`hD`), its tangent vector at `1`;
* `π_k X = S · ((S' X S)_{pq} if wt(p) − wt(q) = k, else 0) · S'` (`wtProj`), the projection to the
  weight-`k` space of `Ad(D)` on `gl(V)`; `k ∈ {−2, …, 2}` (zero otherwise).

**Lemma 8.2.** If `d(t) ∈ \bar H` for all `t` in an infinite set `A ⊆ F^×`, then
`h_D ∈ L = lieSub H` (`hD_mem_lieSub`, T4) and `π_k L ⊆ L` for every `k` (`wtProj_mem_lieSub`).

*Proof of the second claim.* `Ad(d(t)) X = ∑_k t^k π_k X`, so
`t² Ad(d(t)) X = ∑_{j<5} t^j π_{j−2} X ∈ L` for `t ∈ A` (`Ad`-stability, T2). In `V/L` this is a
polynomial in `t` with vector coefficients vanishing at infinitely many points; applying any linear
functional gives a scalar polynomial with infinitely many roots, so every coefficient lies in `L`
(`GradingAux.mem_of_sum_pow_smul_mem`, the Vandermonde step). No division by `2`: every
characteristic.

`grading_of_not_isOfFinOrder` supplies `A = {x^k}` from one `g = d(x) ∈ H`, `x` of infinite order.
-/

open Matrix BDH BDH.StarAux

namespace Cited.Gerhardt

section Defs

variable {F : Type*} [Field F] {r : Type*} [Fintype r] [DecidableEq r]

/-- The weights `(1, −1, 0)` of the blocks `+, −, 0`. -/
def wtZ : Fin 3 → ℤ := ![1, -1, 0]

/-- The torus `d(t) = S · diag(t·1, t⁻¹·1, 1) · S'`. -/
def torusD (S S' : Matrix (Fin 3 × r) (Fin 3 × r) F) (t : F) : Matrix (Fin 3 × r) (Fin 3 × r) F :=
  S * diagonal (fun p => t ^ wtZ p.1) * S'

/-- `h_D = S · diag(1, −1, 0) · S'`, the tangent vector of the torus at `1`. -/
def hD (S S' : Matrix (Fin 3 × r) (Fin 3 × r) F) : Matrix (Fin 3 × r) (Fin 3 × r) F :=
  S * diagonal (fun p => (wtZ p.1 : F)) * S'

/-- The weight-`k` projection `π_k` for `Ad(D)` on `gl(V)` (in the frame `S`). -/
def wtProj (S S' : Matrix (Fin 3 × r) (Fin 3 × r) F) (k : ℤ) (X : Matrix (Fin 3 × r) (Fin 3 × r) F) :
    Matrix (Fin 3 × r) (Fin 3 × r) F :=
  S * Matrix.of (fun p q => if wtZ p.1 - wtZ q.1 = k then (S' * X * S) p q else 0) * S'

end Defs

namespace GradingAux

variable {F : Type*} [Field F]

/-- **Vandermonde step.** If `∑_{j<n} t^j v_j ∈ L` for infinitely many `t`, then every `v_j ∈ L`. -/
theorem mem_of_sum_pow_smul_mem {V : Type*} [AddCommGroup V] [Module F V] (L : Submodule F V)
    (n : ℕ) (v : ℕ → V) {A : Set F} (hA : A.Infinite)
    (h : ∀ t ∈ A, ∑ j ∈ Finset.range n, t ^ j • v j ∈ L) {j : ℕ} (hj : j < n) : v j ∈ L := by
  rw [← Submodule.Quotient.mk_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff F _).1 fun φ => ?_
  set p : Polynomial F :=
    ∑ i ∈ Finset.range n, Polynomial.C (φ (L.mkQ (v i))) * Polynomial.X ^ i
  have hp : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot p (hA.mono fun t ht => ?_)
    have h1 : L.mkQ (∑ j ∈ Finset.range n, t ^ j • v j) = 0 :=
      (Submodule.Quotient.mk_eq_zero L).2 (h t ht)
    have h2 := congrArg φ h1
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h2
    change p.eval t = 0
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [← h2]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have := congrArg (fun q : Polynomial F => q.coeff j) hp
  simpa [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hj] using this

variable {r : Type*} [Fintype r] [DecidableEq r]

theorem wtZ_bound (i : Fin 3) : -1 ≤ wtZ i ∧ wtZ i ≤ 1 := by
  fin_cases i <;> simp [wtZ]

/-- `t² · Ad(d(t)) X = ∑_{j<5} t^j π_{j−2} X`. -/
theorem conj_torusD_eq_sum (S S' : Matrix (Fin 3 × r) (Fin 3 × r) F) {t : F} (ht : t ≠ 0)
    (X : Matrix (Fin 3 × r) (Fin 3 × r) F) :
    t ^ 2 • (torusD S S' t * X * torusD S S' t⁻¹) =
      ∑ j ∈ Finset.range 5, t ^ j • wtProj S S' ((j : ℤ) - 2) X := by
  have hL : torusD S S' t * X * torusD S S' t⁻¹ =
      S * (diagonal (fun p : Fin 3 × r => t ^ wtZ p.1) * (S' * X * S) *
        diagonal (fun p : Fin 3 × r => t⁻¹ ^ wtZ p.1)) * S' := by
    simp only [torusD, Matrix.mul_assoc]
  have hR : ∀ j : ℕ, t ^ j • wtProj S S' ((j : ℤ) - 2) X = S * (t ^ j • Matrix.of
      (fun p q : Fin 3 × r => if wtZ p.1 - wtZ q.1 = (j : ℤ) - 2 then (S' * X * S) p q else 0)) * S' := by
    intro j; simp only [wtProj, Matrix.mul_smul, Matrix.smul_mul]
  have hs : ∀ (c : F) (N : Matrix (Fin 3 × r) (Fin 3 × r) F), c • (S * N * S') = S * (c • N) * S' :=
    fun c N => by simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [hL, Finset.sum_congr rfl fun j _ => hR j, ← Finset.sum_mul, ← Finset.mul_sum, hs]
  congr 2
  ext ⟨i, a⟩ ⟨k, b⟩
  simp only [Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.sum_apply,
    Matrix.of_apply, smul_eq_mul, Finset.sum_range_succ, Finset.sum_range_zero]
  fin_cases i <;> fin_cases k <;> simp [wtZ]
  all_goals first | (left; field_simp; done) | field_simp

theorem sum_wtProj (S S' : Matrix (Fin 3 × r) (Fin 3 × r) F) (hSS' : S * S' = 1)
    (X : Matrix (Fin 3 × r) (Fin 3 × r) F) :
    ∑ j ∈ Finset.range 5, wtProj S S' ((j : ℤ) - 2) X = X := by
  simp only [wtProj]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have : ∑ j ∈ Finset.range 5, Matrix.of (fun p q : Fin 3 × r =>
      if wtZ p.1 - wtZ q.1 = (j : ℤ) - 2 then (S' * X * S) p q else 0) = S' * X * S := by
    ext ⟨i, a⟩ ⟨k, b⟩
    simp only [Matrix.sum_apply, Matrix.of_apply, Finset.sum_range_succ, Finset.sum_range_zero]
    fin_cases i <;> fin_cases k <;> simp [wtZ]
  rw [this, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hSS', Matrix.one_mul, Matrix.mul_assoc, hSS',
    Matrix.mul_one]

omit [DecidableEq r] in
theorem wtProj_eq_zero (S S' : Matrix (Fin 3 × r) (Fin 3 × r) F) {k : ℤ} (hk : ¬ (-2 ≤ k ∧ k ≤ 2))
    (X : Matrix (Fin 3 × r) (Fin 3 × r) F) : wtProj S S' k X = 0 := by
  have : Matrix.of (fun p q : Fin 3 × r =>
      if wtZ p.1 - wtZ q.1 = k then (S' * X * S) p q else 0) = 0 := by
    ext p q
    have h1 := wtZ_bound p.1
    have h2 := wtZ_bound q.1
    rw [Matrix.of_apply, ite_eq_right_iff.2 (fun h => absurd h (by omega)), Matrix.zero_apply]
  rw [wtProj, this, Matrix.mul_zero, Matrix.zero_mul]

theorem torusD_mul_inv (S S' : Matrix (Fin 3 × r) (Fin 3 × r) F) (hS'S : S' * S = 1) {t : F}
    (ht : t ≠ 0) : torusD S S' t * torusD S S' t⁻¹ = S * S' := by
  have hd : diagonal (fun p : Fin 3 × r => t ^ wtZ p.1) *
      diagonal (fun p : Fin 3 × r => t⁻¹ ^ wtZ p.1) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext p
    rw [_root_.inv_zpow', ← zpow_add₀ ht, add_neg_cancel, zpow_zero]
  calc torusD S S' t * torusD S S' t⁻¹
      = S * (diagonal (fun p : Fin 3 × r => t ^ wtZ p.1) * (S' * S) *
        diagonal (fun p : Fin 3 × r => t⁻¹ ^ wtZ p.1)) * S' := by
          simp only [torusD, Matrix.mul_assoc]
    _ = S * S' := by rw [hS'S, Matrix.mul_one, hd, Matrix.mul_one]

theorem det_torusD (S S' : Matrix (Fin 3 × r) (Fin 3 × r) F) (hSS' : S * S' = 1) {t : F}
    (ht : t ≠ 0) : (torusD S S' t).det = 1 := by
  have hdet : S.det * S'.det = 1 := by rw [← det_mul, hSS', det_one]
  rw [torusD, det_mul, det_mul, det_diagonal, mul_comm (S.det), mul_assoc, hdet, mul_one,
    Fintype.prod_prod_type, Fin.prod_univ_three]
  simp [wtZ, ht]

/-- The torus element `d(t)` as an element of `SL`, with its inverse. -/
theorem exists_torusD_sl (S S' : Matrix (Fin 3 × r) (Fin 3 × r) F) (hSS' : S * S' = 1) {t : F}
    (ht : t ≠ 0) : ∃ g : SpecialLinearGroup (Fin 3 × r) F, (g : Matrix (Fin 3 × r) (Fin 3 × r) F) =
      torusD S S' t ∧ ((g⁻¹ : SpecialLinearGroup (Fin 3 × r) F) : Matrix (Fin 3 × r) (Fin 3 × r) F) =
        torusD S S' t⁻¹ := by
  refine ⟨⟨torusD S S' t, det_torusD S S' hSS' ht⟩, rfl, ?_⟩
  have h1 : torusD S S' t * torusD S S' t⁻¹ = 1 := by
    rw [torusD_mul_inv S S' (mul_eq_one_comm.1 hSS') ht, hSS']
  set g : SpecialLinearGroup (Fin 3 × r) F := ⟨torusD S S' t, det_torusD S S' hSS' ht⟩
  calc ((g⁻¹ : SpecialLinearGroup (Fin 3 × r) F) : Matrix (Fin 3 × r) (Fin 3 × r) F)
      = ((g⁻¹ : SpecialLinearGroup (Fin 3 × r) F) : Matrix (Fin 3 × r) (Fin 3 × r) F) *
          ((g : Matrix (Fin 3 × r) (Fin 3 × r) F) * torusD S S' t⁻¹) := by rw [h1, Matrix.mul_one]
    _ = torusD S S' t⁻¹ := by
      have hgg : ((g⁻¹ : SpecialLinearGroup (Fin 3 × r) F) : Matrix (Fin 3 × r) (Fin 3 × r) F) *
          (g : Matrix (Fin 3 × r) (Fin 3 × r) F) = 1 :=
        congrArg (fun u : SpecialLinearGroup (Fin 3 × r) F => (u : Matrix (Fin 3 × r) (Fin 3 × r) F))
          (inv_mul_cancel g)
      rw [← Matrix.mul_assoc, hgg, Matrix.one_mul]

theorem torusD_pow (S S' : Matrix (Fin 3 × r) (Fin 3 × r) F) (hS'S : S' * S = 1) (x : F)
    (k : ℕ) : torusD S S' (x ^ k) = torusD S S' x ^ k := by
  have hp : (fun p : Fin 3 × r => (x ^ k) ^ wtZ p.1) = (fun p : Fin 3 × r => x ^ wtZ p.1) ^ k := by
    funext p
    rw [Pi.pow_apply, ← zpow_natCast x k, ← zpow_natCast (x ^ wtZ p.1) k, ← _root_.zpow_mul,
      ← _root_.zpow_mul, mul_comm]
  rw [torusD, torusD, TorusCurveAux.conj_pow hS'S, diagonal_pow, hp]

end GradingAux

open GradingAux

variable {F : Type} [Field F] {r : Type} [Fintype r] [DecidableEq r]

/-- **Lemma 8.2 (torus in the closure).** If `d(t) ∈ \bar H` as a point, then `d(t) ∈ zclSub H`. -/
theorem torusD_mem_zclSub (H : Subgroup (SpecialLinearGroup (Fin 3 × r) F))
    {S S' : Matrix (Fin 3 × r) (Fin 3 × r) F} (hSS' : S * S' = 1) {t : F} (ht : t ≠ 0)
    (hd : matPt (torusD S S' t) ∈ zcl (sgSet H)) :
    ∃ g ∈ zclSub H, (g : Matrix (Fin 3 × r) (Fin 3 × r) F) = torusD S S' t := by
  obtain ⟨g, hg, -⟩ := exists_torusD_sl S S' hSS' ht
  exact ⟨g, by rw [mem_zclSub_iff, hg]; exact hd, hg⟩

/-- **Lemma 8.2 (`h_D ∈ L`), T4.** If `d(t) ∈ \bar H` for all `t` in an infinite set `A ⊆ F^×`,
then `h_D ∈ lieSub H`. -/
theorem hD_mem_lieSub (H : Subgroup (SpecialLinearGroup (Fin 3 × r) F))
    {S S' : Matrix (Fin 3 × r) (Fin 3 × r) F} (hSS' : S * S' = 1) {A : Set F} (hA : A.Infinite)
    (hA0 : ∀ t ∈ A, t ≠ 0) (hd : ∀ t ∈ A, matPt (torusD S S' t) ∈ zcl (sgSet H)) :
    matPt (hD S S') ∈ lieSub H :=
  conjDiag_mem_tangentSpace S S' hSS' (fun p => wtZ p.1) hA hA0 hd

/-- **Lemma 8.2 (grading), every characteristic.** If `d(t) ∈ \bar H` for all `t` in an infinite
set `A ⊆ F^×`, then every weight component `π_k X` of every `X ∈ lieSub H` lies in `lieSub H`
(`π_k = 0` for `k ∉ {−2, …, 2}`). -/
theorem wtProj_mem_lieSub (H : Subgroup (SpecialLinearGroup (Fin 3 × r) F))
    {S S' : Matrix (Fin 3 × r) (Fin 3 × r) F} (hSS' : S * S' = 1) {A : Set F} (hA : A.Infinite)
    (hA0 : ∀ t ∈ A, t ≠ 0) (hd : ∀ t ∈ A, matPt (torusD S S' t) ∈ zcl (sgSet H))
    {X : Matrix (Fin 3 × r) (Fin 3 × r) F} (hX : matPt X ∈ lieSub H) (k : ℤ) :
    matPt (wtProj S S' k X) ∈ lieSub H := by
  by_cases hk : -2 ≤ k ∧ k ≤ 2
  swap
  · rw [wtProj_eq_zero S S' hk X]; exact (lieSub H).zero_mem
  set L : Submodule F (Matrix (Fin 3 × r) (Fin 3 × r) F) :=
    (lieSub H).comap (matPtLin (K := F))
  have hmem : ∀ t ∈ A, ∑ j ∈ Finset.range 5, t ^ j • wtProj S S' ((j : ℤ) - 2) X ∈ L := by
    intro t ht
    rw [← conj_torusD_eq_sum S S' (hA0 t ht) X]
    refine L.smul_mem _ ?_
    obtain ⟨g, hg, hgi⟩ := exists_torusD_sl S S' hSS' (hA0 t ht)
    have hgz : g ∈ zclSub H := by rw [mem_zclSub_iff, hg]; exact hd t ht
    have := conj_mem_lieSub H hgz hX
    rwa [hg, hgi] at this
  have := mem_of_sum_pow_smul_mem L 5 (fun j => wtProj S S' ((j : ℤ) - 2) X) hA hmem
    (j := (k + 2).toNat) (by omega)
  have hk' : ((k + 2).toNat : ℤ) - 2 = k := by omega
  simp only [hk'] at this
  exact this

/-- The weight components add up to `X`. -/
theorem sum_wtProj_eq (S S' : Matrix (Fin 3 × r) (Fin 3 × r) F) (hSS' : S * S' = 1)
    (X : Matrix (Fin 3 × r) (Fin 3 × r) F) :
    ∑ j ∈ Finset.range 5, wtProj S S' ((j : ℤ) - 2) X = X :=
  sum_wtProj S S' hSS' X

/-- In the standard frame `S = S' = 1`, `π_k` keeps the blocks `(a, b)` with `wt a − wt b = k`. -/
theorem wtProj_one (k : ℤ) (X : Matrix (Fin 3 × r) (Fin 3 × r) F) :
    wtProj 1 1 k X = Matrix.of fun p q => if wtZ p.1 - wtZ q.1 = k then X p q else 0 := by
  simp [wtProj]

/-- **Lemma 8.2 from one element of infinite order.** If `g ∈ H` is `d(x)` with `x ≠ 0` of infinite
order, then `A = {x^k}` is an infinite subset of `F^×` with `d(t) ∈ \bar H` for `t ∈ A`; hence
`h_D ∈ lieSub H` and `π_k(lieSub H) ⊆ lieSub H` for all `k`. -/
theorem grading_of_not_isOfFinOrder (H : Subgroup (SpecialLinearGroup (Fin 3 × r) F))
    {S S' : Matrix (Fin 3 × r) (Fin 3 × r) F} (hSS' : S * S' = 1) {x : F} (hx0 : x ≠ 0)
    (hx : ¬ IsOfFinOrder x) {g : SpecialLinearGroup (Fin 3 × r) F} (hg : g ∈ H)
    (hgx : (g : Matrix (Fin 3 × r) (Fin 3 × r) F) = torusD S S' x) :
    matPt (hD S S') ∈ lieSub H ∧
      ∀ X : Matrix (Fin 3 × r) (Fin 3 × r) F, matPt X ∈ lieSub H →
        ∀ k : ℤ, matPt (wtProj S S' k X) ∈ lieSub H := by
  set A : Set F := Set.range fun k : ℕ => x ^ k
  have hA : A.Infinite := by
    refine Set.infinite_range_of_injective ?_
    have hu : ¬ IsOfFinOrder (Units.mk0 x hx0) := by
      rwa [← Units.isOfFinOrder_val, Units.val_mk0]
    intro m n hmn
    exact injective_pow_iff_not_isOfFinOrder.2 hu (Units.ext (by simpa using hmn))
  have hA0 : ∀ t ∈ A, t ≠ 0 := by
    rintro _ ⟨k, rfl⟩; exact pow_ne_zero k hx0
  have hd : ∀ t ∈ A, matPt (torusD S S' t) ∈ zcl (sgSet H) := by
    rintro _ ⟨k, rfl⟩
    rw [torusD_pow S S' (mul_eq_one_comm.1 hSS') x k, ← hgx,
      ← Matrix.SpecialLinearGroup.coe_pow g k]
    exact subset_zcl _ ((matPt_mem_sgSet_iff H _).2 (pow_mem hg k))
  exact ⟨hD_mem_lieSub H hSS' hA hA0 hd, fun X hX k => wtProj_mem_lieSub H hSS' hA hA0 hd hX k⟩

end Cited.Gerhardt
