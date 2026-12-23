import DiameterSLn.External.BoundedRankPrime.ClVar
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Tangent.Group

/-!
# [BDH21] helper H5: the tangent space of `Cl(g)`

BDH: `T_{x} Cl(x) = φ(𝔤)`, `φ(Y) = Ad_x(Y) - Y`; stated here after translation by `x` (`{Yx - xY}`),
in `gl_N`.

* `⊇`: for `M` with `M² = 0` and `det(1 + tM) = 1`, the polynomial curve
  `t ↦ (1 + tM) x (1 - tM) = x + t[M, x] - t² MxM` lies in `Cl(g)`, so `[M, x] ∈ T_x`. The
  matrices `E_ab` (`a ≠ b`) and `(1 - E_ba) E_ab (1 + E_ba) = E_ab + E_aa - E_bb - E_ba` are of
  this form, so `[Y, x] ∈ T_x` for every trace-zero `Y`. A trace-one `Z` commuting with `x`
  (a conjugate of `E_aa` in an eigenbasis) gives every `Y` (no assumption on the characteristic).
* `⊆`: generic smoothness (`exists_finrank_tangentSpace_eq_vdim`) gives `x₀ ∈ Cl(g)` with
  `dim T_{x₀} = dim Cl(g) = N² - N`; homogeneity (`finrank_tangentSpace_le`) gives
  `dim T_x ≤ N² - N` for every `x ∈ Cl(g)`, and `dim {[Y, x]} ≥ N² - N` by
  `finrank_centralizer_le`.
-/

namespace BDH21

open BDH MvPolynomial Matrix StarAux

variable {n : Type} [Fintype n] [DecidableEq n] {L : Type} [Field L]

/-- A polynomial curve `t ↦ x + t v + t² w` in `X` has tangent `v` at `x`. -/
private theorem clt_curve {ι : Type} [Fintype ι] [Infinite L] {S : Set (ι → L)}
    {x v w : ι → L} (h : ∀ t : L, x + t • v + t ^ 2 • w ∈ S) : v ∈ tangentSpace S x := by
  simp only [tangentSpace, Submodule.mem_iInf, LinearMap.mem_ker]
  intro f hf
  let c : PolyMap L Unit ι := fun j => C (x j) + X () * C (v j) + X () ^ 2 * C (w j)
  have hc : ∀ p : Unit → L, c.eval p = x + p () • v + p () ^ 2 • w := by
    intro p; funext j; simp [c, PolyMap.eval, mul_comm]
  have h0 : bind₁ c f = 0 := MvPolynomial.funext fun p => by
    rw [eval_bind₁', hc, map_zero]
    exact mem_vanishingIdeal'.1 hf _ (h _)
  have h1 := differential_bind₁' c f 0 (fun _ => 1)
  have hd : (fun j => differential (c j) 0 (fun _ => 1)) = v := by
    funext j
    simp [c, differential_add', differential_mul', differential_C', differential_X', pow_two]
  rw [h0, hc, hd] at h1
  simpa [differential_apply'] using h1.symm

/-- `Cl(g)` is stable under conjugation by `SL_N(L)`. -/
private theorem clt_conj_mem {g : SpecialLinearGroup n L} {A B : Matrix n n L} (hA : A.det = 1)
    (hAB : A * B = 1) {x : n × n → L} (hx : x ∈ clVar (g : Matrix n n L)) :
    matPt (A * toMat x * B) ∈ clVar (g : Matrix n n L) := by
  obtain ⟨y, rfl⟩ := hx
  obtain ⟨A', hA'⟩ : ∃ A' : SpecialLinearGroup n L, (A' : Matrix n n L) = A := ⟨⟨A, hA⟩, rfl⟩
  refine ⟨A' * y, ?_⟩
  have hB : B = adjugate A := by
    have := congrArg (adjugate A * ·) hAB
    simp only [← Matrix.mul_assoc, adjugate_mul, hA, one_smul, Matrix.one_mul,
      Matrix.mul_one] at this
    exact this
  rw [toMat_matPt', _root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv A', hA', hB]
  simp only [Matrix.mul_assoc]

/-- `Y ↦ Y x - x Y`. -/
private noncomputable def cltAd (x : n × n → L) : Matrix n n L →ₗ[L] (n × n → L) where
  toFun Y := matPt (Y * toMat x - toMat x * Y)
  map_add' Y Z := by
    rw [Matrix.add_mul, Matrix.mul_add]
    funext p
    simp only [matPt, Pi.add_apply, Matrix.add_apply, Matrix.sub_apply]
    ring
  map_smul' c Y := by
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
    rfl

/-- Square-zero `M` with `det(1 + tM) = 1`: `[M, x] ∈ T_x Cl(g)`. -/
private theorem clt_nil_mem [Infinite L] {g : SpecialLinearGroup n L} {M : Matrix n n L}
    (hM : M * M = 0) (hdet : ∀ t : L, (1 + t • M).det = 1) {x : n × n → L}
    (hx : x ∈ clVar (g : Matrix n n L)) :
    M ∈ (tangentSpace (clVar (g : Matrix n n L)) x).comap (cltAd x) := by
  refine clt_curve (w := matPt (-(M * toMat x * M))) fun t => ?_
  have hAB : (1 + t • M) * (1 - t • M) = 1 := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hM, smul_zero, smul_zero, sub_zero, sub_add_cancel]
  have h := clt_conj_mem (hdet t) hAB hx
  convert h using 1
  have e : (1 + t • M) * toMat x * (1 - t • M) =
      toMat x + t • (M * toMat x - toMat x * M) + t ^ 2 • (-(M * toMat x * M)) := by
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul]
    module
  rw [e]
  rfl

/-- The square-zero matrices used: `E_ab` and `(1 - E_ba) E_ab (1 + E_ba)`, `a ≠ b`. -/
private theorem clt_single_mem [Infinite L] {g : SpecialLinearGroup n L} {x : n × n → L}
    (hx : x ∈ clVar (g : Matrix n n L)) {a b : n} (hab : a ≠ b) :
    single a b (1 : L) ∈ (tangentSpace (clVar (g : Matrix n n L)) x).comap (cltAd x) := by
  refine clt_nil_mem (single_mul_single_of_ne (1 : L) a b a hab.symm 1) (fun t => ?_) hx
  rw [smul_single, smul_eq_mul, mul_one]
  exact det_transvection_of_ne a b hab t

private theorem clt_diag_mem [Infinite L] {g : SpecialLinearGroup n L} {x : n × n → L}
    (hx : x ∈ clVar (g : Matrix n n L)) {a b : n} (hab : a ≠ b) :
    single a a (1 : L) - single b b 1 ∈
      (tangentSpace (clVar (g : Matrix n n L)) x).comap (cltAd x) := by
  set E := single b a (1 : L)
  set F := single a b (1 : L)
  have hEE : E * E = 0 := single_mul_single_of_ne (1 : L) b a b hab 1
  have hinv : (1 + E) * (1 - E) = 1 := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hEE, sub_zero,
      sub_add_cancel]
  have hinv' : (1 - E) * (1 + E) = 1 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hEE, add_zero,
      add_sub_cancel_right]
  set M := (1 - E) * F * (1 + E)
  have hM : M * M = 0 := by
    have : M * M = (1 - E) * (F * ((1 + E) * (1 - E)) * F) * (1 + E) := by
      simp only [M, Matrix.mul_assoc]
    rw [this, hinv, Matrix.mul_one, single_mul_single_of_ne (1 : L) a b a hab.symm 1,
      Matrix.mul_zero,
      Matrix.zero_mul]
  have hdet : ∀ t : L, (1 + t • M).det = 1 := by
    intro t
    have : 1 + t • M = (1 - E) * (1 + t • F) * (1 + E) := by
      rw [Matrix.mul_add (1 - E) 1 (t • F), Matrix.mul_one, Matrix.add_mul _ _ (1 + E), hinv',
        Matrix.mul_smul, Matrix.smul_mul]
    rw [this, det_mul, det_mul]
    have h1 : (1 + E).det = 1 := det_transvection_of_ne b a hab.symm 1
    have h2 : (1 - E).det = 1 := by
      have := congrArg det hinv'
      rwa [det_mul, h1, mul_one, det_one] at this
    have h3 : (1 + t • F).det = 1 := by
      rw [smul_single, smul_eq_mul, mul_one]
      exact det_transvection_of_ne a b hab t
    rw [h1, h2, h3, one_mul, one_mul]
  have hMeq : M = F + single a a 1 - single b b 1 - E := by
    simp only [M, E, F, Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul,
      single_mul_single_same, mul_one]
    abel
  have hMm := clt_nil_mem hM hdet hx
  have hFm := clt_single_mem hx hab
  have hEm := clt_single_mem hx hab.symm
  have : single a a (1 : L) - single b b 1 = M - F + E := by rw [hMeq]; abel
  rw [this]
  exact Submodule.add_mem _ (Submodule.sub_mem _ hMm hFm) hEm

/-- `Y - tr(Y) E_{a₀a₀}` lies in the preimage of `T_x`. -/
private theorem clt_trace_mem [Infinite L] {g : SpecialLinearGroup n L} {x : n × n → L}
    (hx : x ∈ clVar (g : Matrix n n L)) (a₀ : n) (Y : Matrix n n L) :
    Y - trace Y • single a₀ a₀ (1 : L) ∈
      (tangentSpace (clVar (g : Matrix n n L)) x).comap (cltAd x) := by
  set f : n → n → Matrix n n L := fun a b =>
    if a = b then Y a a • (single a a (1 : L) - single a₀ a₀ 1) else Y a b • single a b 1
  have hf : ∀ a b, f a b = Y a b • single a b 1 - if a = b then Y a a • single a₀ a₀ 1 else 0 := by
    intro a b
    by_cases h : a = b
    · subst h; simp [f, smul_sub]
    · simp [f, h]
  have heq : Y - trace Y • single a₀ a₀ (1 : L) = ∑ a, ∑ b, f a b := by
    have hY := matrix_eq_sum_single Y
    simp only [hf, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, trace,
      diag, Finset.sum_smul, smul_single, smul_eq_mul, mul_one]
    rw [← hY]
  rw [heq]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
  by_cases h : a = b
  · subst h
    simp only [f, ite_true]
    refine Submodule.smul_mem _ _ ?_
    by_cases h0 : a = a₀
    · subst h0; simp
    · exact clt_diag_mem hx h0
  · simp only [f, h, ite_false]
    exact Submodule.smul_mem _ _ (clt_single_mem hx h)

/-- A matrix commuting with `x ∈ Cl(g)` of trace `1`. -/
private theorem clt_exists_trace_one [IsAlgClosed L] {g : SpecialLinearGroup n L}
    (hg : IsRegSS (g : Matrix n n L)) (a₀ : n) {x : n × n → L}
    (hx : x ∈ clVar (g : Matrix n n L)) :
    ∃ Z : Matrix n n L, Z * toMat x = toMat x * Z ∧ trace Z = 1 := by
  obtain ⟨U, d, -, hU⟩ :=
    exists_units_conj_diagonal (IsAlgClosed.splits _) (Polynomial.nodup_roots hg)
  obtain ⟨y, rfl⟩ := hx
  set V : Matrix n n L := (y : Matrix n n L) * U.val
  set V' : Matrix n n L := (U⁻¹).val * ((y⁻¹ : SpecialLinearGroup n L) : Matrix n n L)
  have hVV : V' * V = 1 := by
    have : ((y⁻¹ : SpecialLinearGroup n L) : Matrix n n L) * (y : Matrix n n L) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    simp only [V, V', Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _ (y : Matrix n n L), this, Matrix.one_mul, Units.inv_mul]
  have hx : toMat (matPt ((y : Matrix n n L) * (g : Matrix n n L) *
      ((y⁻¹ : SpecialLinearGroup n L) :
      Matrix n n L))) = V * diagonal d * V' := by
    rw [toMat_matPt', ← hU]
    simp only [V, V', Matrix.mul_assoc, Units.mul_inv_cancel_left]
  refine ⟨V * single a₀ a₀ 1 * V', ?_, ?_⟩
  · rw [hx]
    have hc : single a₀ a₀ (1 : L) * diagonal d = diagonal d * single a₀ a₀ 1 := by
      ext i j
      by_cases hi : i = a₀ <;> by_cases hj : j = a₀ <;> simp [single, hi, hj, eq_comm] <;> aesop
    calc V * single a₀ a₀ 1 * V' * (V * diagonal d * V')
        = V * (single a₀ a₀ 1 * (V' * V) * diagonal d) * V' := by
          simp only [Matrix.mul_assoc]
      _ = V * diagonal d * (V' * V) * single a₀ a₀ 1 * V' := by
          rw [hVV, Matrix.mul_one, hc, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  · rw [trace_mul_cycle, hVV, Matrix.one_mul, trace_single_eq_same]

/-- **H5** (BDH). For `g ∈ SL_N(L)` regular semisimple and every `x ∈ Cl(g)`, `T_x Cl(g) = {Y x -
x Y : Y ∈ gl_N}`. -/
theorem tangentSpace_clVar (hT : TextbookFacts) [IsAlgClosed L] (hn : 2 ≤ Fintype.card n)
    {g : SpecialLinearGroup n L} (hg : IsRegSS (g : Matrix n n L)) {x : n × n → L}
    (hx : x ∈ clVar (g : Matrix n n L)) (v : n × n → L) :
    v ∈ tangentSpace (clVar (g : Matrix n n L)) x ↔
      ∃ Y : Matrix n n L, v = matPt (Y * toMat x - toMat x * Y) := by
  have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨a₀⟩ := this
  set Cl := clVar (g : Matrix n n L)
  set T' := (tangentSpace Cl x).comap (cltAd x)
  -- `⊇`
  have hall : ∀ Y, Y ∈ T' := by
    obtain ⟨Z, hZx, hZ⟩ := clt_exists_trace_one hg a₀ hx
    have hZm : Z ∈ T' := by
      change cltAd x Z ∈ tangentSpace Cl x
      have : cltAd x Z = 0 := by
        change matPt (Z * toMat x - toMat x * Z) = 0
        rw [hZx, sub_self]; rfl
      rw [this]; exact Submodule.zero_mem _
    have hE : single a₀ a₀ (1 : L) ∈ T' := by
      have := clt_trace_mem hx a₀ Z
      rw [hZ, one_smul] at this
      simpa using Submodule.sub_mem _ hZm this
    intro Y
    have := Submodule.add_mem _ (clt_trace_mem hx a₀ Y) (Submodule.smul_mem _ (trace Y) hE)
    rwa [sub_add_cancel] at this
  have hle : LinearMap.range (cltAd x) ≤ tangentSpace Cl x := by
    rintro _ ⟨Y, rfl⟩; exact hall Y
  -- `⊆`: dimensions
  obtain ⟨heq, hirr, hdim, -⟩ := clVar_spec hT hn hg
  obtain ⟨x₀, hx₀, hdim₀⟩ := TangentAux.exists_finrank_tangentSpace_eq_vdim hirr
  rw [hdim] at hdim₀
  have hT₀ : Module.finrank L (tangentSpace Cl x₀) = Fintype.card n ^ 2 - Fintype.card n := by
    exact_mod_cast hdim₀
  have hTx : Module.finrank L (tangentSpace Cl x) ≤ Fintype.card n ^ 2 - Fintype.card n := by
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨y₀, rfl⟩ := hx₀
    set P : SpecialLinearGroup n L := y₀ * y⁻¹
    have hPQ : (P : Matrix n n L) * ((P⁻¹ : SpecialLinearGroup n L) : Matrix n n L) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have hQP : ((P⁻¹ : SpecialLinearGroup n L) : Matrix n n L) * (P : Matrix n n L) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    have h := TangentAux.finrank_tangentSpace_le (Y := Cl) (P : Matrix n n L)
      ((P⁻¹ : SpecialLinearGroup n L) : Matrix n n L) _ _ hQP hQP
      (fun z hz => clt_conj_mem P.2 hPQ hz)
      (matPt ((y : Matrix n n L) * (g : Matrix n n L) *
        ((y⁻¹ : SpecialLinearGroup n L) : Matrix n n L)))
    have e : matPt ((P : Matrix n n L) * toMat (matPt ((y : Matrix n n L) * (g : Matrix n n L) *
        ((y⁻¹ : SpecialLinearGroup n L) : Matrix n n L))) *
        ((P⁻¹ : SpecialLinearGroup n L) : Matrix n n L)) =
        matPt ((y₀ : Matrix n n L) * (g : Matrix n n L) *
          ((y₀⁻¹ : SpecialLinearGroup n L) : Matrix n n L)) := by
      have hS : P * (y * g * y⁻¹) * P⁻¹ = y₀ * g * y₀⁻¹ := by simp [P, mul_assoc]
      have := congrArg (fun s : SpecialLinearGroup n L => matPt (s : Matrix n n L)) hS
      simpa only [toMat_matPt', Matrix.SpecialLinearGroup.coe_mul] using this
    rw [e] at h
    exact h.trans hT₀.le
  have hreg : IsRegSS (toMat x) := by
    have := (heq ▸ hx : x ∈ charpolyVar n (g : Matrix n n L).charpoly).2
    unfold IsRegSS; rw [this]; exact hg
  have hker : Module.finrank L (LinearMap.ker (cltAd x)) ≤ Fintype.card n := by
    refine le_trans ?_ (finrank_centralizer_le hreg)
    rw [← Subalgebra.finrank_toSubmodule]
    refine Submodule.finrank_mono fun Y hY => ?_
    rw [LinearMap.mem_ker] at hY
    change Y ∈ Subalgebra.centralizer L _
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ rfl
    have : Y * toMat x - toMat x * Y = 0 := matPt_injective hY
    exact (sub_eq_zero.1 this).symm
  have hrn := LinearMap.finrank_range_add_finrank_ker (cltAd x)
  simp only [Module.finrank_matrix, Module.finrank_self, mul_one] at hrn
  have hrange : Module.finrank L (tangentSpace Cl x) ≤
      Module.finrank L (LinearMap.range (cltAd x)) := by
    have : Fintype.card n ≤ Fintype.card n * Fintype.card n := Nat.le_mul_self _
    rw [sq] at hTx
    omega
  have hEq := Submodule.eq_of_le_of_finrank_le hle hrange
  rw [← hEq, LinearMap.mem_range]
  constructor
  · rintro ⟨Y, rfl⟩; exact ⟨Y, rfl⟩
  · rintro ⟨Y, rfl⟩; exact ⟨Y, rfl⟩

end BDH21
