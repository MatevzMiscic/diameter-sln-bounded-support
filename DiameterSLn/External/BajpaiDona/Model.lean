import DiameterSLn.External.BajpaiDona.SL2Sub
import DiameterSLn.External.BajpaiDona.ClosedImage

/-!
# Bajpai–Dona, type A: the model `M = sl_N / (sl_N ∩ k·1)`

`k` is any field and `n` a finite index type (`N = card n`); nothing here needs `k` algebraically
closed or `N ≥ 2`, except that `(3)` needs two indices `i ≠ j`.

* `slSub n k = sl_N = {Z | tr Z = 0}` (a submodule of `Mat_N(k)`), `scalSub n k = sl_N ∩ k·1`
  (a submodule of `sl_N`; it is `⊥` iff `(N : k) ≠ 0`, `scalSub_eq_bot`), and
  `Model n k = M = sl_N ⧸ (sl_N ∩ k·1)`. `mkM Z hZ = [Z]`.
* `rho : SL_N(k) →* (Module.End k M)ˣ`, `ρ(g)[Z] = [g Z g⁻¹]` (`rho_mkM`).
* `beta : M →ₗ[k] M →ₗ[k] k`, `β([Z],[Z']) = tr(Z Z')` (`beta_mkM`), symmetric (`beta_comm`),
  nondegenerate (`beta_separatingLeft`, `beta_nondegenerate`), since the radical of the trace form
  on `sl_N` is `sl_N ∩ k·1` (`exists_eq_smul_one_of_trace_mul_eq_zero`); `ρ`-invariant
  (`beta_rho`).
* `m0 hij = m₀ = [E_ij]` (`i ≠ j`; `i, j` play the roles of `1, N`, as in `SL2Sub`), and
  `beta_rho_m0 : β(ρ(g) m₀, ρ(g') m₀) = τ(g⁻¹ g')` with `τ = tau i j` of `SL2Sub`.
* Faithfulness on `PSL_N`: `rho_eq_one_iff : ρ(g) = 1 ↔ g` is scalar, `rho_eq_rho_iff`, and
  `ker_rho : ρ.ker = (adSL o).ker` (the same kernel as `Ad`, so `ρ` factors injectively through
  the Lean `PGL k o = Ad(SL_N(k))`).
* Coordinates: for any basis `b : Basis ι k M`, `rhoMat b : SL_N(k) →* GL_ι(k)` is `ρ` in the basis
  `b` (`rhoMat_apply`), `rhoPoly b` is a polynomial map with `IsPolyRep (rhoMat b) (rhoPoly b)`
  (`isPolyRep_rhoMat`) and `mdeg ≤ N` (`mdeg_rhoPoly_le`). The basis is arbitrary (e.g.
  `Module.finBasis k (Model n k)`); the polynomials are `ℓ_α(X Z_β adj X)` with `ℓ_α` a linear
  extension of the `α`-th coordinate to `Mat_N` and `Z_β` a trace-zero lift of `b β`.
  `finrank_Model_add`: `dim M + dim (sl_N ∩ k·1) = N² - 1`; `finrank_Model_of_ne_zero`: `dim M = N²
  - 1` if `(N : k) ≠ 0`.

*Proof of the radical.* If `tr(Z Z') = 0` for all `Z' ∈ sl_N`, then `Z' = E_ba` (`a ≠ b`) gives
`Z_ab = 0` and `Z' = E_aa - E_bb` gives `Z_aa = Z_bb`; so `Z` is scalar.

*Proof of faithfulness.* If `g E_ab g⁻¹ = E_ab + c` with `a ≠ b`, then
`0 = g E_ab² g⁻¹ = (E_ab + c)² = 2c E_ab + c²`, whose `(a, a)` entry is `c²`; so `c = 0`, `g`
commutes with every `E_ab` and is scalar. (This is nilpotence argument, in its
simplest form.)
-/

open Matrix Module MvPolynomial BDH BDH.StarAux

namespace Cited.BajpaiDona

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k]

/-! ### The module -/

variable (n k) in
/-- `sl_N(k)`, the trace-zero matrices, as a submodule of `Mat_N(k)`. -/
def slSub : Submodule k (Matrix n n k) := LinearMap.ker (Matrix.traceLinearMap n k k)

omit [DecidableEq n] in
theorem mem_slSub {Z : Matrix n n k} : Z ∈ slSub n k ↔ trace Z = 0 := LinearMap.mem_ker

variable (n k) in
/-- `sl_N ∩ k·1`, as a submodule of `sl_N`. -/
def scalSub : Submodule k (slSub n k) :=
  (Submodule.span k {(1 : Matrix n n k)}).comap (slSub n k).subtype

theorem mem_scalSub {Z : slSub n k} :
    Z ∈ scalSub n k ↔ ∃ c : k, (Z : Matrix n n k) = c • 1 := by
  simp [scalSub, Submodule.mem_span_singleton, eq_comm]

variable (n k) in
/-- The model `M = sl_N / (sl_N ∩ k·1)`. -/
abbrev Model := slSub n k ⧸ scalSub n k

/-- `[Z] ∈ M` for a trace-zero `Z`. -/
def mkM (Z : Matrix n n k) (hZ : trace Z = 0) : Model n k :=
  Submodule.Quotient.mk ⟨Z, mem_slSub.2 hZ⟩

theorem mkM_surjective (m : Model n k) : ∃ Z hZ, mkM (n := n) (k := k) Z hZ = m := by
  obtain ⟨⟨Z, hZ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  exact ⟨Z, mem_slSub.1 hZ, rfl⟩

theorem mkM_eq_mkM_iff {Z Z' : Matrix n n k} (hZ : trace Z = 0) (hZ' : trace Z' = 0) :
    mkM Z hZ = mkM Z' hZ' ↔ ∃ c : k, Z - Z' = c • 1 := by
  rw [mkM, mkM, Submodule.Quotient.eq, mem_scalSub]
  rfl

/-- If `(N : k) ≠ 0`, then `sl_N ∩ k·1 = 0`, so `M = sl_N`. -/
theorem scalSub_eq_bot (hN : (Fintype.card n : k) ≠ 0) : scalSub n k = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun Z hZ => ?_
  obtain ⟨c, hc⟩ := mem_scalSub.1 hZ
  have h1 := mem_slSub.1 Z.2
  rw [hc, trace_smul, trace_one, smul_eq_mul, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact Subtype.ext (by rw [hc, h1, zero_smul]; rfl)
  · exact absurd h1 hN

/-! ### The representation -/

/-- Conjugation by `g` on `sl_N`. -/
def conjSl (g : SpecialLinearGroup n k) : slSub n k →ₗ[k] slSub n k where
  toFun Z := ⟨(g : Matrix n n k) * Z * ((g⁻¹ : SpecialLinearGroup n k) : Matrix n n k), by
    rw [mem_slSub, trace_mul_cycle, inv_mul_coe, Matrix.one_mul]
    exact mem_slSub.1 Z.2⟩
  map_add' Z Z' := Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' c Z := Subtype.ext (by simp)

theorem coe_conjSl (g : SpecialLinearGroup n k) (Z : slSub n k) :
    (conjSl g Z : Matrix n n k) =
      (g : Matrix n n k) * Z * ((g⁻¹ : SpecialLinearGroup n k) : Matrix n n k) := rfl

theorem scalSub_le_comap_conjSl (g : SpecialLinearGroup n k) :
    scalSub n k ≤ (scalSub n k).comap (conjSl g) := by
  intro Z hZ
  obtain ⟨c, hc⟩ := mem_scalSub.1 hZ
  refine mem_scalSub.2 ⟨c, ?_⟩
  rw [coe_conjSl, hc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, mul_inv_coe]

/-- `ρ(g)` as an endomorphism of `M`. -/
def rhoEnd : SpecialLinearGroup n k →* Module.End k (Model n k) where
  toFun g := (scalSub n k).mapQ (scalSub n k) (conjSl g) (scalSub_le_comap_conjSl g)
  map_one' := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun Z => ?_)
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
      Module.End.one_apply]
    congr 1
    exact Subtype.ext (by simp [coe_conjSl])
  map_mul' g g' := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun Z => ?_)
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
      Module.End.mul_apply]
    congr 1
    exact Subtype.ext (by simp [coe_conjSl, Matrix.mul_assoc])

/-- `ρ : SL_N(k) → GL(M)`, `ρ(g)[Z] = [g Z g⁻¹]`. -/
def rho : SpecialLinearGroup n k →* (Module.End k (Model n k))ˣ := (rhoEnd (n := n)).toHomUnits

theorem rho_mkM (g : SpecialLinearGroup n k) (Z : Matrix n n k) (hZ : trace Z = 0) :
    (rho g : Module.End k (Model n k)) (mkM Z hZ) =
      mkM ((g : Matrix n n k) * Z * ((g⁻¹ : SpecialLinearGroup n k) : Matrix n n k))
        (mem_slSub.1 (conjSl g ⟨Z, mem_slSub.2 hZ⟩).2) := rfl

/-! ### The form -/

/-- The trace form `(Z, Z') ↦ tr(Z Z')` on `sl_N`. -/
def traceFormSl : slSub n k →ₗ[k] slSub n k →ₗ[k] k :=
  LinearMap.mk₂ k (fun Z Z' => trace ((Z : Matrix n n k) * (Z' : Matrix n n k)))
    (fun Z₁ Z₂ Z' => by simp [Matrix.add_mul, trace_add])
    (fun c Z Z' => by simp)
    (fun Z Z₁ Z₂ => by simp [Matrix.mul_add, trace_add])
    (fun c Z Z' => by simp)

theorem scalSub_le_ker_traceFormSl :
    scalSub n k ≤ LinearMap.ker (traceFormSl (n := n) (k := k)) := by
  intro Z hZ
  obtain ⟨c, hc⟩ := mem_scalSub.1 hZ
  refine LinearMap.mem_ker.2 (LinearMap.ext fun Z' => ?_)
  change trace ((Z : Matrix n n k) * (Z' : Matrix n n k)) = 0
  rw [hc, Matrix.smul_mul, Matrix.one_mul, trace_smul, mem_slSub.1 Z'.2, smul_zero]

/-- The trace form with the first argument in `M`. -/
def betaL : Model n k →ₗ[k] slSub n k →ₗ[k] k :=
  (scalSub n k).liftQ traceFormSl scalSub_le_ker_traceFormSl

theorem scalSub_le_ker_betaL_flip :
    scalSub n k ≤ LinearMap.ker (betaL (n := n) (k := k)).flip := by
  intro Z hZ
  obtain ⟨c, hc⟩ := mem_scalSub.1 hZ
  refine LinearMap.mem_ker.2 (LinearMap.ext fun m => ?_)
  obtain ⟨Z', rfl⟩ := Submodule.Quotient.mk_surjective _ m
  change trace ((Z' : Matrix n n k) * (Z : Matrix n n k)) = 0
  rw [hc, Matrix.mul_smul, Matrix.mul_one, trace_smul, mem_slSub.1 Z'.2, smul_zero]

/-- `β([Z], [Z']) = tr(Z Z')` on `M`. -/
def beta : Model n k →ₗ[k] Model n k →ₗ[k] k :=
  ((scalSub n k).liftQ betaL.flip scalSub_le_ker_betaL_flip).flip

theorem beta_mkM (Z Z' : Matrix n n k) (hZ : trace Z = 0) (hZ' : trace Z' = 0) :
    beta (mkM Z hZ) (mkM Z' hZ') = trace (Z * Z') := rfl

theorem beta_comm (m m' : Model n k) : beta m m' = beta m' m := by
  obtain ⟨Z, hZ, rfl⟩ := mkM_surjective m
  obtain ⟨Z', hZ', rfl⟩ := mkM_surjective m'
  rw [beta_mkM, beta_mkM, trace_mul_comm]

/-- The radical of the trace form on `sl_N` is `sl_N ∩ k·1`. -/
theorem exists_eq_smul_one_of_trace_mul_eq_zero {Z : Matrix n n k}
    (h : ∀ Z' : Matrix n n k, trace Z' = 0 → trace (Z * Z') = 0) : ∃ c : k, Z = c • 1 := by
  have hoff : ∀ a b, a ≠ b → Z a b = 0 := by
    intro a b hab
    have := h (single b a 1) (trace_single_eq_of_ne _ _ _ hab.symm)
    simpa [trace_mul_single] using this
  have hdiag : ∀ a b, Z a a = Z b b := by
    intro a b
    have := h (single a a 1 - single b b 1) (by simp)
    simpa [Matrix.mul_sub, trace_mul_single, sub_eq_zero] using this
  cases isEmpty_or_nonempty n with
  | inl _ => exact ⟨0, Subsingleton.elim _ _⟩
  | inr hne =>
    obtain ⟨o⟩ := hne
    refine ⟨Z o o, Matrix.ext fun a b => ?_⟩
    rcases eq_or_ne a b with rfl | hab
    · simp [hdiag a o]
    · simp [hoff a b hab, hab]

/-- `β` is nondegenerate: `β(m, ·) = 0` forces `m = 0`. -/
theorem beta_separatingLeft (m : Model n k) (h : ∀ m', beta m m' = 0) : m = 0 := by
  obtain ⟨Z, hZ, rfl⟩ := mkM_surjective m
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_trace_mul_eq_zero fun Z' hZ' => h (mkM Z' hZ')
  exact (Submodule.Quotient.mk_eq_zero _).2 (mem_scalSub.2 ⟨c, hc⟩)

theorem beta_nondegenerate : (beta (n := n) (k := k)).Nondegenerate := by
  refine ⟨fun m h => beta_separatingLeft m h, fun m h => beta_separatingLeft m fun m' => ?_⟩
  rw [beta_comm]
  exact h m'

/-- `β` is `ρ`-invariant. -/
theorem beta_rho (g : SpecialLinearGroup n k) (m m' : Model n k) :
    beta ((rho g : Module.End k (Model n k)) m) ((rho g : Module.End k (Model n k)) m') =
      beta m m' := by
  obtain ⟨Z, hZ, rfl⟩ := mkM_surjective m
  obtain ⟨Z', hZ', rfl⟩ := mkM_surjective m'
  rw [rho_mkM, rho_mkM, beta_mkM, beta_mkM]
  have e : (g : Matrix n n k) * Z * ((g⁻¹ : SpecialLinearGroup n k) : Matrix n n k) *
      ((g : Matrix n n k) * Z' * ((g⁻¹ : SpecialLinearGroup n k) : Matrix n n k)) =
      (g : Matrix n n k) * (Z * Z' * ((g⁻¹ : SpecialLinearGroup n k) : Matrix n n k)) := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc _ (g : Matrix n n k), inv_mul_coe,
      Matrix.one_mul]
  rw [e, trace_mul_comm, Matrix.mul_assoc, inv_mul_coe, Matrix.mul_one]

/-! ### `β` on the orbit of `m₀ = [E_ij]` -/

/-- `m₀ = [E_ij]`, `i ≠ j`. -/
def m0 {i j : n} (hij : i ≠ j) : Model n k :=
  mkM (single i j 1) (trace_single_eq_of_ne _ _ _ hij)

/-- `β(ρ(g) m₀, ρ(g') m₀) = τ(g⁻¹ g')`. -/
theorem beta_rho_m0 {i j : n} (hij : i ≠ j) (g g' : SpecialLinearGroup n k) :
    beta ((rho g : Module.End k (Model n k)) (m0 hij))
      ((rho g' : Module.End k (Model n k)) (m0 hij)) = tau i j (g⁻¹ * g') := by
  rw [← beta_rho g⁻¹, ← Module.End.mul_apply, ← Module.End.mul_apply, ← Units.val_mul,
    ← Units.val_mul, ← map_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
    Module.End.one_apply, m0, rho_mkM, beta_mkM, tau_eq_trace_single]
  simp only [Matrix.mul_assoc]

/-! ### Faithfulness on `PSL_N` -/

/-- `ρ(g) = 1` iff `g` is scalar. -/
theorem rho_eq_one_iff (g : SpecialLinearGroup n k) :
    rho g = 1 ↔ ∃ c : k, (g : Matrix n n k) = c • 1 := by
  constructor
  · intro h
    have hcomm : Pairwise fun a b => Commute (single a b (1 : k)) (g : Matrix n n k) := by
      intro a b hab
      have h1 := congrArg (fun φ : (Module.End k (Model n k))ˣ =>
        (φ : Module.End k (Model n k)) (mkM (single a b 1) (trace_single_eq_of_ne _ _ _ hab))) h
      simp only [Units.val_one, Module.End.one_apply, rho_mkM, mkM_eq_mkM_iff] at h1
      obtain ⟨c, hc⟩ := h1
      set X := (g : Matrix n n k) * single a b 1 * ((g⁻¹ : SpecialLinearGroup n k) : Matrix n n k)
      have hX : X = single a b 1 + c • 1 := by rw [← hc]; abel
      have hEE : single a b (1 : k) * single a b 1 = 0 :=
        single_mul_single_of_ne (1 : k) a b a hab.symm 1
      have hXX : X * X = 0 := by
        simp only [X, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc _ (g : Matrix n n k), inv_mul_coe, Matrix.one_mul,
          ← Matrix.mul_assoc (single a b (1 : k)), hEE,
          Matrix.zero_mul, Matrix.mul_zero]
      have hc0 : c = 0 := by
        have := congrFun (congrFun hXX a) a
        rw [hX] at this
        simpa [Matrix.add_mul, Matrix.mul_add, hab.symm] using this
      rw [hc0, zero_smul, add_zero] at hX
      change single a b 1 * (g : Matrix n n k) = (g : Matrix n n k) * single a b 1
      calc single a b 1 * (g : Matrix n n k) = X * (g : Matrix n n k) := by rw [hX]
        _ = (g : Matrix n n k) * single a b 1 := by
          simp only [X, Matrix.mul_assoc, inv_mul_coe, Matrix.mul_one]
    obtain ⟨c, hc⟩ := mem_range_scalar_of_commute_single hcomm
    exact ⟨c, by rw [← hc, scalar_apply, smul_one_eq_diagonal]⟩
  · rintro ⟨c, hc⟩
    refine Units.ext (Submodule.linearMap_qext _ (LinearMap.ext fun Z => ?_))
    obtain ⟨Z, hZ⟩ := Z
    change (rho g : Module.End k (Model n k)) (mkM Z (mem_slSub.1 hZ)) = mkM Z (mem_slSub.1 hZ)
    rw [rho_mkM]
    congr 1
    have h3 := mul_inv_coe g
    rw [hc, Matrix.smul_mul, Matrix.one_mul] at h3
    rw [hc, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, ← Matrix.mul_smul, h3,
      Matrix.mul_one]

/-- `ρ(g) = ρ(g')` iff `g⁻¹ g'` is scalar. -/
theorem rho_eq_rho_iff (g g' : SpecialLinearGroup n k) :
    rho g = rho g' ↔ ∃ c : k, ((g⁻¹ * g' : SpecialLinearGroup n k) : Matrix n n k) = c • 1 := by
  rw [← rho_eq_one_iff, map_mul, map_inv, inv_mul_eq_one, eq_comm]

/-- `ρ` and `Ad` have the same kernel (the scalar matrices), so `ρ` is injective on `PSL_N`. -/
theorem ker_rho (o : n) : (rho (n := n) (k := k)).ker = (adSL (F := k) o).ker := by
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, rho_eq_one_iff, adSL, MonoidHom.comp_apply,
    adGL_eq_one_iff]
  rfl

/-- `dim M + dim (sl_N ∩ k·1) = N² - 1`. -/
theorem finrank_Model_add :
    finrank k (Model n k) + finrank k (scalSub n k) = Fintype.card n ^ 2 - 1 := by
  rw [Submodule.finrank_quotient_add_finrank]
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap n k k)
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, ← sq] at h
  change finrank k (LinearMap.ker (Matrix.traceLinearMap n k k)) = _
  cases isEmpty_or_nonempty n with
  | inl _ =>
    have h0 : Fintype.card n = 0 := Fintype.card_eq_zero
    rw [h0] at h ⊢
    omega
  | inr hne =>
    obtain ⟨o⟩ := hne
    have hr : LinearMap.range (Matrix.traceLinearMap n k k) = ⊤ :=
      LinearMap.range_eq_top.2 fun c => ⟨single o o c, by simp⟩
    rw [hr, finrank_top, Module.finrank_self] at h
    omega

/-- If `(N : k) ≠ 0`, then `dim M = N² - 1`. -/
theorem finrank_Model_of_ne_zero (hN : (Fintype.card n : k) ≠ 0) :
    finrank k (Model n k) = Fintype.card n ^ 2 - 1 := by
  have h := finrank_Model_add (n := n) (k := k)
  have h0 : finrank k (scalSub n k) = 0 := by
    rw [Submodule.finrank_eq_zero]
    exact scalSub_eq_bot hN
  omega

/-! ### Coordinates: `ρ` is a polynomial representation -/

section Coordinates

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `ρ` in a basis `b` of `M`, as a homomorphism into `GL_ι(k)`. -/
noncomputable def rhoMat (b : Basis ι k (Model n k)) : SpecialLinearGroup n k →* GL ι k :=
  (Units.map (LinearMap.toMatrixAlgEquiv b : Module.End k (Model n k) →* Matrix ι ι k)).comp rho

theorem rhoMat_apply (b : Basis ι k (Model n k)) (g : SpecialLinearGroup n k) (α β : ι) :
    (rhoMat b g : Matrix ι ι k) α β = b.repr ((rho g : Module.End k (Model n k)) (b β)) α := by
  simp [rhoMat, LinearMap.toMatrixAlgEquiv_apply]

/-- A linear functional on `Mat_N(k)` extending `Z ↦ (b.repr [Z]) α` from `sl_N`. -/
noncomputable def coordExt (b : Basis ι k (Model n k)) (α : ι) : Matrix n n k →ₗ[k] k :=
  (LinearMap.exists_extend ((b.coord α).comp (scalSub n k).mkQ)).choose

omit [Fintype ι] [DecidableEq ι] in
theorem coordExt_spec (b : Basis ι k (Model n k)) (α : ι) (Z : Matrix n n k) (hZ : trace Z = 0) :
    coordExt b α Z = b.repr (mkM Z hZ) α := by
  have h := congrArg (fun f => f ⟨Z, mem_slSub.2 hZ⟩)
    (LinearMap.exists_extend ((b.coord α).comp (scalSub n k).mkQ)).choose_spec
  exact h

/-- A trace-zero lift of `b β`. -/
noncomputable def liftB (b : Basis ι k (Model n k)) (β : ι) : Matrix n n k :=
  (mkM_surjective (b β)).choose

omit [Fintype ι] [DecidableEq ι] in
theorem trace_liftB (b : Basis ι k (Model n k)) (β : ι) : trace (liftB b β) = 0 :=
  (mkM_surjective (b β)).choose_spec.choose

omit [Fintype ι] [DecidableEq ι] in
theorem mkM_liftB (b : Basis ι k (Model n k)) (β : ι) :
    mkM (liftB b β) (trace_liftB b β) = b β :=
  (mkM_surjective (b β)).choose_spec.choose_spec

/-- The polynomial map `g ↦ (ρ(g))_{αβ} = ℓ_α(g Z_β adj(g))`, with `ℓ_α = coordExt b α` and
`Z_β = liftB b β`. -/
noncomputable def rhoPoly (b : Basis ι k (Model n k)) : PolyMap k (n × n) (ι × ι) := fun p =>
  ∑ x, ∑ y, C (coordExt b p.1 (single x y 1)) *
    ((Xmat * (liftB b p.2).map C * Xmat.adjugate : Matrix n n (MvPolynomial (n × n) k)) x y)

theorem eval_conj (A : Matrix n n k) (g : SpecialLinearGroup n k) (x y : n) :
    eval (matPt (g : Matrix n n k))
      ((Xmat * A.map C * Xmat.adjugate : Matrix n n (MvPolynomial (n × n) k)) x y) =
      ((g : Matrix n n k) * A * ((g⁻¹ : SpecialLinearGroup n k) : Matrix n n k)) x y := by
  have hX : (Xmat : Matrix n n (MvPolynomial (n × n) k)).map (eval (matPt (g : Matrix n n k))) =
      (g : Matrix n n k) := Xmat_map _
  have hX' : (Xmat : Matrix n n (MvPolynomial (n × n) k)).adjugate.map
      (eval (matPt (g : Matrix n n k))) = ((g⁻¹ : SpecialLinearGroup n k) : Matrix n n k) := by
    rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply, hX]
    exact (Matrix.SpecialLinearGroup.coe_inv _).symm
  have hA : (A.map C : Matrix n n (MvPolynomial (n × n) k)).map
      (eval (matPt (g : Matrix n n k))) = A := by
    ext; simp
  rw [← Matrix.map_apply (f := eval (matPt (g : Matrix n n k))), Matrix.map_mul, Matrix.map_mul,
    hX, hX', hA]

theorem linear_eq_sum_single (ℓ : Matrix n n k →ₗ[k] k) (M : Matrix n n k) :
    ℓ M = ∑ x, ∑ y, ℓ (single x y 1) * M x y := by
  conv_lhs => rw [matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have e : single x y (M x y) = M x y • single x y (1 : k) := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [e, map_smul, smul_eq_mul, mul_comm]

/-- `ρ` in the basis `b` is given by the polynomials `rhoPoly b`. -/
theorem isPolyRep_rhoMat (b : Basis ι k (Model n k)) : IsPolyRep (rhoMat b) (rhoPoly b) := by
  intro g
  funext p
  change eval _ (∑ x, ∑ y, _) = (rhoMat b g : Matrix ι ι k) p.1 p.2
  simp only [map_sum, map_mul, eval_C, eval_conj]
  have ht : trace ((g : Matrix n n k) * liftB b p.2 *
      ((g⁻¹ : SpecialLinearGroup n k) : Matrix n n k)) = 0 := by
    rw [trace_mul_cycle, inv_mul_coe, Matrix.one_mul]
    exact trace_liftB b p.2
  rw [← linear_eq_sum_single, rhoMat_apply, coordExt_spec b p.1 _ ht,
    ← rho_mkM g _ (trace_liftB b p.2), mkM_liftB]

omit [DecidableEq ι] in
/-- The polynomials of `ρ` have degree `≤ N`. -/
theorem mdeg_rhoPoly_le (b : Basis ι k (Model n k)) :
    (rhoPoly b).mdeg ≤ Fintype.card n := by
  refine Finset.sup_le fun p _ => totalDegree_finsetSum_le fun x _ =>
    totalDegree_finsetSum_le fun y _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  simp only [Matrix.mul_apply]
  refine totalDegree_finsetSum_le fun c _ => (totalDegree_mul _ _).trans ?_
  have h2 := ClosedImageAux.totalDegree_adjugate_le (k := k) c y
  have hpos : 1 ≤ Fintype.card n := Fintype.card_pos_iff.2 ⟨x⟩
  have h1 : (∑ j, (Xmat : Matrix n n (MvPolynomial (n × n) k)) x j *
      (liftB b p.2).map C j c).totalDegree ≤ 1 := by
    refine totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans ?_
    simp only [Xmat, of_apply, map_apply, totalDegree_C, totalDegree_X]
    rfl
  omega

omit [DecidableEq ι] in
theorem max_one_mdeg_rhoPoly_le [Nonempty n] (b : Basis ι k (Model n k)) :
    max 1 (rhoPoly b).mdeg ≤ Fintype.card n :=
  max_le Fintype.card_pos (mdeg_rhoPoly_le b)

/-- **A1 for `ρ`.** `S = ρ(SL_N(k))`, in any basis of `M`, is Zariski closed, of dimension
`≤ N² - 1` and degree `≤ N · N^(N² - 1) = N^(δ+1)`. -/
theorem closedImage_rhoMat [IsAlgClosed k] [Nonempty n] (b : Basis ι k (Model n k)) :
    IsZariskiClosed (entrySet (rhoMat b).range) ∧
      vdim (entrySet (rhoMat b).range) ≤ (slDim n : WithBot ℕ∞) ∧
      varietyDegree (entrySet (rhoMat b).range) ≤
        (Fintype.card n * Fintype.card n ^ slDim n : ℕ) := by
  obtain ⟨h1, h2, h3⟩ := closedImage (isPolyRep_rhoMat b)
  refine ⟨h1, h2, h3.trans ?_⟩
  have := max_one_mdeg_rhoPoly_le b
  exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_left this _)

end Coordinates

end Cited.BajpaiDona
