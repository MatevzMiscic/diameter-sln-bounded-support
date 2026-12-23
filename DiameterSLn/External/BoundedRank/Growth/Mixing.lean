import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Group
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The mixing inequality of Gowers and Babai–Nikolov–Pyber

For a finite group `H`, let `m` be a lower bound for the dimension of every nonzero complex
representation of `H` without nonzero invariant vectors. Gowers (and Babai–Nikolov–Pyber) showed
that subsets `X, Y, Z ⊆ H` with `|X| |Y| |Z| > |H|³ / m` satisfy `X Y Z = H`.

We encode the hypothesis on `H` without representation theory: `MinDegreeGe H m` says that
every nonzero space of complex functions on `H` that is invariant under right translations and
consists of functions with sum zero has dimension at least `m`. (Such a space is a representation
of `H` without nonzero invariant vectors: an invariant vector would be a constant function.)

The proof is linear algebra. Let `K` be the matrix of the convolution operator
`f ↦ (y ↦ ∑_{a ∈ X} f (a⁻¹ y))`, `C` the orthogonal projection onto the functions with sum zero,
and `M = (K C)ᴴ (K C)`. Then `M` is positive semidefinite, commutes with right translations, its
image consists of functions with sum zero, and its trace is at most `|X| |H|`. Every eigenspace
for a positive eigenvalue is therefore a space as above, of dimension at least `m`, which bounds
every eigenvalue by `|X| |H| / m`. Hence `‖K f‖² ≤ (|X| |H| / m) ‖f‖²` for `f` of sum zero
(`sum_norm_sq_convMat_mulVec_le`), and the mixing inequality follows by testing `K` against
`1_Y - |Y| / |H|` (`mem_mul_mul_of_minDegreeGe`).
-/

open Matrix
open scoped ComplexOrder Pointwise

namespace BDH

section Spectral

variable {H : Type*} [Fintype H]

lemma re_star_dotProduct_self (f : H → ℂ) :
    RCLike.re (star f ⬝ᵥ f) = ∑ y, ‖f y‖ ^ 2 := by
  simp [dotProduct, Complex.conj_mul', ← Complex.ofReal_pow]

variable [DecidableEq H]

/-- If every eigenvalue of a Hermitian matrix `M` is at most `Λ`, then `⟨f, M f⟩ ≤ Λ ‖f‖²`. -/
lemma re_dotProduct_le_of_eigenvalues_le {M : Matrix H H ℂ} (hM : M.IsHermitian) {Λ : ℝ}
    (hΛ : ∀ j, hM.eigenvalues j ≤ Λ) (f : H → ℂ) :
    RCLike.re (star f ⬝ᵥ (M *ᵥ f)) ≤ Λ * ∑ y, ‖f y‖ ^ 2 := by
  set U : Matrix H H ℂ := (hM.eigenvectorUnitary : Matrix H H ℂ)
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hspec : M = U * diagonal (RCLike.ofReal ∘ hM.eigenvalues) * star U := hM.spectral_theorem
  have hN : (Λ : ℂ) • (1 : Matrix H H ℂ) - M =
      U * diagonal (fun k => ((Λ - hM.eigenvalues k : ℝ) : ℂ)) * Uᴴ := by
    rw [← star_eq_conjTranspose]
    conv_lhs => rw [hspec, ← hUU]
    have : diagonal (fun k => ((Λ - hM.eigenvalues k : ℝ) : ℂ)) =
        (Λ : ℂ) • 1 - diagonal (RCLike.ofReal ∘ hM.eigenvalues) := by
      ext a b
      by_cases hab : a = b <;> simp [hab, one_apply]
    rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hpos : (U * diagonal (fun k => ((Λ - hM.eigenvalues k : ℝ) : ℂ)) * Uᴴ).PosSemidef :=
    (PosSemidef.diagonal fun k => by
      simpa using sub_nonneg.2 (hΛ k)).mul_mul_conjTranspose_same U
  rw [← hN] at hpos
  have := hpos.re_dotProduct_nonneg f
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, map_sub,
    smul_eq_mul] at this
  have e : RCLike.re ((Λ : ℂ) * (star f ⬝ᵥ f)) = Λ * ∑ y, ‖f y‖ ^ 2 := by
    rw [← re_star_dotProduct_self, RCLike.re_to_complex, RCLike.re_to_complex,
      Complex.re_ofReal_mul]
  linarith

/-- The eigenspace of a Hermitian matrix for the eigenvalue `λ_j` has dimension at most the
multiplicity of `λ_j` in the list of eigenvalues. -/
lemma finrank_eigenspace_le {M : Matrix H H ℂ} (hM : M.IsHermitian) (j : H) :
    Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' M) (hM.eigenvalues j : ℂ)) ≤
      Fintype.card {k // hM.eigenvalues k = hM.eigenvalues j} := by
  set U : Matrix H H ℂ := (hM.eigenvectorUnitary : Matrix H H ℂ)
  set E := Module.End.eigenspace (Matrix.toLin' M) (hM.eigenvalues j : ℂ)
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hUU' : star U * U = 1 := Unitary.coe_star_mul_self _
  have hspec : M = U * diagonal (RCLike.ofReal ∘ hM.eigenvalues) * star U := hM.spectral_theorem
  have hcomm : star U * M = diagonal (RCLike.ofReal ∘ hM.eigenvalues) * star U := by
    conv_lhs => rw [hspec]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU', Matrix.one_mul]
  let φ : E →ₗ[ℂ] ({k // hM.eigenvalues k = hM.eigenvalues j} → ℂ) :=
    LinearMap.funLeft ℂ ℂ Subtype.val ∘ₗ Matrix.toLin' (star U) ∘ₗ E.subtype
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hMv : M *ᵥ (v : H → ℂ) = (hM.eigenvalues j : ℂ) • (v : H → ℂ) := by
      have := v.2
      rwa [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at this
    have h1 : diagonal (RCLike.ofReal ∘ hM.eigenvalues) *ᵥ (star U *ᵥ (v : H → ℂ)) =
        (hM.eigenvalues j : ℂ) • (star U *ᵥ (v : H → ℂ)) := by
      rw [mulVec_mulVec, ← hcomm, ← mulVec_mulVec, hMv, mulVec_smul]
    have hw : star U *ᵥ (v : H → ℂ) = 0 := by
      funext k
      by_cases hk : hM.eigenvalues k = hM.eigenvalues j
      · simpa [φ] using congrFun hv ⟨k, hk⟩
      · have h2 := congrFun h1 k
        rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h2
        have h3 : ((hM.eigenvalues k : ℂ) - hM.eigenvalues j) * (star U *ᵥ (v : H → ℂ)) k = 0 := by
          rw [sub_mul, sub_eq_zero]
          exact h2
        rcases mul_eq_zero.1 h3 with h | h
        · exact absurd (by exact_mod_cast sub_eq_zero.1 h) hk
        · simpa using h
    have : (v : H → ℂ) = 0 := by
      rw [← one_mulVec (v : H → ℂ), ← hUU, ← mulVec_mulVec, hw, mulVec_zero]
    exact Subtype.ext this
  have := LinearMap.finrank_le_finrank_of_injective hφ
  simpa [Module.finrank_fintype_fun_eq_card] using this

end Spectral

/-- `MinDegreeGe H m`: every nonzero complex vector space of functions on `H` that is invariant
under right translations and consists of functions with sum zero has dimension at least `m`.
Equivalently: every nonzero complex representation of `H` without nonzero invariant vectors that
embeds in the right regular representation has dimension at least `m`. -/
def MinDegreeGe (H : Type*) [Group H] [Fintype H] (m : ℝ) : Prop :=
  ∀ V : Submodule ℂ (H → ℂ), (∀ h : H, ∀ f ∈ V, (fun x => f (x * h)) ∈ V) →
    (∀ f ∈ V, ∑ x, f x = 0) → V ≠ ⊥ → m ≤ Module.finrank ℂ V

section Mixing

variable {H : Type*} [Group H] [Fintype H] [DecidableEq H]

/-- A matrix indexed by `H` whose entries are invariant under simultaneous right translation;
equivalently, it commutes with the right regular representation. -/
def IsRightInvKernel (T : Matrix H H ℂ) : Prop := ∀ y x h : H, T (y * h) (x * h) = T y x

omit [DecidableEq H] in
lemma IsRightInvKernel.mul {S T : Matrix H H ℂ} (hS : IsRightInvKernel S)
    (hT : IsRightInvKernel T) : IsRightInvKernel (S * T) := by
  intro y x h
  simp only [mul_apply]
  rw [← Equiv.sum_comp (Equiv.mulRight h)]
  exact Finset.sum_congr rfl fun z _ => by rw [Equiv.coe_mulRight, hS y z h, hT z x h]

omit [Fintype H] [DecidableEq H] in
lemma IsRightInvKernel.conjTranspose {T : Matrix H H ℂ} (hT : IsRightInvKernel T) :
    IsRightInvKernel Tᴴ := by
  intro y x h
  simp only [conjTranspose_apply, hT x y h]

omit [DecidableEq H] in
lemma IsRightInvKernel.mulVec {T : Matrix H H ℂ} (hT : IsRightInvKernel T) (f : H → ℂ) (h : H) :
    T *ᵥ (fun x => f (x * h)) = fun y => (T *ᵥ f) (y * h) := by
  funext y
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (Equiv.mulRight h⁻¹)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Equiv.coe_mulRight, inv_mul_cancel_right]
  rw [← hT y (x * h⁻¹) h, inv_mul_cancel_right]

/-- The matrix of the convolution operator `f ↦ (y ↦ ∑_{a ∈ X} f (a⁻¹ y))`. -/
def convMat (X : Finset H) : Matrix H H ℂ := of fun y x => if y * x⁻¹ ∈ X then 1 else 0

/-- The orthogonal projection onto the functions with sum zero. -/
noncomputable def centerMat : Matrix H H ℂ :=
  of fun y x => (if y = x then 1 else 0) - (Fintype.card H : ℂ)⁻¹

omit [Fintype H] in
lemma convMat_rightInv (X : Finset H) : IsRightInvKernel (convMat X) := by
  intro y x h
  simp [convMat, _root_.mul_inv_rev, mul_assoc]

lemma centerMat_rightInv : IsRightInvKernel (centerMat (H := H)) := by
  intro y x h
  simp [centerMat]

omit [Group H] in
lemma centerMat_conjTranspose : (centerMat (H := H))ᴴ = centerMat := by
  ext y x
  by_cases hyx : y = x
  · simp [centerMat, hyx]
  · simp [centerMat, hyx, Ne.symm hyx]

omit [Group H] in
lemma centerMat_mulVec (f : H → ℂ) :
    centerMat *ᵥ f = fun y => f y - (Fintype.card H : ℂ)⁻¹ * ∑ x, f x := by
  funext y
  simp [Matrix.mulVec, dotProduct, centerMat, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]

omit [Group H] in
lemma centerMat_mulVec_of_sum_eq_zero {f : H → ℂ} (hf : ∑ x, f x = 0) : centerMat *ᵥ f = f := by
  rw [centerMat_mulVec, hf, mul_zero]
  simp

lemma sum_centerMat_mulVec (f : H → ℂ) : ∑ y, (centerMat *ᵥ f) y = 0 := by
  have hH : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [centerMat_mulVec, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hH, one_mul, sub_self]

lemma card_filter_mul_inv_mem (X : Finset H) (y : H) :
    (Finset.univ.filter fun x => y * x⁻¹ ∈ X).card = X.card := by
  refine Finset.card_nbij' (fun x => y * x⁻¹) (fun a => a⁻¹ * y) ?_ ?_ ?_ ?_
  · intro x hx
    simpa using hx
  · intro a ha
    simpa using ha
  · intro x _
    simp
  · intro a _
    simp

/-- `∑_x (1_s(x) - c)² ≤ |s|` for `c = |s| / |H|`. -/
lemma sum_indicator_sub_sq_le (s : Finset H) {c : ℝ} (hc : c = s.card / Fintype.card H) :
    ∑ x, ((if x ∈ s then (1 : ℝ) else 0) - c) ^ 2 ≤ s.card := by
  have hH : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  have hx : ∀ x, ((if x ∈ s then (1 : ℝ) else 0) - c) ^ 2 =
      (if x ∈ s then 1 else 0) - 2 * c * (if x ∈ s then 1 else 0) + c ^ 2 := by
    intro x
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [Finset.filter_univ_mem]
  have key : (s.card : ℝ) - 2 * c * s.card + Fintype.card H * c ^ 2 =
      s.card - (s.card : ℝ) ^ 2 / Fintype.card H := by
    rw [hc]
    field_simp
    ring
  rw [key]
  linarith [div_nonneg (sq_nonneg (s.card : ℝ)) hH.le]

lemma convMat_mul_centerMat_apply (X : Finset H) (y x : H) :
    (convMat X * centerMat (H := H)) y x =
      (((if y * x⁻¹ ∈ X then (1 : ℝ) else 0) - X.card / Fintype.card H : ℝ) : ℂ) := by
  simp only [mul_apply, convMat, centerMat, of_apply, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_mul]
  rw [Finset.sum_boole, card_filter_mul_inv_mem]
  split_ifs <;> push_cast <;> ring

lemma re_trace_le (X : Finset H) :
    RCLike.re ((convMat X * centerMat (H := H))ᴴ * (convMat X * centerMat (H := H))).trace ≤
      X.card * Fintype.card H := by
  set B := convMat X * centerMat (H := H)
  have h1 : RCLike.re (Bᴴ * B).trace = ∑ y, ∑ x, ‖B y x‖ ^ 2 := by
    rw [Finset.sum_comm]
    simp only [Matrix.trace, diag_apply, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← re_star_dotProduct_self (fun y => B y x)]
    simp [mul_apply, dotProduct]
  rw [h1]
  have h2 : ∀ y, ∑ x, ‖B y x‖ ^ 2 ≤ X.card := by
    intro y
    have := sum_indicator_sub_sq_le (Finset.univ.filter fun x => y * x⁻¹ ∈ X)
      (c := X.card / Fintype.card H) (by rw [card_filter_mul_inv_mem])
    rw [card_filter_mul_inv_mem] at this
    refine le_of_eq_of_le (Finset.sum_congr rfl fun x _ => ?_) this
    rw [show B y x = _ from convMat_mul_centerMat_apply X y x, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    simp [Finset.mem_filter]
  calc ∑ y, ∑ x, ‖B y x‖ ^ 2 ≤ ∑ _y : H, (X.card : ℝ) := Finset.sum_le_sum fun y _ => h2 y
    _ = X.card * Fintype.card H := by simp [mul_comm]

/-- **Operator bound.** If `MinDegreeGe H m`, the convolution operator by `X` satisfies
`‖K f‖² ≤ (|X| |H| / m) ‖f‖²` on the functions with sum zero. -/
theorem sum_norm_sq_convMat_mulVec_le {m : ℝ} (hm : 0 < m) (hH : MinDegreeGe H m)
    (X : Finset H) (f : H → ℂ) (hf : ∑ x, f x = 0) :
    ∑ y, ‖(convMat X *ᵥ f) y‖ ^ 2 ≤ X.card * Fintype.card H / m * ∑ y, ‖f y‖ ^ 2 := by
  set B := convMat X * centerMat (H := H)
  set M := Bᴴ * B
  have hpsd : M.PosSemidef := posSemidef_conjTranspose_mul_self B
  have hherm : M.IsHermitian := hpsd.isHermitian
  have hinvB : IsRightInvKernel B := (convMat_rightInv X).mul centerMat_rightInv
  have hinvM : IsRightInvKernel M := hinvB.conjTranspose.mul hinvB
  have hsumM : ∀ v, ∑ y, (M *ᵥ v) y = 0 := by
    intro v
    have : M = centerMat * ((convMat X)ᴴ * B) := by
      simp only [M, B, conjTranspose_mul, centerMat_conjTranspose, Matrix.mul_assoc]
    rw [this, ← mulVec_mulVec]
    exact sum_centerMat_mulVec _
  have htr : ∑ k, hherm.eigenvalues k ≤ X.card * Fintype.card H := by
    have h2 : RCLike.re M.trace = ∑ k, hherm.eigenvalues k := by
      rw [hherm.trace_eq_sum_eigenvalues]
      simp
    rw [← h2]
    exact re_trace_le X
  have heig : ∀ j, hherm.eigenvalues j ≤ X.card * Fintype.card H / m := by
    intro j
    set ev := hherm.eigenvalues j with hev
    rcases le_or_gt ev 0 with h0 | hpos
    · exact h0.trans (by positivity)
    set E := Module.End.eigenspace (toLin' M) (ev : ℂ)
    have hmemE : ∀ v, v ∈ E ↔ M *ᵥ v = (ev : ℂ) • v := by
      intro v
      rw [Module.End.mem_eigenspace_iff, toLin'_apply]
    have hm_le : m ≤ Module.finrank ℂ E := by
      refine hH E (fun h v hv => ?_) (fun v hv => ?_) ?_
      · rw [hmemE] at hv ⊢
        rw [hinvM.mulVec, hv]
        rfl
      · rw [hmemE] at hv
        have hv' : v = (ev : ℂ)⁻¹ • (M *ᵥ v) := by
          rw [hv, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hpos.ne'), one_smul]
        rw [hv']
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsumM, mul_zero]
      · rw [Submodule.ne_bot_iff]
        refine ⟨⇑(hherm.eigenvectorBasis j), ?_, ?_⟩
        · rw [hmemE, hherm.mulVec_eigenvectorBasis j]
          ext k
          simp [hev]
        · exact (WithLp.ofLp_eq_zero 2).ne.2 (hherm.eigenvectorBasis.orthonormal.ne_zero j)
    have hcount := finrank_eigenspace_le hherm j
    have h1 : m * ev ≤ (Fintype.card {k // hherm.eigenvalues k = ev} : ℝ) * ev :=
      mul_le_mul_of_nonneg_right (hm_le.trans (by exact_mod_cast hcount)) hpos.le
    have h2 : (Fintype.card {k // hherm.eigenvalues k = ev} : ℝ) * ev =
        ∑ k ∈ Finset.univ.filter (fun k => hherm.eigenvalues k = ev), hherm.eigenvalues k := by
      rw [Finset.sum_congr rfl (fun k hk => (Finset.mem_filter.1 hk).2), Finset.sum_const,
        nsmul_eq_mul, Fintype.card_subtype]
    have h3 : ∑ k ∈ Finset.univ.filter (fun k => hherm.eigenvalues k = ev), hherm.eigenvalues k ≤
        ∑ k, hherm.eigenvalues k :=
      Finset.sum_le_univ_sum_of_nonneg fun k => hpsd.eigenvalues_nonneg k
    rw [le_div_iff₀ hm]
    linarith
  have hquad : RCLike.re (star f ⬝ᵥ (M *ᵥ f)) = ∑ y, ‖(convMat X *ᵥ f) y‖ ^ 2 := by
    have hBf : B *ᵥ f = convMat X *ᵥ f := by
      rw [← mulVec_mulVec, centerMat_mulVec_of_sum_eq_zero hf]
    rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, hBf, re_star_dotProduct_self]
  rw [← hquad]
  exact re_dotProduct_le_of_eigenvalues_le hherm heig f

/-- **Gowers / Babai–Nikolov–Pyber mixing.** If `MinDegreeGe H m` with `m > 0`, and
`X, Y, Z ⊆ H` satisfy `|H|³ < m |X| |Y| |Z|`, then `X Y Z = H`. -/
theorem mem_mul_mul_of_minDegreeGe {m : ℝ} (hm : 0 < m) (hH : MinDegreeGe H m)
    (X Y Z : Finset H) (hXYZ : (Fintype.card H : ℝ) ^ 3 < m * X.card * Y.card * Z.card)
    (x : H) : x ∈ X * Y * Z := by
  by_contra hx
  set N : ℝ := (Fintype.card H : ℝ) with hNdef
  have hN : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  set c : ℝ := Y.card / N with hc
  set f : H → ℂ := fun z => (((if z ∈ Y then (1 : ℝ) else 0) - c : ℝ) : ℂ) with hfdef
  have hf : ∑ z, f z = 0 := by
    have : ∑ z, ((if z ∈ Y then (1 : ℝ) else 0) - c) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Finset.filter_univ_mem, hc]
      field_simp
      ring
    simp only [f, ← Complex.ofReal_sum, this, Complex.ofReal_zero]
  have hfnorm : ∑ z, ‖f z‖ ^ 2 ≤ Y.card := by
    simp only [f, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact sum_indicator_sub_sq_le Y hc
  have hval : ∀ z ∈ Z, (convMat X *ᵥ f) (x * z⁻¹) = -((c * X.card : ℝ) : ℂ) := by
    intro z hz
    simp only [Matrix.mulVec, dotProduct, convMat, of_apply, f]
    have h0 : ∀ y, (if x * z⁻¹ * y⁻¹ ∈ X then (1 : ℂ) else 0) *
        (((if y ∈ Y then (1 : ℝ) else 0) - c : ℝ) : ℂ) =
          -(c : ℂ) * (if x * z⁻¹ * y⁻¹ ∈ X then 1 else 0) := by
      intro y
      by_cases h1 : x * z⁻¹ * y⁻¹ ∈ X
      · have hy : y ∉ Y := fun hy => hx (by
          rw [show x = x * z⁻¹ * y⁻¹ * y * z by group]
          exact Finset.mul_mem_mul (Finset.mul_mem_mul h1 hy) hz)
        simp [h1, hy]
      · simp [h1]
    rw [Finset.sum_congr rfl fun y _ => h0 y, ← Finset.mul_sum, Finset.sum_boole,
      card_filter_mul_inv_mem X (x * z⁻¹)]
    push_cast
    ring
  have hlow : (Z.card : ℝ) * (c * X.card) ^ 2 ≤ ∑ y, ‖(convMat X *ᵥ f) y‖ ^ 2 := by
    calc (Z.card : ℝ) * (c * X.card) ^ 2 = ∑ z ∈ Z, ‖(convMat X *ᵥ f) (x * z⁻¹)‖ ^ 2 := by
          rw [Finset.sum_congr rfl fun z hz => by rw [hval z hz]]
          rw [Finset.sum_const, nsmul_eq_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
            sq_abs]
      _ = ∑ y ∈ Z.image (fun z => x * z⁻¹), ‖(convMat X *ᵥ f) y‖ ^ 2 :=
          (Finset.sum_image (f := fun y => ‖(convMat X *ᵥ f) y‖ ^ 2) (s := Z)
            (g := fun z => x * z⁻¹) fun a _ b _ h => by simpa using h).symm
      _ ≤ ∑ y, ‖(convMat X *ᵥ f) y‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
  have hup := sum_norm_sq_convMat_mulVec_le hm hH X f hf
  have h := hlow.trans (hup.trans (mul_le_mul_of_nonneg_left hfnorm (by positivity)))
  -- `h : |Z| (|Y| |X| / N)² ≤ |X| N / m · |Y|`
  have key : m * Z.card * ((X.card : ℝ) * Y.card) ^ 2 ≤ X.card * Y.card * N ^ 3 := by
    rw [← hNdef] at h
    have e1 : m * Z.card * ((X.card : ℝ) * Y.card) ^ 2 = m * N ^ 2 * (Z.card * (c * X.card) ^ 2) := by
      rw [hc]
      field_simp
    have e2 : m * N ^ 2 * (X.card * N / m * Y.card) = X.card * Y.card * N ^ 3 := by
      field_simp
    rw [e1, ← e2]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hXY : (0 : ℝ) ≤ X.card * Y.card := by positivity
  rcases hXY.eq_or_lt with h0 | hpos
  · have e : m * X.card * Y.card * Z.card = m * Z.card * ((X.card : ℝ) * Y.card) := by ring
    rw [e, ← h0, mul_zero] at hXYZ
    linarith [pow_pos hN 3]
  · have := mul_lt_mul_of_pos_right hXYZ hpos
    nlinarith

end Mixing

end BDH
