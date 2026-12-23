import DiameterSLn.External.Statements.Nori
import DiameterSLn.Paper.FullCertificate
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-!
# Jordan's theorem

## Main results

* `exists_normal_abelian_index_le`: a finite group of elements of norm at most `1` in a real normed
  algebra of dimension `d` has an abelian normal subgroup of index at most `5 ^ d`.
* `isJordanBound_five_pow`: Jordan's theorem (`thm:jordan`), with the bound `5 ^ (2 N ^ 2)`.
-/

open Module
open scoped commutatorElement

section NormedAlgebra

variable {A : Type*} [NormedRing A] {H : Type*} [Group H] (ρ : H →* A)

theorem MonoidHom.map_mul_inv_self (g : H) : ρ g * ρ g⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

variable {ρ} (hρ : ∀ g, ‖ρ g‖ ≤ 1)
include hρ

theorem norm_mul_map_le (x : A) (g : H) : ‖x * ρ g‖ ≤ ‖x‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hρ g))

theorem norm_map_mul_le (x : A) (g : H) : ‖ρ g * x‖ ≤ ‖x‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hρ g))

theorem norm_conj_sub_one_le (g h : H) : ‖ρ (g * h * g⁻¹) - 1‖ ≤ ‖ρ h - 1‖ := by
  have : ρ (g * h * g⁻¹) - 1 = ρ g * (ρ h - 1) * ρ g⁻¹ := by
    rw [mul_sub, sub_mul, mul_one, ρ.map_mul_inv_self, map_mul, map_mul]
  rw [this]
  exact (norm_mul_map_le hρ _ _).trans (norm_map_mul_le hρ _ _)

/-- `‖[g, h] - 1‖ ≤ 2 ‖g - 1‖ ‖h - 1‖`. -/
theorem norm_map_commutator_sub_one_le (g h : H) :
    ‖ρ ⁅g, h⁆ - 1‖ ≤ 2 * ‖ρ g - 1‖ * ‖ρ h - 1‖ := by
  have h1 : ρ ⁅g, h⁆ - 1 =
      ((ρ g - 1) * (ρ h - 1) - (ρ h - 1) * (ρ g - 1)) * ρ (g⁻¹ * h⁻¹) := by
    have h2 : (ρ g - 1) * (ρ h - 1) - (ρ h - 1) * (ρ g - 1) = ρ g * ρ h - ρ h * ρ g := by
      noncomm_ring
    rw [h2, sub_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, commutatorElement_def]
    congr 1
    · group
    · rw [← map_one ρ]
      congr 1
      group
  rw [h1]
  refine (norm_mul_map_le hρ _ _).trans ((norm_sub_le _ _).trans ?_)
  have h3 := norm_mul_le (ρ g - 1) (ρ h - 1)
  have h4 := norm_mul_le (ρ h - 1) (ρ g - 1)
  linarith

variable [NormedAlgebra ℝ A] [Finite H] (hinj : Function.Injective ρ)
include hinj

omit hρ in
/-- An element all of whose powers are at distance less than `1` from `1` is trivial. -/
theorem eq_one_of_forall_norm_pow_sub_one_lt {u : H} {r : ℝ} (hr : r < 1)
    (hu : ∀ k : ℕ, ‖ρ (u ^ k) - 1‖ ≤ r) : u = 1 := by
  set m := orderOf u
  have hm : 0 < m := orderOf_pos u
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  set T : A := ∑ k ∈ Finset.range m, ρ (u ^ k)
  have hT : ρ u * T = T := by
    have h1 := Finset.sum_range_succ' (fun k => ρ (u ^ k)) m
    have h2 := Finset.sum_range_succ (fun k => ρ (u ^ k)) m
    rw [pow_orderOf_eq_one, ← pow_zero u] at h2
    have h3 := add_right_cancel (h1.symm.trans h2)
    rw [Finset.mul_sum]
    refine Eq.trans ?_ h3
    exact Finset.sum_congr rfl fun k _ => by rw [pow_succ', map_mul]
  have hTk : ∀ k : ℕ, ρ (u ^ k) * T = T := fun k => by
    induction k with
    | zero => rw [pow_zero, map_one, one_mul]
    | succ k ih => rw [pow_succ, map_mul, mul_assoc, hT, ih]
  set E : A := 1 - (m : ℝ)⁻¹ • T
  have hTT : T * T = (m : ℝ) • T := by
    conv_lhs => rw [show T * T = ∑ k ∈ Finset.range m, ρ (u ^ k) * T from Finset.sum_mul _ _ _]
    rw [Finset.sum_congr rfl fun k _ => hTk k, Finset.sum_const, Finset.card_range,
      Nat.cast_smul_eq_nsmul]
  have hEE : E * E = E := by
    have : ((m : ℝ)⁻¹ • T) * ((m : ℝ)⁻¹ • T) = (m : ℝ)⁻¹ • T := by
      rw [smul_mul_smul_comm, hTT, smul_smul, mul_assoc, inv_mul_cancel₀ hm', mul_one]
    simp only [E]
    rw [mul_sub, mul_one, sub_mul, one_mul, this, sub_self, sub_zero]
  have hE : ‖E‖ ≤ r := by
    have h1 : E = -((m : ℝ)⁻¹ • ∑ k ∈ Finset.range m, (ρ (u ^ k) - 1)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hm', one_smul, neg_sub]
    rw [h1, norm_neg, norm_smul, norm_inv, Real.norm_natCast, inv_mul_le_iff₀ (by positivity)]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ r fun k _ => hu k).trans ?_)
    rw [Finset.card_range, nsmul_eq_mul]
  have hE0 : E = 0 := by
    by_contra hne
    have h1 : 0 < ‖E‖ := norm_pos_iff.2 hne
    have h2 := norm_mul_le E E
    rw [hEE] at h2
    nlinarith
  have hT1 : (m : ℝ)⁻¹ • T = 1 := (sub_eq_zero.1 hE0).symm
  refine hinj ?_
  rw [map_one, ← mul_one (ρ u), ← hT1, mul_smul_comm, hT]

/-- If `a` commutes with the commutator `[a, b]` and `b` is close to `1`, then `a` commutes with
`b`. -/
theorem commute_of_commute_commutator {a b : H} (hab : Commute a ⁅a, b⁆)
    (hb : ‖ρ b - 1‖ < 1 / 2) : Commute a b := by
  have hcomm : Commute (b * a * b⁻¹) a⁻¹ := by
    have h1 : b * a * b⁻¹ = ⁅a, b⁆⁻¹ * a := by
      rw [commutatorElement_def]
      group
    rw [h1]
    exact (hab.symm.inv_left.mul_left (Commute.refl a)).inv_right
  have hu : b * a * b⁻¹ * a⁻¹ = 1 := by
    refine eq_one_of_forall_norm_pow_sub_one_lt hinj (r := 2 * ‖ρ b - 1‖) (by linarith)
      fun k => ?_
    have h1 : (b * a * b⁻¹ * a⁻¹) ^ k = b * a ^ k * b⁻¹ * (a ^ k)⁻¹ := by
      rw [hcomm.mul_pow, conj_pow, inv_pow]
    have h2 : ρ (b * a ^ k * b⁻¹ * (a ^ k)⁻¹) - 1 =
        ((ρ b - 1) * ρ (a ^ k) - ρ (a ^ k) * (ρ b - 1)) * ρ (b⁻¹ * (a ^ k)⁻¹) := by
      have h3 : (ρ b - 1) * ρ (a ^ k) - ρ (a ^ k) * (ρ b - 1) =
          ρ b * ρ (a ^ k) - ρ (a ^ k) * ρ b := by noncomm_ring
      rw [h3, sub_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
      congr 1
      · group
      · rw [← map_one ρ]
        congr 1
        group
    rw [h1, h2]
    refine (norm_mul_map_le hρ _ _).trans ((norm_sub_le _ _).trans ?_)
    have h4 := norm_mul_map_le hρ (ρ b - 1) (a ^ k)
    have h5 := norm_map_mul_le hρ (ρ b - 1) (a ^ k)
    linarith
  have h1 : b * a * b⁻¹ = a := mul_inv_eq_one.1 hu
  exact (mul_inv_eq_iff_eq_mul.1 h1).symm

/-- Two elements at distance less than `1 / 2` from `1` commute. -/
theorem commute_of_norm_sub_one_lt {g h : H} (hg : ‖ρ g - 1‖ < 1 / 2)
    (hh : ‖ρ h - 1‖ < 1 / 2) : Commute g h := by
  let c : ℕ → H := fun k => (fun x => ⁅g, x⁆)^[k] h
  have hc : ∀ k, c (k + 1) = ⁅g, c k⁆ := fun k => Function.iterate_succ_apply' _ _ _
  set t := 2 * ‖ρ g - 1‖ with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := by linarith
  have hbound : ∀ k, ‖ρ (c k) - 1‖ ≤ t ^ k * ‖ρ h - 1‖ := fun k => by
    induction k with
    | zero => simp [c]
    | succ k ih =>
      rw [hc, pow_succ', mul_assoc]
      exact (norm_map_commutator_sub_one_le hρ g (c k)).trans (mul_le_mul_of_nonneg_left ih ht0)
  have hsmall : ∀ k, ‖ρ (c k) - 1‖ < 1 / 2 := fun k =>
    ((hbound k).trans (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ ht0 ht1.le))).trans_lt hh
  -- the iterated commutators reach `1`
  obtain ⟨k, hk⟩ : ∃ k, c k = 1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x, hx1, hx⟩ : ∃ x : H, x ≠ 1 ∧ ∀ y : H, y ≠ 1 → ‖ρ x - 1‖ ≤ ‖ρ y - 1‖ :=
      Set.exists_min_image {x : H | x ≠ 1} (fun x => ‖ρ x - 1‖) (Set.toFinite _) ⟨c 0, hcon 0⟩
    have hpos : 0 < ‖ρ x - 1‖ := norm_pos_iff.2 fun h0 =>
      hx1 (hinj (by rw [map_one]; exact sub_eq_zero.1 h0))
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos ht1
    have h1 := (hx _ (hcon k)).trans (hbound k)
    have h2 : t ^ k * ‖ρ h - 1‖ ≤ t ^ k :=
      mul_le_of_le_one_right (pow_nonneg ht0 k) (by linarith)
    linarith
  have hdesc : ∀ k, Commute g (c k) → Commute g h := fun k => by
    induction k with
    | zero => exact id
    | succ k ih =>
      intro h1
      rw [hc] at h1
      exact ih (commute_of_commute_commutator hρ hinj h1 (hsmall k))
  exact hdesc k (hk ▸ Commute.one_right g)

/-- A finite group of elements of norm at most `1` in a real normed algebra of dimension `d` has an
abelian normal subgroup of index at most `5 ^ d`. -/
theorem exists_normal_abelian_index_le [FiniteDimensional ℝ A] :
    ∃ Λ : Subgroup H, Λ.Normal ∧ (∀ x ∈ Λ, ∀ y ∈ Λ, x * y = y * x) ∧
      Λ.index ≤ 5 ^ finrank ℝ A := by
  classical
  let S : Set H := {h | ‖ρ h - 1‖ < 1 / 2}
  refine ⟨Subgroup.closure S, ⟨fun x hx g => ?_⟩, ?_, ?_⟩
  · induction hx using Subgroup.closure_induction with
    | mem x hx => exact Subgroup.subset_closure ((norm_conj_sub_one_le hρ g x).trans_lt hx)
    | one => rw [mul_one, mul_inv_cancel]; exact Subgroup.one_mem _
    | mul x y _ _ hx hy =>
      rw [show g * (x * y) * g⁻¹ = g * x * g⁻¹ * (g * y * g⁻¹) by group]
      exact Subgroup.mul_mem _ hx hy
    | inv x _ hx =>
      rw [show g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ by group]
      exact Subgroup.inv_mem _ hx
  · have h1 : Subgroup.closure S ≤ Subgroup.centralizer S := by
      refine (Subgroup.closure_le _).2 fun x hx => Subgroup.mem_centralizer_iff.2 fun y hy => ?_
      exact commute_of_norm_sub_one_lt hρ hinj hy hx
    have h2 : Subgroup.closure S ≤ Subgroup.centralizer (Subgroup.closure S : Set H) := by
      refine (Subgroup.closure_le _).2 fun x hx => Subgroup.mem_centralizer_iff.2 fun y hy => ?_
      exact (Subgroup.mem_centralizer_iff.1 (h1 hy) x hx).symm
    exact fun x hx y hy => (Subgroup.mem_centralizer_iff.1 (h2 hx) y hy).symm
  · cases nonempty_fintype (H ⧸ Subgroup.closure S)
    let f : H ⧸ Subgroup.closure S → A := fun q => (2 : ℝ) • ρ q.out
    have hsep : ∀ q r, q ≠ r → 1 ≤ ‖f q - f r‖ := by
      intro q r hqr
      by_contra hlt
      push Not at hlt
      refine hqr ?_
      rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' r]
      refine QuotientGroup.eq.2 (Subgroup.subset_closure ?_)
      change ‖ρ (q.out⁻¹ * r.out) - 1‖ < 1 / 2
      have h1 : ρ (q.out⁻¹ * r.out) - 1 = ρ q.out⁻¹ * (ρ r.out - ρ q.out) := by
        rw [mul_sub, ← map_mul, ← map_mul, inv_mul_cancel, map_one]
      rw [h1]
      refine (norm_map_mul_le hρ _ _).trans_lt ?_
      rw [← smul_sub, norm_smul, Real.norm_ofNat, norm_sub_rev] at hlt
      linarith
    have hfinj : Function.Injective f := fun q r hqr => by
      by_contra hne
      have := hsep q r hne
      rw [hqr, sub_self, norm_zero] at this
      linarith
    have hcard := Besicovitch.card_le_of_separated (Finset.univ.image f)
      (fun x hx => by
        obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
        rw [norm_smul, Real.norm_ofNat]
        linarith [hρ q.out])
      (fun x hx y hy hxy => by
        obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hy
        exact hsep q r fun h => hxy (congrArg f h))
    rwa [Finset.card_image_of_injective _ hfinj, Finset.card_univ, ← Nat.card_eq_fintype_card]
      at hcard

end NormedAlgebra

/-- The complex version of `exists_normal_abelian_index_le`. -/
theorem exists_normal_abelian_index_le_complex {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [FiniteDimensional ℂ A] {H : Type*} [Group H] [Finite H] {ρ : H →* A}
    (hρ : ∀ g, ‖ρ g‖ ≤ 1) (hinj : Function.Injective ρ) :
    ∃ Λ : Subgroup H, Λ.Normal ∧ (∀ x ∈ Λ, ∀ y ∈ Λ, x * y = y * x) ∧
      Λ.index ≤ 5 ^ (2 * finrank ℂ A) := by
  let _ : NormedAlgebra ℝ A := NormedAlgebra.complexToReal
  have : FiniteDimensional ℝ A := FiniteDimensional.complexToReal A
  have h := exists_normal_abelian_index_le hρ hinj
  rwa [show finrank ℝ A = 2 * finrank ℂ A from finrank_real_of_complex A] at h

/-- A finite group acting faithfully by contractions on a complex normed space of dimension `N` has
an abelian normal subgroup of index at most `5 ^ (2 N ^ 2)`. -/
theorem exists_normal_abelian_index_le_of_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {H : Type*} [Group H] [Finite H]
    (act : H →* Module.End ℂ E) (hact : ∀ h v, ‖act h v‖ ≤ ‖v‖) (hinj : Function.Injective act) :
    ∃ Λ : Subgroup H, Λ.Normal ∧ (∀ x ∈ Λ, ∀ y ∈ Λ, x * y = y * x) ∧
      Λ.index ≤ 5 ^ (2 * finrank ℂ E ^ 2) := by
  let ρ : H →* (E →L[ℂ] E) :=
    (Module.End.toContinuousLinearMap E).toAlgHom.toMonoidHom.comp act
  have hρapply : ∀ h v, ρ h v = act h v := fun _ _ => rfl
  have hfin : finrank ℂ (E →L[ℂ] E) = finrank ℂ E ^ 2 := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := E) (F' := E)).finrank_eq,
      Module.finrank_linearMap, sq]
  have hfd : FiniteDimensional ℂ (E →L[ℂ] E) :=
    (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := E) (F' := E)).finiteDimensional
  rw [← hfin]
  refine exists_normal_abelian_index_le_complex (ρ := ρ) (fun h => ?_) fun g h hgh => ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [hρapply, one_mul]
    exact hact h v
  · exact hinj (LinearMap.ext fun v => by rw [← hρapply, ← hρapply, hgh])

section Jordan

/-- **Jordan's theorem** (`thm:jordan`): every finite subgroup of `GL_N(ℂ)` has an abelian normal
subgroup of index at most `5 ^ (2 N ^ 2)`. -/
theorem isJordanBound_five_pow (N : ℕ) : IsJordanBound N (5 ^ (2 * N ^ 2)) := by
  intro H hH
  cases nonempty_fintype H
  -- an `H`-invariant norm on `ℂ ^ N`, through the embedding `v ↦ (h v)_h`
  let j : (Fin N → ℂ) →ₗ[ℂ] (H → Fin N → ℂ) :=
    LinearMap.pi fun h => Matrix.toLin' h.1.val
  have hj : Function.Injective j := fun v w hvw => by
    have := congrFun hvw 1
    simpa [j] using this
  let W := LinearMap.range j
  let e : (Fin N → ℂ) ≃ₗ[ℂ] W := LinearEquiv.ofInjective j hj
  let act : H →* Module.End ℂ W :=
    { toFun h := e.toLinearMap ∘ₗ Matrix.toLin' h.1.val ∘ₗ e.symm.toLinearMap
      map_one' := by
        ext w
        simp
      map_mul' g h := by
        refine LinearMap.ext fun w => ?_
        simp [Matrix.toLin'_mul] }
  have happly : ∀ h v, act h (e v) = e (Matrix.toLin' h.1.val v) := fun h v => by
    change e (Matrix.toLin' h.1.val (e.symm (e v))) = _
    rw [e.symm_apply_apply]
  have hW : finrank ℂ W = N := by rw [← e.finrank_eq, Module.finrank_fin_fun]
  have hmain := exists_normal_abelian_index_le_of_norm_le act (fun h w => by
    obtain ⟨v, rfl⟩ := e.surjective w
    rw [happly]
    change ‖j (Matrix.toLin' h.1.val v)‖ ≤ ‖j v‖
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_
    have : j (Matrix.toLin' h.1.val v) k = j v (k * h) := by
      simp [j, Matrix.mulVec_mulVec]
    rw [this]
    exact norm_le_pi_norm (j v) (k * h)) fun g h hgh => by
      refine Subtype.ext (Units.ext (Matrix.toLin'.injective (LinearMap.ext fun v => ?_)))
      have h1 := congrArg (fun T : Module.End ℂ W => T (e v)) hgh
      simp only [happly] at h1
      exact e.injective h1
  rwa [hW] at hmain

/-- `J(N)` is a bound in Jordan's theorem. -/
theorem isJordanBound_jordanConst (N : ℕ) : IsJordanBound N (jordanConst N) :=
  Nat.sInf_mem (s := {J | IsJordanBound N J}) ⟨_, isJordanBound_five_pow N⟩

/-- An explicit value for Jordan's theorem: `J(N) ≤ 5 ^ (2 N ^ 2)`. -/
theorem jordanConst_le (N : ℕ) : jordanConst N ≤ 5 ^ (2 * N ^ 2) :=
  Nat.sInf_le (isJordanBound_five_pow N)

end Jordan
