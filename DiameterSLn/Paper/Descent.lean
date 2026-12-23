import DiameterSLn.Paper.FullCertificate
import DiameterSLn.Paper.SmallFields
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Int.Star
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Moving witnesses between fields and dimensions (§5.4)

## Main results

* `exists_isWitness_of_extension`: Lemma 5.14 (`lem:descent`).
* `exists_isWitness_of_dim`: Lemma 5.15 (`lem:witnessG`).
* `exists_isWitness_mem_pow`: Corollary 5.16 (`cor:shortconj`).
-/

open Module MvPolynomial Matrix Matrix.SpecialLinearGroup

open scoped Pointwise

universe u

theorem coe_toGLin_inv {F n : Type*} [Field F] [Fintype n] [DecidableEq n]
    (x : SpecialLinearGroup n F) :
    (((toGLin x)⁻¹ : LinearMap.GeneralLinearGroup F (n → F)) : End F (n → F)) =
      Matrix.toLin' (x⁻¹).val := by
  rw [← map_inv]
  rfl

namespace RankFactorization

variable {s : ℕ} {F : Type*} [Field F] {n : Type*} [Fintype n] [DecidableEq n]
  {h : SpecialLinearGroup n F} (φ : RankFactorization ((toGLin h : End F (n → F)) - 1) s)

theorem toMatrix_mul : LinearMap.toMatrix' φ.inc * LinearMap.toMatrix' φ.proj = h.val - 1 := by
  rw [← LinearMap.toMatrix'_comp, φ.inc_comp_proj, map_sub, LinearMap.toMatrix'_one, coe_toGLin,
    LinearMap.toMatrix'_toLin']

theorem exists_left_inverse : ∃ I' : Matrix (Fin s) n F, I' * LinearMap.toMatrix' φ.inc = 1 := by
  obtain ⟨g, hg⟩ := φ.inc.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 φ.inc_injective)
  exact ⟨LinearMap.toMatrix' g, by rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]⟩

theorem exists_right_inverse : ∃ P' : Matrix n (Fin s) F, LinearMap.toMatrix' φ.proj * P' = 1 := by
  obtain ⟨g, hg⟩ :=
    φ.proj.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 φ.proj_surjective)
  exact ⟨LinearMap.toMatrix' g, by rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]⟩

/-- A factorization given by matrices `I` and `P` with one-sided inverses. -/
noncomputable def ofMatrix {h : SpecialLinearGroup n F} (I : Matrix n (Fin s) F)
    (P : Matrix (Fin s) n F) (hI : ∃ I' : Matrix (Fin s) n F, I' * I = 1)
    (hP : ∃ P' : Matrix n (Fin s) F, P * P' = 1) (hIP : I * P = h.val - 1) :
    RankFactorization ((toGLin h : End F (n → F)) - 1) s where
  inc := Matrix.toLin' I
  proj := Matrix.toLin' P
  inc_injective := by
    obtain ⟨I', hI'⟩ := hI
    refine Function.LeftInverse.injective (g := Matrix.toLin' I') fun u => ?_
    rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hI', Matrix.toLin'_one, LinearMap.id_apply]
  proj_surjective := by
    obtain ⟨P', hP'⟩ := hP
    refine Function.RightInverse.surjective (g := Matrix.toLin' P') fun u => ?_
    rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hP', Matrix.toLin'_one, LinearMap.id_apply]
  inc_comp_proj := by
    rw [← Matrix.toLin'_mul, hIP, map_sub, Matrix.toLin'_one, coe_toGLin]
    rfl

/-- The factorization `h - 1 = ιπ` over a larger field. -/
noncomputable def baseChange (K : Type*) [Field K] [Algebra F K] :
    RankFactorization
      ((toGLin (SpecialLinearGroup.map (algebraMap F K) h) : End K (n → K)) - 1) s :=
  ofMatrix ((LinearMap.toMatrix' φ.inc).map (algebraMap F K))
    ((LinearMap.toMatrix' φ.proj).map (algebraMap F K))
    (by
      obtain ⟨I', hI'⟩ := φ.exists_left_inverse
      exact ⟨I'.map (algebraMap F K), by
        rw [← Matrix.map_mul, hI', Matrix.map_one _ (map_zero _) (map_one _)]⟩)
    (by
      obtain ⟨P', hP'⟩ := φ.exists_right_inverse
      exact ⟨P'.map (algebraMap F K), by
        rw [← Matrix.map_mul, hP', Matrix.map_one _ (map_zero _) (map_one _)]⟩)
    (by
      rw [← Matrix.map_mul, φ.toMatrix_mul, Matrix.map_sub _ (map_sub _),
        Matrix.map_one _ (map_zero _) (map_one _)]
      rfl)

theorem toMatrix_baseChange_inc (K : Type*) [Field K] [Algebra F K] :
    LinearMap.toMatrix' (φ.baseChange K).inc = (LinearMap.toMatrix' φ.inc).map (algebraMap F K) :=
  LinearMap.toMatrix'_toLin' _

theorem toMatrix_baseChange_proj (K : Type*) [Field K] [Algebra F K] :
    LinearMap.toMatrix' (φ.baseChange K).proj =
      (LinearMap.toMatrix' φ.proj).map (algebraMap F K) :=
  LinearMap.toMatrix'_toLin' _

/-- The entries of the Gram matrix in terms of matrices. -/
theorem gram_apply {κ : Type*} (x : κ → SpecialLinearGroup n F) (p q : κ × Fin s) :
    gram φ (fun i => toGLin (x i)) p q =
      (LinearMap.toMatrix' φ.proj * ((x p.1)⁻¹).val *
        ((x q.1).val * LinearMap.toMatrix' φ.inc)) p.2 q.2 := by
  change LinearMap.toMatrix' (conjProj φ (fun i => toGLin (x i)) p.1 ∘ₗ
    conjInc φ (fun i => toGLin (x i)) q.1) p.2 q.2 = _
  rw [LinearMap.toMatrix'_comp, conjProj, conjInc, LinearMap.toMatrix'_comp,
    LinearMap.toMatrix'_comp, coe_toGLin (x q.1), LinearMap.toMatrix'_toLin',
    coe_toGLin_inv (x p.1), LinearMap.toMatrix'_toLin']

theorem gram_baseChange {κ : Type*} (K : Type*) [Field K] [Algebra F K]
    (x : κ → SpecialLinearGroup n F) :
    gram (φ.baseChange K) (fun i => toGLin (SpecialLinearGroup.map (algebraMap F K) (x i))) =
      (gram φ fun i => toGLin (x i)).map (algebraMap F K) := by
  ext p q
  rw [Matrix.map_apply, gram_apply, gram_apply, toMatrix_baseChange_inc,
    toMatrix_baseChange_proj, ← map_inv]
  have h1 : ∀ g : SpecialLinearGroup n F, (SpecialLinearGroup.map (algebraMap F K) g).val =
      g.val.map (algebraMap F K) := fun _ => rfl
  rw [h1, h1, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_apply]

end RankFactorization

section ClearDenominators

variable {κ : Type*} {s : ℕ} {K : Type*} [Field K] {n : Type*}

/-- The point of `M ^ κ` with components `(A i, B i)`, in coordinates. -/
def conjPoint (A : κ → Matrix n (Fin s) K) (B : κ → Matrix (Fin s) n K) :
    κ × ((n × Fin s) ⊕ (Fin s × n)) → K :=
  fun p => Sum.elim (fun k => A p.1 k.1 k.2) (fun k => B p.1 k.1 k.2) p.2

variable [Fintype n] [DecidableEq n]

theorem evalConj_eq {h : SpecialLinearGroup n K}
    (φ : RankFactorization ((toGLin h : End K (n → K)) - 1) s) (x : κ → SpecialLinearGroup n K) :
    evalConj φ x = eval (conjPoint (fun i => (x i).val * LinearMap.toMatrix' φ.inc)
      fun i => LinearMap.toMatrix' φ.proj * ((x i)⁻¹).val) := by
  rw [evalConj]
  congr 1
  funext ⟨i, k⟩
  rcases k with k | k
  · rw [conjBasis_repr_inl]
    change LinearMap.toMatrix' ((toGLin (x i) : End K (n → K)) ∘ₗ φ.inc) k.1 k.2 = _
    rw [LinearMap.toMatrix'_comp, coe_toGLin (x i), LinearMap.toMatrix'_toLin']
    rfl
  · rw [conjBasis_repr_inr]
    change LinearMap.toMatrix' (φ.proj ∘ₗ
      ((toGLin (x i))⁻¹ : LinearMap.GeneralLinearGroup K (n → K)).val) k.1 k.2 = _
    rw [LinearMap.toMatrix'_comp, coe_toGLin_inv (x i), LinearMap.toMatrix'_toLin']
    rfl

theorem slotDegree_pow {ι : Type*} [Fintype ι] {i : κ} {f : MvPolynomial (κ × ι) K} {d : ℕ}
    (hf : slotDegree i f ≤ d) (k : ℕ) : slotDegree i (f ^ k) ≤ k * d := by
  rw [← Finset.card_range k, ← Finset.prod_const, Finset.card_range]
  exact (slotDegree_prod fun _ _ => hf).trans (by simp)

variable [Fintype κ]

/-- Clearing denominators (proof of Lemma 5.14): for a polynomial `f` of degree at most `D` in each
copy of `M`, the function `∏ det (x i) ^ (D + 1) f (x · v)` is a polynomial in the entries of the
matrices `x i`, of degree at most `(N + 1) (D + 1)` in the entries of each of them. -/
theorem exists_clear_denominators (I : Matrix n (Fin s) K) (P : Matrix (Fin s) n K) {D : ℕ}
    {f : MvPolynomial (κ × ((n × Fin s) ⊕ (Fin s × n))) K} (hf : ∀ i, slotDegree i f ≤ D) :
    ∃ Q : MvPolynomial (κ × (n × n)) K,
      (∀ i, slotDegree i Q ≤ (Fintype.card n + 1) * (D + 1)) ∧
      ∀ x : κ → Matrix n n K, eval (fun p => x p.1 p.2.1 p.2.2) Q =
        (∏ i, (x i).det ^ (D + 1)) *
          eval (conjPoint (fun i => x i * I) fun i => P * (x i)⁻¹) f := by
  classical
  let R := MvPolynomial (κ × (n × n)) K
  let c : K →+* R := C
  let Y : κ → Matrix n n R := fun i => Matrix.of fun a b => X (i, (a, b))
  let db : (κ × ((n × Fin s) ⊕ (Fin s × n)) →₀ ℕ) → κ → ℕ := fun m i => ∑ k, m (i, Sum.inr k)
  let da : (κ × ((n × Fin s) ⊕ (Fin s × n)) →₀ ℕ) → κ → ℕ := fun m i => ∑ k, m (i, Sum.inl k)
  let T : (κ × ((n × Fin s) ⊕ (Fin s × n)) →₀ ℕ) → κ → R := fun m i =>
    (Y i).det ^ (D + 1 - db m i) *
      ((∏ k : n × Fin s, (Y i * I.map c : Matrix n (Fin s) R) k.1 k.2 ^ m (i, Sum.inl k)) *
        ∏ k : Fin s × n, (P.map c * (Y i).adjugate : Matrix (Fin s) n R) k.1 k.2 ^ m (i, Sum.inr k))
  have hsum : ∀ m ∈ f.support, ∀ i, da m i + db m i ≤ D := fun m hm i => by
    have := slotDegree_le_iff.1 (hf i) m hm
    rwa [Fintype.sum_sum_type] at this
  refine ⟨∑ m ∈ f.support, C (AddMonoidAlgebra.coeff f m) * ∏ i, T m i, fun i => ?_, fun x => ?_⟩
  · refine slotDegree_sum fun m hm => ?_
    set e : κ → ℕ := fun j => if j = i then 1 else 0 with he
    set N := Fintype.card n
    have hY : ∀ j a b, slotDegree i (Y j a b) ≤ e j := fun j a b => slotDegree_X i _
    have hdet : ∀ j, slotDegree i (Y j).det ≤ N * e j := fun j => slotDegree_det (hY j)
    have hadj : ∀ j a b, slotDegree i ((Y j).adjugate a b) ≤ N * e j := fun j a b => by
      rw [Matrix.adjugate_apply]
      refine slotDegree_det fun a' b' => ?_
      rw [Matrix.updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs
        · rw [← C_1]; exact (slotDegree_C i _).trans (Nat.zero_le _)
        · rw [← C_0]; exact (slotDegree_C i _).trans (Nat.zero_le _)
      · exact hY j a' b'
    have hA : ∀ j (k : n × Fin s),
        slotDegree i ((Y j * I.map c : Matrix n (Fin s) R) k.1 k.2) ≤ e j := fun j k => by
      rw [Matrix.mul_apply]
      exact slotDegree_sum fun a _ => slotDegree_mul (e := 0) (hY j _ _) (slotDegree_C i _)
    have hB : ∀ j (k : Fin s × n),
        slotDegree i ((P.map c * (Y j).adjugate : Matrix (Fin s) n R) k.1 k.2) ≤ N * e j :=
      fun j k => by
        rw [Matrix.mul_apply]
        exact slotDegree_sum fun a _ =>
          (slotDegree_mul (d := 0) (slotDegree_C i _) (hadj j _ _)).trans (Nat.zero_add _).le
    have hT : ∀ j, slotDegree i (T m j) ≤ e j * ((N + 1) * (D + 1)) := fun j => by
      refine (slotDegree_mul (slotDegree_pow (hdet j) _) (slotDegree_mul
        (slotDegree_prod fun k _ => slotDegree_pow (hA j k) _)
        (slotDegree_prod fun k _ => slotDegree_pow (hB j k) _))).trans ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      change (D + 1 - db m j) * (N * e j) + (da m j * e j + db m j * (N * e j)) ≤ _
      have h1 := hsum m hm j
      obtain ⟨t, ht⟩ : ∃ t, D + 1 = db m j + t := ⟨D + 1 - db m j, by omega⟩
      have h2 : D + 1 - db m j = t := by omega
      have h3 : da m j ≤ D + 1 := by omega
      calc (D + 1 - db m j) * (N * e j) + (da m j * e j + db m j * (N * e j))
          = e j * (N * (db m j + t) + da m j) := by rw [h2]; ring
        _ ≤ e j * ((N + 1) * (D + 1)) := by
          rw [← ht]
          refine Nat.mul_le_mul_left _ ?_
          rw [Nat.succ_mul]
          exact Nat.add_le_add_left h3 _
    refine (slotDegree_mul (slotDegree_C i _) (slotDegree_prod fun j _ => hT j)).trans ?_
    rw [Nat.zero_add, ← Finset.sum_mul, he]
    simp
  · rw [map_sum, eval_eq' _ f, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [map_mul, eval_C, map_prod, mul_left_comm]
    congr 1
    rw [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    set ev : R →+* K := eval fun p => x p.1 p.2.1 p.2.2
    have hYev : (Y i).map ev = x i := by
      ext a b
      exact eval_X _
    have hdet : ev (Y i).det = (x i).det := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hYev]
    have hCI : (I.map c).map ev = I := by
      ext a b
      exact eval_C _
    have hCP : (P.map c).map ev = P := by
      ext a b
      exact eval_C _
    have hA : ∀ k : n × Fin s,
        ev ((Y i * I.map c : Matrix n (Fin s) R) k.1 k.2) = (x i * I) k.1 k.2 := fun k => by
      rw [← Matrix.map_apply (f := ev), Matrix.map_mul, hYev, hCI]
    have hB : ∀ k : Fin s × n, ev ((P.map c * (Y i).adjugate : Matrix (Fin s) n R) k.1 k.2) =
        (P * (x i).adjugate) k.1 k.2 := fun k => by
      have h1 : (Y i).adjugate.map ev = (x i).adjugate := by
        rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply, hYev]
      rw [← Matrix.map_apply (f := ev), Matrix.map_mul, h1, hCP]
    simp only [T, map_mul, map_pow, map_prod, hdet, hA, hB]
    rw [Fintype.prod_sum_type]
    change _ = (x i).det ^ (D + 1) * ((∏ k : n × Fin s, (x i * I) k.1 k.2 ^ m (i, Sum.inl k)) *
      ∏ k : Fin s × n, (P * (x i)⁻¹) k.1 k.2 ^ m (i, Sum.inr k))
    have hdb : db m i ≤ D := (Nat.le_add_left _ _).trans (hsum m hm i)
    by_cases h0 : (x i).det = 0
    · rw [h0, zero_pow (by omega), zero_pow (by omega), zero_mul, zero_mul]
    · have hinv : ∀ k : Fin s × n, (P * (x i)⁻¹) k.1 k.2 =
          (x i).det⁻¹ * (P * (x i).adjugate) k.1 k.2 := fun k => by
        rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
      simp only [hinv, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      change _ = (x i).det ^ (D + 1) * (_ * ((x i).det⁻¹ ^ db m i * _))
      have hpow : (x i).det ^ (D + 1) = (x i).det ^ (D + 1 - db m i) * (x i).det ^ db m i := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hone : (x i).det ^ db m i * (x i).det⁻¹ ^ db m i = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ h0, one_pow]
      rw [hpow]
      linear_combination (-(x i).det ^ (D + 1 - db m i) *
        (∏ k : n × Fin s, (x i * I) k.1 k.2 ^ m (i, Sum.inl k)) *
        ∏ k : Fin s × n, (P * (x i).adjugate) k.1 k.2 ^ m (i, Sum.inr k)) * hone

end ClearDenominators

section Descent

variable {s : ℕ} {F : Type u} [Field F] {n : Type*} [Fintype n] [DecidableEq n]
  {h : SpecialLinearGroup n F} (φ : RankFactorization ((toGLin h : End F (n → F)) - 1) s)

theorem RankFactorization.finrank_ker_add :
    finrank F (LinearMap.ker φ.proj) + s = Fintype.card n := by
  have := LinearMap.finrank_range_add_finrank_ker φ.proj
  rw [LinearMap.range_eq_top.2 φ.proj_surjective, finrank_top, Module.finrank_fin_fun,
    Module.finrank_fintype_fun_eq_card] at this
  omega

theorem RankFactorization.finrank_range_inc : finrank F (LinearMap.range φ.inc) = s := by
  rw [LinearMap.finrank_range_of_inj φ.inc_injective, Module.finrank_fin_fun]

/-- The determinant can be corrected without moving `v = (ι, π)` (proof of Lemma 5.14). -/
theorem RankFactorization.exists_det_eq (hn : 2 * s < Fintype.card n) (l : F) :
    ∃ c : Matrix n n F, c.det = l ∧ c * LinearMap.toMatrix' φ.inc = LinearMap.toMatrix' φ.inc ∧
      LinearMap.toMatrix' φ.proj * c = LinearMap.toMatrix' φ.proj := by
  obtain ⟨e, he, heI⟩ : ∃ e ∈ LinearMap.ker φ.proj, e ∉ LinearMap.range φ.inc := by
    by_contra hcon
    push Not at hcon
    have h1 := Submodule.finrank_mono (show LinearMap.ker φ.proj ≤ LinearMap.range φ.inc from hcon)
    have h2 := φ.finrank_ker_add
    rw [φ.finrank_range_inc] at h1
    omega
  obtain ⟨ψ, hψ, hψI⟩ := Submodule.exists_dual_map_eq_bot_of_notMem heI inferInstance
  let E : Matrix n Unit F := Matrix.of fun i _ => (l - 1) * (ψ e)⁻¹ * e i
  let Ψ : Matrix Unit n F := Matrix.of fun _ j => ψ (Pi.single j 1)
  have hΨ : ∀ v : n → F, ∑ j, ψ (Pi.single j 1) * v j = ψ v := fun v => by
    conv_rhs => rw [LinearMap.pi_apply_eq_sum_univ ψ v]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_mul, mul_comm]
    congr 2
    ext k
    simp [Pi.single_apply, eq_comm]
  have hΨI : Ψ * LinearMap.toMatrix' φ.inc = 0 := by
    ext i j
    rw [Matrix.mul_apply]
    have h1 : ψ (φ.inc (Pi.single j 1)) = 0 := by
      have : ψ (φ.inc (Pi.single j 1)) ∈ (LinearMap.range φ.inc).map ψ :=
        ⟨_, LinearMap.mem_range_self _ _, rfl⟩
      rwa [hψI, Submodule.mem_bot] at this
    rw [Matrix.zero_apply, ← h1, ← hΨ]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.toMatrix'_apply]
    rfl
  have hPE : LinearMap.toMatrix' φ.proj * E = 0 := by
    ext i j
    have h1 : (LinearMap.toMatrix' φ.proj).mulVec e i = 0 := by
      rw [LinearMap.toMatrix'_mulVec, show φ.proj e = 0 from he, Pi.zero_apply]
    rw [Matrix.mul_apply, Matrix.zero_apply, ← mul_zero ((l - 1) * (ψ e)⁻¹), ← h1, Matrix.mulVec,
      dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [E, Matrix.of_apply]
    ring
  refine ⟨1 + E * Ψ, ?_, ?_, ?_⟩
  · rw [Matrix.det_one_add_mul_comm, Matrix.det_unique, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.mul_apply]
    have h1 : ∑ j, Ψ default j * E j default = (l - 1) * (ψ e)⁻¹ * ψ e := by
      refine Eq.trans ?_ (congrArg ((l - 1) * (ψ e)⁻¹ * ·) (hΨ e))
      simp only [Finset.mul_sum, E, Ψ, Matrix.of_apply]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h1, mul_assoc, inv_mul_cancel₀ hψ]
    ring
  · rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, hΨI, Matrix.mul_zero, add_zero]
  · rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, hPE, Matrix.zero_mul, add_zero]

omit [DecidableEq n] in
/-- A nonzero polynomial over a field containing the finite field `F`, of degree less than `|F|` in
the entries of each matrix, does not vanish at some tuple of matrices over `F`. -/
theorem exists_eval_map_ne_zero {κ K : Type*} [Finite κ] [Field K] [Algebra F K] [Finite F]
    {Q : MvPolynomial (κ × (n × n)) K} (hQ : Q ≠ 0) (hdeg : ∀ i, slotDegree i Q < Nat.card F) :
    ∃ x : κ → Matrix n n F, eval (fun p => algebraMap F K (x p.1 p.2.1 p.2.2)) Q ≠ 0 := by
  classical
  cases nonempty_fintype F
  by_contra hcon
  push Not at hcon
  refine hQ (eq_zero_of_eval_zero_at_prod_finset Q
    (fun _ => Finset.univ.image (algebraMap F K)) (fun p => ?_) fun x hx => ?_)
  · rw [Finset.card_image_of_injective _ (algebraMap F K).injective, Finset.card_univ,
      ← Nat.card_eq_fintype_card]
    refine lt_of_le_of_lt (degreeOf_le_iff.2 fun m hm => ?_) (hdeg p.1)
    refine le_trans ?_ (slotDegree_le_iff.1 le_rfl m hm)
    exact Finset.single_le_sum (f := fun j => m (p.1, j)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ p.2)
  · choose a ha using fun i => Finset.mem_image.1 (hx i)
    have h1 := hcon fun i => Matrix.of fun b c => a (i, (b, c))
    have h2 : (fun p : κ × (n × n) => algebraMap F K
        ((Matrix.of fun b c => a (p.1, (b, c)) : Matrix n n F) p.2.1 p.2.2)) = x :=
      funext fun p => (ha p).2
    rwa [h2] at h1

/-- Every invertible matrix `x` of size `N = 3 s` can be replaced by a matrix of determinant `1`
with the same point `x · v` (proof of Lemma 5.14). -/
theorem RankFactorization.exists_specialLinearGroup (hn : Fintype.card n = 3 * s)
    (x : Matrix n n F) (hx : x.det ≠ 0) : ∃ z : SpecialLinearGroup n F,
      z.val * LinearMap.toMatrix' φ.inc = x * LinearMap.toMatrix' φ.inc ∧
      LinearMap.toMatrix' φ.proj * (z⁻¹).val = LinearMap.toMatrix' φ.proj * x⁻¹ := by
  obtain ⟨c, hcdet, hcI, hcP⟩ : ∃ c : Matrix n n F, c.det = x.det⁻¹ ∧
      c * LinearMap.toMatrix' φ.inc = LinearMap.toMatrix' φ.inc ∧
      LinearMap.toMatrix' φ.proj * c = LinearMap.toMatrix' φ.proj := by
    rcases Nat.eq_zero_or_pos s with hs | hs
    · have hempty : IsEmpty n := by
        rw [← Fintype.card_eq_zero_iff]
        omega
      exact ⟨1, by rw [Matrix.det_isEmpty, Matrix.det_isEmpty, inv_one], Matrix.one_mul _,
        Matrix.mul_one _⟩
    · exact φ.exists_det_eq (by omega) _
  let z : SpecialLinearGroup n F := ⟨x * c, by rw [Matrix.det_mul, hcdet, mul_inv_cancel₀ hx]⟩
  refine ⟨z, ?_, ?_⟩
  · change x * c * LinearMap.toMatrix' φ.inc = _
    rw [Matrix.mul_assoc, hcI]
  · have hinv : (z⁻¹).val = (x * c)⁻¹ :=
      (Matrix.inv_eq_left_inv (congrArg Subtype.val (inv_mul_cancel z))).symm
    have hcu : IsUnit c.det := by
      rw [hcdet]
      exact (inv_ne_zero hx).isUnit
    have h1 : LinearMap.toMatrix' φ.proj * c⁻¹ = LinearMap.toMatrix' φ.proj := by
      conv_lhs => rw [← hcP]
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hcu, Matrix.mul_one]
    rw [hinv, Matrix.mul_inv_rev, ← Matrix.mul_assoc, h1]

theorem Matrix.map_algebraMap_inv {m K : Type*} [Fintype m] [DecidableEq m] [Field K] [Algebra F K]
    (x : Matrix m m F) (hx : x.det ≠ 0) :
    (x.map (algebraMap F K))⁻¹ = x⁻¹.map (algebraMap F K) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hx.isUnit,
    Matrix.map_one _ (map_zero _) (map_one _)]

theorem RankFactorization.evalConj_baseChange {κ K : Type*} [Field K] [Algebra F K]
    (z : κ → SpecialLinearGroup n K) : evalConj (φ.baseChange K) z =
      eval (conjPoint (fun i => (z i).val * (LinearMap.toMatrix' φ.inc).map (algebraMap F K))
        fun i => (LinearMap.toMatrix' φ.proj).map (algebraMap F K) * ((z i)⁻¹).val) := by
  rw [evalConj_eq, φ.toMatrix_baseChange_inc, φ.toMatrix_baseChange_proj]

/-- **Lemma 5.14** (`lem:descent`): let `P` be uniformly certified in degree `D` and independent of
the field, let `F` be a finite field with more than `3 (N + 1) (D + 1)` elements, and let
`h ∈ SL_N(F)` have support `s`. If `h` has a witness for `P` over some field containing `F`, then it
has one over `F`. -/
theorem exists_isWitness_of_extension {n : Type} [Fintype n] [DecidableEq n]
    {h : SpecialLinearGroup n F} (φ : RankFactorization ((toGLin h : End F (n → F)) - 1) s)
    {p D : ℕ} {P : GramProp.{u} s}
    (hP : IsUniformlyCertified p P D) (hPi : FieldIndependent p P) [Finite F] [CharP F p]
    (hq : 3 * (3 * s + 1) * (D + 1) < Nat.card F) (hn : Fintype.card n = 3 * s)
    (K : Type u) [Field K] [Algebra F K] (hw : ∃ z, IsWitness P (φ.baseChange K) z) :
    ∃ z, IsWitness P φ z := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  obtain ⟨z₀, hz₀⟩ := hw
  obtain ⟨f, hf⟩ := hP K n hn.ge _ (φ.baseChange K) z₀ hz₀
  obtain ⟨Q, hQdeg, hQ⟩ := exists_clear_denominators (κ := Fin 3)
    ((LinearMap.toMatrix' φ.inc).map (algebraMap F K))
    ((LinearMap.toMatrix' φ.proj).map (algebraMap F K)) hf.slotDegree_le
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    have h1 := hQ fun i => (z₀ i).val
    have h2 : ∀ i, (z₀ i).val.det = 1 := fun i => (z₀ i).2
    have h3 : ∀ i, ((z₀ i).val)⁻¹ = ((z₀ i)⁻¹).val := fun i =>
      Matrix.inv_eq_left_inv (congrArg Subtype.val (inv_mul_cancel (z₀ i)))
    simp only [h2, h3, map_zero, one_pow, Finset.prod_const_one, one_mul] at h1
    refine hf.eval_ne_zero ?_
    change evalConj (φ.baseChange K) z₀ f = 0
    rw [φ.evalConj_baseChange]
    exact h1.symm
  obtain ⟨x, hx⟩ := exists_eval_map_ne_zero hQ0 (F := F) fun i => by
    refine lt_of_le_of_lt (hQdeg i) (lt_of_le_of_lt ?_ hq)
    rw [hn, Nat.mul_assoc 3]
    omega
  have hxQ := hQ fun i => (x i).map (algebraMap F K)
  have hx' : eval (fun p : Fin 3 × (n × n) => (x p.1).map (algebraMap F K) p.2.1 p.2.2) Q ≠ 0 := hx
  rw [hxQ] at hx'
  have hdet : ∀ i, (x i).det ≠ 0 := fun i h0 => by
    refine left_ne_zero_of_mul hx' (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero, zero_pow (Nat.succ_ne_zero D)]
  choose z hzI hzP using fun i => φ.exists_specialLinearGroup hn (x i) (hdet i)
  let zK : Fin 3 → SpecialLinearGroup n K := fun i => SpecialLinearGroup.map (algebraMap F K) (z i)
  have e1 : ∀ i, (zK i).val * (LinearMap.toMatrix' φ.inc).map (algebraMap F K) =
      (x i).map (algebraMap F K) * (LinearMap.toMatrix' φ.inc).map (algebraMap F K) := fun i => by
    change (z i).val.map (algebraMap F K) * (LinearMap.toMatrix' φ.inc).map (algebraMap F K) = _
    rw [← Matrix.map_mul, hzI, Matrix.map_mul]
  have e2 : ∀ i, (LinearMap.toMatrix' φ.proj).map (algebraMap F K) * ((zK i)⁻¹).val =
      (LinearMap.toMatrix' φ.proj).map (algebraMap F K) *
        ((x i).map (algebraMap F K))⁻¹ := fun i => by
    have h1 : ((zK i)⁻¹).val = ((z i)⁻¹).val.map (algebraMap F K) :=
      congrArg Subtype.val (map_inv (SpecialLinearGroup.map (algebraMap F K)) (z i)).symm
    rw [h1, Matrix.map_algebraMap_inv _ (hdet i), ← Matrix.map_mul, hzP, Matrix.map_mul]
  have hev : evalConj (φ.baseChange K) zK f ≠ 0 := by
    rw [φ.evalConj_baseChange, funext e1, funext e2]
    exact right_ne_zero_of_mul hx'
  have hwit : P K (gram (φ.baseChange K) fun i => toGLin (zK i)) := hf.of_eval_ne_zero zK hev
  have hgram : gram (φ.baseChange K) (fun i => toGLin (zK i)) =
      (gram φ fun i => toGLin (z i)).map (algebraMap F K) := φ.gram_baseChange K z
  exact ⟨z, (hPi F K _).2 (hgram ▸ hwit)⟩

end Descent

section Dimension

variable {s : ℕ} {F : Type u} [Field F]

/-- The splitting `F ^ n = U ⊕ W` of the proof of Lemma 5.15, where `U` has dimension `N = 3 s` and
contains the image of `ι`, and `W` lies in the kernel of `π`: `A` is the inclusion of `U` and `B`
the projection to `U`. -/
theorem RankFactorization.exists_splitting {n : Type*} [Fintype n] [DecidableEq n]
    {h : SpecialLinearGroup n F} (φ : RankFactorization ((toGLin h : End F (n → F)) - 1) s)
    (hn : 3 * s ≤ Fintype.card n) :
    ∃ (A : Matrix n (Fin (3 * s)) F) (B : Matrix (Fin (3 * s)) n F), B * A = 1 ∧
      A * B * LinearMap.toMatrix' φ.inc = LinearMap.toMatrix' φ.inc ∧
      LinearMap.toMatrix' φ.proj * (A * B) = LinearMap.toMatrix' φ.proj := by
  set I := LinearMap.range φ.inc
  set K := LinearMap.ker φ.proj
  have hI : finrank F I = s := φ.finrank_range_inc
  have hK : finrank F K + s = Fintype.card n := φ.finrank_ker_add
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl I
  -- a subspace of the kernel which meets the image trivially
  have hKC : Fintype.card n - 3 * s ≤ finrank F (K ⊓ C : Submodule F (n → F)) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq K C
    have h2 := Submodule.finrank_add_eq_of_isCompl hC
    have h3 := Submodule.finrank_le (K ⊔ C)
    rw [Module.finrank_fintype_fun_eq_card] at h2 h3
    omega
  obtain ⟨W, hW, hWdim⟩ := Submodule.exists_le_finrank_eq _ hKC
  have hdisj : Disjoint W I := (hC.disjoint.mono_right (hW.trans inf_le_right)).symm
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl (W ⊔ I)
  have hcompl : IsCompl (I ⊔ T) W := by
    refine IsCompl.symm ⟨?_, ?_⟩
    · exact hdisj.disjoint_sup_right_of_disjoint_sup_left hT.disjoint
    · rw [codisjoint_iff, ← sup_assoc]
      exact hT.sup_eq_top
  set U := I ⊔ T
  have hU : finrank F U = 3 * s := by
    have := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [Module.finrank_fintype_fun_eq_card] at this
    omega
  let e : U ≃ₗ[F] (Fin (3 * s) → F) := LinearEquiv.ofFinrankEq _ _ (by simp [hU])
  let a : (Fin (3 * s) → F) →ₗ[F] (n → F) := U.subtype ∘ₗ e.symm.toLinearMap
  let b : (n → F) →ₗ[F] (Fin (3 * s) → F) := e.toLinearMap ∘ₗ U.projectionOnto W hcompl
  have hab : ∀ v ∈ U, a (b v) = v := fun v hv => by
    change ((e.symm (e (U.projectionOnto W hcompl v)) : U) : n → F) = v
    rw [e.symm_apply_apply, Submodule.projectionOnto_apply_left hcompl ⟨v, hv⟩]
  have hbW : ∀ v ∈ W, b v = 0 := fun v hv => by
    change e (U.projectionOnto W hcompl v) = 0
    rw [(Submodule.projectionOnto_apply_eq_zero_iff hcompl).2 hv, map_zero]
  refine ⟨LinearMap.toMatrix' a, LinearMap.toMatrix' b, ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    refine LinearMap.ext fun u => ?_
    change e (U.projectionOnto W hcompl (e.symm u : U)) = u
    rw [Submodule.projectionOnto_apply_left, e.apply_symm_apply]
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp]
    congr 1
    refine LinearMap.ext fun u => ?_
    exact hab _ ((le_sup_left : I ≤ U) (LinearMap.mem_range_self _ u))
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp]
    congr 1
    refine LinearMap.ext fun v => ?_
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1
      (show v ∈ U ⊔ W by rw [hcompl.sup_eq_top]; trivial)
    change φ.proj (a (b (u + w))) = φ.proj (u + w)
    have hwK : φ.proj w = 0 := (hW.trans inf_le_left) hw
    rw [map_add, hbW w hw, add_zero, hab u hu, map_add, hwK, add_zero]

/-- **Lemma 5.15** (`lem:witnessG`): if every element of `SL_N(F)` of support `s` has a witness for
`P`, then so does every element of `SL_n(F)` of support `s`, for every `n ≥ N`. -/
theorem exists_isWitness_of_dim {P : GramProp.{u} s}
    (hP : ∀ (h : SpecialLinearGroup (Fin (3 * s)) F)
      (φ : RankFactorization ((toGLin h : End F (Fin (3 * s) → F)) - 1) s), ∃ z, IsWitness P φ z)
    {n : Type*} [Fintype n] [DecidableEq n] (hn : 3 * s ≤ Fintype.card n)
    {h : SpecialLinearGroup n F} (φ : RankFactorization ((toGLin h : End F (n → F)) - 1) s) :
    ∃ y, IsWitness P φ y := by
  obtain ⟨A, B, hBA, hI, hPr⟩ := φ.exists_splitting hn
  obtain ⟨I', hI'⟩ := φ.exists_left_inverse
  obtain ⟨P', hP'⟩ := φ.exists_right_inverse
  set I := LinearMap.toMatrix' φ.inc
  set Pr := LinearMap.toMatrix' φ.proj
  have hdet : (1 + B * I * (Pr * A)).det = 1 := by
    rw [Matrix.det_one_add_mul_comm]
    have h1 : Pr * A * (B * I) = Pr * I := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, hI]
    rw [h1, Matrix.det_one_add_mul_comm, φ.toMatrix_mul, add_sub_cancel]
    exact h.2
  let hU : SpecialLinearGroup (Fin (3 * s)) F := ⟨_, hdet⟩
  let φU : RankFactorization ((toGLin hU : End F (Fin (3 * s) → F)) - 1) s :=
    RankFactorization.ofMatrix (B * I) (Pr * A)
      ⟨I' * A, by rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, hI, hI']⟩
      ⟨B * P', by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, ← Matrix.mul_assoc, hPr, hP']⟩
      (by simp [hU])
  obtain ⟨z, hz⟩ := hP hU φU
  have hext : ∀ g g' : Matrix (Fin (3 * s)) (Fin (3 * s)) F,
      (1 + A * (g - 1) * B) * (1 + A * (g' - 1) * B) = 1 + A * (g * g' - 1) * B := by
    intro g g'
    have h1 : A * (g - 1) * B * (A * (g' - 1) * B) = A * ((g - 1) * (g' - 1)) * B := by
      calc A * (g - 1) * B * (A * (g' - 1) * B) = A * (g - 1) * (B * A) * (g' - 1) * B := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hBA]; simp only [Matrix.mul_assoc, Matrix.one_mul]
    have h2 : g * g' - 1 = (g - 1) + (g' - 1) + (g - 1) * (g' - 1) := by noncomm_ring
    rw [add_mul, mul_add, mul_add, h1, h2, one_mul, one_mul, mul_one, Matrix.mul_add,
      Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    abel
  let y : Fin 3 → SpecialLinearGroup n F := fun i => ⟨1 + A * ((z i).val - 1) * B, by
    rw [Matrix.mul_assoc, Matrix.det_one_add_mul_comm, Matrix.mul_assoc, hBA, Matrix.mul_one,
      add_sub_cancel]
    exact (z i).2⟩
  have hyinv : ∀ i, ((y i)⁻¹).val = 1 + A * (((z i)⁻¹).val - 1) * B := by
    intro i
    have : (y i)⁻¹ = ⟨1 + A * (((z i)⁻¹).val - 1) * B, by
        rw [Matrix.mul_assoc, Matrix.det_one_add_mul_comm, Matrix.mul_assoc, hBA, Matrix.mul_one,
          add_sub_cancel]
        exact ((z i)⁻¹).2⟩ := by
      refine inv_eq_of_mul_eq_one_left (Subtype.ext ?_)
      change (1 + A * (((z i)⁻¹).val - 1) * B) * (1 + A * ((z i).val - 1) * B) = 1
      have h1 : ((z i)⁻¹).val * (z i).val = 1 := congrArg Subtype.val (inv_mul_cancel (z i))
      rw [hext, h1, sub_self, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    rw [this]
  refine ⟨y, ?_⟩
  have hgram : gram φ (fun i => toGLin (y i)) = gram φU fun i => toGLin (z i) := by
    ext p q
    rw [φ.gram_apply, φU.gram_apply, hyinv]
    have e1 : LinearMap.toMatrix' φU.inc = B * I := LinearMap.toMatrix'_toLin' _
    have e2 : LinearMap.toMatrix' φU.proj = Pr * A := LinearMap.toMatrix'_toLin' _
    have e3 : (y q.1).val * I = A * (z q.1).val * (B * I) := by
      change (1 + A * ((z q.1).val - 1) * B) * I = _
      have : A * ((z q.1).val - 1) * B * I = A * (z q.1).val * (B * I) - A * B * I := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      rw [Matrix.add_mul, Matrix.one_mul, this, hI]
      abel
    have e4 : Pr * (1 + A * (((z p.1)⁻¹).val - 1) * B) = Pr * A * ((z p.1)⁻¹).val * B := by
      have : Pr * (A * (((z p.1)⁻¹).val - 1) * B) =
          Pr * A * ((z p.1)⁻¹).val * B - Pr * (A * B) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_sub]
        simp only [Matrix.mul_assoc]
      rw [Matrix.mul_add, Matrix.mul_one, this, hPr]
      abel
    rw [e1, e2, e3, e4]
    refine congrFun (congrFun ?_ _) _
    calc Pr * A * ((z p.1)⁻¹).val * B * (A * (z q.1).val * (B * I))
        = Pr * A * ((z p.1)⁻¹).val * (B * A) * ((z q.1).val * (B * I)) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hBA, Matrix.mul_one]
  rw [IsWitness, hgram]
  exact hz

/-- **Corollary 5.16** (`cor:shortconj`). Let `P` be uniformly certified in degree `D` and
independent of the field, and let `F` be a finite field with more than `3 (N + 1) (D + 1)` elements.
If every element of `SL_N(F)` of support `s` has a witness for `P` over some field containing `F`,
then for `n ≥ N` and every symmetric generating set `A` of `SL_n(F)`, every element of support `s`
has a witness for `P` in `A ^ k`, for some `k < n ^ (2 D)`. -/
theorem exists_isWitness_mem_pow {p D : ℕ} {P : GramProp.{u} s} (hs : 1 ≤ s)
    (hP : IsUniformlyCertified p P D) (hPi : FieldIndependent p P) [Finite F] [CharP F p]
    (hq : 3 * (3 * s + 1) * (D + 1) < Nat.card F)
    (hw : ∀ (h : SpecialLinearGroup (Fin (3 * s)) F)
      (φ : RankFactorization ((toGLin h : End F (Fin (3 * s) → F)) - 1) s),
      ∃ (K : Type u) (_ : Field K) (_ : Algebra F K), ∃ z, IsWitness P (φ.baseChange K) z)
    {n : Type} [Fintype n] [DecidableEq n] (hn : 3 * s ≤ Fintype.card n)
    {A : Set (SpecialLinearGroup n F)} (hA : IsSymmGen A)
    {h : SpecialLinearGroup n F} (φ : RankFactorization ((toGLin h : End F (n → F)) - 1) s) :
    ∃ k < Fintype.card n ^ (2 * D), ∃ x : Fin 3 → SpecialLinearGroup n F,
      (∀ i, x i ∈ A ^ k) ∧ IsWitness P φ x := by
  obtain ⟨y, hy⟩ := exists_isWitness_of_dim (P := P) (fun h φ => by
    obtain ⟨K, _, _, hz⟩ := hw h φ
    exact exists_isWitness_of_extension φ hP hPi hq (Fintype.card_fin _) K hz) hn φ
  obtain ⟨f, hf⟩ := hP F n hn h φ y hy
  obtain ⟨k, hk, x, hx, hPx⟩ := hf.exists_mem_pow hA
  refine ⟨k, hk.trans_le ?_, x, hx, hPx⟩
  rw [finrank_conjModule, Module.finrank_fintype_fun_eq_card, pow_mul]
  refine Nat.pow_le_pow_left ?_ D
  nlinarith

end Dimension
