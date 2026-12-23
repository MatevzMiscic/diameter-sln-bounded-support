import DiameterSLn.External.Statements.Halasi
import DiameterSLn.Paper.Escape
import DiameterSLn.Paper.Gram
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Int.Star
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Convert
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small fields (§4)

## Main results

* `Matrix.supp_commutator`, `exists_isTransvection_commutator`: the commutator trick
  (Lemma 4.1, `lem:commutator`).
* `exists_specialLinearGroup_map_eq`: `SL` is transitive on pairs of subspaces
  (`lem:transitive-pairs`).
* `exists_isCertificate_isCompressed`: the certificate (Lemma 4.3, `lem:polynomialp`).
* `exists_mem_pow_isTransvection`: a short transvection (Proposition 4.5, `prop:shortp`).
* `cayleyDiam_le_of_small_field`: small fields (Theorem 1.4, `thm:fixedp`).
* `exists_witness_subspaces`: the position of the witness (Lemma 4.4, `lem:witness`).
-/

open Module
open scoped commutatorElement

section Commutator

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

/-- **Lemma 4.1** (`lem:commutator`), first part: for `h = 1 + θ` and `h' = 1 + θ'` in `GL`, the
support of `[h, h'] = h h' h⁻¹ h'⁻¹` is the rank of `θ θ' - θ' θ`. -/
theorem Matrix.supp_commutator (h h' : GL n F) :
    (⁅h, h'⁆ : GL n F).val.supp =
      ((h.val - 1) * (h'.val - 1) - (h'.val - 1) * (h.val - 1)).rank := by
  have e : (⁅h, h'⁆ : GL n F).val - 1 =
      ((h.val - 1) * (h'.val - 1) - (h'.val - 1) * (h.val - 1)) * (h⁻¹ * h'⁻¹ : GL n F).val := by
    have h1 : (h.val - 1) * (h'.val - 1) - (h'.val - 1) * (h.val - 1) =
        (h * h' : GL n F).val - (h' * h : GL n F).val := by
      simp only [Units.val_mul]
      noncomm_ring
    rw [h1, sub_mul, ← Units.val_mul, ← Units.val_mul, commutatorElement_def]
    congr 1
    · congr 1
      group
    · rw [show h' * h * (h⁻¹ * h'⁻¹) = 1 by group]
      rfl
  rw [Matrix.supp, e, Matrix.rank_mul_eq_left_of_isUnit_det]
  exact (Matrix.isUnit_iff_isUnit_det _).1 (h⁻¹ * h'⁻¹ : GL n F).isUnit

/-- **Lemma 4.1** (`lem:commutator`), second part: if `θ θ' = 0` and `θ' θ` has rank one, then
`[h, h']` is a transvection of `SL`. -/
theorem exists_isTransvection_commutator (h h' : GL n F)
    (h0 : (h.val - 1) * (h'.val - 1) = 0) (h1 : ((h'.val - 1) * (h.val - 1)).rank = 1) :
    ∃ t : Matrix.SpecialLinearGroup n F, (t : GL n F) = ⁅h, h'⁆ ∧ t.IsTransvection := by
  have hdet : (⁅h, h'⁆ : GL n F).val.det = 1 := by
    have : Matrix.GeneralLinearGroup.det ⁅h, h'⁆ = 1 := by
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
    exact congrArg Units.val this
  refine ⟨⟨(⁅h, h'⁆ : GL n F).val, hdet⟩, Units.ext rfl, ?_⟩
  change (⁅h, h'⁆ : GL n F).val.supp = 1
  rw [Matrix.supp_commutator, h0, zero_sub, ← h1,
    ← neg_one_mul ((h'.val - 1) * (h.val - 1))]
  exact Matrix.rank_mul_eq_right_of_isUnit_det _ _
    ((Matrix.isUnit_iff_isUnit_det _).1 isUnit_one.neg)

end Commutator

section Subspaces

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

omit [FiniteDimensional F V] in
theorem Submodule.exists_le_finrank_eq (K : Submodule F V) {k : ℕ} (hk : k ≤ finrank F K) :
    ∃ J ≤ K, finrank F J = k := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank hk
  refine ⟨(Submodule.span F (Set.range f)).map K.subtype, Submodule.map_subtype_le _ _, ?_⟩
  rw [Submodule.finrank_map_subtype_eq, finrank_span_eq_card hf, Fintype.card_fin]

/-- There is a linear map with a kernel of any dimension `k` allowed by the dimensions. -/
theorem LinearMap.exists_finrank_ker_eq {M N : Type*} [AddCommGroup M] [Module F M]
    [FiniteDimensional F M] [AddCommGroup N] [Module F N] [FiniteDimensional F N] {k : ℕ}
    (h1 : k ≤ finrank F M) (h2 : finrank F M ≤ k + finrank F N) :
    ∃ f : M →ₗ[F] N, finrank F (LinearMap.ker f) = k := by
  obtain ⟨J, -, hJ⟩ := Submodule.exists_le_finrank_eq (⊤ : Submodule F M) (k := k) (by simpa)
  have hq := Submodule.finrank_quotient_add_finrank J
  obtain ⟨g, hg⟩ := (finrank_le_iff_exists_linearMap (R := F) (M := M ⧸ J) (M' := N)).1 (by omega)
  exact ⟨g ∘ₗ J.mkQ, by
    rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 hg), Submodule.ker_mkQ, hJ]⟩

/-- **Lemma 4.4** (`lem:witness`). Let `I, K ≤ V` with `dim I = s ≥ 1`, `dim K = n - s` and
`dim (I ∩ K) = δ`. If `n ≥ 3 s`, there are `I', K' ≤ V` with `dim I' = s`, `dim K' = n - s`,
`dim (I' ∩ K') = δ`, `I' ≤ K` and `dim (I ∩ K') = s - 1`.

In the proof, `K'` is the kernel of a map `V → F ^ s` defined separately
on the three summands of `V = I ⊕ I' ⊕ C`. -/
theorem exists_witness_subspaces {s d : ℕ} (hs : 1 ≤ s) {I K : Submodule F V}
    (hI : finrank F I = s) (hK : finrank F K + s = finrank F V)
    (hd : finrank F (I ⊓ K : Submodule F V) = d) (hn : 3 * s ≤ finrank F V) :
    ∃ I' K' : Submodule F V, finrank F I' = s ∧ finrank F K' + s = finrank F V ∧
      finrank F (I' ⊓ K' : Submodule F V) = d ∧ I' ≤ K ∧
      finrank F (I ⊓ K' : Submodule F V) + 1 = s := by
  have hds : d ≤ s := by
    rw [← hd, ← hI]
    exact Submodule.finrank_mono inf_le_left
  -- `I' ≤ K` of dimension `s`, disjoint from `I`
  obtain ⟨I', hI'K, hII', hI'⟩ : ∃ I' ≤ K, Disjoint I I' ∧ finrank F I' = s := by
    obtain ⟨C₀, hC₀⟩ := Submodule.exists_isCompl (I ⊓ K)
    have hsup : (I ⊓ K) ⊔ (C₀ ⊓ K) = K := by
      rw [← sup_inf_assoc_of_le C₀ (inf_le_right : I ⊓ K ≤ K), hC₀.sup_eq_top, top_inf_eq]
    have hinf : (I ⊓ K) ⊓ (C₀ ⊓ K) = ⊥ :=
      le_bot_iff.1 (hC₀.inf_eq_bot ▸ inf_le_inf_left _ inf_le_left)
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq (I ⊓ K) (C₀ ⊓ K)
    rw [hsup, hinf, finrank_bot] at hdim
    obtain ⟨I', hle, hI'⟩ := Submodule.exists_le_finrank_eq (C₀ ⊓ K) (k := s) (by omega)
    refine ⟨I', hle.trans inf_le_right, ?_, hI'⟩
    rw [disjoint_iff, ← le_bot_iff, ← hinf]
    exact le_inf (le_inf inf_le_left (inf_le_right.trans (hle.trans inf_le_right)))
      (inf_le_right.trans hle)
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (I ⊔ I')
  have h1 : IsCompl I (I' ⊔ C) :=
    ⟨hII'.disjoint_sup_right_of_disjoint_sup_left hC.disjoint,
      codisjoint_iff.2 (by rw [← sup_assoc]; exact hC.sup_eq_top)⟩
  have h2 : IsCompl I' (I ⊔ C) :=
    ⟨hII'.symm.disjoint_sup_right_of_disjoint_sup_left (by rw [sup_comm]; exact hC.disjoint),
      codisjoint_iff.2 (by rw [← sup_assoc, sup_comm I']; exact hC.sup_eq_top)⟩
  have hdimC : finrank F C + 2 * s = finrank F V := by
    have e1 := Submodule.finrank_sup_add_finrank_inf_eq I I'
    have e2 := Submodule.finrank_add_eq_of_isCompl hC
    rw [hII'.eq_bot, finrank_bot] at e1
    omega
  obtain ⟨T₁, hT₁⟩ := LinearMap.exists_finrank_ker_eq (F := F) (M := I) (N := Fin s → F)
    (k := s - 1) (by omega) (by simp; omega)
  obtain ⟨T₂, hT₂⟩ := LinearMap.exists_finrank_ker_eq (F := F) (M := I') (N := Fin s → F)
    (k := d) (by omega) (by simp; omega)
  obtain ⟨T₃, hT₃⟩ := LinearMap.exists_finrank_ker_eq (F := F) (M := C) (N := Fin s → F)
    (k := finrank F C - s) (by omega) (by simp; omega)
  let T : V →ₗ[F] (Fin s → F) := LinearMap.ofIsCompl h1 T₁ 0 + LinearMap.ofIsCompl h2 T₂ 0 +
    LinearMap.ofIsCompl hC 0 T₃
  have hTI : T ∘ₗ I.subtype = T₁ := LinearMap.ext fun u => by
    have e2 := LinearMap.ofIsCompl_apply_right h2 (φ := T₂) (ψ := 0)
      ⟨u, Submodule.mem_sup_left u.2⟩
    have e3 := LinearMap.ofIsCompl_apply_left hC (φ := 0) (ψ := T₃)
      ⟨u, Submodule.mem_sup_left u.2⟩
    simp only [LinearMap.zero_apply] at e2 e3
    simp [T, e2, e3]
  have hTI' : T ∘ₗ I'.subtype = T₂ := LinearMap.ext fun u => by
    have e1 := LinearMap.ofIsCompl_apply_right h1 (φ := T₁) (ψ := 0)
      ⟨u, Submodule.mem_sup_left u.2⟩
    have e3 := LinearMap.ofIsCompl_apply_left hC (φ := 0) (ψ := T₃)
      ⟨u, Submodule.mem_sup_right u.2⟩
    simp only [LinearMap.zero_apply] at e1 e3
    simp [T, e1, e3]
  have hTC : T ∘ₗ C.subtype = T₃ := LinearMap.ext fun u => by
    have e1 := LinearMap.ofIsCompl_apply_right h1 (φ := T₁) (ψ := 0)
      ⟨u, Submodule.mem_sup_right u.2⟩
    have e2 := LinearMap.ofIsCompl_apply_right h2 (φ := T₂) (ψ := 0)
      ⟨u, Submodule.mem_sup_right u.2⟩
    simp only [LinearMap.zero_apply] at e1 e2
    simp [T, e1, e2]
  have hker : ∀ (J : Submodule F V) (f : J →ₗ[F] (Fin s → F)), T ∘ₗ J.subtype = f →
      finrank F (J ⊓ LinearMap.ker T : Submodule F V) = finrank F (LinearMap.ker f) := by
    rintro J _ rfl
    rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq, LinearMap.ker_comp]
  refine ⟨I', LinearMap.ker T, hI', ?_, by rw [hker _ _ hTI', hT₂], hI'K, ?_⟩
  · have e1 := LinearMap.finrank_range_add_finrank_ker T
    have e2 := LinearMap.finrank_range_add_finrank_ker T₃
    have e3 : finrank F (LinearMap.range T₃) ≤ finrank F (LinearMap.range T) := by
      rw [← hTC]
      exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
    have e4 : finrank F (LinearMap.range T) ≤ s := by
      simpa using Submodule.finrank_le (LinearMap.range T)
    omega
  · rw [hker _ _ hTI, hT₁]
    omega

/-- The coordinate space in which a pair of subspaces `(I, K)` has the shape (7): the four factors
are `I ∩ K`, the rest of `I`, the rest of `K`, and a complement of `I + K`. -/
abbrev PairModel (F : Type*) (d a b c : ℕ) : Type _ :=
  ((Fin d → F) × (Fin a → F)) × ((Fin b → F) × (Fin c → F))

/-- Adapted bases (7): the position of a pair of subspaces is determined by the dimensions. -/
theorem exists_pairModel_equiv (I K : Submodule F V) {d a b c : ℕ}
    (hd : finrank F (I ⊓ K : Submodule F V) = d) (ha : finrank F I = d + a)
    (hb : finrank F K = d + b) (hc : finrank F V = d + a + b + c) :
    ∃ e : PairModel F d a b c ≃ₗ[F] V,
      (∀ x, e x ∈ I ↔ x.2 = 0) ∧ (∀ x, e x ∈ K ↔ x.1.2 = 0 ∧ x.2.2 = 0) := by
  have split : ∀ J : Submodule F V, I ⊓ K ≤ J → ∃ A ≤ J, Disjoint (I ⊓ K) A ∧
      finrank F A + d = finrank F J := by
    intro J hJ
    obtain ⟨C₀, hC₀⟩ := Submodule.exists_isCompl (I ⊓ K)
    have hsup : (I ⊓ K) ⊔ (C₀ ⊓ J) = J := by
      rw [← sup_inf_assoc_of_le C₀ hJ, hC₀.sup_eq_top, top_inf_eq]
    have hdis : Disjoint (I ⊓ K) (C₀ ⊓ J) := hC₀.disjoint.mono_right inf_le_left
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq (I ⊓ K) (C₀ ⊓ J)
    rw [hsup, hdis.eq_bot, finrank_bot] at hdim
    exact ⟨_, inf_le_right, hdis, by omega⟩
  obtain ⟨A, hAI, hA, hAd⟩ := split I inf_le_left
  obtain ⟨B, hBK, hB, hBd⟩ := split K inf_le_right
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (I ⊔ K)
  have hIK := Submodule.finrank_sup_add_finrank_inf_eq I K
  have hCd := Submodule.finrank_add_eq_of_isCompl hC
  let eD : (Fin d → F) ≃ₗ[F] (I ⊓ K : Submodule F V) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [hd])
  let eA : (Fin a → F) ≃ₗ[F] A := LinearEquiv.ofFinrankEq _ _ (by simp; omega)
  let eB : (Fin b → F) ≃ₗ[F] B := LinearEquiv.ofFinrankEq _ _ (by simp; omega)
  let eC : (Fin c → F) ≃ₗ[F] C := LinearEquiv.ofFinrankEq _ _ (by simp; omega)
  let f : PairModel F d a b c →ₗ[F] V :=
    (((Submodule.subtype _) ∘ₗ eD.toLinearMap).coprod (A.subtype ∘ₗ eA.toLinearMap)).coprod
      ((B.subtype ∘ₗ eB.toLinearMap).coprod (C.subtype ∘ₗ eC.toLinearMap))
  have hf : ∀ x, f x = ((eD x.1.1 : V) + eA x.1.2) + (eB x.2.1 + eC x.2.2) := fun x => by
    simp [f]
  have mD : ∀ u, (eD u : V) ∈ I ∧ (eD u : V) ∈ K := fun u => (eD u).2
  have mA : ∀ u, (eA u : V) ∈ I := fun u => hAI (eA u).2
  have mB : ∀ u, (eB u : V) ∈ K := fun u => hBK (eB u).2
  have zC : ∀ u, (eC u : V) ∈ I ⊔ K → u = 0 := fun u hu => by
    have : (eC u : V) = 0 := Submodule.disjoint_def.1 hC.disjoint _ hu (eC u).2
    simpa using this
  have zB : ∀ u, (eB u : V) ∈ I → u = 0 := fun u hu => by
    have : (eB u : V) = 0 := Submodule.disjoint_def.1 hB _ ⟨hu, mB u⟩ (eB u).2
    simpa using this
  have zA : ∀ u, (eA u : V) ∈ K → u = 0 := fun u hu => by
    have : (eA u : V) = 0 := Submodule.disjoint_def.1 hA _ ⟨mA u, hu⟩ (eA u).2
    simpa using this
  have hI : ∀ x, f x ∈ I ↔ x.2 = 0 := by
    intro x
    constructor
    · intro hx
      rw [hf, Submodule.add_mem_iff_right _ (I.add_mem (mD _).1 (mA _))] at hx
      have h2 : x.2.2 = 0 := zC _ (by
        have := Submodule.sub_mem _ (Submodule.mem_sup_left (T := K) hx)
          (Submodule.mem_sup_right (S := I) (mB x.2.1))
        simpa using this)
      rw [h2] at hx
      exact Prod.ext (zB _ (by simpa using hx)) h2
    · intro hx
      rw [hf, hx]
      simpa using I.add_mem (mD _).1 (mA _)
  have hK : ∀ x, f x ∈ K ↔ x.1.2 = 0 ∧ x.2.2 = 0 := by
    intro x
    constructor
    · intro hx
      have h0 : (eA x.1.2 : V) + eC x.2.2 ∈ K := by
        have := K.sub_mem hx (K.add_mem (mD x.1.1).2 (mB x.2.1))
        rw [hf] at this
        convert this using 1
        abel
      have h2 : x.2.2 = 0 := zC _ (by
        have := Submodule.sub_mem _ (Submodule.mem_sup_right (S := I) h0)
          (Submodule.mem_sup_left (T := K) (mA x.1.2))
        simpa using this)
      rw [h2] at h0
      exact ⟨zA _ (by simpa using h0), h2⟩
    · rintro ⟨h1, h2⟩
      rw [hf, h1, h2]
      simpa using K.add_mem (mD x.1.1).2 (mB x.2.1)
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h2 := (hI x).1 (hx ▸ I.zero_mem)
    have h1 := ((hK x).1 (hx ▸ K.zero_mem)).1
    rw [hf, h1, h2] at hx
    have h3 : x.1.1 = 0 := by simpa using hx
    exact Prod.ext (Prod.ext h3 h1) h2
  exact ⟨LinearEquiv.ofInjectiveOfFinrankEq f hinj (by simp; omega), hI, hK⟩

theorem exists_linearMap_det_eq {k : ℕ} (hk : k ≠ 0) (u : F) :
    ∃ δ : End F (Fin k → F), LinearMap.det δ = u := by
  refine ⟨Matrix.toLin' (Matrix.diagonal (Function.update 1 ⟨0, by omega⟩ u)), ?_⟩
  rw [LinearMap.det_toLin', Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
  simp

/-- `SL(V)` is transitive on the pairs of subspaces `(I, K)` with `dim I = s ≥ 1`,
`dim K = n - s` and `dim (I ∩ K) = δ` (§4.4, `lem:transitive-pairs`). -/
theorem exists_specialLinearGroup_map_eq {n : Type*} [Fintype n] [DecidableEq n] {s : ℕ}
    (hs : 1 ≤ s) {I K I' K' : Submodule F (n → F)} (hI : finrank F I = s)
    (hK : finrank F K + s = Fintype.card n) (hI' : finrank F I' = s)
    (hK' : finrank F K' + s = Fintype.card n)
    (hd : finrank F (I' ⊓ K' : Submodule F (n → F)) = finrank F (I ⊓ K : Submodule F (n → F))) :
    ∃ g : Matrix.SpecialLinearGroup n F,
      I.map (Matrix.toLin' g.val) = I' ∧ K.map (Matrix.toLin' g.val) = K' := by
  set d := finrank F (I ⊓ K : Submodule F (n → F)) with hdd
  have hn : finrank F (n → F) = Fintype.card n := by simp
  have h1 : d ≤ finrank F I := Submodule.finrank_mono inf_le_left
  have h2 : d ≤ finrank F K := Submodule.finrank_mono inf_le_right
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le h2
  obtain ⟨c, hc⟩ : ∃ c, finrank F (n → F) = d + a + b + c :=
    Nat.exists_eq_add_of_le (by omega)
  obtain ⟨e, heI, heK⟩ := exists_pairModel_equiv I K rfl ha hb hc
  obtain ⟨e', heI', heK'⟩ := exists_pairModel_equiv I' K' hd (a := a) (b := b) (c := c)
    (by omega) (by omega) hc
  let g₀ : (n → F) ≃ₗ[F] (n → F) := e.symm ≪≫ₗ e'
  have hg₀ : LinearMap.det (g₀ : End F (n → F)) ≠ 0 := (LinearEquiv.isUnit_det' g₀).ne_zero
  -- a map of the model preserving both subspaces, with the determinant needed
  obtain ⟨T, hTdet, hT⟩ : ∃ T : End F (PairModel F d a b c),
      LinearMap.det T = (LinearMap.det (g₀ : End F (n → F)))⁻¹ ∧
      ∀ x, (x.2 = 0 → (T x).2 = 0) ∧ (x.1.2 = 0 ∧ x.2.2 = 0 → (T x).1.2 = 0 ∧ (T x).2.2 = 0) := by
    obtain hd0 | ha0 : d ≠ 0 ∨ a ≠ 0 := by omega
    · obtain ⟨δ, hδ⟩ := exists_linearMap_det_eq hd0 (LinearMap.det (g₀ : End F (n → F)))⁻¹
      refine ⟨(δ.prodMap LinearMap.id).prodMap LinearMap.id, ?_, fun x => by simp⟩
      rw [LinearMap.det_prodMap, LinearMap.det_prodMap, LinearMap.det_id, LinearMap.det_id, hδ,
        mul_one, mul_one]
    · obtain ⟨δ, hδ⟩ := exists_linearMap_det_eq ha0 (LinearMap.det (g₀ : End F (n → F)))⁻¹
      refine ⟨(LinearMap.id.prodMap δ).prodMap LinearMap.id, ?_, fun x => by simp +contextual⟩
      rw [LinearMap.det_prodMap, LinearMap.det_prodMap, LinearMap.det_id, LinearMap.det_id, hδ,
        mul_one, one_mul]
  let g : End F (n → F) := (g₀ : End F (n → F)) ∘ₗ (e : _ →ₗ[F] _) ∘ₗ T ∘ₗ (e.symm : _ →ₗ[F] _)
  have hgdet : LinearMap.det g = 1 := by
    rw [LinearMap.det_comp, LinearMap.det_conj, hTdet, mul_inv_cancel₀ hg₀]
  have hgapp : ∀ x, g (e x) = e' (T x) := fun x => by simp [g, g₀]
  have hginj : Function.Injective g := by
    have := (LinearMap.isUnit_iff_isUnit_det g).2 (hgdet ▸ isUnit_one)
    exact ((End.isUnit_iff g).1 this).1
  have key : ∀ J J' : Submodule F (n → F), finrank F J = finrank F J' →
      (∀ x, e x ∈ J → e' (T x) ∈ J') → J.map g = J' := by
    intro J J' hJ h
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨x, rfl⟩ := e.surjective w
      rw [hgapp]
      exact h x hw
    · rw [← hJ, (Submodule.equivMapOfInjective g hginj J).finrank_eq]
  refine ⟨⟨LinearMap.toMatrix' g, by rw [LinearMap.det_toMatrix', hgdet]⟩, ?_, ?_⟩
  · rw [Matrix.toLin'_toMatrix']
    exact key _ _ (by omega) fun x hx => (heI' _).2 ((hT x).1 ((heI x).1 hx))
  · rw [Matrix.toLin'_toMatrix']
    exact key _ _ (by omega) fun x hx => (heK' _).2 ((hT x).2 ((heK x).1 hx))

end Subspaces

section Certificate

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F] {s : ℕ}
  {h : LinearMap.GeneralLinearGroup F (n → F)}

/-- The conditions (6) (`eq:compress`) on `x`: `π x ι = 0` and `rank (π x⁻¹ ι) = 1`. -/
def IsCompressed (φ : RankFactorization ((h : End F (n → F)) - 1) s)
    (x : Matrix.SpecialLinearGroup n F) : Prop :=
  φ.proj ∘ₗ (toGLin x : End F (n → F)) ∘ₗ φ.inc = 0 ∧
    (LinearMap.toMatrix'
      (φ.proj ∘ₗ ((toGLin x)⁻¹ : LinearMap.GeneralLinearGroup F (n → F)).val ∘ₗ φ.inc)).rank = 1

open MvPolynomial in
/-- **Lemma 4.3** (`lem:polynomialp`): a certificate of degree at most `2 q s ^ 2` for the
conditions (6) at any witness `y`. -/
theorem exists_isCertificate_isCompressed [Finite F]
    (φ : RankFactorization ((h : End F (n → F)) - 1) s) {y : Matrix.SpecialLinearGroup n F}
    (hy : IsCompressed φ y) :
    ∃ f, IsCertificate (conjBasis F s n) ((conjRep F (n → F) s).comp toGLin) (φ.inc, φ.proj)
      (IsCompressed φ) (2 * Nat.card F * s ^ 2) y f := by
  classical
  cases nonempty_fintype F
  set q := Nat.card F with hq
  have hq1 : 1 ≤ q := Nat.card_pos
  have hpow : ∀ t : F, 1 - t ^ (q - 1) ≠ 0 ↔ t = 0 := fun t => by
    have hq2 : 1 < q := Finite.one_lt_card
    constructor
    · intro ht
      by_contra h0
      rw [hq, Nat.card_eq_fintype_card, FiniteField.pow_card_sub_one_eq_one t h0, sub_self] at ht
      exact ht rfl
    · rintro rfl
      rw [zero_pow (by omega), sub_zero]
      exact one_ne_zero
  let P := LinearMap.toMatrix' φ.proj
  let I := LinearMap.toMatrix' φ.inc
  let c := LinearMap.toMatrix'
    (φ.proj ∘ₗ ((toGLin y)⁻¹ : LinearMap.GeneralLinearGroup F (n → F)).val ∘ₗ φ.inc)
  -- the entries of `π a` and of `b ι - c`
  let u : Fin s × Fin s → MvPolynomial ((n × Fin s) ⊕ (Fin s × n)) F := fun p =>
    ∑ k, C (P p.1 k) * X (Sum.inl (k, p.2))
  let w : Fin s × Fin s → MvPolynomial ((n × Fin s) ⊕ (Fin s × n)) F := fun p =>
    ∑ k, X (Sum.inr (p.1, k)) * C (I k p.2) - C (c p.1 p.2)
  have hu : ∀ p, (u p).totalDegree ≤ 1 := fun p =>
    totalDegree_finsetSum_le fun k _ => (totalDegree_mul _ _).trans (by simp)
  have hw : ∀ p, (w p).totalDegree ≤ 1 := fun p => by
    refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
    exact totalDegree_finsetSum_le fun k _ => (totalDegree_mul _ _).trans (by simp)
  have hdeg : ∀ t : Fin s × Fin s → MvPolynomial ((n × Fin s) ⊕ (Fin s × n)) F,
      (∀ p, (t p).totalDegree ≤ 1) → (∏ p, (1 - t p ^ (q - 1))).totalDegree ≤ q * s ^ 2 := by
    intro t ht
    refine (totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ q fun p _ => ?_).trans (by simp [sq, mul_comm])
    refine (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_pow _ _).trans ?_))
    exact (Nat.mul_le_mul_left _ (ht p)).trans (by omega)
  have hev : ∀ x : Matrix.SpecialLinearGroup n F,
      eval ((conjBasis F s n).repr (((conjRep F (n → F) s).comp toGLin) x (φ.inc, φ.proj)))
        ((∏ p, (1 - u p ^ (q - 1))) * ∏ p, (1 - w p ^ (q - 1))) ≠ 0 ↔
      φ.proj ∘ₗ (toGLin x : End F (n → F)) ∘ₗ φ.inc = 0 ∧ LinearMap.toMatrix'
        (φ.proj ∘ₗ ((toGLin x)⁻¹ : LinearMap.GeneralLinearGroup F (n → F)).val ∘ₗ φ.inc) = c := by
    intro x
    have e1 : ∀ p, eval ((conjBasis F s n).repr
        (((conjRep F (n → F) s).comp toGLin) x (φ.inc, φ.proj))) (u p) =
        LinearMap.toMatrix' (φ.proj ∘ₗ (toGLin x : End F (n → F)) ∘ₗ φ.inc) p.1 p.2 := fun p => by
      rw [LinearMap.toMatrix'_comp, Matrix.mul_apply]
      simp [u, P, conjBasis_repr_inl, conjRep_apply]
    have e2 : ∀ p, eval ((conjBasis F s n).repr
        (((conjRep F (n → F) s).comp toGLin) x (φ.inc, φ.proj))) (w p) =
        LinearMap.toMatrix' (φ.proj ∘ₗ
          ((toGLin x)⁻¹ : LinearMap.GeneralLinearGroup F (n → F)).val ∘ₗ φ.inc) p.1 p.2 -
          c p.1 p.2 := fun p => by
      rw [← LinearMap.comp_assoc, LinearMap.toMatrix'_comp, Matrix.mul_apply]
      simp [w, I, conjBasis_repr_inr, conjRep_apply]
    simp only [map_mul, map_prod, map_sub, map_one, map_pow, e1, e2, mul_ne_zero_iff,
      Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff, hpow, sub_eq_zero]
    refine and_congr ?_ ?_
    · rw [← (LinearMap.toMatrix' (R := F)).map_eq_zero_iff]
      exact ⟨fun H => Matrix.ext fun i j => H (i, j), fun H p => by rw [H]; rfl⟩
    · exact ⟨fun H => Matrix.ext fun i j => H (i, j), fun H p => by rw [H]⟩
  refine ⟨_, ?_, (hev y).2 ⟨hy.1, rfl⟩, fun x hx => ?_⟩
  · refine (totalDegree_mul _ _).trans ((add_le_add (hdeg u hu) (hdeg w hw)).trans ?_)
    exact le_of_eq (by ring)
  · obtain ⟨h1, h2⟩ := (hev x).1 hx
    exact ⟨h1, by rw [h2]; exact hy.2⟩

/-- The existence of a witness for the conditions (6) (§4.4). -/
theorem exists_isCompressed (φ : RankFactorization ((h : End F (n → F)) - 1) s) (hs : 1 ≤ s)
    (hn : 3 * s ≤ Fintype.card n) : ∃ y, IsCompressed φ y := by
  have hdim : finrank F (n → F) = Fintype.card n := by simp
  have hI : finrank F (LinearMap.range φ.inc) = s := by
    rw [LinearMap.finrank_range_of_inj φ.inc_injective]
    simp
  have hK : finrank F (LinearMap.ker φ.proj) + s = finrank F (n → F) := by
    have := LinearMap.finrank_range_add_finrank_ker φ.proj
    rw [LinearMap.range_eq_top.2 φ.proj_surjective, finrank_top] at this
    simp only [Module.finrank_fin_fun] at this
    omega
  obtain ⟨I', K', hI', hK', hd, hle, hone⟩ :=
    exists_witness_subspaces hs hI hK rfl (hdim ▸ hn)
  obtain ⟨y, hy1, hy2⟩ := exists_specialLinearGroup_map_eq hs hI (hdim ▸ hK) hI' (hdim ▸ hK') hd
  have hyy : ∀ w, ((toGLin y)⁻¹ : LinearMap.GeneralLinearGroup F (n → F)).val
      ((toGLin y : End F (n → F)) w) = w := fun w => by
    rw [← End.mul_apply, Units.inv_mul, End.one_apply]
  have hyy' : ∀ w, (toGLin y : End F (n → F))
      (((toGLin y)⁻¹ : LinearMap.GeneralLinearGroup F (n → F)).val w) = w := fun w => by
    rw [← End.mul_apply, Units.mul_inv, End.one_apply]
  refine ⟨y, LinearMap.ext fun u => ?_, ?_⟩
  · have : (toGLin y : End F (n → F)) (φ.inc u) ∈ I' := by
      rw [← hy1]
      exact ⟨_, LinearMap.mem_range_self _ _, rfl⟩
    exact hle this
  · have hker : LinearMap.ker (φ.proj ∘ₗ
        ((toGLin y)⁻¹ : LinearMap.GeneralLinearGroup F (n → F)).val) = K' := by
      rw [← hy2]
      ext w
      constructor
      · intro hw
        exact ⟨_, hw, hyy' w⟩
      · rintro ⟨w, hw, rfl⟩
        change φ.proj (((toGLin y)⁻¹ : LinearMap.GeneralLinearGroup F (n → F)).val
          ((toGLin y : End F (n → F)) w)) = 0
        rw [hyy]
        exact hw
    have h1 := LinearMap.finrank_range_add_finrank_ker ((φ.proj ∘ₗ
      ((toGLin y)⁻¹ : LinearMap.GeneralLinearGroup F (n → F)).val).domRestrict
        (LinearMap.range φ.inc))
    rw [LinearMap.ker_domRestrict, hker, LinearMap.range_domRestrict, ← LinearMap.range_comp,
      ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, hI] at h1
    rw [Matrix.rank, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix', ← LinearMap.comp_assoc]
    omega

/-- The conditions (6) make the commutator `[h, x h x⁻¹]` a transvection. -/
theorem IsCompressed.isTransvection {h x : Matrix.SpecialLinearGroup n F}
    {φ : RankFactorization ((toGLin h : End F (n → F)) - 1) s} (hx : IsCompressed φ x) :
    (⁅h, x * h * x⁻¹⁆ : Matrix.SpecialLinearGroup n F).IsTransvection := by
  have e1 : Matrix.toLin' (h.val - 1) = φ.inc ∘ₗ φ.proj := by
    rw [φ.inc_comp_proj, map_sub, Matrix.toLin'_one]
    rfl
  have e2 : Matrix.toLin' ((x * h * x⁻¹ : Matrix.SpecialLinearGroup n F).val - 1) =
      (toGLin x : End F (n → F)) ∘ₗ φ.inc ∘ₗ φ.proj ∘ₗ
        ((toGLin x)⁻¹ : LinearMap.GeneralLinearGroup F (n → F)).val := by
    have : (x * h * x⁻¹ : Matrix.SpecialLinearGroup n F).val - 1 =
        x.val * (h.val - 1) * (x⁻¹ : Matrix.SpecialLinearGroup n F).val := by
      rw [mul_sub, sub_mul, mul_one, ← Matrix.SpecialLinearGroup.coe_mul,
        ← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]
      rfl
    rw [this, Matrix.toLin'_mul, Matrix.toLin'_mul, e1, ← map_inv]
    rfl
  obtain ⟨t, ht, htr⟩ := exists_isTransvection_commutator
    (h : GL n F) ((x * h * x⁻¹ : Matrix.SpecialLinearGroup n F) : GL n F) (by
      refine Matrix.toLin'.injective ?_
      change Matrix.toLin' ((h.val - 1) *
        ((x * h * x⁻¹ : Matrix.SpecialLinearGroup n F).val - 1)) = _
      rw [Matrix.toLin'_mul, e1, e2, map_zero]
      refine LinearMap.ext fun w => ?_
      have := LinearMap.congr_fun hx.1 (φ.proj
        (((toGLin x)⁻¹ : LinearMap.GeneralLinearGroup F (n → F)).val w))
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at this ⊢
      rw [this, map_zero]) (by
      change (((x * h * x⁻¹ : Matrix.SpecialLinearGroup n F).val - 1) * (h.val - 1)).rank = 1
      rw [← hx.2, Matrix.rank, Matrix.rank, ← Matrix.toLin'_apply', ← Matrix.toLin'_apply',
        Matrix.toLin'_toMatrix', Matrix.toLin'_mul, e1, e2]
      set m := φ.proj ∘ₗ ((toGLin x)⁻¹ : LinearMap.GeneralLinearGroup F (n → F)).val ∘ₗ φ.inc
        with hm
      have : ((toGLin x : End F (n → F)) ∘ₗ φ.inc ∘ₗ φ.proj ∘ₗ
          ((toGLin x)⁻¹ : LinearMap.GeneralLinearGroup F (n → F)).val) ∘ₗ φ.inc ∘ₗ φ.proj =
          ((toGLin x : End F (n → F)) ∘ₗ φ.inc) ∘ₗ (m ∘ₗ φ.proj) := rfl
      rw [this, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _
        (LinearMap.range_eq_top.2 φ.proj_surjective)]
      refine (Submodule.equivMapOfInjective _ ?_ _).finrank_eq.symm
      exact ((End.isUnit_iff _).1 (toGLin x).isUnit).1.comp φ.inc_injective)
  have : t = ⁅h, x * h * x⁻¹⁆ := by
    apply Matrix.SpecialLinearGroup.toGL_injective
    rw [map_commutatorElement]
    exact ht
  exact this ▸ htr

end Certificate

open scoped Pointwise in
/-- **Proposition 4.5** (`prop:shortp`). Let `s ≥ 1`, `n ≥ 3 s`, and let `A` be a symmetric
generating set of `SL_n(F_q)` containing an element of support `s`. Then `A ^ m` contains a
transvection for some `m ≤ 4 n ^ (4 q s ^ 2)`. -/
theorem exists_mem_pow_isTransvection {F : Type*} [Field F] [Finite F] {n s : ℕ} (hs : 1 ≤ s)
    (hn : 3 * s ≤ n) {A : Set (Matrix.SpecialLinearGroup (Fin n) F)} (hA : IsSymmGen A)
    {h : Matrix.SpecialLinearGroup (Fin n) F} (hh : h ∈ A) (hsupp : h.val.supp = s) :
    ∃ m ≤ 4 * n ^ (4 * Nat.card F * s ^ 2), ∃ t ∈ A ^ m, t.IsTransvection := by
  obtain ⟨φ⟩ := RankFactorization.nonempty_of_finrank ((toGLin h : End F (Fin n → F)) - 1)
    (s := s) (by
      rw [← hsupp, Matrix.supp, Matrix.rank, ← Matrix.toLin'_apply', map_sub, Matrix.toLin'_one]
      rfl)
  obtain ⟨y, hy⟩ := exists_isCompressed φ hs (by simpa using hn)
  obtain ⟨f, hf⟩ := exists_isCertificate_isCompressed φ hy
  obtain ⟨k, hk, x, hx, hxc⟩ := hf.exists_mem_pow hA
  refine ⟨4 * k + 4, ?_, _, ?_, hxc.isTransvection⟩
  · rw [finrank_conjModule, Module.finrank_fin_fun] at hk
    calc 4 * k + 4 ≤ 4 * (2 * n * s + 1) ^ (2 * Nat.card F * s ^ 2) := by omega
      _ ≤ 4 * (n ^ 2) ^ (2 * Nat.card F * s ^ 2) := by
          gcongr
          nlinarith
      _ = 4 * n ^ (4 * Nat.card F * s ^ 2) := by
          rw [← pow_mul]
          ring_nf
  · have hx' : x⁻¹ ∈ A ^ k := by
      rw [← hA.inv_eq, inv_pow]
      simpa using hx
    have hh' := hA.inv_mem hh
    have : ⁅h, x * h * x⁻¹⁆ = h * (x * h * x⁻¹) * h⁻¹ * (x * h⁻¹ * x⁻¹) := by
      rw [commutatorElement_def]
      group
    rw [this, show 4 * k + 4 = 1 + (k + 1 + k) + 1 + (k + 1 + k) by ring]
    simp only [pow_add, pow_one]
    exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul hh
      (Set.mul_mem_mul (Set.mul_mem_mul hx hh) hx')) hh')
      (Set.mul_mem_mul (Set.mul_mem_mul hx hh') hx')

theorem card_specialLinearGroup_le (F : Type*) [Field F] [Finite F] (n : ℕ) :
    Nat.card (Matrix.SpecialLinearGroup (Fin n) F) ≤ Nat.card F ^ (n * n) := by
  have h1 : Nat.card (Matrix.SpecialLinearGroup (Fin n) F) ≤ Nat.card (Fin n → Fin n → F) :=
    Nat.card_le_card_of_injective (fun g => (g.val : Fin n → Fin n → F)) Subtype.val_injective
  simpa [Nat.card_fun, pow_mul] using h1

universe u

open scoped Pointwise in
/-- **Theorem 1.4** (`thm:fixedp`), small fields, assuming Theorem 1.2: there is an absolute
constant `C` such that `diam(SL_n(F_q), A) ≤ n ^ (C q s ^ 2)` for every `s ≥ 1` and every symmetric
generating set `A` containing a nonidentity element of support at most `s`. -/
theorem cayleyDiam_le_of_small_field (hHalasi : HalasiThm.{u}) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 1 ≤ s → ∀ (n : ℕ) (F : Type u) [Field F] [Finite F]
      (A : Set (Matrix.SpecialLinearGroup (Fin n) F)), IsSymmGen A →
      (∃ h ∈ A, h ≠ 1 ∧ h.val.supp ≤ s) →
      (cayleyDiam (Matrix.SpecialLinearGroup (Fin n) F) A : ℝ) ≤
        (n : ℝ) ^ (C * Nat.card F * s ^ 2) := by
  obtain ⟨C₀, hC₀⟩ := hHalasi
  set C₁ := max C₀ 0
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  refine ⟨9 + 2 * C₁, by positivity, fun s _ n F _ _ A hA ⟨h, hh, hne, hs⟩ => ?_⟩
  set q := Nat.card F
  have hq : 2 ≤ q := Finite.one_lt_card
  have hn : 2 ≤ n := by
    by_contra hlt
    have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 (by omega)
    exact hne (Subsingleton.elim _ _)
  have hqn : q ≤ n ^ q := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hn q)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  -- the support of `h`
  obtain ⟨r, hr⟩ : ∃ r, h.val.supp = r := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by
    rw [← hr, Nat.one_le_iff_ne_zero, Ne, Matrix.supp_eq_zero]
    exact fun H => hne (Subtype.ext H)
  have hrs : (r : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 := by
    have : (r : ℝ) ≤ s := by exact_mod_cast hr ▸ hs
    gcongr
  have hr1R : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hr1)
  have hqr : (q : ℝ) ≤ q * (r : ℝ) ^ 2 := le_mul_of_one_le_right (by positivity) hr1R
  suffices H : (cayleyDiam (Matrix.SpecialLinearGroup (Fin n) F) A : ℝ) ≤
      (n : ℝ) ^ ((9 + 2 * C₁) * q * (r : ℝ) ^ 2) from
    H.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by gcongr))
  by_cases h3 : 3 * r ≤ n
  · -- a short transvection
    obtain ⟨m, hm, t, ht, htr⟩ := exists_mem_pow_isTransvection hr1 h3 hA hh hr
    have hm0 : m ≠ 0 := by
      rintro rfl
      obtain rfl : t = 1 := by simpa using ht
      have h0 : ((1 : Matrix.SpecialLinearGroup (Fin n) F).val).supp = 0 :=
        Matrix.supp_eq_zero.2 rfl
      exact absurd (h0.symm.trans htr) (by norm_num)
    have h1 := hC₀ n hn F (A ^ m) (hA.pow hm0) ⟨t, ht, htr⟩
    have hlog1 : 1 ≤ Real.logb 2 q := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
      simpa using hqR
    have hlogq : Real.logb 2 q ≤ q := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
      exact_mod_cast Nat.lt_two_pow_self.le
    have hbase1 : 1 ≤ n * Real.logb 2 q := one_le_mul_of_one_le_of_one_le hn1 hlog1
    have hbase : n * Real.logb 2 q ≤ (n : ℝ) ^ ((q : ℝ) + 1) := by
      rw [Real.rpow_add (by positivity), Real.rpow_one, Real.rpow_natCast, mul_comm]
      gcongr
      exact hlogq.trans (by exact_mod_cast hqn)
    have h2 : (n * Real.logb 2 q) ^ C₀ ≤ (n : ℝ) ^ (((q : ℝ) + 1) * C₁) := by
      rw [Real.rpow_mul (by positivity)]
      exact (Real.rpow_le_rpow_of_exponent_le hbase1 (le_max_left _ _)).trans
        (Real.rpow_le_rpow (by positivity) hbase hC₁)
    have h4 : (m : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) + 4 * q * (r : ℝ) ^ 2) := by
      have h5 : m ≤ n ^ (2 + 4 * q * r ^ 2) := by
        rw [pow_add]
        exact hm.trans (Nat.mul_le_mul_right _ (by nlinarith))
      calc (m : ℝ) ≤ ((n ^ (2 + 4 * q * r ^ 2) : ℕ) : ℝ) := by exact_mod_cast h5
        _ = _ := by rw [Nat.cast_pow, ← Real.rpow_natCast]; push_cast; rfl
    calc (cayleyDiam (Matrix.SpecialLinearGroup (Fin n) F) A : ℝ)
        ≤ m * cayleyDiam (Matrix.SpecialLinearGroup (Fin n) F) (A ^ m) := by
          exact_mod_cast cayleyDiam_le_mul hA hm0
      _ ≤ (n : ℝ) ^ ((2 : ℝ) + 4 * q * (r : ℝ) ^ 2) * (n : ℝ) ^ (((q : ℝ) + 1) * C₁) :=
          mul_le_mul h4 (h1.trans h2) (by positivity) (by positivity)
      _ = (n : ℝ) ^ ((2 : ℝ) + 4 * q * (r : ℝ) ^ 2 + ((q : ℝ) + 1) * C₁) := by
          rw [← Real.rpow_add (by positivity)]
      _ ≤ _ := by
          refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
          have : ((q : ℝ) + 1) * C₁ ≤ 2 * (q * (r : ℝ) ^ 2) * C₁ :=
            mul_le_mul_of_nonneg_right (by linarith) hC₁
          nlinarith
  · -- the trivial bound
    have h1 : cayleyDiam (Matrix.SpecialLinearGroup (Fin n) F) A ≤ n ^ (9 * q * r ^ 2) := by
      calc _ ≤ q ^ (n * n) := hA.cayleyDiam_le_card.trans (card_specialLinearGroup_le F n)
        _ ≤ q ^ (9 * r ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
        _ ≤ (n ^ q) ^ (9 * r ^ 2) := Nat.pow_le_pow_left hqn _
        _ = _ := by rw [← pow_mul]; ring_nf
    calc (cayleyDiam (Matrix.SpecialLinearGroup (Fin n) F) A : ℝ)
        ≤ ((n ^ (9 * q * r ^ 2) : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (n : ℝ) ^ ((9 : ℝ) * q * (r : ℝ) ^ 2) := by
          rw [Nat.cast_pow, ← Real.rpow_natCast]; push_cast; rfl
      _ ≤ _ := by
          refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
          gcongr
          linarith
