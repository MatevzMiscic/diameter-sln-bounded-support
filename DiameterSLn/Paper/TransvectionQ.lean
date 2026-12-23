import DiameterSLn.Paper.DiamTransport
import DiameterSLn.Paper.MonVec
import DiameterSLn.Paper.NumericQ
import DiameterSLn.Paper.Sandwich
import DiameterSLn.Paper.ShortTransvection
import DiameterSLn.Paper.SuQ
import DiameterSLn.Paper.WitnessQ
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Int.Star
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A short transvection over any finite field (§6.4, Proposition 6.11)
-/

open Module Matrix Matrix.SpecialLinearGroup
open scoped Pointwise

section Core

variable {G₀ G' : Type*} [Group G₀] [Group G']

/-- **The group-theoretic core of Proposition 6.11.** Let `S₀` be a symmetric generating set of a
subgroup `H` of a finite group `G₀`, `ψ : G₀ → G'` an injective homomorphism, and `L ≤ ψ(H)` a
subgroup of index at most `ℓ` in `ψ(H)` all of whose symmetric generating sets have diameter at
most `M`. Then every `y ∈ L` is `ψ x` for some `x ∈ S₀ ^ d`, with `d ≤ (2 ℓ - 1) M`. -/
theorem exists_preimage_mem_pow [Finite G₀] {H : Subgroup G₀} {S₀ : Set G₀}
    (h1 : 1 ∈ S₀) (hinv : S₀⁻¹ = S₀) (hcl : Subgroup.closure S₀ = H) {ψ : G₀ →* G'}
    (hψ : Function.Injective ψ) {L : Subgroup G'} (hL : L ≤ H.map ψ) {ℓ : ℕ}
    (hidx : L.relIndex (H.map ψ) ≤ ℓ) {M : ℝ}
    (hM : ∀ T : Set L, IsSymmGen T → (cayleyDiam L T : ℝ) ≤ M) :
    ∀ y ∈ L, ∃ x ∈ H, ψ x = y ∧ ∃ d : ℕ, (d : ℝ) ≤ ((2 * ℓ - 1 : ℕ) : ℝ) * M ∧ x ∈ S₀ ^ d := by
  intro y hy
  have hLr : L ≤ ψ.range := hL.trans (Subgroup.map_le_range ψ H)
  have : Finite ψ.range := Finite.of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective
  have hfin : Finite L := Finite.of_injective (Subgroup.inclusion hLr)
    (Subgroup.inclusion_injective hLr)
  set K : Subgroup G₀ := L.comap ψ with hK
  have hKH : K ≤ H := by
    intro x hx
    obtain ⟨x', hx', hxx⟩ := hL hx
    rwa [← hψ hxx]
  set Ŝ : Set H := H.subtype ⁻¹' S₀ with hŜ
  have hŜsymm : IsSymmGen Ŝ := by
    refine ⟨h1, ?_, closure_subtype_preimage_eq_top hcl⟩
    ext x
    simp only [Set.mem_inv, hŜ, Set.mem_preimage, Subgroup.coe_subtype, Subgroup.coe_inv]
    rw [← Set.mem_inv, hinv]
  -- the isomorphism `L ≃* K`
  let φ : K →* L := (ψ.domRestrict K).codRestrict L (fun x => x.2)
  have hφ : Function.Bijective φ := by
    refine ⟨fun a b hab => Subtype.ext (hψ (congrArg Subtype.val hab)), fun z => ?_⟩
    obtain ⟨x, hx, hxz⟩ := hL z.2
    exact ⟨⟨x, show ψ x ∈ L by rw [hxz]; exact z.2⟩, Subtype.ext hxz⟩
  let eK : L ≃* K := (MulEquiv.ofBijective φ hφ).symm
  let e : L ≃* K.subgroupOf H := eK.trans (Subgroup.subgroupOfEquivOfLe hKH).symm
  have hidx' : (K.subgroupOf H).index ≤ ℓ := by
    have : (K.subgroupOf H).index = K.relIndex H := rfl
    rw [this, ← Subgroup.relIndex_map_map_of_injective K H hψ]
    have hKmap : K.map ψ = L := by
      rw [hK, Subgroup.map_comap_eq]
      exact inf_eq_right.2 (hL.trans (Subgroup.map_le_range ψ H))
    rwa [hKmap]
  have hM0 : 0 ≤ M := by
    refine le_trans (Nat.cast_nonneg _) (hM Set.univ ?_)
    refine ⟨Set.mem_univ _, ?_, ?_⟩
    · ext x; simp
    · exact Subgroup.closure_univ
  obtain ⟨x, hxH, hxy⟩ := hL hy
  have hxK : x ∈ K := by rw [hK]; change ψ x ∈ L; rw [hxy]; exact hy
  obtain ⟨d, hd, hmem⟩ := exists_mem_pow_of_index hŜsymm (K.subgroupOf H) e M hM ⟨x, hxH⟩ hxK
  refine ⟨x, hxH, hxy, d, hd.trans ?_, ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ hM0
    exact_mod_cast Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 hidx') 1
  · have := Set.mem_image_of_mem H.subtype hmem
    rw [Set.image_pow] at this
    exact Set.pow_subset_pow_left (by rintro _ ⟨z, hz, rfl⟩; exact hz) this

end Core

section Supp

/-- Extending the field does not change the rank of a matrix. -/
theorem Matrix.rank_map_fieldHom {α T : Type} [Fintype α] [Finite T] {F E : Type*} [Field F]
    [Field E]
    (ε : F →+* E) (A : Matrix T α F) : (A.map ε).rank = A.rank := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨κ, _, _, r, c, hcard, hu⟩ := exists_isUnit_submatrix (A.map ε)
    rw [← hcard]
    have hsub : (A.map ε).submatrix r c = (A.submatrix r c).map ε := rfl
    rw [hsub, Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      isUnit_iff_ne_zero, map_ne_zero, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det] at hu
    exact card_le_rank_of_isUnit_submatrix A r c hu
  · obtain ⟨κ, _, _, r, c, hcard, hu⟩ := exists_isUnit_submatrix A
    rw [← hcard]
    refine card_le_rank_of_isUnit_submatrix (A.map ε) r c ?_
    have hsub : (A.map ε).submatrix r c = (A.submatrix r c).map ε := rfl
    rw [hsub]
    exact hu.map (RingHom.mapMatrix ε)

/-- Conjugating and extending the field do not change the support. -/
theorem supp_conj_map {ι : Type} [Fintype ι] [DecidableEq ι] {F E : Type*} [Field F] [Field E]
    (ε : F →+* E) (g : SpecialLinearGroup ι E) (x : SpecialLinearGroup ι F) :
    (g * SpecialLinearGroup.map ε x * g⁻¹).val.supp = x.val.supp := by
  have hGG : g.val * (g⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel g)
  have h1 : (g * SpecialLinearGroup.map ε x * g⁻¹).val - 1 =
      g.val * ((x.val.map ε) - 1) * (g⁻¹).val := by
    change g.val * x.val.map ε * (g⁻¹).val - 1 = _
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hGG]
  have hdg : IsUnit g.val.det := by rw [g.prop]; exact isUnit_one
  have hdg' : IsUnit (g⁻¹).val.det := by rw [(g⁻¹).prop]; exact isUnit_one
  rw [Matrix.supp, h1, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdg',
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdg]
  have h2 : x.val.map ε - 1 = (x.val - 1).map ε := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.sub_apply, hij]
  rw [h2, Matrix.rank_map_fieldHom, Matrix.supp]

end Supp

section Helpers

variable {F : Type*} [Field F] {n : Type*} [Fintype n] [DecidableEq n] {s : ℕ}
  {h : SpecialLinearGroup n F} (φ : RankFactorization ((toGLin h : End F (n → F)) - 1) s)
  (y : Fin 3 → LinearMap.GeneralLinearGroup F (n → F))

theorem closure_blockGens : Subgroup.closure (blockGens φ y) = blockGroup (gram φ y) := by
  rw [blockGroup_gram]
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) (Subgroup.closure_mono ?_)
  · rintro g (rfl | ⟨j, rfl | rfl⟩)
    · exact one_mem _
    · exact Subgroup.subset_closure ⟨j, rfl⟩
    · exact inv_mem (Subgroup.subset_closure ⟨j, rfl⟩)
  · rintro _ ⟨j, rfl⟩
    exact Or.inr ⟨j, Or.inl rfl⟩

theorem one_mem_blockGens : (1 : SpecialLinearGroup (Fin 3 × Fin s) F) ∈ blockGens φ y :=
  Or.inl rfl

theorem blockGens_inv : (blockGens φ y)⁻¹ = blockGens φ y := by
  have hinv : ∀ g ∈ blockGens φ y, g⁻¹ ∈ blockGens φ y := by
    rintro g (rfl | ⟨j, rfl | rfl⟩)
    · exact Or.inl inv_one
    · exact Or.inr ⟨j, Or.inr rfl⟩
    · exact Or.inr ⟨j, Or.inl (inv_inv _)⟩
  exact Set.ext fun g => ⟨fun hg => by simpa using hinv _ hg, fun hg => by simpa using hinv _ hg⟩

end Helpers

theorem boundedRankBound_mono_c {c c' : ℝ} (hc : c ≤ c') {d q : ℕ} (hq : 2 ≤ q) :
    boundedRankBound c d q ≤ boundedRankBound c' d q := by
  unfold boundedRankBound
  have hx : 0 ≤ (d : ℝ) ^ 2 * Real.logb 2 d := by
    have : 0 ≤ Real.logb 2 (d : ℝ) := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · exact Real.logb_nonneg one_lt_two (by exact_mod_cast hd)
    positivity
  have hq1 : 1 ≤ Real.logb 2 (q : ℝ) := one_le_logb_two hq
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hc hx))
  · exact Real.rpow_le_rpow_of_exponent_le hq1 (mul_le_mul_of_nonneg_right hc hx)

theorem natCard_specialLinearGroup_le (m : Type) [Fintype m] [DecidableEq m] (F : Type) [Field F]
    [Finite F] :
    Nat.card (SpecialLinearGroup m F) ≤ Nat.card F ^ (Fintype.card m * Fintype.card m) := by
  classical
  have : Fintype F := Fintype.ofFinite F
  calc Nat.card (SpecialLinearGroup m F) ≤ Nat.card (Matrix m m F) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ = Nat.card F ^ (Fintype.card m * Fintype.card m) := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        change Fintype.card (m → m → F) = _
        rw [Fintype.card_fun, Fintype.card_fun, ← pow_mul]

section Main

/-- For the group `L` of the sandwich: a transvection, a bound on the diameters of symmetric
generating sets, and the size. -/
theorem exists_data_of_sandwich (hSL : BoundedRankSLThm) (hSU : BoundedRankSUThm) :
    ∃ c : ℝ, ∀ (n : Type) [Fintype n] [DecidableEq n], 3 ≤ Fintype.card n → ∀ (p : ℕ)
      [Fact p.Prime] (e : ℕ), 1 ≤ e →
      ∀ L : Subgroup (SpecialLinearGroup n (AlgebraicClosure (ZMod p))), Finite L →
      (L = slFixed (iterateFrobenius _ p e) ∨
        L = SpecialLinearGroup.unitary (iterateFrobenius _ p e)) →
      ∃ q' : ℕ, 2 ≤ q' ∧ q' ≤ Nat.card L + 1 ∧
        (∀ T : Set L, IsSymmGen T → (cayleyDiam L T : ℝ) ≤ boundedRankBound c (Fintype.card n) q') ∧
        ∃ t ∈ L, t.IsTransvection := by
  obtain ⟨c1, hc1⟩ := SlFixedQ.exists_diam_slFixed_le hSL
  obtain ⟨c2, hc2⟩ := hSU
  refine ⟨max c1 c2, fun n _ _ hn p _ e he L hLfin hL => ?_⟩
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card n)
  rcases hL with rfl | rfl
  · obtain ⟨q', hq2, hq, hT⟩ := hc1 n (by omega) p e he
    refine ⟨q', hq2, hq, fun T hT' => (hT T hT').trans ?_, ?_⟩
    · exact boundedRankBound_mono_c (le_max_left _ _) hq2
    · exact exists_transvection_mem_slFixed _ hab
  · have hq2 : 2 ≤ p ^ e := by
      have := (Fact.out : p.Prime).two_le
      calc 2 ≤ p := this
        _ ≤ p ^ e := Nat.le_self_pow (by omega) p
    refine ⟨p ^ e, hq2, ?_, fun T hT' => ?_, ?_⟩
    · have := le_natCard_unitary p e he hab
      omega
    · exact (hc2 n (by omega) p e he T hT').trans (boundedRankBound_mono_c (le_max_right _ _) hq2)
    · exact exists_transvection_mem_unitary p e he hab


/-- **Proposition 6.11** (`prop:transvectionq`). -/
theorem exists_mem_pow_isTransvection_of_large_field {B K : ℕ → ℕ} (hBD : BajpaiDonaThm B K)
    (hSt : SteinbergThm) (hHe : HeintzThm) (hSL : BoundedRankSLThm) (hSU : BoundedRankSUThm) :
    ∃ c : ℝ, 0 < c ∧ ∀ (s : ℕ), 2 ≤ s → ∀ (o : Fin 3 × Fin s) (n : Type) [Fintype n]
      [DecidableEq n], 3 * s ≤ Fintype.card n → ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
      [Finite F] [CharP F p], 3 * (3 * s + 1) * (Dsq B K s o + 1) < Nat.card F →
      ∀ A : Set (SpecialLinearGroup n F), IsSymmGen A → ∀ h ∈ A, h.val.supp = s →
      ∃ m : ℕ, (m : ℝ) ≤ (Fintype.card n : ℝ) ^ (2 * Dsq B K s o) *
          (2 : ℝ) ^ ((2 : ℝ) ^ (c * ((s : ℝ) ^ 2 * Real.logb 2 s))) *
          Real.logb 2 (Nat.card F) ^ (c * ((s : ℝ) ^ 2 * Real.logb 2 s)) ∧
        ∃ t ∈ A ^ m, t.IsTransvection := by
  obtain ⟨c0, hc0⟩ := exists_data_of_sandwich hSL hSU
  obtain ⟨c', hc', hnum⟩ := exists_numeric_q (c := max c0 1) (le_max_right _ _)
  refine ⟨c', hc', fun s hs o n _ _ hn p _ F _ _ _ hq A hA h hh hsupp => ?_⟩
  have hs1 : 1 ≤ s := by omega
  obtain ⟨φ⟩ := RankFactorization.nonempty_of_finrank
    ((toGLin h : End F (n → F)) - 1) (s := s) (by
      rw [← hsupp, Matrix.supp, Matrix.rank, ← Matrix.toLin'_apply', map_sub, Matrix.toLin'_one]
      rfl)
  obtain ⟨k, hk, x, hxA, hxw⟩ := exists_isWitness_mem_pow_isStronglyFull B K hs1 o F hq hn hA φ
  set y : Fin 3 → LinearMap.GeneralLinearGroup F (n → F) := fun i => toGLin (x i) with hy
  have hunit : IsUnit (gram φ y) := hxw.isUnit
  set H := blockGroup (gram φ y) with hH
  let ε : F →+* AlgebraicClosure (ZMod p) :=
    haveI : Algebra (ZMod p) F := ZMod.algebra F p
    (IsAlgClosed.lift (R := ZMod p) (S := F) (M := AlgebraicClosure (ZMod p))).toRingHom
  have hmapinj : Function.Injective (SpecialLinearGroup.map ε :
      SpecialLinearGroup (Fin 3 × Fin s) F →* _) := fun a b hab => by
    ext i j
    exact ε.injective (congrArg (fun z => z.val i j) hab)
  set H' := H.map (SpecialLinearGroup.map ε) with hH'
  have hcardι : Fintype.card (Fin 3 × Fin s) = 3 * s := by simp
  have hSG : IsSufficientlyGeneral (B (Fintype.card (Fin 3 × Fin s)))
      (K (Fintype.card (Fin 3 × Fin s))) o H' := by
    rw [hcardι]
    refine isSufficientlyGeneral_map_of_polyAdDense o hHe (B (3 * s)) (K (3 * s)) H
      hxw.polyAdDense ?_ ε
    simpa [hcardι] using hxw.lt_card
  have hfinH' : Finite H' :=
    Finite.of_surjective ((SpecialLinearGroup.map ε).subgroupMap H)
      (MonoidHom.subgroupMap_surjective _ _)
  have hn4 : 4 ≤ Fintype.card (Fin 3 × Fin s) := by rw [hcardι]; omega
  obtain ⟨g, e, L, he, hLcases, hLle, hLidx⟩ := exists_conj_contains hBD hSt o hn4 H' hfinH' hSG
  set ψ : SpecialLinearGroup (Fin 3 × Fin s) F →* SpecialLinearGroup (Fin 3 × Fin s)
      (AlgebraicClosure (ZMod p)) := (MulAut.conj g).toMonoidHom.comp (SpecialLinearGroup.map ε)
    with hψdef
  have hψinj : Function.Injective ψ := (MulAut.conj g).injective.comp hmapinj
  have hHψ : H.map ψ = H'.map (MulAut.conj g).toMonoidHom := by
    rw [hH', Subgroup.map_map]
  rw [← hHψ] at hLle hLidx
  have hfinHψ : Finite (H.map ψ) :=
    Finite.of_surjective (ψ.subgroupMap H) (MonoidHom.subgroupMap_surjective _ _)
  have hLfin : Finite L := Finite.of_injective (Subgroup.inclusion hLle)
    (Subgroup.inclusion_injective hLle)
  obtain ⟨q', hq2, hq'L, hM, t, htL, htT⟩ :=
    hc0 (Fin 3 × Fin s) (by omega) p e he L hLfin hLcases
  rw [hcardι] at hM
  have hidx : L.relIndex (H.map ψ) ≤ (3 * s) ^ 2 := by
    have := hLidx
    rwa [hcardι] at this
  obtain ⟨x₀, hx₀H, hx₀t, d, hd, hx₀mem⟩ := exists_preimage_mem_pow (one_mem_blockGens φ y)
    (blockGens_inv φ y) (closure_blockGens φ y) hψinj hLle hidx hM t htL
  have hsupp1 : x₀.val.supp = 1 := by
    have h1 : t.val.supp = 1 := htT
    rw [← hx₀t] at h1
    rw [← h1]
    exact (supp_conj_map ε g x₀).symm
  obtain ⟨t₁, ht₁mem, ht₁supp⟩ := exists_mem_pow_supp_eq φ x hunit
    (B := A ^ (2 * k + 1)) (Set.one_mem_pow hA.one_mem) (fun j => ⟨conj_mem_pow hA (hxA j) hh, by
      rw [show (x j * h * (x j)⁻¹)⁻¹ = x j * h⁻¹ * (x j)⁻¹ by group]
      exact conj_mem_pow hA (hxA j) (hA.inv_mem hh)⟩) x₀ hx₀mem
  refine ⟨(2 * k + 1) * d, ?_, t₁, by rwa [pow_mul], ?_⟩
  · -- size of `L`
    have hcardF : 2 ≤ Nat.card F := by
      have : 3 ≤ 3 * (3 * s + 1) * (Dsq B K s o + 1) := by
        have h1 : 1 ≤ 3 * s + 1 := by omega
        have h2 : 1 ≤ Dsq B K s o + 1 := by omega
        calc 3 = 3 * 1 * 1 := by norm_num
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2
      omega
    have hLH : Nat.card L ≤ Nat.card H := by
      calc Nat.card L ≤ Nat.card (H.map ψ) :=
            Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective hLle)
        _ = Nat.card H := (Nat.card_congr (Subgroup.equivMapOfInjective H ψ hψinj).toEquiv).symm
    have hHS : Nat.card H ≤ Nat.card F ^ (3 * s * (3 * s)) := by
      refine (Nat.card_le_card_of_injective _ (Subgroup.subtype_injective H)).trans ?_
      have := natCard_specialLinearGroup_le (Fin 3 × Fin s) F
      rwa [hcardι] at this
    have hq'le : q' ≤ Nat.card F ^ (3 * s * (3 * s) + 1) := by
      have h1 : Nat.card F ^ (3 * s * (3 * s)) ≥ 1 := Nat.one_le_pow _ _ (by omega)
      calc q' ≤ Nat.card L + 1 := hq'L
        _ ≤ Nat.card F ^ (3 * s * (3 * s)) + 1 := by have := hLH.trans hHS; omega
        _ ≤ Nat.card F ^ (3 * s * (3 * s)) * Nat.card F := by
            have := Nat.mul_le_mul h1 hcardF
            nlinarith
        _ = _ := (pow_succ _ _).symm
    have hQ1 : 1 ≤ Real.logb 2 (Nat.card F : ℝ) := one_le_logb_two hcardF
    have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
    have hlq : Real.logb 2 (q' : ℝ) ≤ 10 * (s : ℝ) ^ 2 * Real.logb 2 (Nat.card F : ℝ) := by
      have hq'pos : (0 : ℝ) < q' := by exact_mod_cast (by omega : 0 < q')
      calc Real.logb 2 (q' : ℝ)
          ≤ Real.logb 2 (((Nat.card F ^ (3 * s * (3 * s) + 1) : ℕ)) : ℝ) :=
            Real.logb_le_logb_of_le one_lt_two hq'pos (by exact_mod_cast hq'le)
        _ = ((3 * s * (3 * s) + 1 : ℕ) : ℝ) * Real.logb 2 (Nat.card F : ℝ) := by
            rw [Nat.cast_pow, Real.logb_pow]
        _ ≤ 10 * (s : ℝ) ^ 2 * Real.logb 2 (Nat.card F : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (by linarith)
            push_cast
            nlinarith
    have hP : (1 : ℝ) ≤ (Fintype.card n : ℝ) ^ (2 * Dsq B K s o) :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ Fintype.card n))
    have hnum' := hnum s hs _ _ q' hP hQ1 hq2 hlq
    have hMmono : boundedRankBound c0 (3 * s) q' ≤ boundedRankBound (max c0 1) (3 * s) q' :=
      boundedRankBound_mono_c (le_max_left _ _) hq2
    have hM0 : 0 ≤ boundedRankBound c0 (3 * s) q' := by
      unfold boundedRankBound
      have : 0 < Real.logb 2 (q' : ℝ) := by
        have := one_le_logb_two hq2; linarith
      positivity
    -- bookkeeping
    have hk' : (2 * k + 1 : ℝ) ≤ 2 * (Fintype.card n : ℝ) ^ (2 * Dsq B K s o) := by
      have : (k : ℝ) + 1 ≤ (Fintype.card n : ℝ) ^ (2 * Dsq B K s o) := by exact_mod_cast hk
      linarith
    have hl' : ((2 * (3 * s) ^ 2 - 1 : ℕ) : ℝ) ≤ 18 * (s : ℝ) ^ 2 := by
      have : 2 * (3 * s) ^ 2 - 1 ≤ 18 * s ^ 2 := by
        have : 2 * (3 * s) ^ 2 = 18 * s ^ 2 := by ring
        omega
      exact_mod_cast this
    calc (((2 * k + 1) * d : ℕ) : ℝ) = (2 * k + 1 : ℝ) * d := by push_cast; ring
      _ ≤ (2 * (Fintype.card n : ℝ) ^ (2 * Dsq B K s o)) *
            (((2 * (3 * s) ^ 2 - 1 : ℕ) : ℝ) * boundedRankBound c0 (3 * s) q') := by
          gcongr
      _ ≤ (2 * (Fintype.card n : ℝ) ^ (2 * Dsq B K s o)) *
            (18 * (s : ℝ) ^ 2 * boundedRankBound c0 (3 * s) q') := by gcongr
      _ = 36 * (s : ℝ) ^ 2 * (Fintype.card n : ℝ) ^ (2 * Dsq B K s o) *
            boundedRankBound c0 (3 * s) q' := by ring
      _ ≤ 36 * (s : ℝ) ^ 2 * (Fintype.card n : ℝ) ^ (2 * Dsq B K s o) *
            boundedRankBound (max c0 1) (3 * s) q' := by gcongr
      _ ≤ _ := hnum'
  · exact ht₁supp.trans hsupp1

end Main
