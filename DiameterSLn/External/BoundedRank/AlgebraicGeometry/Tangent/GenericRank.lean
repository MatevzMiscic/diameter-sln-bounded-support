import Mathlib

/-!
# Generic rank of a matrix over a domain

Let `A` be a domain with fraction field `L` and `J` a matrix over `A`. There is `s ≠ 0` in `A`
such that for every ring map `φ : A → K` to a field with `φ s ≠ 0`, the rank of `φ(J)` equals the
rank of `J` over `L`. (Clear denominators in a rank factorisation `J = Q D` and in a one-sided
inverse `C J P = 1` over `L`.)
-/

open Matrix

namespace BDH

namespace TangentAux

section Factor

variable {L : Type*} [Field L] {σ ι : Type*} [Fintype σ] [Fintype ι]

/-- A rank factorisation with one-sided inverses over a field. -/
theorem exists_rank_factor (M : Matrix σ ι L) :
    ∃ (C : Matrix (Fin M.rank) σ L) (P : Matrix ι (Fin M.rank) L) (Q : Matrix σ (Fin M.rank) L)
      (D : Matrix (Fin M.rank) ι L), C * M * P = 1 ∧ Q * D = M := by
  classical
  set V := LinearMap.range M.mulVecLin
  let b : Module.Basis (Fin M.rank) L V := Module.finBasisOfFinrankEq L V rfl
  let q : (Fin M.rank → L) →ₗ[L] (σ → L) := V.subtype ∘ₗ b.equivFun.symm.toLinearMap
  let d : (ι → L) →ₗ[L] (Fin M.rank → L) := b.equivFun.toLinearMap ∘ₗ M.mulVecLin.rangeRestrict
  have hqd : q ∘ₗ d = M.mulVecLin := LinearMap.ext fun v => by simp [q, d]
  have hq : LinearMap.ker q = ⊥ := LinearMap.ker_eq_bot.2
    (Subtype.val_injective.comp b.equivFun.symm.injective)
  have hd : LinearMap.range d = ⊤ := LinearMap.range_eq_top.2
    (b.equivFun.surjective.comp M.mulVecLin.surjective_rangeRestrict)
  obtain ⟨c, hc⟩ := q.exists_leftInverse_of_injective hq
  obtain ⟨p, hp⟩ := d.exists_rightInverse_of_surjective hd
  refine ⟨LinearMap.toMatrix' c, LinearMap.toMatrix' p, LinearMap.toMatrix' q,
    LinearMap.toMatrix' d, ?_, ?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix',
      Matrix.toLin'_one]
    refine LinearMap.ext fun v => ?_
    have h1 : d (p v) = v := LinearMap.congr_fun hp v
    have h2 : c (q v) = v := LinearMap.congr_fun hc v
    have h3 : Matrix.toLin' M (p v) = q (d (p v)) := (LinearMap.congr_fun hqd (p v)).symm
    simp only [LinearMap.comp_apply, LinearMap.id_apply, h3, h1, h2]
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix', hqd]
    rfl

end Factor

section Generic

variable {A : Type*} [CommRing A] [IsDomain A]

/-- Clearing denominators in a matrix over the fraction field. -/
theorem exists_clear_denom {m n : Type*} [Finite m] [Finite n]
    (M : Matrix m n (FractionRing A)) :
    ∃ (b : A) (M' : Matrix m n A), b ≠ 0 ∧ M'.map (algebraMap A (FractionRing A)) = b • M := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors A)
    (Finset.univ : Finset (m × n)) (fun p => M p.1 p.2)
  refine ⟨b, Matrix.of fun i j => (hb (i, j) (Finset.mem_univ _)).choose,
    nonZeroDivisors.ne_zero b.2, ?_⟩
  ext i j
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply]
  exact (hb (i, j) (Finset.mem_univ _)).choose_spec

theorem map_smul_ringHom {m n R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (b : R)
    (M : Matrix m n R) : (b • M).map f = f b • M.map f := by
  ext i j
  simp

theorem rank_smul_of_ne_zero {m n K : Type*} [Finite m] [Fintype n] [Field K] {a : K}
    (ha : a ≠ 0) (M : Matrix m n K) : (a • M).rank = M.rank := by
  classical
  have := Fintype.ofFinite m
  apply le_antisymm
  · have := Matrix.rank_mul_le_right (a • (1 : Matrix m m K)) M
    rwa [Matrix.smul_mul, Matrix.one_mul] at this
  · have := Matrix.rank_mul_le_right (a⁻¹ • (1 : Matrix m m K)) (a • M)
    rwa [Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ ha, one_smul] at this

theorem rank_smul_one {n K : Type*} [Fintype n] [DecidableEq n] [Field K] {a : K} (ha : a ≠ 0) :
    (a • (1 : Matrix n n K)).rank = Fintype.card n := by
  rw [rank_smul_of_ne_zero ha, Matrix.rank_one]

/-- **Generic rank.** For a matrix `J` over a domain `A` there is `s ≠ 0` such that every ring
map `φ : A → K` to a field with `φ s ≠ 0` preserves the rank of `J` over `Frac A`. -/
theorem exists_generic_rank {σ ι : Type*} [Finite σ] [Fintype ι] (J : Matrix σ ι A) :
    ∃ s : A, s ≠ 0 ∧ ∀ (K : Type*) [Field K] (φ : A →+* K), φ s ≠ 0 →
      (J.map φ).rank = (J.map (algebraMap A (FractionRing A))).rank := by
  classical
  have := Fintype.ofFinite σ
  set JL := J.map (algebraMap A (FractionRing A))
  have hinj := Matrix.map_injective (m := Fin JL.rank) (n := Fin JL.rank)
    (IsFractionRing.injective A (FractionRing A))
  have hinj' := Matrix.map_injective (m := σ) (n := ι)
    (IsFractionRing.injective A (FractionRing A))
  obtain ⟨C, P, Q, D, h1, h2⟩ := exists_rank_factor JL
  obtain ⟨c1, C', hc1, hC'⟩ := exists_clear_denom C
  obtain ⟨c2, P', hc2, hP'⟩ := exists_clear_denom P
  obtain ⟨c3, Q', hc3, hQ'⟩ := exists_clear_denom Q
  obtain ⟨c4, D', hc4, hD'⟩ := exists_clear_denom D
  have e1 : C' * J * P' = (c1 * c2) • (1 : Matrix (Fin JL.rank) (Fin JL.rank) A) := by
    apply hinj
    dsimp only
    rw [Matrix.map_mul, Matrix.map_mul, hC', hP', map_smul_ringHom, Matrix.map_one _ (map_zero _)
      (map_one _), Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, h1, smul_smul,
      algebraMap_smul, mul_comm]
  have e2 : Q' * D' = (c3 * c4) • J := by
    apply hinj'
    dsimp only
    rw [Matrix.map_mul, hQ', hD', map_smul_ringHom, Matrix.smul_mul, Matrix.mul_smul, h2,
      smul_smul, ← algebraMap_smul (FractionRing A) (c3 * c4), map_mul, mul_comm]
  refine ⟨c1 * c2 * (c3 * c4), mul_ne_zero (mul_ne_zero hc1 hc2) (mul_ne_zero hc3 hc4),
    fun K _ φ hφ => ?_⟩
  rw [map_mul] at hφ
  have ha := left_ne_zero_of_mul hφ
  have hb := right_ne_zero_of_mul hφ
  apply le_antisymm
  · have f2 := congrArg (Matrix.map · φ) e2
    simp only [Matrix.map_mul, map_smul_ringHom] at f2
    rw [← rank_smul_of_ne_zero hb, ← f2]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _) |>.trans_eq
      (Fintype.card_fin _)
  · have f1 := congrArg (Matrix.map · φ) e1
    simp only [Matrix.map_mul, map_smul_ringHom, Matrix.map_one _ (map_zero φ) (map_one φ)] at f1
    have := rank_smul_one (n := Fin JL.rank) ha
    rw [Fintype.card_fin, ← f1] at this
    rw [← this]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end Generic

end TangentAux

end BDH
