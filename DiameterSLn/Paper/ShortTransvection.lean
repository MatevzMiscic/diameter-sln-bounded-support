import DiameterSLn.External.Statements.BoundedRank
import DiameterSLn.Paper.CertDegree
import DiameterSLn.Paper.GerhardtWitness
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Int.Star
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A short transvection (§5.5)

## Main results

* `exists_uncountable_algClosed`: an uncountable algebraically closed field of characteristic `p`.
* `Matrix.supp_eq_of_acting`: the support of an element acting on a block by `τ` and trivially on
  a complement.
* `exists_mem_pow_isTransvection_of_large_prime`: Proposition 5.18 (`prop:transvection`).
-/

open Module Matrix Matrix.SpecialLinearGroup
open scoped Pointwise

/-- An uncountable algebraically closed field containing `F_p`. -/
theorem exists_uncountable_algClosed (p : ℕ) [Fact p.Prime] :
    ∃ (K : Type) (_ : Field K) (_ : Algebra (ZMod p) K), IsAlgClosed K ∧ Uncountable K := by
  let R := MvPolynomial ℝ (ZMod p)
  let K := AlgebraicClosure (FractionRing R)
  refine ⟨K, inferInstance, inferInstance, inferInstance, ?_⟩
  have h1 : Function.Injective (fun r : ℝ => (algebraMap (FractionRing R) K)
      (algebraMap R (FractionRing R) (MvPolynomial.X r))) := by
    intro a b hab
    have h2 := (algebraMap (FractionRing R) K).injective hab
    have h3 := IsFractionRing.injective R (FractionRing R) h2
    exact MvPolynomial.X_injective h3
  exact h1.uncountable

section Support

variable {F : Type*} [Field F] {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m]

/-- If `g` acts on the image of an injective `ι : F ^ m → F ^ n` by the matrix `τ`, and fixes a
complement `W` of that image pointwise, then `g` and `τ` have the same support. -/
theorem Matrix.supp_eq_of_acting (ι : (m → F) →ₗ[F] (n → F)) (hι : Function.Injective ι)
    (g : Matrix n n F) (τ : Matrix m m F) (hg : ∀ u, g *ᵥ ι u = ι (τ *ᵥ u))
    (W : Submodule F (n → F)) (hW : ∀ w ∈ W, g *ᵥ w = w) (htop : LinearMap.range ι ⊔ W = ⊤) :
    g.supp = τ.supp := by
  have key : ∀ (M : Matrix n n F) (v : n → F), Matrix.toLin' (M - 1) v = M *ᵥ v - v :=
    fun M v => by rw [Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
  have key' : ∀ (u : m → F), Matrix.toLin' (τ - 1) u = τ *ᵥ u - u := fun u => by
    rw [Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
  have hr : LinearMap.range (Matrix.toLin' (g - 1)) =
      (LinearMap.range (Matrix.toLin' (τ - 1))).map ι := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      have hx : x ∈ LinearMap.range ι ⊔ W := htop ▸ Submodule.mem_top
      obtain ⟨_, ⟨u, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.1 hx
      refine ⟨Matrix.toLin' (τ - 1) u, ⟨u, rfl⟩, ?_⟩
      rw [key, key' u, map_sub, ← hg, Matrix.mulVec_add, hW w hw]
      abel
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      refine ⟨ι u, ?_⟩
      rw [key, key' u, map_sub, hg]
  rw [Matrix.supp, Matrix.supp, Matrix.rank, Matrix.rank, ← Matrix.toLin'_apply',
    ← Matrix.toLin'_apply', hr]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective ι hι _)).symm

end Support

section Core

variable {F : Type*} [Field F] {n : Type*} [Fintype n] [DecidableEq n] {s : ℕ}
  {h : SpecialLinearGroup n F} (φ : RankFactorization ((toGLin h : End F (n → F)) - 1) s)
  (y : Fin 3 → LinearMap.GeneralLinearGroup F (n → F))

/-- The symmetric set `{1, ĥ_j, ĥ_j⁻¹}` generating the block group. -/
def blockGens : Set (SpecialLinearGroup (Fin 3 × Fin s) F) :=
  {g | g = 1 ∨ ∃ j, g = gramSL φ y j ∨ g = (gramSL φ y j)⁻¹}

theorem blockGens_isSymmGen (hH : blockGroup (gram φ y) = ⊤) : IsSymmGen (blockGens φ y) where
  one_mem := Or.inl rfl
  inv_eq := by
    have hinv : ∀ g ∈ blockGens φ y, g⁻¹ ∈ blockGens φ y := by
      rintro g (rfl | ⟨j, rfl | rfl⟩)
      · exact Or.inl inv_one
      · exact Or.inr ⟨j, Or.inr rfl⟩
      · exact Or.inr ⟨j, Or.inl (inv_inv _)⟩
    exact Set.ext fun g => ⟨fun hg => by simpa using hinv _ hg, fun hg => by simpa using hinv _ hg⟩
  closure_eq := by
    rw [eq_top_iff, ← hH, blockGroup_gram, Subgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    exact Subgroup.subset_closure (Or.inr ⟨j, Or.inl rfl⟩)


/-- A word of length `d` in the matrices `ĥ_j^{±1}` lifts to a word of length `d` in the conjugates
`h_j^{±1}` with the same support (proof of Proposition 5.18). -/
theorem exists_mem_pow_supp_eq (x : Fin 3 → SpecialLinearGroup n F)
    (hΓ : IsUnit (gram φ fun i => toGLin (x i))) {B : Set (SpecialLinearGroup n F)} (h1 : 1 ∈ B)
    (hB : ∀ j, x j * h * (x j)⁻¹ ∈ B ∧ (x j * h * (x j)⁻¹)⁻¹ ∈ B) {d : ℕ}
    (τ : SpecialLinearGroup (Fin 3 × Fin s) F)
    (hτ : τ ∈ (blockGens φ fun i => toGLin (x i)) ^ d) :
    ∃ t ∈ B ^ d, t.val.supp = τ.val.supp := by
  set y : Fin 3 → LinearMap.GeneralLinearGroup F (n → F) := fun i => toGLin (x i) with hy
  obtain ⟨hinj, hrange, hmem, -⟩ := gram_group φ y hΓ
  -- the group of pairs acting compatibly
  let P := actingPairs (sumInc (conjInc φ y)) (gramCoblock (toGLin h) y)
  let Q : Subgroup (SpecialLinearGroup n F × SpecialLinearGroup (Fin 3 × Fin s) F) :=
    P.comap ((toGLin).prodMap (SpecialLinearGroup.toGL))
  let c : Fin 3 → SpecialLinearGroup n F := fun j => x j * h * (x j)⁻¹
  let Gs : Set (SpecialLinearGroup n F × SpecialLinearGroup (Fin 3 × Fin s) F) :=
    {q | q = (1, 1) ∨ ∃ j, q = (c j, gramSL φ y j) ∨ q = ((c j)⁻¹, (gramSL φ y j)⁻¹)}
  have hGsQ : Gs ⊆ Q := by
    have hgen : ∀ j, (c j, gramSL φ y j) ∈ Q := fun j => by
      change (toGLin (c j), toGL (gramSL φ y j)) ∈ P
      rw [toGL_gramSL]
      have : toGLin (c j) = y j * toGLin h * (y j)⁻¹ := by simp [c, hy, map_mul, map_inv]
      rw [this]
      exact hmem j
    rintro q (rfl | ⟨j, rfl | rfl⟩)
    · exact Q.one_mem
    · exact hgen j
    · have := Q.inv_mem (hgen j)
      rwa [Prod.inv_mk] at this
  let sndH := MonoidHom.snd (SpecialLinearGroup n F) (SpecialLinearGroup (Fin 3 × Fin s) F)
  let fstH := MonoidHom.fst (SpecialLinearGroup n F) (SpecialLinearGroup (Fin 3 × Fin s) F)
  have hsnd : ⇑sndH '' Gs = blockGens φ y := by
    ext g
    constructor
    · rintro ⟨q, hq | ⟨j, hq | hq⟩, rfl⟩ <;> subst hq
      · exact Or.inl rfl
      · exact Or.inr ⟨j, Or.inl rfl⟩
      · exact Or.inr ⟨j, Or.inr rfl⟩
    · rintro (rfl | ⟨j, rfl | rfl⟩)
      · exact ⟨(1, 1), Or.inl rfl, rfl⟩
      · exact ⟨(c j, _), Or.inr ⟨j, Or.inl rfl⟩, rfl⟩
      · exact ⟨((c j)⁻¹, _), Or.inr ⟨j, Or.inr rfl⟩, rfl⟩
  have hfst : ⇑fstH '' Gs ⊆ B := by
    rintro _ ⟨q, hq | ⟨j, hq | hq⟩, rfl⟩ <;> subst hq
    · exact h1
    · exact (hB j).1
    · exact (hB j).2
  have hGs1 : 1 ∈ Gs := Or.inl rfl
  rw [← hsnd, ← Set.image_pow sndH] at hτ
  obtain ⟨q, hq, rfl⟩ := hτ
  have hqQ : q ∈ Q := by
    obtain ⟨l, -, hl, rfl⟩ := (mem_pow_iff_exists_list hGs1).1 hq
    exact Q.list_prod_mem fun a ha => hGsQ (hl a ha)
  refine ⟨q.1, ?_, ?_⟩
  · have : q.1 ∈ ⇑fstH '' (Gs ^ d) := ⟨q, hq, rfl⟩
    rw [Set.image_pow fstH] at this
    exact Set.pow_subset_pow_left hfst this
  · obtain ⟨hact, hW⟩ := hqQ
    refine Matrix.supp_eq_of_acting (sumInc (conjInc φ y)) hinj q.1.val q.2.val
      (fun u => ?_) (gramCoblock (toGLin h) y) (fun w hw => ?_) ?_
    · exact hact u
    · exact hW w hw
    · rw [hrange]
      exact ((gram_isUnit_iff φ y).1 hΓ).1.sup_eq_top

end Core

section Bound

/-- The arithmetic of the final bound in Proposition 5.18: for `m = (2 k + 1) d` with
`k < n ^ (2 D)` and `d ≤ (3 s) ^ (c (3 s) ^ 4) L ^ (c (3 s) ^ 2)` we get
`m ≤ n ^ (2 D + (81 c + 1) s ^ 4) L ^ ((81 c + 1) s ^ 2)`, if `L ≥ 1`, `c ≥ 1`, `3 s ≤ n` and
`s ≥ 1`. -/
theorem final_bound {n s D k d : ℕ} {c L : ℝ} (hs : 1 ≤ s) (hn : 3 * s ≤ n) (hc : 1 ≤ c)
    (hL : 1 ≤ L) (hk : k < n ^ (2 * D))
    (hd : (d : ℝ) ≤ ((3 * s : ℕ) : ℝ) ^ (c * ((3 * s : ℕ) : ℝ) ^ 4) *
      L ^ (c * ((3 * s : ℕ) : ℝ) ^ 2)) :
    (((2 * k + 1) * d : ℕ) : ℝ) ≤ (n : ℝ) ^ (((2 * D : ℕ) : ℝ) + (81 * c + 1) * (s : ℝ) ^ 4) *
      L ^ ((81 * c + 1) * (s : ℝ) ^ 2) := by
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hnpos : (0 : ℝ) < n := by linarith
  have hs4 : (1 : ℝ) ≤ (s : ℝ) ^ 4 := one_le_pow₀ hs1
  have hs2 : (1 : ℝ) ≤ (s : ℝ) ^ 2 := one_le_pow₀ hs1
  push_cast at hd ⊢
  -- the factor `2 k + 1`
  have hk' : (2 * (k : ℝ) + 1) ≤ 2 * (n : ℝ) ^ (2 * D) := by
    have : (k : ℝ) + 1 ≤ (n : ℝ) ^ (2 * D) := by exact_mod_cast hk
    linarith
  have hpow : (n : ℝ) ^ (2 * D) = (n : ℝ) ^ (2 * (D : ℝ)) := by
    rw [← Real.rpow_natCast]
    push_cast
    rfl
  -- the factor `d`
  have hd1 : (d : ℝ) ≤ (n : ℝ) ^ (c * 81 * (s : ℝ) ^ 4) * L ^ (9 * c * (s : ℝ) ^ 2) := by
    refine hd.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    · calc (3 * (s : ℝ)) ^ (c * (3 * (s : ℝ)) ^ 4) ≤ (n : ℝ) ^ (c * (3 * (s : ℝ)) ^ 4) :=
            Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) (by positivity)
        _ = (n : ℝ) ^ (c * 81 * (s : ℝ) ^ 4) := by congr 1; ring
    · apply le_of_eq
      congr 1
      ring
  have h2 : (2 : ℝ) ≤ (n : ℝ) ^ ((s : ℝ) ^ 4) :=
    (by linarith : (2 : ℝ) ≤ n).trans (Real.self_le_rpow_of_one_le hn0 hs4)
  have hexp : (n : ℝ) ^ (2 * (D : ℝ) + (81 * c + 1) * (s : ℝ) ^ 4) =
      (n : ℝ) ^ (2 * (D : ℝ)) * (n : ℝ) ^ ((s : ℝ) ^ 4) * (n : ℝ) ^ (c * 81 * (s : ℝ) ^ 4) := by
    rw [← Real.rpow_add hnpos, ← Real.rpow_add hnpos]
    congr 1
    ring
  have hL' : L ^ (9 * c * (s : ℝ) ^ 2) ≤ L ^ ((81 * c + 1) * (s : ℝ) ^ 2) :=
    Real.rpow_le_rpow_of_exponent_le hL (by nlinarith)
  have hnD : (0 : ℝ) ≤ (n : ℝ) ^ (2 * (D : ℝ)) := by positivity
  calc (2 * (k : ℝ) + 1) * d ≤ (2 * (n : ℝ) ^ (2 * D)) *
        ((n : ℝ) ^ (c * 81 * (s : ℝ) ^ 4) * L ^ (9 * c * (s : ℝ) ^ 2)) :=
        mul_le_mul hk' hd1 (by positivity) (by positivity)
    _ ≤ (n : ℝ) ^ (2 * (D : ℝ) + (81 * c + 1) * (s : ℝ) ^ 4) *
        L ^ ((81 * c + 1) * (s : ℝ) ^ 2) := by
        rw [hexp, hpow]
        have hA : 2 * (n : ℝ) ^ (2 * (D : ℝ)) ≤
            (n : ℝ) ^ (2 * (D : ℝ)) * (n : ℝ) ^ ((s : ℝ) ^ 4) := by
          nlinarith
        calc 2 * (n : ℝ) ^ (2 * (D : ℝ)) *
              ((n : ℝ) ^ (c * 81 * (s : ℝ) ^ 4) * L ^ (9 * c * (s : ℝ) ^ 2))
            ≤ ((n : ℝ) ^ (2 * (D : ℝ)) * (n : ℝ) ^ ((s : ℝ) ^ 4)) *
              ((n : ℝ) ^ (c * 81 * (s : ℝ) ^ 4) * L ^ ((81 * c + 1) * (s : ℝ) ^ 2)) :=
              mul_le_mul hA (mul_le_mul_of_nonneg_left hL' (by positivity)) (by positivity)
                (by positivity)
          _ = _ := by ring

end Bound

section Main

theorem conj_mem_pow {G : Type*} [Group G] {A : Set G} (hA : IsSymmGen A) {x h : G} {k : ℕ}
    (hx : x ∈ A ^ k) (hh : h ∈ A) : x * h * x⁻¹ ∈ A ^ (2 * k + 1) := by
  have hx' : x⁻¹ ∈ A ^ k := by
    rw [← hA.inv_eq, inv_pow]
    simpa using hx
  rw [show 2 * k + 1 = k + 1 + k by ring, pow_add, pow_add, pow_one]
  exact Set.mul_mem_mul (Set.mul_mem_mul hx hh) hx'

/-- The common core of Proposition 5.18 and Remark 5.19: if a property `P` of the Gram matrix is
uniformly certified in degree `D` and independent of the field, has witnesses over an uncountable
algebraically closed field, and a witness forces `Γ` invertible and the block group to be
`SL_{3 s}(F_p)`, then `A ^ m` contains a transvection with
`m ≤ n ^ (2 D + c s ^ 4) (log p) ^ (c s ^ 2)`,
for `c = 81 max(c₀, 1) + 1` and `c₀` the constant of bounded rank. -/
theorem exists_mem_pow_isTransvection_core {cBR : ℝ}
    (hcBR : ∀ (n : Type) [Fintype n] [DecidableEq n], 2 ≤ Fintype.card n →
      ∀ (p : ℕ) [Fact p.Prime], 2 * Fintype.card n < p →
      ∀ S : Set (SpecialLinearGroup n (ZMod p)), IsSymmGen S →
        (cayleyDiam (SpecialLinearGroup n (ZMod p)) S : ℝ) ≤
          (Fintype.card n : ℝ) ^ (cBR * Fintype.card n ^ 4) *
            Real.logb 2 p ^ (cBR * Fintype.card n ^ 2))
    {s : ℕ} (hs : 1 ≤ s) {n p : ℕ} [Fact p.Prime] (hn : 3 * s ≤ n) {D : ℕ} (P : GramProp.{0} s)
    (hP : IsUniformlyCertified p P D) (hPi : FieldIndependent p P)
    (hp : 3 * (3 * s + 1) * (D + 1) < p)
    (hw : ∀ (h : SpecialLinearGroup (Fin (3 * s)) (ZMod p))
      (φ : RankFactorization ((toGLin h : End (ZMod p) (Fin (3 * s) → ZMod p)) - 1) s),
      ∃ (K : Type) (_ : Field K) (_ : Algebra (ZMod p) K), ∃ z, IsWitness P (φ.baseChange K) z)
    {A : Set (SpecialLinearGroup (Fin n) (ZMod p))} (hA : IsSymmGen A)
    {h : SpecialLinearGroup (Fin n) (ZMod p)} (hh : h ∈ A) (hsupp : h.val.supp = s)
    (hTop : ∀ (φ : RankFactorization ((toGLin h : End (ZMod p) (Fin n → ZMod p)) - 1) s)
      (y : Fin 3 → SpecialLinearGroup (Fin n) (ZMod p)), IsWitness P φ y →
      IsUnit (gram φ fun i => toGLin (y i)) ∧
        blockGroup (gram φ fun i => toGLin (y i)) = ⊤) :
    ∃ m : ℕ, (m : ℝ) ≤ (n : ℝ) ^ (((2 * D : ℕ) : ℝ) + (81 * max cBR 1 + 1) * (s : ℝ) ^ 4) *
      Real.logb 2 p ^ ((81 * max cBR 1 + 1) * (s : ℝ) ^ 2) ∧ ∃ t ∈ A ^ m, t.IsTransvection := by
  set cB : ℝ := max cBR 1 with hcB
  have hcB1 : 1 ≤ cB := le_max_right _ _
  have hp2 : 2 * (3 * s) < p := by nlinarith
  have hpge : 2 ≤ p := (Fact.out : p.Prime).two_le
  -- a rank factorization of `h - 1`
  obtain ⟨φ⟩ := RankFactorization.nonempty_of_finrank
    ((toGLin h : End (ZMod p) (Fin n → ZMod p)) - 1) (s := s) (by
      rw [← hsupp, Matrix.supp, Matrix.rank, ← Matrix.toLin'_apply', map_sub, Matrix.toLin'_one]
      rfl)
  -- a witness among short conjugates
  obtain ⟨k, hk, x, hxA, hxw⟩ := exists_isWitness_mem_pow (F := ZMod p) (s := s) hs hP hPi
    (by rw [Nat.card_zmod]; exact hp) hw (by simpa using hn) hA φ
  obtain ⟨hunit, hTopx⟩ := hTop φ x hxw
  have hSymm := blockGens_isSymmGen φ (fun i => toGLin (x i)) hTopx
  -- the diameter of the block group
  have hcard : Fintype.card (Fin 3 × Fin s) = 3 * s := by simp
  have hd := hcBR (Fin 3 × Fin s) (by omega) p (by omega) _ hSymm
  rw [hcard] at hd
  have hL : 1 ≤ Real.logb 2 p := by
    have := Real.logb_le_logb_of_le (b := 2) one_lt_two (by norm_num)
      (by exact_mod_cast hpge : (2 : ℝ) ≤ p)
    rwa [Real.logb_self_eq_one one_lt_two] at this
  have h3s : (1 : ℝ) ≤ ((3 * s : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 3 * s)
  have hd' : (cayleyDiam (SpecialLinearGroup (Fin 3 × Fin s) (ZMod p)) (blockGens φ fun i =>
      toGLin (x i)) : ℝ) ≤ ((3 * s : ℕ) : ℝ) ^ (cB * ((3 * s : ℕ) : ℝ) ^ 4) *
      Real.logb 2 p ^ (cB * ((3 * s : ℕ) : ℝ) ^ 2) := by
    refine hd.trans (mul_le_mul (Real.rpow_le_rpow_of_exponent_le h3s ?_)
      (Real.rpow_le_rpow_of_exponent_le hL ?_) (by positivity) (by positivity))
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  -- a transvection of the block group, lifted to `G`
  have hij : ((0 : Fin 3), (⟨0, hs⟩ : Fin s)) ≠ ((1 : Fin 3), (⟨0, hs⟩ : Fin s)) := by simp
  set τ := SpecialLinearGroup.transvection hij (1 : ZMod p) with hτdef
  have hτ : τ.IsTransvection := isTransvection_transvection hij one_ne_zero
  set d := cayleyDiam (SpecialLinearGroup (Fin 3 × Fin s) (ZMod p)) (blockGens φ fun i =>
    toGLin (x i)) with hdd
  have hτmem : τ ∈ (blockGens φ fun i => toGLin (x i)) ^ d := by
    rw [hdd, hSymm.pow_cayleyDiam]
    trivial
  obtain ⟨t, htB, htsupp⟩ := exists_mem_pow_supp_eq φ x hunit
    (B := A ^ (2 * k + 1)) (Set.one_mem_pow hA.one_mem) (fun j => ⟨conj_mem_pow hA (hxA j) hh, by
      rw [show (x j * h * (x j)⁻¹)⁻¹ = x j * h⁻¹ * (x j)⁻¹ by group]
      exact conj_mem_pow hA (hxA j) (hA.inv_mem hh)⟩) τ hτmem
  refine ⟨(2 * k + 1) * d, ?_, t, by rwa [pow_mul], ?_⟩
  · have hk3 : 3 * s ≤ n := hn
    have := final_bound (D := D) (c := cB) (L := Real.logb 2 p) hs hk3 hcB1 hL
      (by rwa [Fintype.card_fin] at hk) hd'
    exact this
  · exact htsupp.trans hτ

/-- **Proposition 5.18** (`prop:transvection`). There is an absolute constant `c` such that: if
`s ≥ 2`, `n ≥ 3 s`, `A` is a symmetric generating set of `SL_n(F_p)`, `h ∈ A` has support `s`, and
`p > 3 (N + 1) (D(s) + 1)` with `N = 3 s`, then `A ^ m` contains a transvection for some
`m ≤ n ^ (2 D(s) + c s ^ 4) (log p) ^ (c s ^ 2)`; the version for `s ≥ 2` with the bound
`n ^ exp (c s log s)` is `exists_mem_pow_isTransvection_of_large_prime_exp`. -/
theorem exists_mem_pow_isTransvection_of_large_prime (hNori : NoriThmC) (hGur : GuralnickThm)
    (hLie : LieDimThm) (hBR : BoundedRankThm) :
    ∃ c : ℝ, 0 < c ∧ ∀ (s : ℕ), 2 ≤ s → ∀ (n p : ℕ) [Fact p.Prime], 3 * s ≤ n →
      3 * (3 * s + 1) * (certDegree s + 1) < p →
      ∀ A : Set (SpecialLinearGroup (Fin n) (ZMod p)), IsSymmGen A → ∀ h ∈ A, h.val.supp = s →
      ∃ m : ℕ, (m : ℝ) ≤ (n : ℝ) ^ (((2 * certDegree s : ℕ) : ℝ) + c * (s : ℝ) ^ 4) *
          Real.logb 2 p ^ (c * (s : ℝ) ^ 2) ∧ ∃ t ∈ A ^ m, t.IsTransvection := by
  obtain ⟨cBR, hcBR⟩ := hBR
  refine ⟨81 * max cBR 1 + 1, by positivity, fun s hs2 n p _ hn hp A hA h hh hsupp => ?_⟩
  have hs : 1 ≤ s := by omega
  refine exists_mem_pow_isTransvection_core hcBR hs hn (fun _ _ Γ => IsFull Γ)
    (isUniformlyCertified_isFull.{0} p s) (fun F K _ _ _ _ Γ => (isFull_map_iff Γ).symm) hp
    (fun h φ => ?_) hA hh hsupp (fun φ y hy => ?_)
  · obtain ⟨K, _, _, hK1, hK2⟩ := exists_uncountable_algClosed p
    have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
    have hp3 : 3 * s < p := by nlinarith
    exact ⟨K, inferInstance, inferInstance, exists_isWitness_isFull K hp3 hs
      (Fintype.card_fin _) (φ.baseChange K)⟩
  · have hp9 : 3 * s + 3 ≤ p := by nlinarith
    have hfull : IsFull (gram φ fun i => toGLin (y i)) := hy
    exact ⟨hfull.isUnit, hfull.blockGroup_eq_top hNori hGur hLie hp9⟩

/-- The exponent `2 D + c s ^ 4` is at most `exp (C s log s)` if `D ≤ exp (a s log s)`, for
`s ≥ 2`. -/
theorem two_mul_add_le_exp {D s : ℕ} {a c : ℝ} (hc : 0 < c) (hs : 2 ≤ s)
    (hD : (D : ℝ) ≤ Real.exp (a * (s * Real.logb 2 s))) :
    2 * (D : ℝ) + c * (s : ℝ) ^ 4 ≤
      Real.exp ((max a 4 + Real.log (2 + c)) * (s * Real.logb 2 s)) := by
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hlog1 : 1 ≤ Real.logb 2 s := by
    have := Real.logb_le_logb_of_le (b := 2) one_lt_two (by norm_num) hs2
    rwa [Real.logb_self_eq_one one_lt_two] at this
  set u := (s : ℝ) * Real.logb 2 s with hu
  have hu2 : 2 ≤ u := by nlinarith
  have hlns : Real.log s ≤ u := by
    have h1 : Real.log s ≤ Real.logb 2 s := by
      rw [Real.logb, le_div_iff₀ (Real.log_pos one_lt_two)]
      have : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9
        linarith
      nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ s)]
    nlinarith
  have hs4 : (s : ℝ) ^ 4 ≤ Real.exp (4 * u) := by
    rw [show (s : ℝ) ^ 4 = Real.exp (4 * Real.log s) by
      rw [show (4 : ℝ) * Real.log s = ((4 : ℕ) : ℝ) * Real.log s by norm_num, Real.exp_nat_mul,
        Real.exp_log (by linarith : (0 : ℝ) < s)]]
    exact Real.exp_le_exp.2 (by linarith)
  have hD' : (D : ℝ) ≤ Real.exp (max a 4 * u) :=
    hD.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)))
  have h4 : Real.exp (4 * u) ≤ Real.exp (max a 4 * u) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
  have hl : 0 ≤ Real.log (2 + c) := Real.log_nonneg (by linarith)
  calc 2 * (D : ℝ) + c * (s : ℝ) ^ 4 ≤ (2 + c) * Real.exp (max a 4 * u) := by nlinarith
    _ = Real.exp (Real.log (2 + c) + max a 4 * u) := by
        rw [Real.exp_add, Real.exp_log (by linarith)]
    _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)

/-- **Proposition 5.18** (`prop:transvection`), second part: for `s ≥ 2` the bound is
`n ^ exp (c s log s) (log p) ^ (c s ^ 2)`. -/
theorem exists_mem_pow_isTransvection_of_large_prime_exp (hCollins : CollinsThm)
    (hNori : NoriThmC) (hGur : GuralnickThm) (hLie : LieDimThm) (hBR : BoundedRankThm) :
    ∃ c : ℝ, 0 < c ∧ ∀ (s : ℕ), 2 ≤ s → ∀ (n p : ℕ) [Fact p.Prime], 3 * s ≤ n →
      3 * (3 * s + 1) * (certDegree s + 1) < p →
      ∀ A : Set (SpecialLinearGroup (Fin n) (ZMod p)), IsSymmGen A → ∀ h ∈ A, h.val.supp = s →
      ∃ m : ℕ, (m : ℝ) ≤ (n : ℝ) ^ Real.exp (c * (s * Real.logb 2 s)) *
          Real.logb 2 p ^ (c * (s : ℝ) ^ 2) ∧ ∃ t ∈ A ^ m, t.IsTransvection := by
  obtain ⟨c₁, hc₁, h₁⟩ := exists_mem_pow_isTransvection_of_large_prime hNori hGur hLie hBR
  obtain ⟨a, ha, hD⟩ := exists_certDegree_le hCollins
  refine ⟨max c₁ (max a 4 + Real.log (2 + c₁)), lt_max_of_lt_left hc₁,
    fun s hs n p _ hn hp A hA h hh hsupp => ?_⟩
  obtain ⟨m, hm, ht⟩ := h₁ s hs n p hn hp A hA h hh hsupp
  refine ⟨m, hm.trans ?_, ht⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hpge : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hL : 1 ≤ Real.logb 2 p := by
    have := Real.logb_le_logb_of_le (b := 2) one_lt_two (by norm_num)
      (by exact_mod_cast hpge : (2 : ℝ) ≤ p)
    rwa [Real.logb_self_eq_one one_lt_two] at this
  refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le hn1 ?_)
    (Real.rpow_le_rpow_of_exponent_le hL
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    (by positivity) (by positivity)
  push_cast
  refine (two_mul_add_le_exp hc₁ hs (hD s hs)).trans (Real.exp_le_exp.2 ?_)
  have hlog : 0 ≤ Real.logb 2 (s : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ s))
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **Remark 5.19** (`rem:transvectionF1F2`). If the order of `h` is divisible by `p` or larger than
`J_N`, `n ≥ 3 s` and `p > 3 (N + 1) (D_0(s) + 1)`, then `A ^ m` contains a transvection for some
`m ≤ n ^ (2 D_0(s) + c s ^ 4) (log p) ^ (c s ^ 2)`, and this is at most
`n ^ (c s ^ 8) (log p) ^ (c s ^ 2)`. -/
theorem exists_mem_pow_isTransvection_of_orderOf (hNori : NoriThmC) (hGur : GuralnickThm)
    (hLie : LieDimThm) (hBR : BoundedRankThm) :
    ∃ c : ℝ, 0 < c ∧ ∀ (s : ℕ), 1 ≤ s → ∀ (n p : ℕ) [Fact p.Prime], 3 * s ≤ n →
      3 * (3 * s + 1) * (certDegreeZero s + 1) < p →
      ∀ A : Set (SpecialLinearGroup (Fin n) (ZMod p)), IsSymmGen A → ∀ h ∈ A, h.val.supp = s →
      (p ∣ orderOf h ∨ 3 * s * jordanConst (3 * s) < orderOf h) →
      ∃ m : ℕ, (m : ℝ) ≤ (n : ℝ) ^ (((2 * certDegreeZero s : ℕ) : ℝ) + c * (s : ℝ) ^ 4) *
          Real.logb 2 p ^ (c * (s : ℝ) ^ 2) ∧
        (m : ℝ) ≤ (n : ℝ) ^ (c * (s : ℝ) ^ 8) * Real.logb 2 p ^ (c * (s : ℝ) ^ 2) ∧
        ∃ t ∈ A ^ m, t.IsTransvection := by
  obtain ⟨cBR, hcBR⟩ := hBR
  set c₁ : ℝ := 81 * max cBR 1 + 1 with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  refine ⟨c₁ + 2 * 13124, by positivity, fun s hs n p _ hn hp A hA h hh hsupp hord => ?_⟩
  obtain ⟨m, hm, ht⟩ := exists_mem_pow_isTransvection_core hcBR hs hn
    (fun _ _ Γ => IsUnit Γ ∧ AdAbsIrreducible (blockGroup Γ))
    (isUniformlyCertified_isUnit_and_adAbsIrreducible.{0} p s)
    (fun F K _ _ _ _ Γ => by
      change (IsUnit Γ ∧ AdAbsIrreducible (blockGroup Γ)) ↔
        (IsUnit (Γ.map (algebraMap F K)) ∧ AdAbsIrreducible (blockGroup (Γ.map (algebraMap F K))))
      refine and_congr (Matrix.isUnit_map_algebraMap_iff Γ).symm ?_
      rw [blockGroup_map, adAbsIrreducible_map_iff])
    hp (fun h φ => by
      obtain ⟨K, _, _, hK1, hK2⟩ := exists_uncountable_algClosed p
      have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
      have hp3 : 3 * s < p := by nlinarith
      obtain ⟨z, hz⟩ := exists_isWitness_isFull K hp3 hs (Fintype.card_fin _)
        (φ.baseChange K)
      have hfull : IsFull _ := hz
      exact ⟨K, inferInstance, inferInstance, z, hfull.isUnit, hfull.adAbsIrreducible⟩)
    hA hh hsupp (fun φ y hy => ⟨hy.1, blockGroup_eq_top_of_orderOf hNori hGur hLie
      (by nlinarith) φ (fun i => toGLin (y i)) hy.1 hy.2 hord⟩)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hpge : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hL : 1 ≤ Real.logb 2 p := by
    have := Real.logb_le_logb_of_le (b := 2) one_lt_two (by norm_num)
      (by exact_mod_cast hpge : (2 : ℝ) ≤ p)
    rwa [Real.logb_self_eq_one one_lt_two] at this
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs4 : (1 : ℝ) ≤ (s : ℝ) ^ 4 := one_le_pow₀ hs1
  have hs48 : (s : ℝ) ^ 4 ≤ (s : ℝ) ^ 8 := pow_le_pow_right₀ hs1 (by norm_num)
  have hD0 : (certDegreeZero s : ℝ) ≤ 13124 * (s : ℝ) ^ 8 := by exact_mod_cast certDegreeZero_le s
  have hs2 : (0 : ℝ) ≤ (s : ℝ) ^ 2 := by positivity
  refine ⟨m, hm.trans ?_, hm.trans ?_, ht⟩
  · refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le hn1 ?_)
      (Real.rpow_le_rpow_of_exponent_le hL ?_) (by positivity) (by positivity)
    · nlinarith
    · nlinarith
  · refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le hn1 ?_)
      (Real.rpow_le_rpow_of_exponent_le hL ?_) (by positivity) (by positivity)
    · push_cast
      nlinarith
    · nlinarith

end Main
