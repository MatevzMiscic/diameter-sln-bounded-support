import DiameterSLn.Paper.Classical
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Siegel transformations of a hermitian space

Let `σ` be an involution of a field `k`. We study the standard hermitian form on `k ^ n` and the
special unitary group, and show that for `n ≥ 4` the Siegel transformations are products of
commutators. This is the first half of the proof that `SU_N(q')` is perfect (`lem:perfect-su`).

## Main definitions and results

* `Matrix.herm σ x y = ∑ i, x i * σ (y i)`.
* `Matrix.SpecialLinearGroup.unitary σ`: the matrices `g ∈ SL_n` with `σ(g) gᵀ = 1`.
* `Matrix.siegel σ u y c`: the transformation
  `x ↦ x + (x, u) (y - c u) - (x, y) u`.
* `Matrix.siegel_mem_commutator`.
-/

open Matrix
open scoped commutatorElement

namespace Matrix

variable {n k : Type*} [Fintype n] [DecidableEq n] [Field k] (σ : k →+* k)

/-- The standard hermitian form `∑ i, x i * σ (y i)`. -/
def herm (x y : n → k) : k := ∑ i, x i * σ (y i)

section Form

variable {σ}

omit [DecidableEq n] in
theorem herm_add_left (x x' y : n → k) : herm σ (x + x') y = herm σ x y + herm σ x' y := by
  simp [herm, add_mul, Finset.sum_add_distrib]

omit [DecidableEq n] in
theorem herm_smul_left (a : k) (x y : n → k) : herm σ (a • x) y = a * herm σ x y := by
  simp [herm, Finset.mul_sum, mul_assoc]

omit [DecidableEq n] in
theorem herm_add_right (x y y' : n → k) : herm σ x (y + y') = herm σ x y + herm σ x y' := by
  simp [herm, mul_add, Finset.sum_add_distrib]

omit [DecidableEq n] in
theorem herm_smul_right (a : k) (x y : n → k) : herm σ x (a • y) = σ a * herm σ x y := by
  simp only [herm, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, map_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq n] in
theorem herm_neg_left (x y : n → k) : herm σ (-x) y = -herm σ x y := by simp [herm]

omit [DecidableEq n] in
theorem herm_neg_right (x y : n → k) : herm σ x (-y) = -herm σ x y := by simp [herm]

omit [DecidableEq n] in
theorem herm_sub_left (x x' y : n → k) : herm σ (x - x') y = herm σ x y - herm σ x' y := by
  rw [sub_eq_add_neg, herm_add_left, herm_neg_left, sub_eq_add_neg]

omit [DecidableEq n] in
theorem herm_sub_right (x y y' : n → k) : herm σ x (y - y') = herm σ x y - herm σ x y' := by
  rw [sub_eq_add_neg, herm_add_right, herm_neg_right, sub_eq_add_neg]

omit [DecidableEq n] in
theorem herm_zero_left (y : n → k) : herm σ 0 y = 0 := by simp [herm]

omit [DecidableEq n] in
theorem herm_zero_right (x : n → k) : herm σ x 0 = 0 := by simp [herm]

omit [DecidableEq n] in
theorem map_herm (hσ : ∀ a, σ (σ a) = a) (x y : n → k) : σ (herm σ x y) = herm σ y x := by
  simp only [herm, map_sum, map_mul, hσ]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem herm_single_right (x : n → k) (i : n) : herm σ x (Pi.single i 1) = x i := by
  rw [herm, Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero, mul_zero])
    (by simp), Pi.single_eq_same, map_one, mul_one]

theorem herm_single_left (x : n → k) (i : n) : herm σ (Pi.single i 1) x = σ (x i) := by
  rw [herm, Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul])
    (by simp), Pi.single_eq_same, one_mul]

end Form

/-- The expansion of the form over sums, differences and multiples. -/
macro "herm_simp" : tactic => `(tactic| simp only [herm_add_left, herm_add_right, herm_sub_left,
  herm_sub_right, herm_smul_left, herm_smul_right, herm_neg_left, herm_neg_right, herm_zero_left,
  herm_zero_right])

section RankTwo

/-- The identity plus a matrix of rank at most two. -/
def rankTwo (a b a' b' : n → k) : Matrix n n k := 1 + vecMulVec a b + vecMulVec a' b'

theorem rankTwo_mulVec (a b a' b' x : n → k) :
    rankTwo a b a' b' *ᵥ x = x + (b ⬝ᵥ x) • a + (b' ⬝ᵥ x) • a' := by
  have h : ∀ a b : n → k, vecMulVec a b *ᵥ x = (b ⬝ᵥ x) • a := fun a b => by
    funext i
    simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [rankTwo, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, h, h]

theorem det_rankTwo (a b a' b' : n → k) : (rankTwo a b a' b').det =
    (1 + b ⬝ᵥ a) * (1 + b' ⬝ᵥ a') - (b ⬝ᵥ a') * (b' ⬝ᵥ a) := by
  have h : rankTwo a b a' b' = 1 + (Matrix.of ![a, a'])ᵀ * Matrix.of ![b, b'] := by
    ext i j
    simp [rankTwo, Matrix.mul_apply, Fin.sum_univ_two, vecMulVec_apply, add_assoc]
  have e : ∀ i j, (Matrix.of ![b, b'] * (Matrix.of ![a, a'])ᵀ) i j =
      (![b, b'] i) ⬝ᵥ (![a, a'] j) := fun _ _ => rfl
  rw [h, Matrix.det_one_add_mul_comm, Matrix.det_fin_two]
  simp only [Matrix.add_apply, e]
  simp

omit [DecidableEq n] in
theorem comp_dotProduct (u x : n → k) : (fun i => σ (u i)) ⬝ᵥ x = herm σ x u := by
  simp only [dotProduct, herm]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end RankTwo

/-- The Siegel transformation `x ↦ x + (x, u) (y - c u) - (x, y) u`. -/
def siegel (u y : n → k) (c : k) : Matrix n n k :=
  rankTwo (y - c • u) (fun i => σ (u i)) (-u) (fun i => σ (y i))

theorem siegel_mulVec (u y : n → k) (c : k) (x : n → k) :
    siegel σ u y c *ᵥ x = x + herm σ x u • (y - c • u) - herm σ x y • u := by
  rw [siegel, rankTwo_mulVec, comp_dotProduct, comp_dotProduct, smul_neg, ← sub_eq_add_neg]

omit [DecidableEq n] in
theorem ext_mulVec {M M' : Matrix n n k} (h : ∀ x, M *ᵥ x = M' *ᵥ x) : M = M' := by
  classical
  exact Matrix.toLin'.injective (LinearMap.ext h)

namespace SpecialLinearGroup

/-- The special unitary group of `σ`: the `g ∈ SL_n` with `σ(g) gᵀ = 1`. -/
def unitary : Subgroup (SpecialLinearGroup n k) where
  carrier := {g | g.val.map σ * g.valᵀ = 1}
  one_mem' := by
    change (1 : Matrix n n k).map σ * (1 : Matrix n n k)ᵀ = 1
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_one, Matrix.mul_one]
  mul_mem' {g h} hg hh := by
    change (g.val * h.val).map σ * (g.val * h.val)ᵀ = 1
    change g.val.map σ * g.valᵀ = 1 at hg
    change h.val.map σ * h.valᵀ = 1 at hh
    rw [Matrix.map_mul, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (h.val.map σ),
      hh, Matrix.one_mul, hg]
  inv_mem' {g} hg := by
    change (g⁻¹).val.map σ * (g⁻¹).valᵀ = 1
    change g.val.map σ * g.valᵀ = 1 at hg
    have h1 : (g⁻¹).val * g.val = 1 := congrArg Subtype.val (inv_mul_cancel g)
    have h2 : (g⁻¹).val.map σ * g.val.map σ = 1 := by
      rw [← Matrix.map_mul, h1, Matrix.map_one _ (map_zero _) (map_one _)]
    have h3 : g.valᵀ * (g⁻¹).valᵀ = 1 := by
      rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
    calc (g⁻¹).val.map σ * (g⁻¹).valᵀ
        = (g⁻¹).val.map σ * (g.val.map σ * g.valᵀ) * (g⁻¹).valᵀ := by rw [hg, Matrix.mul_one]
      _ = ((g⁻¹).val.map σ * g.val.map σ) * (g.valᵀ * (g⁻¹).valᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h2, h3, Matrix.one_mul]

variable {σ}

theorem mem_unitary {g : SpecialLinearGroup n k} :
    g ∈ unitary σ ↔ g.val.map σ * g.valᵀ = 1 := Iff.rfl

theorem mem_unitary_iff {g : SpecialLinearGroup n k} :
    g ∈ unitary σ ↔ ∀ x y, herm σ (g.val *ᵥ x) (g.val *ᵥ y) = herm σ x y := by
  have hcol : ∀ i j, herm σ (g.val *ᵥ Pi.single i 1) (g.val *ᵥ Pi.single j 1) =
      (g.valᵀ * g.val.map σ) i j := fun i j => by
    simp [herm, Matrix.mul_apply]
  rw [mem_unitary, mul_eq_one_comm]
  constructor
  · intro h x y
    have h1 : herm σ (g.val *ᵥ x) (g.val *ᵥ y) =
        x ⬝ᵥ ((g.valᵀ * g.val.map σ) *ᵥ fun i => σ (y i)) := by
      have h2 : (fun i => σ ((g.val *ᵥ y) i)) = g.val.map σ *ᵥ fun i => σ (y i) := by
        funext i
        simp [Matrix.mulVec, dotProduct]
      change (g.val *ᵥ x) ⬝ᵥ (fun i => σ ((g.val *ᵥ y) i)) = _
      rw [h2, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x, Matrix.vecMul_transpose]
    rw [h1, h, Matrix.one_mulVec]
    rfl
  · intro h
    ext i j
    rw [← hcol, h, herm_single_right, Pi.single_apply, Matrix.one_apply]
    exact if_congr eq_comm rfl rfl

end SpecialLinearGroup

open Matrix.SpecialLinearGroup

variable {σ}

theorem siegel_mul {u y y' : n → k} {c c' : k} (hu : herm σ u u = 0) (hy : herm σ y' u = 0)
    (hy' : herm σ u y = 0) :
    siegel σ u y c * siegel σ u y' c' = siegel σ u (y + y') (c + c' + herm σ y' y) := by
  refine ext_mulVec fun x => ?_
  rw [← Matrix.mulVec_mulVec]
  simp only [siegel_mulVec]
  herm_simp
  rw [hu, hy, hy']
  module

variable (hσ : ∀ a, σ (σ a) = a)
include hσ

/-- A Siegel transformation is a unitary matrix of determinant `1`. -/
theorem exists_unitary_siegel {u y : n → k} {c : k} (hu : herm σ u u = 0) (hy : herm σ y u = 0)
    (hc : c + σ c = herm σ y y) : ∃ g ∈ unitary σ, g.val = siegel σ u y c := by
  have hy' : herm σ u y = 0 := by rw [← map_herm hσ, hy, map_zero]
  refine ⟨⟨siegel σ u y c, ?_⟩, mem_unitary_iff.2 fun x z => ?_, rfl⟩
  · rw [siegel, det_rankTwo]
    simp only [comp_dotProduct]
    herm_simp
    rw [hu, hy, hy']
    ring
  · change herm σ (siegel σ u y c *ᵥ x) (siegel σ u y c *ᵥ z) = _
    simp only [siegel_mulVec]
    herm_simp
    rw [hu, hy, hy', ← map_herm hσ z u, ← map_herm hσ z y]
    linear_combination (-(herm σ x u * σ (herm σ z u))) * hc

/-- The matrices of the elements of the commutator subgroup of the special unitary group. -/
def commMat (σ : k →+* k) : Set (Matrix n n k) :=
  {M | ∃ g ∈ ⁅(unitary σ : Subgroup (SpecialLinearGroup n k)), unitary σ⁆, g.val = M}

omit hσ in
theorem mul_mem_commMat {M M' : Matrix n n k} (h : M ∈ commMat σ) (h' : M' ∈ commMat σ) :
    M * M' ∈ commMat σ := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨g', hg', rfl⟩ := h'
  exact ⟨g * g', Subgroup.mul_mem _ hg hg', rfl⟩

omit hσ in
/-- If `M M' = T M' M` for unitary matrices `M`, `M'` then `T` is a commutator. -/
theorem mem_commMat_of_mul_eq {g h : SpecialLinearGroup n k} (hg : g ∈ unitary σ)
    (hh : h ∈ unitary σ) {T : Matrix n n k} (hT : g.val * h.val = T * (h.val * g.val)) :
    T ∈ commMat σ := by
  refine ⟨⁅g, h⁆, Subgroup.commutator_mem_commutator hg hh, ?_⟩
  have h1 : (h.val * g.val) * ((h * g)⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel (h * g))
  have h2 : ⁅g, h⁆ = g * h * (h * g)⁻¹ := by
    rw [commutatorElement_def]
    group
  rw [h2]
  change g.val * h.val * ((h * g)⁻¹).val = T
  rw [hT, Matrix.mul_assoc, h1, Matrix.mul_one]

omit [DecidableEq n] in
/-- An isotropic vector which is not orthogonal to `x` has a partner in the plane of `u`, `x`. -/
theorem exists_partner {t : k} (ht : t + σ t = 1) {u x : n → k} (hu : herm σ u u = 0)
    (hx : herm σ u x ≠ 0) : ∃ a b : k, herm σ (a • x + b • u) (a • x + b • u) = 0 ∧
      herm σ u (a • x + b • u) = 1 ∧ herm σ (a • x + b • u) u = 1 := by
  set α := herm σ u x with hα
  have hα' : herm σ x u = σ α := (map_herm hσ u x).symm
  have hσα : σ α ≠ 0 := fun h => hx ((map_eq_zero σ).1 h)
  have hxx : σ (herm σ x x) = herm σ x x := map_herm hσ x x
  have h1 : herm σ u ((σ α)⁻¹ • x + (-(t * ((σ α)⁻¹ * α⁻¹ * herm σ x x))) • u) = 1 := by
    herm_simp
    rw [hu, ← hα, map_inv₀, hσ, inv_mul_cancel₀ hx, mul_zero, add_zero]
  refine ⟨(σ α)⁻¹, -(t * ((σ α)⁻¹ * α⁻¹ * herm σ x x)), ?_, h1, ?_⟩
  · herm_simp
    rw [hu, ← hα, hα']
    simp only [map_neg, map_mul, map_inv₀, hσ, hxx]
    field_simp
    linear_combination (-(herm σ x x) * α * σ α) * ht
  · rw [← map_herm hσ, h1, map_one]

/-- The hypotheses on the field: `σ` is an involution, its norm is onto the fixed field, and there
are an element of trace `1` and a nonzero element of trace `0`. -/
structure IsHermitianField (σ : k →+* k) : Prop where
  involutive : ∀ a, σ (σ a) = a
  exists_norm : ∀ a, σ a = a → ∃ x, x * σ x = a
  exists_trace : ∃ t, t + σ t = 1
  exists_skew : ∃ a, a ≠ 0 ∧ σ a = -a

omit hσ

variable (H : IsHermitianField σ)
include H

theorem IsHermitianField.exists_trace_eq {a : k} (ha : σ a = a) : ∃ c, c + σ c = a := by
  obtain ⟨t, ht⟩ := H.exists_trace
  exact ⟨t * a, by rw [map_mul, ha, ← add_mul, ht, one_mul]⟩

omit [DecidableEq n] H in
/-- Three linear conditions leave a nonzero vector in a space of dimension at least four. -/
theorem exists_ne_zero_herm_eq_zero (hn : 4 ≤ Fintype.card n) (a b c : n → k) :
    ∃ x : n → k, x ≠ 0 ∧ herm σ x a = 0 ∧ herm σ x b = 0 ∧ herm σ x c = 0 := by
  let f : (n → k) →ₗ[k] (Fin 3 → k) :=
    { toFun x := ![herm σ x a, herm σ x b, herm σ x c]
      map_add' x y := by
        funext i
        fin_cases i <;> simp [herm_add_left]
      map_smul' r x := by
        funext i
        fin_cases i <;> simp [herm_smul_left] }
  obtain ⟨x, hx, hx0⟩ := (LinearMap.ker f).ne_bot_iff.1
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f) (by simp; omega))
  have h1 : f x = 0 := hx
  exact ⟨x, hx0, congrFun h1 0, congrFun h1 1, congrFun h1 2⟩

/-- **Siegel transformations are products of commutators** in dimension at least four. -/
theorem siegel_mem_commMat (hn : 4 ≤ Fintype.card n) {u y : n → k} {c : k}
    (hu : herm σ u u = 0) (hy : herm σ y u = 0) (hc : c + σ c = herm σ y y) :
    siegel σ u y c ∈ commMat σ := by
  have hσ := H.involutive
  obtain ⟨t, ht⟩ := H.exists_trace
  by_cases hu0 : u = 0
  · have : siegel σ u y c = 1 := ext_mulVec fun x => by
      rw [siegel_mulVec, hu0, herm_zero_right, Matrix.one_mulVec]
      simp
    rw [this]
    exact ⟨1, Subgroup.one_mem _, rfl⟩
  -- a partner `v` of `u`
  have hflip : ∀ {x z : n → k}, herm σ x z = 0 → herm σ z x = 0 := fun {x z} h => by
    rw [← map_herm hσ, h, map_zero]
  have hnd : ∀ x : n → k, x ≠ 0 → ∃ z, herm σ x z ≠ 0 := fun x hx => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    exact ⟨Pi.single i 1, by rwa [herm_single_right]⟩
  obtain ⟨x, hx⟩ := hnd u hu0
  obtain ⟨a, b, hv, huv, hvu⟩ := exists_partner hσ ht hu hx
  set v := a • x + b • u
  -- an isotropic vector `w` orthogonal to `u` and `v`, with a partner `w'`
  obtain ⟨w, hw0, hw, hwu, hwv⟩ : ∃ w : n → k, w ≠ 0 ∧ herm σ w w = 0 ∧ herm σ w u = 0 ∧
      herm σ w v = 0 := by
    obtain ⟨p, hp0, hpu, hpv, -⟩ := exists_ne_zero_herm_eq_zero hn u v v
    by_cases hp : herm σ p p = 0
    · exact ⟨p, hp0, hp, hpu, hpv⟩
    obtain ⟨r, hr0, hru, hrv, hrp⟩ := exists_ne_zero_herm_eq_zero hn u v p
    by_cases hr : herm σ r r = 0
    · exact ⟨r, hr0, hr, hru, hrv⟩
    obtain ⟨l, hl⟩ := H.exists_norm (-(herm σ p p / herm σ r r)) (by
      rw [map_neg, map_div₀, map_herm hσ, map_herm hσ])
    refine ⟨p + l • r, fun h0 => hp ?_, ?_, ?_, ?_⟩
    · have h1 := congrArg (fun z => herm σ z p) h0
      simp only [herm_add_left, herm_smul_left, hrp, herm_zero_left, mul_zero, add_zero] at h1
      exact h1
    · herm_simp
      rw [hrp, hflip hrp]
      field_simp at hl
      linear_combination hl
    · rw [herm_add_left, herm_smul_left, hpu, hru, mul_zero, add_zero]
    · rw [herm_add_left, herm_smul_left, hpv, hrv, mul_zero, add_zero]
  obtain ⟨w', hw', hww', hw'w, hw'u, hw'v⟩ : ∃ w' : n → k, herm σ w' w' = 0 ∧ herm σ w w' = 1 ∧
      herm σ w' w = 1 ∧ herm σ w' u = 0 ∧ herm σ w' v = 0 := by
    obtain ⟨z, hz⟩ := hnd w hw0
    set z' := z - herm σ z v • u - herm σ z u • v with hz'
    have hz'u : herm σ z' u = 0 := by
      rw [hz']
      herm_simp
      rw [hu, hvu]
      ring
    have hz'v : herm σ z' v = 0 := by
      rw [hz']
      herm_simp
      rw [hv, huv]
      ring
    have hwz' : herm σ w z' ≠ 0 := by
      rw [hz']
      herm_simp
      rwa [hwu, hwv, mul_zero, mul_zero, sub_zero, sub_zero]
    obtain ⟨a', b', h1, h2, h3⟩ := exists_partner hσ ht hw hwz'
    refine ⟨_, h1, h2, h3, ?_, ?_⟩
    · rw [herm_add_left, herm_smul_left, herm_smul_left, hz'u, hwu, mul_zero, mul_zero, add_zero]
    · rw [herm_add_left, herm_smul_left, herm_smul_left, hz'v, hwv, mul_zero, mul_zero, add_zero]
  -- transvections
  have htrans : ∀ d, σ d = -d → siegel σ u 0 d ∈ commMat σ := by
    intro d hd
    obtain ⟨g, hg, hgS⟩ := exists_unitary_siegel hσ (c := 0) hu
      (y := (t * d) • w) (by rw [herm_smul_left, hwu, mul_zero]) (by herm_simp; rw [hw]; simp)
    obtain ⟨g', hg', hgS'⟩ := exists_unitary_siegel hσ (c := 0) hu hw'u (by rw [hw']; simp)
    refine mem_commMat_of_mul_eq hg' hg ?_
    rw [hgS, hgS', siegel_mul hu (by rw [herm_smul_left, hwu, mul_zero]) (hflip hw'u),
      siegel_mul hu hw'u (by rw [herm_smul_right, hflip hwu, mul_zero]),
      siegel_mul hu (by herm_simp; rw [hwu, hw'u]; ring) (herm_zero_right _)]
    refine congrArg₂ (siegel σ u) (by abel) ?_
    herm_simp
    rw [hww', hw'w, map_mul, hd]
    linear_combination d * ht
  -- isotropic vectors orthogonal to `u` and `v`
  have hiso : ∀ z, herm σ z z = 0 → herm σ z u = 0 → herm σ z v = 0 →
      ∃ d, d + σ d = 0 ∧ siegel σ u z d ∈ commMat σ := by
    intro z hz hzu hzv
    by_cases hz0 : z = 0
    · subst hz0
      exact ⟨0, by simp, htrans 0 (by simp)⟩
    obtain ⟨s, hs0, hs⟩ := H.exists_skew
    obtain ⟨x₁, hx₁⟩ := hnd z hz0
    set x₂ := x₁ - herm σ x₁ v • u - herm σ x₁ u • v with hx₂
    have hx₂u : herm σ x₂ u = 0 := by
      rw [hx₂]
      herm_simp
      rw [hu, hvu]
      ring
    have hzx₂ : herm σ z x₂ ≠ 0 := by
      rw [hx₂]
      herm_simp
      rwa [hzu, hzv, mul_zero, mul_zero, sub_zero, sub_zero]
    obtain ⟨a', b', h1, h2, h3⟩ := exists_partner hσ ht hz hzx₂
    set z' := a' • x₂ + b' • z
    have hz'u : herm σ z' u = 0 := by
      rw [herm_add_left, herm_smul_left, herm_smul_left, hx₂u, hzu, mul_zero, mul_zero, add_zero]
    -- `g` is a transvection along `z`, `g' = siegel u (-s⁻¹ z') 0`
    obtain ⟨g, hg, hgS⟩ := exists_unitary_siegel hσ (c := s) hz (y := 0) (herm_zero_left _)
      (by rw [hs, herm_zero_left]; ring)
    obtain ⟨g', hg', hgS'⟩ := exists_unitary_siegel hσ (c := 0) hu (y := (-s⁻¹) • z')
      (by rw [herm_smul_left, hz'u, mul_zero]) (by herm_simp; rw [h1]; simp)
    have hsinv : σ s⁻¹ = -s⁻¹ := by rw [map_inv₀, hs, inv_neg]
    have hss : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0
    refine ⟨s⁻¹, by rw [hsinv, add_neg_cancel], mem_commMat_of_mul_eq hg hg' ?_⟩
    rw [hgS, hgS', ← Matrix.mul_assoc,
      siegel_mul hu (by rw [herm_smul_left, hz'u, mul_zero]) (hflip hzu)]
    refine ext_mulVec fun x => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    simp only [siegel_mulVec]
    herm_simp
    simp only [hzu, hflip hzu, h3, h2, hz, map_neg, hsinv]
    have e1 : (s * s⁻¹) • z = z := by rw [hss, one_smul]
    have e2 : (s * s⁻¹) • u = u := by rw [hss, one_smul]
    linear_combination (norm := module) (herm σ x u) • e1 - (herm σ x z) • e2
  -- sums
  have hadd : ∀ z z', herm σ z u = 0 → herm σ z' u = 0 →
      (∃ d, d + σ d = herm σ z z ∧ siegel σ u z d ∈ commMat σ) →
      (∃ d, d + σ d = herm σ z' z' ∧ siegel σ u z' d ∈ commMat σ) →
      ∃ d, d + σ d = herm σ (z + z') (z + z') ∧ siegel σ u (z + z') d ∈ commMat σ := by
    rintro z z' hzu hz'u ⟨d, hd, h⟩ ⟨d', hd', h'⟩
    refine ⟨d + d' + herm σ z' z, ?_, ?_⟩
    · herm_simp
      rw [map_add, map_add, map_herm hσ]
      linear_combination hd + hd'
    · rw [← siegel_mul hu hz'u (hflip hzu)]
      exact mul_mem_commMat h h'
  have hiso' : ∀ z, herm σ z z = 0 → herm σ z u = 0 → herm σ z v = 0 →
      ∃ d, d + σ d = herm σ z z ∧ siegel σ u z d ∈ commMat σ := fun z hz hzu hzv => by
    rw [hz]
    exact hiso z hz hzu hzv
  -- vectors orthogonal to `u` and `v` but not to `w`
  have hnot : ∀ z, herm σ z w ≠ 0 → herm σ z u = 0 → herm σ z v = 0 →
      ∃ d, d + σ d = herm σ z z ∧ siegel σ u z d ∈ commMat σ := by
    intro z hzw hzu hzv
    have hwz : herm σ w z ≠ 0 := fun h => hzw (hflip h)
    obtain ⟨e, he⟩ := H.exists_trace_eq (map_herm hσ z z)
    set l := e * (herm σ w z)⁻¹ with hl
    have hsplit : z = (z - l • w) + l • w := (sub_add_cancel _ _).symm
    have h1 : herm σ (l • w) u = 0 := by rw [herm_smul_left, hwu, mul_zero]
    have h2 : herm σ (l • w) v = 0 := by rw [herm_smul_left, hwv, mul_zero]
    have h3 : herm σ (z - l • w) (z - l • w) = 0 := by
      herm_simp
      rw [hw, hl, map_mul, map_inv₀, map_herm hσ]
      field_simp
      linear_combination (-(herm σ w z * herm σ z w)) * he
    rw [hsplit]
    refine hadd _ _ (by rw [herm_sub_left, hzu, h1, sub_zero]) h1
      (hiso' _ h3 (by rw [herm_sub_left, hzu, h1, sub_zero])
        (by rw [herm_sub_left, hzv, h2, sub_zero])) (hiso' _ ?_ h1 h2)
    herm_simp
    rw [hw, mul_zero, mul_zero]
  have hperp : ∀ z, herm σ z u = 0 → herm σ z v = 0 →
      ∃ d, d + σ d = herm σ z z ∧ siegel σ u z d ∈ commMat σ := by
    intro z hzu hzv
    by_cases hzw : herm σ z w = 0
    · have hsplit : z = (z + w') + -w' := (add_neg_cancel_right _ _).symm
      have h1 : herm σ (-w') u = 0 := by rw [herm_neg_left, hw'u, neg_zero]
      have h2 : herm σ (z + w') u = 0 := by rw [herm_add_left, hzu, hw'u, add_zero]
      rw [hsplit]
      refine hadd _ _ h2 h1 (hnot _ ?_ h2 (by rw [herm_add_left, hzv, hw'v, add_zero]))
        (hiso' _ ?_ h1 (by rw [herm_neg_left, hw'v, neg_zero]))
      · rw [herm_add_left, hzw, hw'w, zero_add]
        exact one_ne_zero
      · rw [herm_neg_left, herm_neg_right, hw', neg_zero, neg_zero]
    · exact hnot z hzw hzu hzv
  -- the general case
  set β := herm σ y v with hβ
  have hy₀ : herm σ (y - β • u) u = 0 := by
    rw [herm_sub_left, herm_smul_left, hy, hu, mul_zero, sub_zero]
  obtain ⟨d, hd, hmem⟩ := hperp (y - β • u) hy₀ (by
    rw [herm_sub_left, herm_smul_left, huv, ← hβ, mul_one, sub_self])
  have hd' : d + σ d = herm σ y y := by
    rw [hd]
    herm_simp
    rw [hu, hy, hflip hy]
    ring
  have hfinal : siegel σ u y c =
      siegel σ u (y - β • u) d * siegel σ u 0 (c - β + σ β - d) := by
    rw [siegel_mul hu (herm_zero_left _) (hflip hy₀)]
    refine ext_mulVec fun x => ?_
    simp only [siegel_mulVec]
    herm_simp
    module
  rw [hfinal]
  refine mul_mem_commMat hmem (htrans _ ?_)
  simp only [map_sub, map_add, hσ]
  linear_combination hc - hd'

end Matrix
