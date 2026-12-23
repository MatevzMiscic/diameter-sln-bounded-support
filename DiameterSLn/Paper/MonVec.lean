import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Push

/-!
# Polynomials of bounded degree as vectors of coefficients (§6.2)

A polynomial of total degree at most `B` in the variables `ι` is a vector indexed by the monomials
`Mon ι B`, and its value at a point `P` is the dot product with the vector `monVec P` of the values
of the monomials. This turns the condition (F2′) into a statement about the rows `monVec P`.
-/

open MvPolynomial Module

section Mon

variable (ι : Type*) [Fintype ι] (B : ℕ)

/-- The monomials of total degree at most `B`. -/
abbrev Mon := {e : ι →₀ ℕ // e.sum (fun _ k => k) ≤ B}

omit [Fintype ι] in
/-- The exponents of a monomial, truncated at `B`. -/
def monFun (e : Mon ι B) : ι → Fin (B + 1) := fun c => ⟨min (e.1 c) B, by omega⟩

omit [Fintype ι] in
theorem monFun_injective : Function.Injective (monFun ι B) := by
  classical
  intro a b hab
  refine Subtype.ext (Finsupp.ext fun c => ?_)
  have h1 : ∀ e : Mon ι B, e.1 c ≤ B := fun e => by
    refine le_trans ?_ e.2
    by_cases hc : c ∈ e.1.support
    · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hc
    · rw [Finsupp.notMem_support_iff.1 hc]
      exact Nat.zero_le _
  have := congrFun hab c
  simp only [monFun, Fin.mk.injEq] at this
  rwa [min_eq_left (h1 a), min_eq_left (h1 b)] at this

omit [Fintype ι] in
instance [Finite ι] : Finite (Mon ι B) := Finite.of_injective _ (monFun_injective ι B)

/-- There are at most `(B + 1) ^ |ι|` monomials of degree at most `B`. -/
theorem natCard_mon_le : Nat.card (Mon ι B) ≤ (B + 1) ^ Fintype.card ι := by
  classical
  calc Nat.card (Mon ι B) ≤ Nat.card (ι → Fin (B + 1)) :=
        Nat.card_le_card_of_injective _ (monFun_injective ι B)
    _ = (B + 1) ^ Fintype.card ι := by
        rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

noncomputable instance : Fintype (Mon ι B) := Fintype.ofFinite _

variable {L : Type*} [Field L]

/-- The values of the monomials of degree at most `B` at the point `P`. -/
def monVec (P : ι → L) : Mon ι B → L := fun e => ∏ c, P c ^ e.1 c

/-- The polynomial with the coefficient vector `v`. -/
noncomputable def polyOf (v : Mon ι B → L) : MvPolynomial ι L := ∑ e, monomial e.1 (v e)

theorem eval_polyOf (P : ι → L) (v : Mon ι B → L) :
    eval P (polyOf ι B v) = v ⬝ᵥ monVec ι B P := by
  simp only [polyOf, map_sum, eval_monomial, dotProduct, monVec]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun c => pow_zero _)]

/-- `eval₂ ψ P (polyOf v)` is the dot product of the image of `v` with `monVec P`. -/
theorem eval₂_polyOf {L' : Type*} [Field L'] (ψ : L →+* L') (P : ι → L') (v : Mon ι B → L) :
    eval₂ ψ P (polyOf ι B v) = (fun e => ψ (v e)) ⬝ᵥ monVec ι B P := by
  rw [polyOf, ← coe_eval₂Hom, map_sum]
  simp only [coe_eval₂Hom, eval₂_monomial, dotProduct, monVec]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun c => pow_zero _)]

/-- The monomials at the image of a point under a ring homomorphism. -/
theorem monVec_map {L' : Type*} [Field L'] (ψ : L →+* L') (P : ι → L) :
    monVec ι B (fun c => ψ (P c)) = fun e => ψ (monVec ι B P e) := by
  funext e
  simp only [monVec, map_prod, map_pow]

theorem totalDegree_polyOf_le (v : Mon ι B → L) : (polyOf ι B v).totalDegree ≤ B := by
  refine totalDegree_finsetSum_le fun e _ => (totalDegree_monomial_le _ _).trans e.2

theorem exists_polyOf_eq {f : MvPolynomial ι L} (hf : f.totalDegree ≤ B) :
    ∃ v, polyOf ι B v = f := by
  classical
  refine ⟨fun e => f.coeff e.1, ?_⟩
  ext m
  rw [polyOf, coeff_sum]
  simp only [coeff_monomial]
  by_cases hm : m.sum (fun _ k => k) ≤ B
  · rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro b _ hb
      exact ite_eq_right_iff.2 fun h => absurd (Subtype.ext h) hb
    · simp
  · rw [Finset.sum_eq_zero]
    · refine (coeff_eq_zero_of_totalDegree_lt ?_).symm
      refine lt_of_le_of_lt hf ?_
      push Not at hm
      exact hm
    · intro b _
      exact ite_eq_right_iff.2 fun h => absurd (h ▸ b.2) hm

end Mon

section LinearAlgebra

variable {α T : Type*} [Fintype α] [Fintype T] {L : Type*} [Field L]

/-- Duality: if every vector orthogonal to `S₁` is orthogonal to `S₂`, then `S₂ ≤ S₁`. -/
theorem le_of_forall_dotProduct_eq_zero {S₁ S₂ : Submodule L (α → L)}
    (h : ∀ v : α → L, (∀ s ∈ S₁, v ⬝ᵥ s = 0) → ∀ s ∈ S₂, v ⬝ᵥ s = 0) : S₂ ≤ S₁ := by
  classical
  intro w hw
  by_contra hw1
  obtain ⟨φ, hφ, hφS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hw1 inferInstance
  have hdot : ∀ u : α → L, φ u = (fun a => φ fun j => if a = j then 1 else 0) ⬝ᵥ u := fun u => by
    rw [LinearMap.pi_apply_eq_sum_univ φ u]
    simp [dotProduct, mul_comm]
  refine hφ ?_
  rw [hdot]
  refine h _ (fun s hs => ?_) w hw
  rw [← hdot]
  exact (Submodule.mem_bot L).1 (hφS ▸ Submodule.mem_map_of_mem hs)

/-- If `S₁ ≤ S₂` and `S₂` is not larger, they are equal. -/
theorem forall_dotProduct_eq_zero_of_finrank_le {S₁ S₂ : Submodule L (α → L)} (h : S₁ ≤ S₂)
    (hrank : finrank L S₂ ≤ finrank L S₁) (v : α → L) (hv : ∀ s ∈ S₁, v ⬝ᵥ s = 0) :
    ∀ s ∈ S₂, v ⬝ᵥ s = 0 := by
  rw [Submodule.eq_of_le_of_finrank_le h hrank] at hv
  exact hv

/-- A matrix of rank `ρ` has an invertible `ρ × ρ` submatrix. -/
theorem exists_isUnit_submatrix {α T : Type} [Fintype α] [Finite T] (A : Matrix T α L) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (r : κ → T) (c : κ → α),
      Fintype.card κ = A.rank ∧ IsUnit (A.submatrix r c) := by
  classical
  have := Fintype.ofFinite T
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' L A.row
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  let B : Matrix κ α L := A.submatrix a id
  have hBrow : B.row = A.row ∘ a := rfl
  have hrB : B.rank = Fintype.card κ := by
    refine LinearIndependent.rank_matrix ?_
    rwa [hBrow]
  have hrBA : B.rank = A.rank := by
    rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row, hBrow, hspan]
  obtain ⟨κ', c, hc, hcspan, hcli⟩ := exists_linearIndependent' L B.col
  have : Finite κ' := Finite.of_injective c hc
  have : Fintype κ' := Fintype.ofFinite κ'
  let C : Matrix κ κ' L := B.submatrix id c
  have hCcol : C.col = B.col ∘ c := rfl
  have hrC : C.rank = Fintype.card κ' := by
    rw [← Matrix.rank_transpose]
    refine LinearIndependent.rank_matrix ?_
    rw [Matrix.row_transpose, hCcol]
    exact hcli
  have hrCB : C.rank = B.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols, hCcol, hcspan]
  have hcard : Fintype.card κ' = Fintype.card κ := by
    rw [← hrC, hrCB, hrB]
  let e : κ' ≃ κ := Fintype.equivOfCardEq hcard
  refine ⟨κ, inferInstance, inferInstance, a, c ∘ e.symm, by rw [← hrB, hrBA], ?_⟩
  rw [← Matrix.linearIndependent_cols_iff_isUnit]
  have hcols : (A.submatrix a (c ∘ e.symm)).col = C.col ∘ e.symm := rfl
  rw [hcols, hCcol]
  have := hcli.comp e.symm e.symm.injective
  convert this using 1

end LinearAlgebra

theorem card_le_rank_of_isUnit_submatrix {α T κ : Type*} [Fintype α] [Finite T] [Fintype κ]
    [DecidableEq κ] {L : Type*} [Field L] (A : Matrix T α L) (r : κ → T) (c : κ → α)
    (h : IsUnit (A.submatrix r c)) : Fintype.card κ ≤ A.rank := by
  have := Fintype.ofFinite T
  have := Matrix.rank_submatrix_le A r c
  rwa [Matrix.rank_of_isUnit _ h] at this

/-- The rank of a matrix does not change under a homomorphism of fields: an invertible submatrix
stays invertible, and conversely. -/
theorem Matrix.rank_map_ringHom {α T : Type} [Fintype α] [Finite T] {L L' : Type*} [Field L]
    [Field L'] (A : Matrix T α L) (ψ : L →+* L') : (A.map ψ).rank = A.rank := by
  have hdet : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (r : κ → T) (c : κ → α),
      IsUnit ((A.map ψ).submatrix r c) ↔ IsUnit (A.submatrix r c) := by
    intro κ _ _ r c
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, Matrix.submatrix_map,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero, isUnit_iff_ne_zero,
      map_ne_zero]
  refine le_antisymm ?_ ?_
  · obtain ⟨κ, _, _, r, c, hcard, hu⟩ := exists_isUnit_submatrix (A.map ψ)
    rw [← hcard]
    exact card_le_rank_of_isUnit_submatrix A r c ((hdet r c).1 hu)
  · obtain ⟨κ, _, _, r, c, hcard, hu⟩ := exists_isUnit_submatrix A
    rw [← hcard]
    exact card_le_rank_of_isUnit_submatrix (A.map ψ) r c ((hdet r c).2 hu)
