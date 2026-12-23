import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Diagonal elements `diag(u, u⁻¹, 1, …, 1)` of `SL_n`

Used to bound below the size of subgroups of `SL_n(F̄)` in the proof of Proposition 6.11.
-/

open Matrix Matrix.SpecialLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Field k]

/-- The diagonal vector `(u, u⁻¹, 1, …)` with `u` at `a` and `u⁻¹` at `b`. -/
def diagVec (a b : n) (u : k) : n → k := fun i => if i = a then u else if i = b then u⁻¹ else 1

theorem prod_diagVec {a b : n} (hab : a ≠ b) {u : k} (hu : u ≠ 0) : ∏ i, diagVec a b u i = 1 := by
  rw [Finset.prod_eq_mul a b hab]
  · simp [diagVec, hab.symm, hu]
  · intro c _ hc
    simp [diagVec, hc.1, hc.2]
  · simp
  · simp

/-- The matrix `diag(u, u⁻¹, 1, …, 1)` as an element of `SL_n(k)`. -/
def diagSL {a b : n} (hab : a ≠ b) (u : kˣ) : SpecialLinearGroup n k :=
  ⟨Matrix.diagonal (diagVec a b (u : k)), by
    rw [Matrix.det_diagonal]
    exact prod_diagVec hab u.ne_zero⟩

theorem diagSL_apply_self {a b : n} (hab : a ≠ b) (u : kˣ) : (diagSL hab u).val a a = u := by
  simp [diagSL, diagVec]

theorem diagSL_injective {a b : n} (hab : a ≠ b) :
    Function.Injective (diagSL (k := k) hab) := fun u v h => by
  have := diagSL_apply_self hab u
  rw [h, diagSL_apply_self] at this
  exact Units.ext this.symm

theorem diagSL_val {a b : n} (hab : a ≠ b) (u : kˣ) (i j : n) :
    (diagSL hab u).val i j = if i = j then diagVec a b (u : k) i else 0 := by
  simp [diagSL, Matrix.diagonal_apply]
