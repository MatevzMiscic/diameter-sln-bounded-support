import DiameterSLn.External.Halasi.RootGroup
import DiameterSLn.External.Halasi.Gauss
import DiameterSLn.External.Halasi.Seed.Choose

/-!
# Halasi seed, `q = 4`: a root element `1 + c N_s`, `c ∉ F_2`, by explicit words

`F` a field with `4` elements (`2 = 0`), `|n| ≥ 3`, `A` a symmetric generating set of `SL_n(F)`
containing the transvection `s = 1 + u fᵀ`. Then `1 + c N_s ∈ A ^ ℓ` for some `c ∉ {0, 1}`, with
`ℓ = 18 (2 (|n|² + 1)⁵ + 1)` (`seed_card_four`).

## Proof

* `F = {0, 1, ω, ω + 1}` with `ω² + ω + 1 = 0` (`exists_omega`).
* Span lemma (instance (V), for conjugates of `s`: `exists_conjSet_prod_ne_zero_conj`), degree 3:
  a conjugate `r = 1 + u_r f_rᵀ ∈ C_{(N²+1)³}` of `s` with `x = tr(N_r N_s) = ω`.
* Degree 5: a conjugate `a = 1 + u_a f_aᵀ ∈ C_{(N²+1)⁵}` of `s` with `y = tr(N_a N_s) = ω`, `z =
  tr(N_a N_r) ≠ 0` and `d ≠ 0`, `d` the determinant of the pairing matrix. Realisability:
  `exists_vec_invariants` of `External/Halasi/Seed/Choose.lean` (prescribed pairings of a new
  transvection with `s` and `r`) and `exists_conj_of_isTransvection`.
* Gauge: rescaling `u_r, f_r, u_a, f_a`, the pairing matrix `G i j = f_i(u_j)` becomes
  `!![0, 1, p; ω, 0, 1; a, z, 0]` with `p a = ω`, `a + p ω z = d ≠ 0`.
* `E = [u | u_r | u_a]`, `P` with rows `f, f_r, f_a`, `G = P E` invertible, and
  `Ψ M = 1 + E (M - 1) G⁻¹ P` is multiplicative on `3 × 3` matrices (`blockHom3`), with
  `Ψ (1 + e_k (row k of G)) = 1 + u_k f_kᵀ`.
* In the `3 × 3` model the identity `word(s, r, a) = 1 + ω² N_s` is checked by `decide` over a
  concrete copy `Q4` of `F_4` (`words_q4`, six gauge classes, words of length 17, 18, 17 for
  `z = 1, ω, ω²`), and transported to `F` along `ev : Q4 → F` (`ev_add`, `ev_mul`).

The equivariant span-lemma instance is proved here (no `Seed/Gauge` dependency); the realisability
lemma is taken from `Seed/Choose`.
-/

open Matrix Matrix.SpecialLinearGroup Module
open scoped Pointwise

set_option linter.unusedSectionVars false

namespace Cited.Halasi

namespace SeedQ4

/-! ### A concrete copy of `F_4` -/

/-- `F_4 = {0, 1, ω, ω + 1}`: `o = 0`, `i = 1`, `w = ω`, `v = ω² = ω + 1`. -/
inductive Q4 | o | i | w | v
  deriving DecidableEq

namespace Q4

/-- Addition in `F_4`. -/
def qadd : Q4 → Q4 → Q4
  | o, q => q
  | q, o => q
  | i, i => o
  | i, w => v
  | i, v => w
  | w, i => v
  | w, w => o
  | w, v => i
  | v, i => w
  | v, w => i
  | v, v => o

/-- Multiplication in `F_4`. -/
def qmul : Q4 → Q4 → Q4
  | o, _ => o
  | _, o => o
  | i, q => q
  | q, i => q
  | w, w => v
  | w, v => i
  | v, w => i
  | v, v => w

end Q4

open Q4

/-- `3 × 3` matrices over `Q4`. -/
structure M3 where
  (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Q4)
  deriving DecidableEq

/-- Matrix product over `Q4`. -/
def mm (A B : M3) : M3 where
  a00 := qadd (qadd (qmul A.a00 B.a00) (qmul A.a01 B.a10)) (qmul A.a02 B.a20)
  a01 := qadd (qadd (qmul A.a00 B.a01) (qmul A.a01 B.a11)) (qmul A.a02 B.a21)
  a02 := qadd (qadd (qmul A.a00 B.a02) (qmul A.a01 B.a12)) (qmul A.a02 B.a22)
  a10 := qadd (qadd (qmul A.a10 B.a00) (qmul A.a11 B.a10)) (qmul A.a12 B.a20)
  a11 := qadd (qadd (qmul A.a10 B.a01) (qmul A.a11 B.a11)) (qmul A.a12 B.a21)
  a12 := qadd (qadd (qmul A.a10 B.a02) (qmul A.a11 B.a12)) (qmul A.a12 B.a22)
  a20 := qadd (qadd (qmul A.a20 B.a00) (qmul A.a21 B.a10)) (qmul A.a22 B.a20)
  a21 := qadd (qadd (qmul A.a20 B.a01) (qmul A.a21 B.a11)) (qmul A.a22 B.a21)
  a22 := qadd (qadd (qmul A.a20 B.a02) (qmul A.a21 B.a12)) (qmul A.a22 B.a22)

/-- The identity matrix over `Q4`. -/
def I3 : M3 := ⟨i, o, o, o, i, o, o, o, i⟩

/-- The gauge pairing matrix `G = !![0, 1, p; ω, 0, 1; a, z, 0]`, `G i j = f_i(u_j)`. -/
def gaugeQ (p z a : Q4) : M3 := ⟨o, i, p, w, o, i, a, z, o⟩

/-- The three transvections `1 + e_k (row k of G)` in the gauge. -/
def gen (p z a : Q4) : Fin 3 → M3
  | 0 => ⟨i, i, p, o, i, o, o, o, i⟩
  | 1 => ⟨i, o, o, w, i, i, o, o, i⟩
  | 2 => ⟨i, o, o, o, i, o, a, z, i⟩

/-- The words (letters `0 = s`, `1 = r`, `2 = a`, product left to right):
`rasrasarsrasarsar` (`z = 1`), `rasrsrasarasasrsar` (`z = ω`), `rsarasasrsasarasr` (`z = ω²`). -/
def wordOf : Q4 → List (Fin 3)
  | i => [1, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 1]
  | w => [1, 2, 0, 1, 0, 1, 2, 0, 2, 1, 2, 0, 2, 0, 1, 0, 2, 1]
  | _ => [1, 0, 2, 1, 2, 0, 2, 0, 1, 0, 2, 0, 2, 1, 2, 0, 1]

/-- Product of a word over `Q4`. -/
def prodQ (g : Fin 3 → M3) : List (Fin 3) → M3
  | [] => I3
  | k :: l => mm (g k) (prodQ g l)

/-- The target `1 + ω² N_s` in the gauge. -/
def targetQ (p : Q4) : M3 := ⟨i, v, qmul v p, o, i, o, o, o, i⟩

theorem wordOf_length (z : Q4) : (wordOf z).length ≤ 18 := by
  cases z <;> decide

/-- **The six word identities over `F_4`** (`decide`). -/
theorem words_q4 : ∀ p z a : Q4, z ≠ o → a ≠ o → qmul p a = w →
    qadd a (qmul (qmul p w) z) ≠ o → prodQ (gen p z a) (wordOf z) = targetQ p := by
  intro p z a; cases p <;> cases z <;> cases a <;> decide

/-! ### Transport to `F` -/

variable {F : Type*} [Field F]

/-- `Q4 → F`, `w ↦ ω`. -/
def ev (ω : F) : Q4 → F
  | o => 0
  | i => 1
  | w => ω
  | v => ω + 1

@[simp] theorem ev_o (ω : F) : ev ω o = 0 := rfl
@[simp] theorem ev_i (ω : F) : ev ω i = 1 := rfl
@[simp] theorem ev_w (ω : F) : ev ω w = ω := rfl

section Ev

variable {ω : F} (h2 : (2 : F) = 0) (hω : ω ^ 2 + ω + 1 = 0)
include h2 hω

theorem ev_add (p q : Q4) : ev ω (qadd p q) = ev ω p + ev ω q := by
  cases p <;> cases q <;> simp only [qadd, ev] <;> grind

theorem ev_mul (p q : Q4) : ev ω (qmul p q) = ev ω p * ev ω q := by
  cases p <;> cases q <;> simp only [qmul, ev] <;> grind

theorem ev_injective : Function.Injective (ev ω) := by
  intro p q h
  cases p <;> cases q <;> simp only [ev] at h <;> first | rfl | grind

/-- A `Q4`-matrix as a matrix over `F`. -/
def toMat (ω : F) (A : M3) : Matrix (Fin 3) (Fin 3) F :=
  !![ev ω A.a00, ev ω A.a01, ev ω A.a02; ev ω A.a10, ev ω A.a11, ev ω A.a12;
    ev ω A.a20, ev ω A.a21, ev ω A.a22]

omit h2 hω in
theorem toMat_I3 : toMat ω I3 = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> rfl

theorem toMat_mm (A B : M3) : toMat ω (mm A B) = toMat ω A * toMat ω B := by
  simp only [toMat, mm, ev_add h2 hω, ev_mul h2 hω, mul_fin_three]

theorem toMat_prodQ (g : Fin 3 → M3) (l : List (Fin 3)) :
    toMat ω (prodQ g l) = (l.map fun k => toMat ω (g k)).prod := by
  induction l with
  | nil => exact toMat_I3
  | cons k l ih => rw [prodQ, toMat_mm h2 hω, ih, List.map_cons, List.prod_cons]

end Ev

/-! ### `F` has four elements -/

theorem exists_omega [Finite F] (h2 : (2 : F) = 0) (hq : Nat.card F = 4) :
    ∃ ω : F, ω ^ 2 + ω + 1 = 0 ∧ ∀ x : F, x = 0 ∨ x = 1 ∨ x = ω ∨ x = ω + 1 := by
  classical
  cases nonempty_fintype F
  have hc : Fintype.card F = 4 := by rw [← Nat.card_eq_fintype_card]; exact hq
  have hpow : ∀ x : F, x ^ 4 = x := fun x => by rw [← hc]; exact FiniteField.pow_card x
  obtain ⟨ω, hω0, hω1⟩ : ∃ ω : F, ω ≠ 0 ∧ ω ≠ 1 := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset F) ⊆ {0, 1} := fun x _ => by
      by_cases hx : x = 0
      · simp [hx]
      · simp [h x hx]
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_univ, hc] at h1
    have h2' : ({0, 1} : Finset F).card ≤ 2 := Finset.card_le_two
    omega
  have hω : ω ^ 2 + ω + 1 = 0 := by
    have h4 : ω * (ω + 1) * (ω ^ 2 + ω + 1) = 0 := by
      linear_combination hpow ω + (ω ^ 3 + ω ^ 2 + ω) * h2
    rcases mul_eq_zero.1 h4 with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h hω0
      · exact absurd (by linear_combination h - h2) hω1
    · exact h
  refine ⟨ω, hω, fun x => ?_⟩
  have h4 : x * (x + 1) * ((x + ω) * (x + ω + 1)) = 0 := by
    linear_combination hpow x + (x ^ 3 + ω * x ^ 3 + ω * x ^ 2) * h2 + (x ^ 2 + x) * hω
  rcases mul_eq_zero.1 h4 with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by linear_combination h - h2))
  · rcases mul_eq_zero.1 h with h | h
    · exact Or.inr (Or.inr (Or.inl (by linear_combination h - ω * h2)))
    · exact Or.inr (Or.inr (Or.inr (by linear_combination h - (ω + 1) * h2)))

theorem exists_ev {ω : F} (hall : ∀ x : F, x = 0 ∨ x = 1 ∨ x = ω ∨ x = ω + 1) (x : F) :
    ∃ q, ev ω q = x := by
  rcases hall x with h | h | h | h
  · exact ⟨o, h.symm⟩
  · exact ⟨i, h.symm⟩
  · exact ⟨w, h.symm⟩
  · exact ⟨v, h.symm⟩

/-! ### The block map `M ↦ 1 + E (M - 1) Q` for `3 × 3` matrices -/

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `M ↦ 1 + E (M - 1) Q`, multiplicative when `Q E = 1`. -/
def blockHom3 (E : Matrix n (Fin 3) F) (Q : Matrix (Fin 3) n F) (hQE : Q * E = 1) :
    Matrix (Fin 3) (Fin 3) F →* Matrix n n F where
  toFun M := 1 + E * (M - 1) * Q
  map_one' := by simp
  map_mul' M M' := by
    have h : E * (M - 1) * Q * (E * (M' - 1) * Q) = E * ((M - 1) * (M' - 1)) * Q := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q E, hQE, Matrix.one_mul]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, h]
    have : M * M' - 1 = (M - 1) + (M' - 1) + (M - 1) * (M' - 1) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
    rw [this, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul]
    abel

theorem blockHom3_apply (E : Matrix n (Fin 3) F) (Q : Matrix (Fin 3) n F) (hQE : Q * E = 1)
    (M : Matrix (Fin 3) (Fin 3) F) : blockHom3 E Q hQE M = 1 + E * (M - 1) * Q := rfl

omit [Fintype n] [DecidableEq n] in
theorem mul_single_mul (E : Matrix n (Fin 3) F) (P : Matrix (Fin 3) n F) (k : Fin 3) (c : F) :
    E * Matrix.single k k c * P = c • vecMulVec (fun a => E a k) (P k) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.single_apply, vecMulVec_apply, Matrix.smul_apply,
    smul_eq_mul, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_mul]
  rw [Finset.sum_eq_single k, Finset.sum_eq_single k]
  · simp only [and_self, ite_true]; ring
  · intro j _ hj; simp [Ne.symm hj]
  · simp
  · intro j _ hj; exact Finset.sum_eq_zero fun x _ => by simp [Ne.symm hj]
  · simp

/-! ### Linear forms -/

omit [DecidableEq n] in
theorem linForm_vecMulVec (p q v χ : n → F) :
    linForm (vecMulVec p q) (vecMulVec v χ) = (p ⬝ᵥ v) * (χ ⬝ᵥ q) := by
  simp only [linForm, vecMulVec_apply, dotProduct, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

omit [DecidableEq n] in
theorem linForm_add_smul (b c : F) (W W' N : Matrix n n F) :
    linForm (b • W + c • W') N = b * linForm W N + c * linForm W' N := by
  simp only [linForm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

omit [DecidableEq n] in
theorem linForm_vecMulVec_eq_trace (p q : n → F) (N : Matrix n n F) :
    linForm (vecMulVec p q) N = trace (N * vecMulVec q p) := by
  rw [trace_mul_eq_linForm, transpose_vecMulVec]

/-- The affine form `N ↦ c + β_W(N)`. -/
def affL (W : Matrix n n F) (c : F) : Option (n × n) → F :=
  fun o => Option.elim o c fun p => W p.1 p.2

omit [DecidableEq n] in
theorem affForm_affL (W : Matrix n n F) (c : F) (N : Matrix n n F) :
    affForm (affL W c) N = c + linForm W N := by
  simp [affForm, affL, Fintype.sum_option, Fintype.sum_prod_type, ext1, linForm]

/-- Instance (V) of Lemma 10.1 for conjugates of `s`, general product form. -/
theorem exists_conjSet_prod_ne_zero_conj {X : Set (SpecialLinearGroup n F)}
    (hX : Submonoid.closure X = ⊤) (s : SpecialLinearGroup n F) {d : ℕ}
    (ℓ : Fin d → Option (n × n) → F) {g x : SpecialLinearGroup n F} (hx : x ∈ X)
    (h : ∏ i, affForm (ℓ i) (NmatConj s (g * x * g⁻¹)) ≠ 0) :
    ∃ c ∈ conjSet X ((Fintype.card n * Fintype.card n + 1) ^ d),
      ∏ i, affForm (ℓ i) (NmatConj s c) ≠ 0 := by
  have hθ : ∀ g c : SpecialLinearGroup n F, veronese d (NmatConj s (g * c * g⁻¹)) =
      veroneseLin d (g : Matrix n n F) ((g⁻¹ : SpecialLinearGroup n F) : Matrix n n F)
        (veronese d (NmatConj s c)) := by
    intro g c
    rw [NmatConj_conj, ← Matrix.mul_assoc, veronese_conj]
  obtain ⟨c, hc, hne⟩ := exists_conjSet_ne_zero (k₀ := F) hX
    (fun g : SpecialLinearGroup n F => veroneseLin d (g : Matrix n n F)
      ((g⁻¹ : SpecialLinearGroup n F) : Matrix n n F))
    (fun c => veronese d (NmatConj s c)) hθ (prodFunctional ℓ) hx
    (by rwa [prodFunctional_veronese])
  rw [finrank_veronese] at hc
  exact ⟨c, hc, by rwa [prodFunctional_veronese] at hne⟩

/-! ### Lists -/

theorem list_prod_mem_pow {G : Type*} [Monoid G] {S : Set G} {ι : Type*} (g : ι → G)
    (hg : ∀ k, g k ∈ S) (l : List ι) : (l.map g).prod ∈ S ^ l.length := by
  induction l with
  | nil => simp
  | cons k l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact Set.mul_mem_mul (hg k) ih

theorem coe_list_prod {ι : Type*} (g : ι → SpecialLinearGroup n F) (l : List ι) :
    (((l.map g).prod : SpecialLinearGroup n F) : Matrix n n F) =
      (l.map fun k => (g k : Matrix n n F)).prod := by
  induction l with
  | nil => simp
  | cons k l ih => rw [List.map_cons, List.prod_cons, coe_mul, ih, List.map_cons, List.prod_cons]

/-! ### Gauge matrices over `F` -/

section GaugeF

variable {F : Type*} [Field F] {ω : F}

theorem toMat_gen (p z a : Q4) (k : Fin 3) :
    toMat ω (gen p z a k) = 1 + Matrix.single k k 1 * toMat ω (gaugeQ p z a) := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [toMat, gen, gaugeQ, ev, Matrix.mul_apply, Matrix.single_apply]

theorem toMat_targetQ (h2 : (2 : F) = 0) (hω : ω ^ 2 + ω + 1 = 0) (p z a : Q4) :
    toMat ω (targetQ p) = 1 + Matrix.single 0 0 (ω + 1) * toMat ω (gaugeQ p z a) := by
  simp only [toMat, targetQ, ev_mul h2 hω]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [gaugeQ, ev, Matrix.mul_apply, Matrix.single_apply]

theorem det_toMat_gaugeQ (p z a : Q4) :
    (toMat ω (gaugeQ p z a)).det = ev ω a + ev ω p * ω * ev ω z := by
  simp [Matrix.det_fin_three, toMat, gaugeQ, ev]

end GaugeF

end SeedQ4

open SeedQ4

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

/-- **The seed for `q = 4`**. `F` a field with `4` elements, `|n| ≥ 3`, `A` a symmetric generating
set of `SL_n(F)` containing the transvection `s = 1 + u fᵀ`. Then `1 + c N_s ∈ A ^ (18 (2
(|n|² + 1)⁵ + 1))` for some `c ∉ {0, 1}` (in fact `c = ω²`). -/
theorem seed_card_four [Finite F] (h2 : (2 : F) = 0) (hq : Nat.card F = 4)
    (hn : 3 ≤ Fintype.card n) {A : Set (SpecialLinearGroup n F)} (hA : IsSymmGen A)
    {u f : n → F} (hfu : f ⬝ᵥ u = 0) (hu : u ≠ 0) (hf : f ≠ 0) (hsA : tvmSL hfu 1 ∈ A) :
    ∃ c ∈ rootSet A hfu (18 * (2 * (Fintype.card n * Fintype.card n + 1) ^ 5 + 1)),
      c ≠ 0 ∧ c ≠ 1 := by
  classical
  obtain ⟨ω, hω, hall⟩ := exists_omega h2 hq
  have hω0 : ω ≠ 0 := fun h => one_ne_zero (α := F) (by linear_combination hω - (ω + 1) * h)
  have hω1 : ω + 1 ≠ 0 := fun h => one_ne_zero (α := F) (by linear_combination hω - ω * h)
  have pin : ∀ x : F, (0 + x) * (1 + x) * (ω + 1 + x) ≠ 0 → x = ω := by
    intro x hx
    rcases hall x with h | h | h | h
    · subst h; simp at hx
    · exfalso; apply hx; rw [h, show (1 : F) + 1 = 0 by linear_combination h2]; simp
    · exact h
    · exfalso; apply hx
      rw [h, show ω + 1 + (ω + 1) = 0 by linear_combination (ω + 1) * h2]; simp
  set s := tvmSL hfu 1 with hsdef
  have hX : Submonoid.closure A = ⊤ := submonoid_closure_eq_top hA.inv_eq hA.closure_eq
  have hs : s.IsTransvection :=
    (isTransvection_iff _).2 ⟨u, f, hu, hf, hfu, by rw [hsdef, tvmSL_coe, one_smul]⟩
  have hNs : Nmat s = vecMulVec u f := Nmat_tvmSL hfu
  -- the conjugates of `s` as `1 + u' f'ᵀ`
  have hconj : ∀ c : SpecialLinearGroup n F, NmatConj s c ≠ 0 → ∃ u' f' : n → F,
      u' ≠ 0 ∧ f' ≠ 0 ∧ f' ⬝ᵥ u' = 0 ∧ (c : Matrix n n F) = 1 + vecMulVec u' f' ∧
      NmatConj s c = vecMulVec u' f' := by
    intro c hc
    obtain ⟨⟨h, rfl⟩, hN⟩ := NmatConj_of_ne_zero hc
    obtain ⟨u', f', hu', hf', hfu', hcv⟩ :=
      (isTransvection_iff _).1 (isTransvection_conj h s hs)
    exact ⟨u', f', hu', hf', hfu', hcv, by rw [hN, Nmat, hcv, add_sub_cancel_left]⟩
  set N := Fintype.card n * Fintype.card n + 1 with hNdef
  /- Step 1: `r` with `tr(N_r N_s) = ω`. -/
  set Wy : Matrix n n F := vecMulVec f u with hWy
  obtain ⟨g0, hg0⟩ := exists_conj_trace_eq hn hfu hu hf ω
  set ℓr : Fin 3 → Option (n × n) → F := ![affL Wy 0, affL Wy 1, affL Wy (ω + 1)] with hℓr
  have hprod3 : ∀ M, ∏ i, affForm (ℓr i) M =
      (0 + linForm Wy M) * (1 + linForm Wy M) * (ω + 1 + linForm Wy M) := by
    intro M; simp [hℓr, Fin.prod_univ_three, affForm_affL]
  have hω3 : (0 + ω) * (1 + ω) * (ω + 1 + ω) ≠ 0 := by
    rw [show ω + 1 + ω = 1 by linear_combination ω * h2, zero_add, mul_one, add_comm]
    exact mul_ne_zero hω0 hω1
  obtain ⟨r, hrC, hr⟩ := exists_conjSet_prod_ne_zero_conj hX s ℓr hsA (g := g0) (by
    rw [hprod3, NmatConj_conj_self, Nmat_conj, hNs, hWy, linForm_vecMulVec_eq_trace]
    have : trace ((g0 : Matrix n n F) * (vecMulVec u f *
        ((g0⁻¹ : SpecialLinearGroup n F) : Matrix n n F)) * vecMulVec u f) = ω := by
      rw [← hg0]; simp only [Matrix.mul_assoc]
    rw [this]; exact hω3)
  rw [hprod3] at hr
  have hr0 : NmatConj s r ≠ 0 := by
    intro h0; rw [h0] at hr; simp [linForm] at hr
  obtain ⟨ur, fr, -, -, hfrur, hrv, hNr⟩ := hconj r hr0
  rw [hNr, hWy, linForm_vecMulVec] at hr
  have hx := pin _ hr
  set β := f ⬝ᵥ ur with hβdef
  set α := fr ⬝ᵥ u with hαdef
  have hβ0 : β ≠ 0 := fun h => hω0 (by rw [← hx, h, zero_mul])
  have hα0 : α ≠ 0 := fun h => hω0 (by rw [← hx, h, mul_zero])
  /- Step 2: `a` with `tr(N_a N_s) = ω`, `tr(N_a N_r) ≠ 0`, `d ≠ 0`. -/
  obtain ⟨p₂, hp₂, hp₂'⟩ : ∃ p₂ : F, p₂ ≠ 0 ∧ β * p₂ + α * ω ≠ 0 := by
    by_cases hb : β + α * ω = 0
    · refine ⟨ω, hω0, fun h => hα0 ?_⟩
      linear_combination h - ω * hb + α * hω - α * ω * h2
    · exact ⟨1, one_ne_zero, by rwa [mul_one]⟩
  obtain ⟨v, χ, hχv, hfv, hfrv, hχu, hχur⟩ := exists_vec_invariants hn hfu hfrur hα0 hβ0 ω p₂ 1 1
  have hτ : (tvmSL hχv 1).IsTransvection := by
    refine (isTransvection_iff _).2 ⟨v, χ, fun h => hω0 ?_, fun h => one_ne_zero (α := F) ?_, hχv,
      by rw [tvmSL_coe, one_smul]⟩
    · rw [← hfv, h, dotProduct_zero]
    · rw [← hχu, h, zero_dotProduct]
  obtain ⟨g1, hg1⟩ := exists_conj_of_isTransvection hn hs hτ
  set Wz : Matrix n n F := vecMulVec fr ur with hWz
  set Wd : Matrix n n F := β • vecMulVec fr u + α • vecMulVec f ur with hWd
  set ℓa : Fin 5 → Option (n × n) → F :=
    ![affL Wy 0, affL Wy 1, affL Wy (ω + 1), affL Wz 0, affL Wd 0] with hℓa
  have hprod5 : ∀ M, ∏ i, affForm (ℓa i) M =
      (0 + linForm Wy M) * (1 + linForm Wy M) * (ω + 1 + linForm Wy M) *
        (0 + linForm Wz M) * (0 + linForm Wd M) := by
    intro M; simp [hℓa, Fin.prod_univ_five, affForm_affL]
  have hdform : ∀ p q : n → F, linForm Wd (vecMulVec p q) =
      β * ((fr ⬝ᵥ p) * (q ⬝ᵥ u)) + α * ((f ⬝ᵥ p) * (q ⬝ᵥ ur)) := by
    intro p q; rw [hWd, linForm_add_smul, linForm_vecMulVec, linForm_vecMulVec]
  obtain ⟨a, haC, ha⟩ := exists_conjSet_prod_ne_zero_conj hX s ℓa hsA (g := g1) (by
    rw [hprod5, NmatConj_conj_self, hg1, Nmat_tvmSL, hdform, hWy, hWz, linForm_vecMulVec,
      linForm_vecMulVec, hfv, hχu, hfrv, hχur]
    have := mul_ne_zero (mul_ne_zero hω3 hp₂) hp₂'
    simpa only [mul_one, zero_add] using this)
  rw [hprod5] at ha
  have ha0 : NmatConj s a ≠ 0 := by
    intro h0; rw [h0] at ha; simp [linForm] at ha
  obtain ⟨ua, fa, -, -, hfaua, hav, hNa⟩ := hconj a ha0
  rw [hNa, hdform, hWy, hWz, linForm_vecMulVec, linForm_vecMulVec] at ha
  obtain ⟨h4, hd⟩ := mul_ne_zero_iff.1 ha
  obtain ⟨hy3, hz⟩ := mul_ne_zero_iff.1 h4
  have hy := pin _ hy3
  rw [zero_add] at hz hd
  have hfrua : fr ⬝ᵥ ua ≠ 0 := left_ne_zero_of_mul hz
  have hfaur : fa ⬝ᵥ ur ≠ 0 := right_ne_zero_of_mul hz
  have hfau : fa ⬝ᵥ u ≠ 0 := fun h => hω0 (by rw [← hy, h, mul_zero])
  /- Step 3: the gauge. -/
  set γ := β * (fr ⬝ᵥ ua) with hγ
  have hγ0 : γ ≠ 0 := mul_ne_zero hβ0 hfrua
  set U : Fin 3 → n → F := ![u, β⁻¹ • ur, γ⁻¹ • ua] with hU
  set Fv : Fin 3 → n → F := ![f, β • fr, γ • fa] with hFv
  set E : Matrix n (Fin 3) F := Matrix.of fun k j => U j k with hE
  set P : Matrix (Fin 3) n F := Matrix.of fun i k => Fv i k with hP
  have hPE : ∀ i j, (P * E) i j = Fv i ⬝ᵥ U j := fun i j => by
    simp [hP, hE, Matrix.mul_apply, dotProduct]
  obtain ⟨qp, hqp⟩ := exists_ev hall (γ⁻¹ * (f ⬝ᵥ ua))
  obtain ⟨qz, hqz⟩ := exists_ev hall ((fr ⬝ᵥ ua) * (fa ⬝ᵥ ur))
  obtain ⟨qa, hqa⟩ := exists_ev hall (γ * (fa ⬝ᵥ u))
  set G := toMat ω (gaugeQ qp qz qa) with hGdef
  have hγ' : β * (fr ⬝ᵥ ua) = γ := rfl
  have hz' : β⁻¹ * (γ * (fa ⬝ᵥ ur)) = (fr ⬝ᵥ ua) * (fa ⬝ᵥ ur) := by
    rw [hγ]; field_simp
  have hG : P * E = G := by
    ext i j
    rw [hPE]
    fin_cases i <;> fin_cases j <;>
      simp [hU, hFv, hGdef, toMat, gaugeQ, hqp, hqz, hqa, dotProduct_smul, smul_dotProduct,
        hfu, hfrur, hfaua, ← hβdef, ← hαdef, inv_mul_cancel₀ hβ0, inv_mul_cancel₀ hγ0, hx, hγ',
        hz']
  /- Step 4: the word identity over `F_4`. -/
  have hqz0 : qz ≠ Q4.o := by rintro rfl; exact hz (by rw [← hqz]; rfl)
  have hqa0 : qa ≠ Q4.o := by
    rintro rfl; exact mul_ne_zero hγ0 hfau (by rw [← hqa]; rfl)
  have hpa : Q4.qmul qp qa = Q4.w := by
    apply ev_injective h2 hω
    rw [ev_mul h2 hω, hqp, hqa, ev_w, ← hy]
    field_simp
  have hdet : G.det = ev ω qa + ev ω qp * ω * ev ω qz := det_toMat_gaugeQ qp qz qa
  have hdet' : ev ω qa + ev ω qp * ω * ev ω qz =
      β * ((fr ⬝ᵥ ua) * (fa ⬝ᵥ u)) + α * ((f ⬝ᵥ ua) * (fa ⬝ᵥ ur)) := by
    rw [hqa, hqp, hqz, ← hx, hγ]
    field_simp
  have hd' : Q4.qadd qa (Q4.qmul (Q4.qmul qp Q4.w) qz) ≠ Q4.o := by
    have he : ev ω (Q4.qadd qa (Q4.qmul (Q4.qmul qp Q4.w) qz)) =
        ev ω qa + ev ω qp * ω * ev ω qz := by
      rw [ev_add h2 hω, ev_mul h2 hω, ev_mul h2 hω, ev_w]
    intro h
    apply hd
    rw [← hdet', ← he, h, ev_o]
  have hword := words_q4 qp qz qa hqz0 hqa0 hpa hd'
  /- Step 5: the block map. -/
  have hGu : IsUnit G.det := by
    rw [hdet, hdet']; exact isUnit_iff_ne_zero.2 hd
  have hQE : (G⁻¹ * P) * E = 1 := by
    rw [Matrix.mul_assoc, hG, Matrix.nonsing_inv_mul G hGu]
  set Ψ := blockHom3 E (G⁻¹ * P) hQE with hΨ
  have hΨk : ∀ (k : Fin 3) (c : F), Ψ (1 + Matrix.single k k c * G) =
      1 + c • vecMulVec (U k) (Fv k) := by
    intro k c
    rw [hΨ, blockHom3_apply, add_sub_cancel_left,
      show E * (Matrix.single k k c * G) * (G⁻¹ * P) = E * Matrix.single k k c * (G * G⁻¹) * P
        by simp only [Matrix.mul_assoc],
      Matrix.mul_nonsing_inv G hGu, Matrix.mul_one, mul_single_mul]
    rfl
  set gens : Fin 3 → SpecialLinearGroup n F := ![s, r, a] with hgens
  have hgensΨ : ∀ k, (gens k : Matrix n n F) = Ψ (toMat ω (gen qp qz qa k)) := by
    intro k
    rw [toMat_gen, ← hGdef, hΨk, one_smul]
    fin_cases k
    · simp [hgens, hU, hFv, hsdef, tvmSL_coe]
    · simp only [hgens, hU, hFv]
      simp [hrv, smul_vecMulVec, vecMulVec_smul, smul_smul, mul_inv_cancel₀ hβ0]
    · simp only [hgens, hU, hFv]
      simp [hav, smul_vecMulVec, vecMulVec_smul, smul_smul, mul_inv_cancel₀ hγ0]
  have hprod : ((wordOf qz).map gens).prod = tvmSL hfu (ω + 1) := by
    apply Subtype.ext
    rw [coe_list_prod, List.map_congr_left (fun k _ => hgensΨ k),
      show (wordOf qz).map (fun k => Ψ (toMat ω (gen qp qz qa k))) =
        ((wordOf qz).map (fun k => toMat ω (gen qp qz qa k))).map Ψ by rw [List.map_map]; rfl,
      ← map_list_prod, ← toMat_prodQ h2 hω, hword, toMat_targetQ h2 hω qp qz qa, ← hGdef, hΨk,
      tvmSL_coe]
    rfl
  /- Step 6: lengths. -/
  have hsub : ∀ m, conjSet A m ⊆ A ^ (2 * m + 1) := by
    intro m
    have := conjSet_subset_pow hA.inv_eq m
    rwa [Set.insert_eq_of_mem hA.one_mem] at this
  have hmem : ∀ k, gens k ∈ A ^ (2 * N ^ 5 + 1) := by
    intro k
    apply hsub
    fin_cases k
    · exact self_subset_conjSet A _ hsA
    · exact conjSet_mono A (Nat.pow_le_pow_right (by omega) (by norm_num)) hrC
    · exact haC
  have hlen := list_prod_mem_pow gens hmem (wordOf qz)
  have h18 := Set.pow_subset_pow_right (Set.one_mem_pow (n := 2 * N ^ 5 + 1) hA.one_mem)
    (wordOf_length qz) hlen
  rw [← pow_mul, hprod, mul_comm] at h18
  refine ⟨ω + 1, h18, hω1, fun h => hω0 (by linear_combination h)⟩

end Cited.Halasi
