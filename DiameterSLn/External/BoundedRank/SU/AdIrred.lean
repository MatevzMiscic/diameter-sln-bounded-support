import DiameterSLn.External.BoundedRank.SU.Field
import DiameterSLn.External.BoundedRank.DimEst.VarDefs
import DiameterSLn.External.BoundedRank.DimEst.AdIrred

/-!
# `(★)` for `SU_n(q)`: `Ad(SU_n(q))`-invariant subspaces of `Mat_n(L)`

Argument. For `u = e_i + a e_j` with `a σ(a) = -1` and `c + σ c = 0`, the Siegel element `siegel σ u
0 c = 1 - c N` (`N = u (σ u)ᵀ`, `N² = 0`) lies in `SU_n(q)`, and `(1 - cN) Z (1 + cN) = Z - c [N, Z]
- c² N Z N`. Two distinct nonzero skew `c` give `[N, Z], N Z N ∈ W`. With `N = E_ii - E_jj - a⁻¹
E_ij + a E_ji`, three values of `a` give `[E_ij, Z] ∈ W` and five values give `E_ij Z E_ij = Z_ji
E_ij ∈ W` (Vandermonde). These are the two conclusions that the proof of
`BDH.scalar_or_traceZero_le` (`External/BoundedRank/DimEst/InvSubspace.lean`) uses, so the same
conclusion follows (`scalar_or_traceZero_le_of_core`, in
`External/BoundedRank/DimEst/AdIrred.lean`).
-/

namespace BDH

open Matrix Matrix.SpecialLinearGroup

section Matrices

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **Vandermonde.** If `∑_{k ≤ d} a_l ^ k M_k ∈ W` for `d + 1` distinct scalars `a_l`, then every
`M_k ∈ W` (`mem_of_poly_mem`; used with `d = 2` for the bracket and `d = 4` for the sandwich).
Valid in every characteristic. -/
theorem mem_of_forall_sum_pow_smul_mem {L : Type} [Field L] {V : Type*} [AddCommGroup V]
    [Module L V] (W : Submodule L V) {d : ℕ} (a : Fin (d + 1) → L) (ha : Function.Injective a)
    (M : Fin (d + 1) → V) (h : ∀ l, ∑ k : Fin (d + 1), a l ^ (k : ℕ) • M k ∈ W) (k : Fin (d + 1)) :
    M k ∈ W := by
  have hdet : IsUnit (vandermonde a).det :=
    isUnit_iff_ne_zero.2 (det_vandermonde_ne_zero_iff.2 ha)
  have hBV : (vandermonde a)⁻¹ * vandermonde a = 1 := nonsing_inv_mul _ hdet
  have hM : M k = ∑ l, (vandermonde a)⁻¹ k l • ∑ k' : Fin (d + 1), a l ^ (k' : ℕ) • M k' := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hc : ∀ k' : Fin (d + 1), ∑ l, ((vandermonde a)⁻¹ k l * a l ^ (k' : ℕ)) • M k' =
        (if k = k' then (1 : L) else 0) • M k' := by
      intro k'
      rw [← Finset.sum_smul]
      congr 1
      have := congrFun (congrFun hBV k) k'
      rw [mul_apply, one_apply] at this
      simpa [vandermonde_apply] using this
    simp_rw [hc]
    simp [ite_smul]
  rw [hM]
  exact W.sum_mem fun l _ => W.smul_mem _ (h l)

variable {k : Type} [Field k] (σ : k →+* k)

omit [Fintype n] in
/-- The Siegel element with `y = 0` is `1 - c u (σ u)ᵀ` (from `siegel_mulVec`). No hypothesis on
`u`. -/
theorem siegel_zero_eq (u : n → k) (c : k) :
    siegel σ u 0 c = 1 - c • vecMulVec u (fun i => σ (u i)) := by
  rw [siegel, rankTwo]
  ext a b
  simp [vecMulVec_apply, Matrix.sub_apply]
  ring

omit [DecidableEq n] in
/-- For isotropic `u`, `N = u (σ u)ᵀ` squares to zero: `N² = herm(u, u) N` up to commuting the
factors of `∑ σ(u_i) u_i`. -/
theorem vecMulVec_mul_self_eq_zero {u : n → k} (hu : herm σ u u = 0) :
    vecMulVec u (fun i => σ (u i)) * vecMulVec u (fun i => σ (u i)) = 0 := by
  ext a b
  simp only [mul_apply, vecMulVec_apply, Matrix.zero_apply]
  have h : ∑ l, u a * σ (u l) * (u l * σ (u b)) = u a * σ (u b) * herm σ u u := by
    rw [herm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h, hu, mul_zero]

omit [Fintype n] in
/-- The matrix `N_a = u (σ u)ᵀ` for `u = e_i + a e_j` with `a σ(a) = -1`: `N_a = E_ii - E_jj +
σ(a) E_ij
+ a E_ji`. -/
theorem vecMulVec_single_add_smul_single {i j : n} (hij : i ≠ j) {a : k} (ha : a * σ a = -1) :
    vecMulVec (Pi.single i 1 + a • Pi.single j 1)
        (fun l => σ ((Pi.single i 1 + a • Pi.single j (1 : k) : n → k) l)) =
      single i i 1 - single j j 1 + σ a • single i j 1 + a • single j i 1 := by
  have hσu : (fun l => σ ((Pi.single i 1 + a • Pi.single j (1 : k) : n → k) l)) =
      Pi.single i 1 + σ a • Pi.single j 1 := by
    funext l
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, map_add, map_mul]
    split_ifs <;> simp
  rw [hσu]
  simp only [add_vecMulVec, vecMulVec_add, smul_vecMulVec, vecMulVec_smul,
    ← single_eq_single_vecMulVec_single]
  match_scalars <;> first | ring1 | linear_combination ha

/-- `e_i + a e_j` is isotropic when `a σ(a) = -1`. -/
theorem herm_single_add_smul_single_self {i j : n} (hij : i ≠ j) {a : k} (ha : a * σ a = -1) :
    herm σ (Pi.single i 1 + a • Pi.single j (1 : k)) (Pi.single i 1 + a • Pi.single j 1) = 0 := by
  herm_simp
  rw [herm_single_right, herm_single_right, herm_single_right, herm_single_right]
  simp [hij, Ne.symm hij]
  linear_combination ha

omit [DecidableEq n] in
/-- **Conjugation by `1 - cN`, `N² = 0`**: `(1 - cN) Z (1 + cN) = Z - c [N, Z] - c² N Z N`, and `1
+ cN` is the inverse of `1 - cN`. -/
theorem one_sub_smul_mul_mul_one_add_smul [DecidableEq n] {L : Type} [Field L]
    {N : Matrix n n L} (hN : N * N = 0) (c : L) (Z : Matrix n n L) :
    (1 - c • N) * (1 + c • N) = 1 ∧
      (1 - c • N) * Z * (1 + c • N) = Z - c • (N * Z - Z * N) - c ^ 2 • (N * Z * N) := by
  have h2 : (c • N) * (c • N) = 0 := by rw [smul_mul_smul_comm, hN, smul_zero]
  constructor
  · simp only [mul_add, sub_mul, one_mul, mul_one, h2]
    abel
  · simp only [sub_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc]
    module

/-- **Bracket and sandwich** (the analogue of `bracket_mem_and_smul_single_mem`). If `N² = 0` and
`W` is stable under conjugation by `1 - cN` for two distinct nonzero `c`, then `[N, Z] ∈ W`
and `N Z N ∈ W` for every `Z ∈ W`. -/
theorem bracket_mem_and_sandwich_mem {L : Type} [Field L] {N : Matrix n n L} (hN : N * N = 0)
    {c₁ c₂ : L} (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0) (h₁₂ : c₁ ≠ c₂) (W : Submodule L (Matrix n n L))
    (hW : ∀ c ∈ ({c₁, c₂} : Set L), ∀ Z ∈ W, (1 - c • N) * Z * (1 + c • N) ∈ W)
    {Z : Matrix n n L} (hZ : Z ∈ W) :
    N * Z - Z * N ∈ W ∧ N * Z * N ∈ W := by
  set C := N * Z - Z * N with hC
  set D := N * Z * N with hD
  have hmem : ∀ c ∈ ({c₁, c₂} : Set L), c ≠ 0 → C + c • D ∈ W := by
    intro c hc hc0
    have h := W.sub_mem (hW c hc Z hZ) hZ
    rw [(one_sub_smul_mul_mul_one_add_smul hN c Z).2] at h
    have e : Z - c • C - c ^ 2 • D - Z = (-c) • (C + c • D) := by
      rw [hC, hD]; module
    rw [e] at h
    exact (W.smul_mem_iff (neg_ne_zero.2 hc0)).1 h
  have hm₁ := hmem c₁ (Set.mem_insert _ _) h₁
  have hm₂ := hmem c₂ (Set.mem_insert_of_mem _ rfl) h₂
  have hDmem : D ∈ W := by
    have h := W.sub_mem hm₁ hm₂
    rw [add_sub_add_left_eq_sub, ← sub_smul] at h
    exact (W.smul_mem_iff (sub_ne_zero.2 h₁₂)).1 h
  refine ⟨?_, hDmem⟩
  have h := W.sub_mem hm₁ (W.smul_mem c₁ hDmem)
  rwa [add_sub_cancel_right] at h

/-- **From the `N_a` to the elementary matrices**. Let `N_a = E_ii - E_jj - a⁻¹ E_ij + a E_ji`
(this is `vecMulVec_single_add_smul_single` with `σ(a) = -a⁻¹`). If `[N_a, Z] ∈ W` and `N_a Z
N_a ∈ W` for five distinct nonzero `a`, then `[E_ij, Z] ∈ W` and `Z_ji E_ij ∈ W`. (Three
values suffice for the bracket.) -/
theorem core_of_bracket_sandwich {L : Type} [Field L] {i j : n} (hij : i ≠ j)
    (W : Submodule L (Matrix n n L)) {Z : Matrix n n L} (a : Fin 5 → L)
    (ha : Function.Injective a) (ha0 : ∀ l, a l ≠ 0) (N : Fin 5 → Matrix n n L)
    (hN : ∀ l, N l = single i i 1 - single j j 1 - (a l)⁻¹ • single i j 1 + a l • single j i 1)
    (hW : ∀ l, N l * Z - Z * N l ∈ W ∧ N l * Z * N l ∈ W) :
    single i j (1 : L) * Z - Z * single i j (1 : L) ∈ W ∧ Z j i • single i j (1 : L) ∈ W := by
  set E : Matrix n n L := single i j (1 : L) with hE
  set D : Matrix n n L := single i i (1 : L) - single j j 1 with hD
  set G : Matrix n n L := single j i (1 : L) with hG
  have hNa : ∀ l, a l • N l = a l • D - E + a l ^ 2 • G := by
    intro l
    have h0 := ha0 l
    rw [hN l, hD, hE, hG]
    match_scalars <;> field_simp
  -- The bracket: three values of `a`.
  have hbr : ∀ l, a l • (N l * Z - Z * N l) = ∑ k : Fin 3, a l ^ (k : ℕ) •
      ![-(E * Z - Z * E), D * Z - Z * D, G * Z - Z * G] k := by
    intro l
    rw [Fin.sum_univ_three, smul_sub, ← smul_mul_assoc, ← mul_smul_comm, hNa l]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.val_zero, Fin.val_one, Fin.val_two, add_mul, sub_mul,
      mul_add, mul_sub, smul_mul_assoc, mul_smul_comm]
    module
  have h35 : 3 ≤ 5 := by norm_num
  have h3 := mem_of_forall_sum_pow_smul_mem W (fun l : Fin 3 => a (Fin.castLE h35 l))
    (ha.comp (Fin.castLE_injective h35)) ![-(E * Z - Z * E), D * Z - Z * D, G * Z - Z * G]
    (fun l => by rw [← hbr]; exact W.smul_mem _ (hW _).1) 0
  -- The sandwich: five values of `a`.
  have hsw : ∀ l, a l ^ 2 • (N l * Z * N l) = ∑ k : Fin 5, a l ^ (k : ℕ) •
      ![E * Z * E, -(D * Z * E + E * Z * D), D * Z * D - (E * Z * G + G * Z * E),
        D * Z * G + G * Z * D, G * Z * G] k := by
    intro l
    rw [Fin.sum_univ_five, pow_two, mul_smul, ← smul_mul_assoc, ← mul_smul_comm, ← smul_mul_assoc,
      hNa l]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, add_mul,
      sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    module
  have h5 := mem_of_forall_sum_pow_smul_mem W a ha
    ![E * Z * E, -(D * Z * E + E * Z * D), D * Z * D - (E * Z * G + G * Z * E),
        D * Z * G + G * Z * D, G * Z * G]
    (fun l => by rw [← hsw]; exact W.smul_mem _ (hW _).2) 0
  refine ⟨?_, ?_⟩
  · simpa only [Matrix.cons_val_zero, neg_neg] using W.neg_mem h3
  · have hEZE : E * Z * E = Z j i • E := by
      rw [hE, single_mul_mul_single, smul_single, one_mul, mul_one, smul_eq_mul, mul_one]
    simpa [hEZE] using h5

end Matrices

section Unitary

variable {n : Type} [Fintype n] [DecidableEq n] {F : Type} [Field F]
  {σ : F →+* F} {q : ℕ} {L : Type} [Field L] [Algebra F L]

/-- For one `a` with `a σ(a) = -1`: the Siegel elements `1 - c N_a`, `c` nonzero skew, lie in
`SU_n(q)`; two of them give `[N_a, Z] ∈ W` and `N_a Z N_a ∈ W` (with `N_a` mapped to `L`, written
with `σ(a) = -a⁻¹`). Needs `q ≥ 3` for two nonzero skew `c`. -/
private lemma unitary_bracket_sandwich (hF : IsFrobInvolution σ q) (hq : 3 ≤ q)
    (W : Submodule L (Matrix n n L))
    (hW : ∀ γ ∈ slMap n F L '' ((SpecialLinearGroup.unitary σ : Subgroup (SpecialLinearGroup n F)) :
      Set (SpecialLinearGroup n F)),
      ∀ Z ∈ W, (γ : Matrix n n L) * Z * ((γ⁻¹ : SpecialLinearGroup n L) : Matrix n n L) ∈ W)
    {i j : n} (hij : i ≠ j) {a : F} (ha : a * σ a = -1) {Z : Matrix n n L} (hZ : Z ∈ W) :
    (single i i 1 - single j j 1 - (algebraMap F L a)⁻¹ • single i j 1 +
        algebraMap F L a • single j i 1) * Z -
      Z * (single i i 1 - single j j 1 - (algebraMap F L a)⁻¹ • single i j 1 +
        algebraMap F L a • single j i 1) ∈ W ∧
    (single i i 1 - single j j 1 - (algebraMap F L a)⁻¹ • single i j 1 +
        algebraMap F L a • single j i 1) * Z *
      (single i i 1 - single j j 1 - (algebraMap F L a)⁻¹ • single i j 1 +
        algebraMap F L a • single j i 1) ∈ W := by
  set f := algebraMap F L with hf
  have hinv : ∀ x, σ (σ x) = x := hF.involutive
  -- Two distinct nonzero skew elements.
  obtain ⟨c₁, c₂, h₁, h₂, h₁₂, hc₁, hc₂⟩ : ∃ c₁ c₂ : F, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ c₁ ≠ c₂ ∧
      c₁ + σ c₁ = 0 ∧ c₂ + σ c₂ = 0 := by
    have hcard := hF.card_skew_ne_zero
    have : Finite {c : F // c ≠ 0 ∧ c + σ c = 0} :=
      Nat.finite_of_card_ne_zero (by rw [hcard]; omega)
    let e := (Finite.equivFin {c : F // c ≠ 0 ∧ c + σ c = 0}).symm
    refine ⟨e ⟨0, by omega⟩, e ⟨1, by omega⟩, (e _).2.1, (e _).2.1, fun h => ?_, (e _).2.2,
      (e _).2.2⟩
    have := e.injective (Subtype.ext h)
    simp at this
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_mul] at ha
    exact neg_ne_zero.2 one_ne_zero ha.symm
  have hσa : σ a = -a⁻¹ := by
    field_simp
    linear_combination ha
  have hσu : ∀ l, σ (σ ((Pi.single i 1 + a • Pi.single j (1 : F) : n → F) l)) =
      (Pi.single i 1 + a • Pi.single j (1 : F) : n → F) l := fun l => hinv _
  have huu := herm_single_add_smul_single_self σ hij ha
  have hNF := vecMulVec_single_add_smul_single σ hij ha
  have hNF2 := vecMulVec_mul_self_eq_zero σ huu
  rw [hNF] at hNF2
  set NF : Matrix n n F := single i i 1 - single j j 1 + σ a • single i j 1 + a • single j i 1
    with hNFdef
  have hNmap : NF.map f = single i i 1 - single j j 1 - (f a)⁻¹ • single i j 1 +
      f a • single j i 1 := by
    rw [hNFdef, hσa]
    ext x y
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      single_apply, smul_eq_mul]
    split_ifs <;> simp [map_neg, map_inv₀] <;> ring
  rw [← hNmap]
  set N : Matrix n n L := NF.map f with hNdef
  have hN2 : N * N = 0 := by
    rw [hNdef, ← Matrix.map_mul, hNF2, Matrix.map_zero _ (map_zero f)]
  have hconj : ∀ c : F, c + σ c = 0 → ∀ Z ∈ W, (1 - f c • N) * Z * (1 + f c • N) ∈ W := by
    intro c hc Z hZ
    obtain ⟨g, hg, hgv⟩ := exists_unitary_siegel' (y := 0) (c := c) hσu (fun _ => by simp) huu
      (herm_zero_left _) (by rw [herm_zero_left]; exact hc)
    have hγ : ((slMap n F L g : SpecialLinearGroup n L) : Matrix n n L) = 1 - f c • N := by
      change (g : Matrix n n F).map f = _
      rw [hgv, siegel_zero_eq, hNF, hNdef]
      ext x y
      simp [Matrix.map_apply, Matrix.sub_apply, one_apply, apply_ite f]
    have hγinv : (((slMap n F L g)⁻¹ : SpecialLinearGroup n L) : Matrix n n L) = 1 + f c • N := by
      have h1 := (one_sub_smul_mul_mul_one_add_smul hN2 (f c) 0).1
      rw [← hγ] at h1
      calc (((slMap n F L g)⁻¹ : SpecialLinearGroup n L) : Matrix n n L)
          = (((slMap n F L g)⁻¹ : SpecialLinearGroup n L) : Matrix n n L) *
              (((slMap n F L g : SpecialLinearGroup n L) : Matrix n n L) * (1 + f c • N)) := by
            rw [h1, Matrix.mul_one]
        _ = (((slMap n F L g)⁻¹ * slMap n F L g : SpecialLinearGroup n L) : Matrix n n L) *
              (1 + f c • N) := by
            rw [← Matrix.mul_assoc]
            rfl
        _ = 1 + f c • N := by
            rw [inv_mul_cancel]
            simp
    have := hW _ ⟨g, hg, rfl⟩ Z hZ
    rwa [hγ, hγinv] at this
  refine bracket_mem_and_sandwich_mem hN2 ((map_ne_zero f).2 h₁) ((map_ne_zero f).2 h₂)
    (fun h => h₁₂ (f.injective h)) W ?_ hZ
  intro c hc
  rcases hc with rfl | rfl
  · exact hconj c₁ hc₁
  · exact hconj c₂ hc₂

/-- **The core conclusions for `SU_n(q)`, `q ≥ 4`**. Let `W ⊆ Mat_n(L)` be invariant under
conjugation by the image of `SU_n(q) ⊆ SL_n(F_{q²})` in `SL_n(L)`. Then for every `i ≠ j` and
`Z ∈ W`, `[E_ij, Z] ∈ W` and `Z_ji E_ij ∈ W`. Thresholds: two nonzero skew `c` need `q ≥ 3`;
five `a` with `a σ(a) = -1` need `q + 1 ≥ 5`. -/
theorem core_of_unitary (hF : IsFrobInvolution σ q) (hq : 4 ≤ q)
    (W : Submodule L (Matrix n n L))
    (hW : ∀ γ ∈ slMap n F L '' ((SpecialLinearGroup.unitary σ : Subgroup (SpecialLinearGroup n F)) :
      Set (SpecialLinearGroup n F)),
      ∀ Z ∈ W, (γ : Matrix n n L) * Z * ((γ⁻¹ : SpecialLinearGroup n L) : Matrix n n L) ∈ W)
    (i j : n) (hij : i ≠ j) {Z : Matrix n n L} (hZ : Z ∈ W) :
    single i j (1 : L) * Z - Z * single i j (1 : L) ∈ W ∧ Z j i • single i j (1 : L) ∈ W := by
  have hq3 : 3 ≤ q := by omega
  have hcard := hF.card_norm_eq_neg_one
  have : Finite {a : F // a * σ a = -1} := Nat.finite_of_card_ne_zero (by rw [hcard]; omega)
  have h5 : 5 ≤ Nat.card {a : F // a * σ a = -1} := by rw [hcard]; omega
  let e := (Finite.equivFin {a : F // a * σ a = -1}).symm
  let b : Fin 5 → {a : F // a * σ a = -1} := fun l => e (Fin.castLE h5 l)
  have hb : Function.Injective b := e.injective.comp (Fin.castLE_injective h5)
  have hb0 : ∀ l, (b l).1 ≠ 0 := fun l h => by
    have := (b l).2
    rw [h, zero_mul] at this
    exact neg_ne_zero.2 one_ne_zero this.symm
  exact core_of_bracket_sandwich hij W (fun l => algebraMap F L (b l).1)
    ((algebraMap F L).injective.comp (Subtype.val_injective.comp hb))
    (fun l => (map_ne_zero _).2 (hb0 l)) _ (fun l => rfl)
    (fun l => unitary_bracket_sandwich hF hq3 W hW hij (b l).2 hZ)

/-- **`(★)` for `SU_n(q)`**: for `n ≥ 2` and `q ≥ 4`, every subspace of `Mat_n(L)` invariant under
conjugation by `SU_n(q)` consists of scalars or contains `𝔰𝔩_n(L)`. -/
theorem adIrred_unitary (hn : 2 ≤ Fintype.card n) (hF : IsFrobInvolution σ q) (hq : 4 ≤ q) :
    AdIrred (slMap n F L '' ((SpecialLinearGroup.unitary σ : Subgroup (SpecialLinearGroup n F)) :
      Set (SpecialLinearGroup n F))) := by
  intro W hW
  exact scalar_or_traceZero_le_of_core hn W fun i j hij Z hZ =>
    core_of_unitary hF hq W hW i j hij hZ

end Unitary

end BDH
