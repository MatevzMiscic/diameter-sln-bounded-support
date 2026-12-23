import DiameterSLn.External.Halasi.Block
import DiameterSLn.External.Halasi.Dickson
import DiameterSLn.External.BoundedRank.SLFinal

/-!
# Halasi: the full root group in odd characteristic (Lemma 10.3, Prop 10.4)

Inputs: `Block.lean` (root sets, block lemma 10.2, span lemma 10.1), `Dickson.lean`
(`dickson_rootPair`), and BDH for `SL_2` (`BDH.boundedRankSLThm`).

## Statements

* `SL2DiamBound F B`: for every subfield `L ⊆ F`, every symmetric generating set `S` of
  `SL_2(L)` has `S ^ B = SL_2(L)`. `sl2DiamBound_of_BDH`: there is `c ≥ 0` with
  `SL2DiamBound F (sl2Bound c q)` for every finite field `F`, `q = |F|`,
  `sl2Bound c q = ⌈2 ^ (2 ^ (4c)) (log₂ q) ^ (4c)⌉`.
* `rootCollect_odd` (**Lemma 10.3, odd**): `F` finite, `2 ≠ 0`, `1 ∈ A = A⁻¹ ⊆ SL_n(F)`,
  `s = 1 + u φᵀ` a transvection, `SL2DiamBound F B`, `T ⊆ F` with `1 ∈ T` and `1 + t N_s ∈ A ^ ℓ_T`
  (`t ∈ T`), `b ∈ A ^ ℓ_b` a transvection with `β = tr(N_b N_s) ≠ 0`, and not
  (`3 = 0`, `β² = -1`, `T ⊆ {0, ±1}`). Then `1 + c N_s ∈ A ^ (max ℓ_T ℓ_b · B)` for all
  `c ∈ F_p(T, β)`.
* `rootSet_eq_univ_odd` (**Prop 10.4, odd `q`**): `F` finite of odd characteristic, `|n| ≥ 3`,
  `A` a symmetric generating set of `SL_n(F)`, `s = 1 + u φᵀ ∈ A` a transvection,
  `SL2DiamBound F B`. Then `rootSet A h (rootLenOdd |n| ⌊log₂ q⌋ B) = F`, where
  `rootLenOdd N lg B = lg · (max ((2 (N² + 1)⁵ + 1) B) (2 N² lg + 1) · B)`.
* `rootSet_eq_univ_odd_BDH`: the same with `B = sl2Bound c q` from `BDH.boundedRankSLThm`, for
  every transvection `s ∈ A` (written `s = 1 + u φᵀ`); no hypothesis left.
-/

open Matrix Matrix.SpecialLinearGroup Module
open scoped Pointwise

namespace Cited.Halasi

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

/-! ### Conjugates of `s` -/

section Conj

/-- `N_c` if `c` is a conjugate of `s`, and `0` otherwise. It is conjugation-equivariant, so the
span lemma applied to it only sees conjugates of `s`. -/
noncomputable def NmatConj (s c : SpecialLinearGroup n F) : Matrix n n F := by
  classical exact if ∃ g, c = g * s * g⁻¹ then Nmat c else 0

theorem isConj_conj_iff (s g c : SpecialLinearGroup n F) :
    (∃ h, g * c * g⁻¹ = h * s * h⁻¹) ↔ ∃ h, c = h * s * h⁻¹ := by
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨g⁻¹ * h, ?_⟩
    have : c = g⁻¹ * (g * c * g⁻¹) * g := by group
    rw [this, hh]; group
  · rintro ⟨h, rfl⟩
    exact ⟨g * h, by group⟩

theorem NmatConj_conj (s g c : SpecialLinearGroup n F) :
    NmatConj s (g * c * g⁻¹) =
      (g : Matrix n n F) * (NmatConj s c * ((g⁻¹ : SpecialLinearGroup n F) : Matrix n n F)) := by
  classical
  unfold NmatConj
  by_cases hc : ∃ h, c = h * s * h⁻¹
  · have hc' : ∃ h, g * c * g⁻¹ = h * s * h⁻¹ := (isConj_conj_iff s g c).2 hc
    simp only [hc, hc', ite_true]
    exact Nmat_conj g c
  · have hc' : ¬ ∃ h, g * c * g⁻¹ = h * s * h⁻¹ := fun h => hc ((isConj_conj_iff s g c).1 h)
    simp only [hc, hc', ite_false, Matrix.zero_mul, Matrix.mul_zero]

theorem NmatConj_of_ne_zero {s c : SpecialLinearGroup n F} (h : NmatConj s c ≠ 0) :
    (∃ g, c = g * s * g⁻¹) ∧ NmatConj s c = Nmat c := by
  classical
  unfold NmatConj at h ⊢
  by_cases hc : ∃ g, c = g * s * g⁻¹
  · simp only [hc, ite_true, true_and]
  · simp only [hc, ite_false, ne_eq, not_true_eq_false] at h

theorem NmatConj_conj_self (s g : SpecialLinearGroup n F) :
    NmatConj s (g * s * g⁻¹) = Nmat (g * s * g⁻¹) := by
  classical
  unfold NmatConj
  simp only [show (∃ h, g * s * g⁻¹ = h * s * h⁻¹) from ⟨g, rfl⟩, ↓reduceIte]

theorem isTransvection_conj (g x : SpecialLinearGroup n F) (hx : x.IsTransvection) :
    (g * x * g⁻¹).IsTransvection := by
  unfold SpecialLinearGroup.IsTransvection Matrix.supp
  change (Nmat (g * x * g⁻¹)).rank = 1
  have hdet : ∀ h : SpecialLinearGroup n F, IsUnit (h : Matrix n n F).det := fun h => by
    rw [Matrix.SpecialLinearGroup.det_coe]; exact isUnit_one
  rw [Nmat_conj, ← Matrix.mul_assoc, Matrix.rank_mul_eq_left_of_isUnit_det _ _ (hdet _),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (hdet _)]
  exact hx

end Conj

/-! ### The span lemma restricted to conjugates of `s` -/

section SpanConj

/-- Instance (V) of Lemma 10.1 for an equivariant `Nm` (`Nm = NmatConj s` below). -/
theorem exists_conjSet_poly_ne_zero_of_equiv {X : Set (SpecialLinearGroup n F)}
    (hX : Submonoid.closure X = ⊤) (Nm : SpecialLinearGroup n F → Matrix n n F)
    (hNm : ∀ g c, Nm (g * c * g⁻¹) =
      (g : Matrix n n F) * (Nm c * ((g⁻¹ : SpecialLinearGroup n F) : Matrix n n F)))
    {d : ℕ} (P : Polynomial F) (hP : P.natDegree ≤ d)
    (w : Matrix n n F) {g x : SpecialLinearGroup n F} (hx : x ∈ X)
    (h : P.eval (linForm w (Nm (g * x * g⁻¹))) ≠ 0) :
    ∃ c ∈ conjSet X ((Fintype.card n * Fintype.card n + 1) ^ d),
      P.eval (linForm w (Nm c)) ≠ 0 := by
  classical
  let ℓβ : Option (n × n) → F := fun o => Option.elim o 0 fun p => w p.1 p.2
  let ℓ1 : Option (n × n) → F := fun o => Option.elim o 1 fun _ => 0
  have hβ : ∀ N, affForm ℓβ N = linForm w N := by
    intro N
    simp [affForm, ℓβ, Fintype.sum_option, Fintype.sum_prod_type, ext1, linForm]
  have h1 : ∀ N, affForm ℓ1 N = 1 := by
    intro N
    simp [affForm, ℓ1, Fintype.sum_option, ext1]
  let ℓ : ℕ → Fin d → Option (n × n) → F := fun j i => if (i : ℕ) < j then ℓβ else ℓ1
  let lam : ((Fin d → Option (n × n)) → F) →ₗ[F] F :=
    ∑ j ∈ Finset.range (d + 1), P.coeff j • prodFunctional (ℓ j)
  have hlam : ∀ N, lam (veronese d N) = P.eval (linForm w N) := by
    intro N
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
    simp only [lam, LinearMap.sum_apply, LinearMap.smul_apply,
      prodFunctional_veronese, smul_eq_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    congr 1
    have : ∀ i : Fin d, affForm (ℓ j i) N = if (i : ℕ) < j then linForm w N else 1 := by
      intro i
      simp only [ℓ]
      split_ifs
      · exact hβ N
      · exact h1 N
    simp only [this]
    exact prod_fin_ite_lt (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) _
  have hθ : ∀ g c : SpecialLinearGroup n F, veronese d (Nm (g * c * g⁻¹)) =
      veroneseLin d (g : Matrix n n F) ((g⁻¹ : SpecialLinearGroup n F) : Matrix n n F)
        (veronese d (Nm c)) := by
    intro g c
    rw [hNm, ← Matrix.mul_assoc, veronese_conj]
  obtain ⟨c, hc, hne⟩ := exists_conjSet_ne_zero (k₀ := F) hX
    (fun g : SpecialLinearGroup n F => veroneseLin d (g : Matrix n n F)
      ((g⁻¹ : SpecialLinearGroup n F) : Matrix n n F))
    (fun c => veronese d (Nm c)) hθ lam hx (by simpa [hlam] using h)
  rw [finrank_veronese] at hc
  exact ⟨c, hc, by simpa [hlam] using hne⟩

variable (k₀ : Type*) [Field k₀] [Algebra k₀ F]

/-- Instance (L) of Lemma 10.1 for conjugates of `s`: some `k₀`-basis of `F` consists of weights
`tr(N_b N_s)` with `b ∈ C_D` a conjugate of `s` (`NmatConj s b = N_b`), `D = |n|² [F : k₀]`. -/
theorem exists_basis_weights_conj [FiniteDimensional k₀ F] (hn : 3 ≤ Fintype.card n)
    {X : Set (SpecialLinearGroup n F)} (hX : Submonoid.closure X = ⊤) {u f : n → F}
    (hfu : f ⬝ᵥ u = 0) (hu : u ≠ 0) (hf : f ≠ 0) (hsX : tvmSL hfu 1 ∈ X) :
    ∃ S : Set F, S ⊆ (fun b => trace (NmatConj (tvmSL hfu 1) b * vecMulVec u f)) ''
        conjSet X (Fintype.card n * Fintype.card n * finrank k₀ F) ∧
      LinearIndependent k₀ (Subtype.val : S → F) ∧ Submodule.span k₀ S = ⊤ := by
  have hD : finrank k₀ (Matrix n n F) = Fintype.card n * Fintype.card n * finrank k₀ F :=
    Module.finrank_matrix _ _ _ _
  have hθ : ∀ g c, NmatConj (tvmSL hfu 1) (g * c * g⁻¹) =
      conjLin k₀ g (NmatConj (tvmSL hfu 1) c) := by
    intro g c; rw [NmatConj_conj]; rfl
  have hspan := span_map_conjSet_eq hX (conjLin k₀) (NmatConj (tvmSL hfu 1)) hθ
    (traceMulLin k₀ (vecMulVec u f)) hD.le
  have htop : Submodule.span k₀
      ((fun c => traceMulLin k₀ (vecMulVec u f) (NmatConj (tvmSL hfu 1) c)) ''
      conjAll X) = ⊤ := by
    rw [eq_top_iff]
    intro c _
    obtain ⟨g, hg⟩ := exists_conj_trace_eq hn hfu hu hf c
    refine Submodule.subset_span ⟨g * tvmSL hfu 1 * g⁻¹, ⟨g, _, hsX, rfl⟩, ?_⟩
    simp only [traceMulLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [NmatConj_conj_self, Nmat_conj, Nmat_tvmSL, ← hg]
    simp only [Matrix.mul_assoc]
  obtain ⟨S, hST, hSspan, hSli⟩ := exists_linearIndependent k₀
    ((fun c => traceMulLin k₀ (vecMulVec u f) (NmatConj (tvmSL hfu 1) c)) ''
      conjSet X (Fintype.card n * Fintype.card n * finrank k₀ F))
  exact ⟨S, hST, hSli, by rw [hSspan, hspan, htop]⟩

end SpanConj

/-! ### Glue: `SL_2(L)` inside `GL_2(F)`, and the `SL_2` diameter hypothesis -/

section Glue

/-- BDH for `SL_2`, in the form used here: for every subfield `L ⊆ F`, every symmetric generating
set `S` of `SL_2(L)` has `S ^ B = SL_2(L)`. (`sl2DiamBound_of_BDH` gives an explicit `B` from
`BDH.boundedRankSLThm`.) -/
def SL2DiamBound (F : Type*) [Field F] (B : ℕ) : Prop :=
  ∀ (L : Subfield F) (S : Set (Matrix.SpecialLinearGroup (Fin 2) L)), IsSymmGen S →
    S ^ B = Set.univ

/-- `SL_2(L) → GL_2(F)` for a subfield `L ⊆ F`. -/
noncomputable def toGL2 (L : Subfield F) :
    Matrix.SpecialLinearGroup (Fin 2) L →* Dickson.GL2 F :=
  Matrix.SpecialLinearGroup.toGL.comp (Matrix.SpecialLinearGroup.map L.subtype)

theorem toGL2_val (L : Subfield F) (g : Matrix.SpecialLinearGroup (Fin 2) L) (i j : Fin 2) :
    (toGL2 L g).val i j = ((g : Matrix (Fin 2) (Fin 2) L) i j : F) := rfl

theorem toGL2_injective (L : Subfield F) : Function.Injective (toGL2 L) := by
  intro g h hgh
  ext i j
  have := congrArg (fun x : Dickson.GL2 F => x.val i j) hgh
  simpa [toGL2_val] using this

theorem toGL2_E12 (L : Subfield F) (x : L) : toGL2 L (E12 x) = Dickson.E12 (x : F) := by
  apply Dickson.ext2 <;>
    simp [toGL2_val, E12, Matrix.SpecialLinearGroup.transvection_coe, Dickson.E12]

theorem toGL2_E21 (L : Subfield F) (x : L) : toGL2 L (E21 x) = Dickson.E21 (x : F) := by
  apply Dickson.ext2 <;>
    simp [toGL2_val, E21, Matrix.SpecialLinearGroup.transvection_coe, Dickson.E21]

theorem toGL2_mem_SL2Over (L : Subfield F) (g : Matrix.SpecialLinearGroup (Fin 2) L) :
    toGL2 L g ∈ Dickson.SL2Over L := by
  refine ⟨?_, fun i j => by rw [toGL2_val]; exact SetLike.coe_mem _⟩
  have hdet := g.2
  rw [Matrix.det_fin_two] at hdet
  simp only [toGL2_val]
  have := congrArg (fun x : L => (x : F)) hdet
  simpa using this

theorem map_subtype_E12 (L : Subfield F) (x : L) :
    Matrix.SpecialLinearGroup.map L.subtype (E12 x) = E12 (x : F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [E12, Matrix.SpecialLinearGroup.transvection_coe, Matrix.single]

theorem map_subtype_E21 (L : Subfield F) (x : L) :
    Matrix.SpecialLinearGroup.map L.subtype (E21 x) = E21 (x : F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [E21, Matrix.SpecialLinearGroup.transvection_coe, Matrix.single]

/-- Dickson's lemma transported to `SL_2(L)`, `L = F_p(T, β)`: outside the exception,
`E_21(β)` and `E_12(t)` (`t ∈ T`) generate `SL_2(L)`. -/
theorem closure_E12_E21_eq_top [Finite F] (h2 : (2 : F) ≠ 0) (T : Set F) (h1T : (1 : F) ∈ T)
    (β : F) (hβ : β ≠ 0) (hexc : ¬ ((3 : F) = 0 ∧ β ^ 2 = -1 ∧ T ⊆ {0, 1, -1})) :
    Subgroup.closure (insert (E21 (⟨β, Subfield.subset_closure (Set.mem_insert _ _)⟩ :
        Subfield.closure (insert β T)))
      (E12 '' {x : Subfield.closure (insert β T) | (x : F) ∈ T})) = ⊤ := by
  set L := Subfield.closure (insert β T)
  have hD : Subgroup.closure (insert (Dickson.E21 β) (Dickson.E12 '' T)) = Dickson.SL2Over L :=
    (dickson_rootPair h2 T h1T β hβ).resolve_right hexc
  have hmap : Subgroup.closure (insert (Dickson.E21 β) (Dickson.E12 '' T)) ≤
      (Subgroup.closure (insert (E21 (⟨β, Subfield.subset_closure (Set.mem_insert _ _)⟩ : L))
        (E12 '' {x : L | (x : F) ∈ T}))).map (toGL2 L) := by
    rw [MonoidHom.map_closure]
    apply Subgroup.closure_mono
    rintro _ (rfl | ⟨t, ht, rfl⟩)
    · exact ⟨_, Set.mem_insert _ _, toGL2_E21 L _⟩
    · exact ⟨E12 ⟨t, Subfield.subset_closure (Set.mem_insert_of_mem _ ht)⟩,
        Set.mem_insert_of_mem _ ⟨_, ht, rfl⟩, toGL2_E12 L _⟩
  rw [eq_top_iff]
  intro g _
  obtain ⟨h, hh, he⟩ := hmap (hD ▸ toGL2_mem_SL2Over L g)
  rwa [toGL2_injective L he] at hh

end Glue

/-! ### Lemma 10.3 (odd characteristic) -/

section RootCollect

/-- **Lemma 10.3 (root collection), odd characteristic**. `F` finite, `char F ≠ 2`, `A ⊆ SL_n(F)`
with `1 ∈ A`, `A⁻¹ = A`; `s = 1 + u φᵀ` a transvection (`N_s = u φᵀ`); `B` a diameter bound
for `SL_2` of the subfields of `F`. Let `T ⊆ F` with `1 ∈ T` and `1 + t N_s ∈ A ^ ℓ_T` for `t
∈ T`, and `b ∈ A ^ ℓ_b` a transvection with `β = tr(N_b N_s) ≠ 0`, outside the exception
(`char F = 3`, `β² = -1`, `T ⊆ {0, ±1}`). Then `1 + c N_s ∈ A ^ (max ℓ_T ℓ_b * B)` for every
`c ∈ F_p(T, β)`. -/
theorem rootCollect_odd [Finite F] (h2 : (2 : F) ≠ 0) {A : Set (SpecialLinearGroup n F)}
    (h1A : 1 ∈ A) (hAinv : A⁻¹ = A) {u f : n → F} (hu : u ≠ 0) (hf : f ≠ 0)
    (hfu : f ⬝ᵥ u = 0) {B : ℕ} (hB : SL2DiamBound F B) (T : Set F) (h1T : (1 : F) ∈ T)
    {ℓT : ℕ} (hT : T ⊆ rootSet A hfu ℓT) {b : SpecialLinearGroup n F}
    (hb : b.IsTransvection) {ℓb : ℕ} (hbA : b ∈ A ^ ℓb)
    (hβ : trace (Nmat b * vecMulVec u f) ≠ 0)
    (hexc : ¬ ((3 : F) = 0 ∧ trace (Nmat b * vecMulVec u f) ^ 2 = -1 ∧ T ⊆ {0, 1, -1})) :
    (Subfield.closure (insert (trace (Nmat b * vecMulVec u f)) T) : Set F) ⊆
      rootSet A hfu (max ℓT ℓb * B) := by
  set β := trace (Nmat b * vecMulVec u f) with hβdef
  have hs : (tvmSL hfu 1).IsTransvection :=
    (isTransvection_iff _).2 ⟨u, f, hu, hf, hfu, by simp [tvmSL_coe]⟩
  have hNs : Nmat (tvmSL hfu 1) = vecMulVec u f := Nmat_tvmSL hfu
  obtain ⟨ι, -, hιb, hιs, -⟩ := exists_blockHom hs hb (by rwa [hNs])
  rw [hNs, ← hβdef] at hιb
  rw [hNs] at hιs
  set L := Subfield.closure (insert β T)
  set β' : L := ⟨β, Subfield.subset_closure (Set.mem_insert _ _)⟩
  set S0 : Set (Matrix.SpecialLinearGroup (Fin 2) L) :=
    insert (E21 β') (E12 '' {x : L | (x : F) ∈ T}) with hS0def
  have hgen : Subgroup.closure S0 = ⊤ := closure_E12_E21_eq_top h2 T h1T β hβ hexc
  set S : Set (Matrix.SpecialLinearGroup (Fin 2) L) := insert 1 (S0 ∪ S0⁻¹)
  have hS : IsSymmGen S := by
    refine ⟨Set.mem_insert _ _, ?_, ?_⟩
    · rw [Set.inv_insert, inv_one, Set.union_inv, inv_inv, Set.union_comm]
    · rw [eq_top_iff, ← hgen]
      exact Subgroup.closure_mono (fun y hy => Set.mem_insert_of_mem _ (Or.inl hy))
  set ψ := ι.comp (Matrix.SpecialLinearGroup.map L.subtype)
  have hψE12 : ∀ x : L, ψ (E12 x) = tvmSL hfu (x : F) := by
    intro x
    apply Subtype.ext
    simp only [ψ, MonoidHom.comp_apply, map_subtype_E12]
    rw [hιs, tvmSL_coe]
  have hψE21 : ψ (E21 β') = b := by
    simp only [ψ, MonoidHom.comp_apply, map_subtype_E21]
    exact hιb
  set m := max ℓT ℓb
  have hinv : ∀ (ℓ : ℕ) (y : SpecialLinearGroup n F), y ∈ A ^ ℓ → y⁻¹ ∈ A ^ ℓ := by
    intro ℓ y hy
    rw [← Set.mem_inv, ← inv_pow, hAinv]; exact hy
  have hS0 : ∀ y ∈ S0, ψ y ∈ A ^ m := by
    rintro _ (rfl | ⟨x, hx, rfl⟩)
    · rw [hψE21]; exact Set.pow_subset_pow_right h1A (le_max_right _ _) hbA
    · rw [hψE12]; exact Set.pow_subset_pow_right h1A (le_max_left _ _) (hT hx)
  have himg : ψ '' S ⊆ A ^ m := by
    rintro _ ⟨y, hy, rfl⟩
    rcases hy with rfl | hy | hy
    · rw [map_one]; exact Set.one_mem_pow h1A
    · exact hS0 y hy
    · have := hinv _ _ (hS0 _ (Set.mem_inv.1 hy))
      rwa [← map_inv, inv_inv] at this
  intro c hc
  have := image_pow_subset ψ himg B ⟨E12 ⟨c, hc⟩, by rw [hB L S hS]; trivial, rfl⟩
  rw [hψE12] at this
  exact this

end RootCollect

/-! ### BDH for `SL_2`: an explicit `B` -/

section BDHBound

/-- The `SL_2` bound `B_2(q) = ⌈2 ^ (2 ^ (4c)) (log₂ q) ^ (4c)⌉`. -/
noncomputable def sl2Bound (c : ℝ) (q : ℕ) : ℕ :=
  ⌈(2 : ℝ) ^ ((2 : ℝ) ^ (4 * c)) * Real.logb 2 q ^ (4 * c)⌉₊

theorem boundedRankBound_two (c : ℝ) (q : ℕ) :
    boundedRankBound c 2 q = (2 : ℝ) ^ ((2 : ℝ) ^ (4 * c)) * Real.logb 2 q ^ (4 * c) := by
  have h : c * (((2 : ℕ) : ℝ) ^ 2 * Real.logb 2 ((2 : ℕ) : ℝ)) = 4 * c := by
    rw [Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two]; ring
  simp only [boundedRankBound, h]

/-- **BDH for `SL_2`** (`BDH.boundedRankSLThm` with `d = 2`), in the form `SL2DiamBound`, with a
constant `c ≥ 0` (so that the bound is monotone in `q`). -/
theorem sl2DiamBound_of_BDH :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (F : Type) [Field F] [Finite F],
      SL2DiamBound F (sl2Bound c (Nat.card F)) := by
  obtain ⟨c, hc⟩ := BDH.boundedRankSLThm
  refine ⟨max c 0, le_max_right _ _, fun F _ _ L S hS => ?_⟩
  have h := hc (Fin 2) (by simp) L S hS
  rw [Fintype.card_fin, boundedRankBound_two] at h
  have hL2 : (2 : ℝ) ≤ Nat.card L := by exact_mod_cast Finite.one_lt_card
  have hLF : (Nat.card L : ℝ) ≤ Nat.card F := by
    exact_mod_cast Nat.card_le_card_of_injective _ Subtype.val_injective
  have hx1 : 1 ≤ Real.logb 2 (Nat.card L) := by
    rw [← Real.logb_self_eq_one (b := 2) one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two two_pos hL2
  have hxy : Real.logb 2 (Nat.card L) ≤ Real.logb 2 (Nat.card F) :=
    Real.logb_le_logb_of_le one_lt_two (by linarith) hLF
  have he : 4 * c ≤ 4 * max c 0 := by linarith [le_max_left c 0]
  have he0 : 0 ≤ 4 * max c 0 := by linarith [le_max_right c 0]
  have hb : (2 : ℝ) ^ ((2 : ℝ) ^ (4 * c)) * Real.logb 2 (Nat.card L) ^ (4 * c) ≤
      (2 : ℝ) ^ ((2 : ℝ) ^ (4 * max c 0)) * Real.logb 2 (Nat.card F) ^ (4 * max c 0) := by
    apply mul_le_mul
    · exact Real.rpow_le_rpow_of_exponent_le one_le_two
        (Real.rpow_le_rpow_of_exponent_le one_le_two he)
    · exact (Real.rpow_le_rpow_of_exponent_le hx1 he).trans
        (Real.rpow_le_rpow (by linarith) hxy he0)
    · exact Real.rpow_nonneg (by linarith) _
    · exact Real.rpow_nonneg (by norm_num) _
  have hd : cayleyDiam _ S ≤ sl2Bound (max c 0) (Nat.card F) := by
    have := (h.trans hb).trans (Nat.le_ceil _)
    exact_mod_cast this
  exact hS.cayleyDiam_le_iff.1 hd

end BDHBound

/-! ### Proposition 10.4 (odd characteristic) -/

section Prop104

/-- The length of Prop 10.4: with `N = |n|`, `lg = ⌊log₂ q⌋` and the `SL_2` bound `B`,
`lg · B · max((2 (N² + 1)⁵ + 1) B, 2 N² lg + 1)`. -/
def rootLenOdd (N lg B : ℕ) : ℕ :=
  lg * (max ((2 * (N * N + 1) ^ 5 + 1) * B) (2 * (N * N * lg) + 1) * B)

theorem pow5_sub_self_of_mem {y : F} (hy : y ∈ ({0, 1, -1} : Set F)) : y ^ 5 = y := by
  rcases hy with rfl | rfl | rfl <;> ring

/-- **Proposition 10.4, odd `q`** (every odd `q`, including `9` and `81`). Let `F` be a finite
field of odd characteristic, `n ≥ 3`, `A ⊆ SL_n(F)` a symmetric generating set containing a
transvection `s = 1 + u φᵀ`, and `B` a diameter bound for `SL_2` over the subfields of `F`. Then
every `1 + c N_s`, `c ∈ F`, lies in `A ^ ℓ` with `ℓ = rootLenOdd |n| ⌊log₂ q⌋ B`. -/
theorem rootSet_eq_univ_odd [Finite F] (h2 : (2 : F) ≠ 0) (hn : 3 ≤ Fintype.card n)
    {A : Set (SpecialLinearGroup n F)} (hA : IsSymmGen A) {u f : n → F} (hu : u ≠ 0)
    (hf : f ≠ 0) (hfu : f ⬝ᵥ u = 0) (hsA : tvmSL hfu 1 ∈ A) {B : ℕ}
    (hB : SL2DiamBound F B) :
    rootSet A hfu (rootLenOdd (Fintype.card n) (Nat.log 2 (Nat.card F)) B) = Set.univ := by
  classical
  set s := tvmSL hfu 1 with hsdef
  set N := Fintype.card n
  set lg := Nat.log 2 (Nat.card F)
  have hX : Submonoid.closure A = ⊤ := submonoid_closure_eq_top hA.inv_eq hA.closure_eq
  have hlen : ∀ k, conjSet A k ⊆ A ^ (2 * k + 1) := by
    intro k
    have := conjSet_subset_pow hA.inv_eq k
    rwa [Set.insert_eq_of_mem hA.one_mem] at this
  have hconjT : ∀ b, (∃ g, b = g * s * g⁻¹) → b.IsTransvection := by
    rintro b ⟨g, rfl⟩
    exact isTransvection_conj g s
      ((isTransvection_iff _).2 ⟨u, f, hu, hf, hfu, by simp [s, tvmSL_coe]⟩)
  have hNs : Nmat s = vecMulVec u f := Nmat_tvmSL hfu
  -- the exceptional case `F_9 ⊆ F`
  set E : Prop := ∃ x : F, x ^ 2 = -1 ∧ (3 : F) = 0 with hEdef
  /- Step (A): `b₀ ∈ C_D` with `β₀ ≠ 0`, and `β₀⁵ ≠ β₀` if `F_9 ⊆ F`. -/
  set P : Polynomial F := if E then Polynomial.X ^ 5 - Polynomial.X else Polynomial.X with hPdef
  have hPdeg : P.natDegree ≤ 5 := by
    by_cases hE : E
    · simp only [hPdef, hE, ↓reduceIte]
      exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
    · simp only [hPdef, hE, ↓reduceIte]
      exact Polynomial.natDegree_X_le.trans (by norm_num)
  have hPev : ∀ y, P.eval y ≠ 0 → y ≠ 0 ∧ (E → y ^ 5 ≠ y) := by
    intro y hy
    by_cases hE : E
    · simp only [hPdef, hE, ↓reduceIte, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, sub_ne_zero] at hy
      refine ⟨fun h0 => hy (by rw [h0]; ring), fun _ => hy⟩
    · simp only [hPdef, hE, ↓reduceIte, Polynomial.eval_X] at hy
      exact ⟨hy, fun h => absurd h hE⟩
  have hc0 : ∃ c0 : F, P.eval c0 ≠ 0 := by
    by_cases hE : E
    · obtain ⟨x, hx, h3⟩ := hE
      refine ⟨x + 1, ?_⟩
      simp only [hPdef, show E from ⟨x, hx, h3⟩, ↓reduceIte, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X]
      have : (x + 1) ^ 5 - (x + 1) = x + 1 := by
        linear_combination (x ^ 3 + 5 * x ^ 2 + 9 * x + 5) * hx + (-2 * (x + 1)) * h3
      rw [this]
      intro h
      have hx1 : x = -1 := by linear_combination h
      rw [hx1] at hx
      exact h2 (by linear_combination hx)
    · exact ⟨1, by simp [hPdef, hE]⟩
  obtain ⟨c0, hc0⟩ := hc0
  obtain ⟨g0, hg0⟩ := exists_conj_trace_eq hn hfu hu hf c0
  have hlin0 : linForm (vecMulVec u f)ᵀ (NmatConj s (g0 * s * g0⁻¹)) = c0 := by
    rw [NmatConj_conj_self, ← trace_mul_eq_linForm, Nmat_conj, hNs, ← hg0]
    simp only [Matrix.mul_assoc]
  obtain ⟨b0, hb0C, hb0P⟩ := exists_conjSet_poly_ne_zero_of_equiv hX (NmatConj s)
    (NmatConj_conj s) P hPdeg (vecMulVec u f)ᵀ hsA (by rwa [hlin0])
  have hb0ne : NmatConj s b0 ≠ 0 := by
    intro h0
    rw [h0] at hb0P
    exact (hPev _ hb0P).1 (by simp [linForm])
  obtain ⟨hb0conj, hb0N⟩ := NmatConj_of_ne_zero hb0ne
  rw [hb0N, ← trace_mul_eq_linForm] at hb0P
  set β0 := trace (Nmat b0 * vecMulVec u f) with hβ0def
  obtain ⟨hβ0, hβ0E⟩ := hPev β0 hb0P
  have hK := rootCollect_odd h2 hA.one_mem hA.inv_eq hu hf hfu hB {1} (Set.mem_singleton 1)
    (ℓT := 1) (by
      rintro _ rfl
      change tvmSL hfu 1 ∈ A ^ 1
      rwa [pow_one])
    (hconjT b0 hb0conj) (hlen _ hb0C) hβ0 (by
      rintro ⟨h3, hsq, -⟩
      exact hβ0E ⟨β0, hsq, h3⟩ (by rw [show β0 ^ 5 = β0 * (β0 ^ 2) ^ 2 by ring, hsq]; ring))
  set K := Subfield.closure (insert β0 ({1} : Set F))
  set ℓK := max 1 (2 * (N * N + 1) ^ 5 + 1) * B
  /- Step (B): an `F_p`-basis of weights `β_j`, each in `R_s`. -/
  set p := ringChar F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let : Algebra (ZMod p) F := ZMod.algebra F p
  have : FiniteDimensional (ZMod p) F := Module.Finite.of_finite
  let : Fintype F := Fintype.ofFinite F
  set fd := finrank (ZMod p) F
  obtain ⟨S, hSsub, hSli, hSspan⟩ := exists_basis_weights_conj (ZMod p) hn hX hfu hu hf hsA
  set ℓB := max ℓK (2 * (N * N * fd) + 1) * B
  have hstepB : ∀ β ∈ S, ∀ ε : ZMod p, ε • β ∈ rootSet A hfu ℓB := by
    intro β hβS ε
    obtain ⟨b, hbC, hbeq⟩ := hSsub hβS
    have hβ : β ≠ 0 := by simpa using hSli.ne_zero ⟨β, hβS⟩
    simp only at hbeq
    have hbne : NmatConj s b ≠ 0 := by
      intro h0; rw [h0, Matrix.zero_mul, Matrix.trace_zero] at hbeq; exact hβ hbeq.symm
    obtain ⟨hbconj, hbN⟩ := NmatConj_of_ne_zero hbne
    rw [hbN] at hbeq
    subst hbeq
    have hsub := rootCollect_odd h2 hA.one_mem hA.inv_eq hu hf hfu hB (K : Set F) K.one_mem
      (ℓT := ℓK) hK (hconjT b hbconj) (hlen _ hbC) hβ (by
        rintro ⟨h3, hsq, hKsub⟩
        have hβ0K : β0 ∈ (K : Set F) := Subfield.subset_closure (Set.mem_insert _ _)
        exact hβ0E ⟨_, hsq, h3⟩ (pow5_sub_self_of_mem (hKsub hβ0K)))
    apply hsub
    rw [Algebra.smul_def, ← ZMod.natCast_zmod_val ε, map_natCast]
    exact Subfield.mul_mem _ (natCast_mem _ _)
      (Subfield.subset_closure (Set.mem_insert _ _))
  /- Step (C): sum over the basis. -/
  have hfd : fd ≤ lg := by
    apply Nat.le_log_of_pow_le one_lt_two
    have hcard : Fintype.card F = p ^ fd := by
      rw [card_eq_pow_finrank (K := ZMod p) (V := F), ZMod.card]
    rw [Nat.card_eq_fintype_card, hcard]
    exact Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _
  let : Fintype S := Fintype.ofFinite S
  let bs := Module.Basis.mk hSli (by rw [Subtype.range_coe, hSspan])
  have hcardS : Fintype.card S = fd := (Module.finrank_eq_card_basis bs).symm
  have hall : ∀ c : F, c ∈ rootSet A hfu (fd * ℓB) := by
    intro c
    have hsum := sum_mem_rootSet (A := A) (hfu := hfu) Finset.univ
      (fun i : S => bs.repr c i • (i : F)) (fun _ => ℓB)
      (fun i _ => hstepB i i.2 _)
    rw [Finset.sum_const, Finset.card_univ, hcardS, smul_eq_mul] at hsum
    have hc : ∑ i : S, bs.repr c i • (i : F) = c := by
      conv_rhs => rw [← bs.sum_repr c]
      simp [bs, Module.Basis.mk_apply]
    rwa [hc] at hsum
  refine Set.eq_univ_of_forall fun c => rootSet_mono hA.one_mem ?_ (hall c)
  have hK1 : max 1 (2 * (N * N + 1) ^ 5 + 1) = 2 * (N * N + 1) ^ 5 + 1 :=
    max_eq_right (by omega)
  simp only [rootLenOdd, ℓB, ℓK, hK1]
  gcongr

/-- **Proposition 10.4, odd `q`, unconditional** (BDH for `SL_2` from `BDH.boundedRankSLThm`).
There is `c ≥ 0` such that for every finite field `F = F_q` of odd characteristic, `n ≥ 3`, every
symmetric generating set `A` of `SL_n(F)` and every transvection `s ∈ A`, written
`s = 1 + u φᵀ`, the whole root group `{1 + c N_s : c ∈ F}` lies in `A ^ ℓ` with
`ℓ = lg · B · max((2 (n² + 1)⁵ + 1) B, 2 n² lg + 1)`, `lg = ⌊log₂ q⌋`,
`B = ⌈2 ^ (2 ^ (4c)) (log₂ q) ^ (4c)⌉`. -/
theorem rootSet_eq_univ_odd_BDH :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F] [Finite F],
      (2 : F) ≠ 0 → 3 ≤ Fintype.card n →
      ∀ (A : Set (SpecialLinearGroup n F)), IsSymmGen A →
      ∀ (s : SpecialLinearGroup n F), s ∈ A → s.IsTransvection →
      ∃ (u f : n → F) (hfu : f ⬝ᵥ u = 0), s = tvmSL hfu 1 ∧
        rootSet A hfu (rootLenOdd (Fintype.card n) (Nat.log 2 (Nat.card F))
          (sl2Bound c (Nat.card F))) = Set.univ := by
  obtain ⟨c, hc0, hc⟩ := sl2DiamBound_of_BDH
  refine ⟨c, hc0, fun n _ _ F _ _ h2 hn A hA s hsA hs => ?_⟩
  obtain ⟨u, f, hu, hf, hfu, hsu⟩ := (isTransvection_iff s).1 hs
  have hs' : s = tvmSL hfu 1 := Subtype.ext (by rw [hsu, tvmSL_coe, one_smul])
  refine ⟨u, f, hfu, hs', ?_⟩
  exact rootSet_eq_univ_odd h2 hn hA hu hf hfu (hs' ▸ hsA) (hc F)

end Prop104

end Cited.Halasi
