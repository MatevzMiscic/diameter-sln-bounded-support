import DiameterSLn.External.Halasi.RootGroup
import DiameterSLn.External.Halasi.DicksonEven

/-!
# Halasi: the root group in characteristic 2 from a seed (Lemma 10.3, Prop 10.5)

Mirrors `RootGroup.lean` (odd characteristic); the `SL_2` input is `dicksonEven_rootPair`
(`DicksonEven.lean`) in place of `dickson_rootPair`.

## Statements

* `rootCollect_even` (**Lemma 10.3, even**): `F` finite, `2 = 0`, `1 ∈ A = A⁻¹ ⊆ SL_n(F)`,
  `s = 1 + u φᵀ` a transvection, `SL2DiamBound F B`, `T ⊆ F` with `1 ∈ T`, some `a ∈ T ∖ {0, 1}`,
  and `1 + t N_s ∈ A ^ ℓ_T` (`t ∈ T`), `b ∈ A ^ ℓ_b` a transvection with
  `β = tr(N_b N_s) ≠ 0`. Then `1 + c N_s ∈ A ^ (max ℓ_T ℓ_b · B)` for all `c ∈ F_2(T, β)`.
  (No exceptional case.)
* `rootSet_eq_univ_even` (**Prop 10.5, conditional on the seed**): `F` finite of characteristic `2`,
  `|n| ≥ 3`, `A` a symmetric generating set of `SL_n(F)`, `s = 1 + u φᵀ ∈ A` a transvection,
  `SL2DiamBound F B`, and a **seed** `a ∈ rootSet A h ℓ₀` with `a ∉ {0, 1}` (kept as an explicit
  hypothesis). Then `rootSet A h (rootLenEven |n| ⌊log₂ q⌋ ℓ₀ B) = F`, where `rootLenEven N lg ℓ₀ B
  = lg · (max ℓ₀ (2 N² lg + 1) · B)`.
* `rootSet_eq_univ_even_BDH`: the same with `B = sl2Bound c q` from `BDH.boundedRankSLThm`; the
  seed is the only hypothesis beyond the setting.
* `rootSet_eq_univ_of_card_two` (`q = 2`): `1, s ∈ A` give `rootSet A h 1 = F`; no seed needed
  (and none exists: `F = {0, 1}`, `not_exists_seed_of_card_two`).
-/

open Matrix Matrix.SpecialLinearGroup Module
open scoped Pointwise

namespace Cited.Halasi

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

/-! ### Glue: Dickson (even) transported to `SL_2(L)` -/

section GlueEven

/-- Dickson's lemma in characteristic `2` transported to `SL_2(L)`, `L = F_2(T, β)`: `E_21(β)` and
`E_12(t)` (`t ∈ T`) generate `SL_2(L)`, provided `1 ∈ T` and some `a ∈ T` is not in `{0, 1}`. -/
theorem closure_E12_E21_eq_top_even [Finite F] (h2 : (2 : F) = 0) (T : Set F)
    (h1T : (1 : F) ∈ T) (hT : ∃ a ∈ T, a ≠ 0 ∧ a ≠ 1) (β : F) (hβ : β ≠ 0) :
    Subgroup.closure (insert (E21 (⟨β, Subfield.subset_closure (Set.mem_insert _ _)⟩ :
        Subfield.closure (insert β T)))
      (E12 '' {x : Subfield.closure (insert β T) | (x : F) ∈ T})) = ⊤ := by
  set L := Subfield.closure (insert β T)
  have hD : Subgroup.closure (insert (Dickson.E21 β) (Dickson.E12 '' T)) = Dickson.SL2Over L :=
    dicksonEven_rootPair h2 T h1T hT β hβ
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

end GlueEven

/-! ### Lemma 10.3 (characteristic 2) -/

section RootCollectEven

/-- **Lemma 10.3 (root collection), characteristic `2`**. `F` finite, `2 = 0`, `A ⊆ SL_n(F)` with
`1 ∈ A`, `A⁻¹ = A`; `s = 1 + u φᵀ`; `B` a diameter bound for `SL_2` of the subfields of `F`.
Let `T ⊆ F` with `1 ∈ T`, some `a ∈ T ∖ {0, 1}`, and `1 + t N_s ∈ A ^ ℓ_T` for `t ∈ T`, and `b
∈ A ^ ℓ_b` a transvection with `β = tr(N_b N_s) ≠ 0`. Then `1 + c N_s ∈ A ^ (max ℓ_T ℓ_b * B)`
for every `c ∈ F_2(T, β)`. -/
theorem rootCollect_even [Finite F] (h2 : (2 : F) = 0) {A : Set (SpecialLinearGroup n F)}
    (h1A : 1 ∈ A) (hAinv : A⁻¹ = A) {u f : n → F} (hu : u ≠ 0) (hf : f ≠ 0)
    (hfu : f ⬝ᵥ u = 0) {B : ℕ} (hB : SL2DiamBound F B) (T : Set F) (h1T : (1 : F) ∈ T)
    (haT : ∃ a ∈ T, a ≠ 0 ∧ a ≠ 1)
    {ℓT : ℕ} (hT : T ⊆ rootSet A hfu ℓT) {b : SpecialLinearGroup n F}
    (hb : b.IsTransvection) {ℓb : ℕ} (hbA : b ∈ A ^ ℓb)
    (hβ : trace (Nmat b * vecMulVec u f) ≠ 0) :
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
  have hgen : Subgroup.closure S0 = ⊤ := closure_E12_E21_eq_top_even h2 T h1T haT β hβ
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

end RootCollectEven

/-! ### Proposition 10.5 (characteristic 2, conditional on the seed) -/

section Prop105

/-- The length of Prop 10.5: with `N = |n|`, `lg = ⌊log₂ q⌋`, the seed length `ℓ₀` and the `SL_2`
bound `B`, `lg · B · max(ℓ₀, 2 N² lg + 1)`. -/
def rootLenEven (N lg ℓ₀ B : ℕ) : ℕ :=
  lg * (max ℓ₀ (2 * (N * N * lg) + 1) * B)

/-- **Proposition 10.5, characteristic `2`, conditional on the seed.** Let `F` be a finite field of
characteristic `2`, `n ≥ 3`, `A ⊆ SL_n(F)` a symmetric generating set containing a transvection `s =
1 + u φᵀ`, `B` a diameter bound for `SL_2` over the subfields of `F`, and `a ∈ rootSet A h ℓ₀` with
`a ∉ {0, 1}` (i.e. `1 + a N_s ∈ A ^ ℓ₀`: the seed). Then every `1 + c N_s`, `c ∈ F`, lies in `A ^ ℓ`
with `ℓ = rootLenEven |n| ⌊log₂ q⌋ ℓ₀ B`. -/
theorem rootSet_eq_univ_even [Finite F] (h2 : (2 : F) = 0) (hn : 3 ≤ Fintype.card n)
    {A : Set (SpecialLinearGroup n F)} (hA : IsSymmGen A) {u f : n → F} (hu : u ≠ 0)
    (hf : f ≠ 0) (hfu : f ⬝ᵥ u = 0) (hsA : tvmSL hfu 1 ∈ A) {B : ℕ}
    (hB : SL2DiamBound F B) {ℓ₀ : ℕ} {a : F} (ha : a ∈ rootSet A hfu ℓ₀) (ha0 : a ≠ 0)
    (ha1 : a ≠ 1) :
    rootSet A hfu (rootLenEven (Fintype.card n) (Nat.log 2 (Nat.card F)) ℓ₀ B) = Set.univ := by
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
  /- The seed: `T = {1, a}`. -/
  set T : Set F := {1, a}
  set ℓT := max 1 ℓ₀
  have hT : T ⊆ rootSet A hfu ℓT := by
    rintro _ (rfl | rfl)
    · refine rootSet_mono hA.one_mem (le_max_left _ _) ?_
      change tvmSL hfu 1 ∈ A ^ 1
      rwa [pow_one]
    · exact rootSet_mono hA.one_mem (le_max_right _ _) ha
  have haT : ∃ a' ∈ T, a' ≠ 0 ∧ a' ≠ 1 := ⟨a, Set.mem_insert_of_mem _ rfl, ha0, ha1⟩
  /- Step (B): an `F_p`-basis of weights `β_j`, each in `R_s`. -/
  set p := ringChar F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let : Algebra (ZMod p) F := ZMod.algebra F p
  have : FiniteDimensional (ZMod p) F := Module.Finite.of_finite
  let : Fintype F := Fintype.ofFinite F
  set fd := finrank (ZMod p) F
  obtain ⟨S, hSsub, hSli, hSspan⟩ := exists_basis_weights_conj (ZMod p) hn hX hfu hu hf hsA
  set ℓB := max ℓT (2 * (N * N * fd) + 1) * B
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
    have hsub := rootCollect_even h2 hA.one_mem hA.inv_eq hu hf hfu hB T
      (Set.mem_insert _ _) haT hT (hconjT b hbconj) (hlen _ hbC) hβ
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
  have hTle : max ℓT (2 * (N * N * fd) + 1) ≤ max ℓ₀ (2 * (N * N * lg) + 1) := by
    simp only [ℓT]
    have : N * N * fd ≤ N * N * lg := Nat.mul_le_mul_left _ hfd
    omega
  simp only [rootLenEven, ℓB]
  gcongr

/-- **Proposition 10.5, characteristic `2`, with BDH for `SL_2`** (`BDH.boundedRankSLThm`), still
conditional on the seed. There is `c ≥ 0` such that for every finite field `F = F_q` of
characteristic `2`, `n ≥ 3`, every symmetric generating set `A` of `SL_n(F)` containing a
transvection `s = 1 + u φᵀ`, and every seed `1 + a N_s ∈ A ^ ℓ₀` with `a ∉ {0, 1}`, the whole root
group `{1 + c N_s : c ∈ F}` lies in `A ^ ℓ` with `ℓ = lg · B · max(ℓ₀, 2 n² lg + 1)`,
`lg = ⌊log₂ q⌋`, `B = ⌈2 ^ (2 ^ (4c)) (log₂ q) ^ (4c)⌉`. -/
theorem rootSet_eq_univ_even_BDH :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F] [Finite F],
      (2 : F) = 0 → 3 ≤ Fintype.card n →
      ∀ (A : Set (SpecialLinearGroup n F)), IsSymmGen A →
      ∀ (u f : n → F) (hfu : f ⬝ᵥ u = 0), u ≠ 0 → f ≠ 0 → tvmSL hfu 1 ∈ A →
      ∀ (ℓ₀ : ℕ) (a : F), a ∈ rootSet A hfu ℓ₀ → a ≠ 0 → a ≠ 1 →
        rootSet A hfu (rootLenEven (Fintype.card n) (Nat.log 2 (Nat.card F)) ℓ₀
          (sl2Bound c (Nat.card F))) = Set.univ := by
  obtain ⟨c, hc0, hc⟩ := sl2DiamBound_of_BDH
  exact ⟨c, hc0, fun n _ _ F _ _ h2 hn A hA u f hfu hu hf hsA ℓ₀ a ha ha0 ha1 =>
    rootSet_eq_univ_even h2 hn hA hu hf hfu hsA (hc F) ha ha0 ha1⟩

end Prop105

/-! ### `q = 2`: nothing to do -/

section CardTwo

theorem eq_zero_or_eq_one_of_card_two [Finite F] (hF : Nat.card F = 2) (c : F) :
    c = 0 ∨ c = 1 := by
  classical
  let _ := Fintype.ofFinite F
  by_contra h
  push Not at h
  have hsub : ({0, 1, c} : Finset F).card ≤ Nat.card F := by
    rw [Nat.card_eq_fintype_card]; exact Finset.card_le_univ _
  rw [hF, Finset.card_insert_of_notMem (by simp [h.1.symm]),
    Finset.card_insert_of_notMem (by simp [h.2.symm]), Finset.card_singleton] at hsub
  omega

/-- For `q = 2` no seed exists: `F = {0, 1}`. -/
theorem not_exists_seed_of_card_two [Finite F] (hF : Nat.card F = 2) :
    ¬ ∃ a : F, a ≠ 0 ∧ a ≠ 1 := by
  rintro ⟨a, h0, h1⟩
  rcases eq_zero_or_eq_one_of_card_two hF a with h | h
  · exact h0 h
  · exact h1 h

/-- **`q = 2`**: if `1, s ∈ A` (`s = 1 + u φᵀ`) then the whole root group is in `A`. -/
theorem rootSet_eq_univ_of_card_two [Finite F] (hF : Nat.card F = 2)
    {A : Set (SpecialLinearGroup n F)} (h1A : 1 ∈ A) {u f : n → F} (hfu : f ⬝ᵥ u = 0)
    (hsA : tvmSL hfu 1 ∈ A) : rootSet A hfu 1 = Set.univ := by
  refine Set.eq_univ_of_forall fun c => ?_
  rcases eq_zero_or_eq_one_of_card_two hF c with rfl | rfl
  · change tvmSL hfu 0 ∈ A ^ 1
    rw [tvmSL_zero, pow_one]; exact h1A
  · change tvmSL hfu 1 ∈ A ^ 1
    rwa [pow_one]

end CardTwo

end Cited.Halasi
