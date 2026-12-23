import DiameterSLn.External.Halasi.Block

/-!
# Halasi: `SL_n(F)` as short products of transvections, and their conjugacy

Here a transvection is an element of support `1` (`IsTransvection`), not only an elementary matrix,
so Gaussian elimination is much shorter than `n² + n`: a whole column (or row) is cleared by one
transvection.  With `T = {transvections} ∪ {1}` and `N = |n|`:

* `transvections_pow_linear : T ^ (4 * (N - 1)) = univ`;
* `transvections_pow_eq_univ : T ^ (N * N + N) = univ`;
* `exists_conj_of_isTransvection`: for `N ≥ 3` any two transvections are conjugate in `SL_n(F)`;
* `pow_eq_univ_of_transvections_mem`: if `1 ∈ X ^ L` and every transvection lies in `X ^ L`, then
  `X ^ (L * (N * N + N)) = univ`.  The hypothesis on `1` cannot be dropped: for `F = 𝔽₂`, `n = 2`,
  `X` the set of transvections and `L = 1`, the set `X ^ 6` consists of even permutations of
  `SL_2(𝔽₂) ≅ S_3`.
-/

open Matrix Matrix.SpecialLinearGroup Module
open scoped Pointwise

namespace Cited.Halasi

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

/-! ### Transvections or `1` -/

/-- `1 + c u fᵀ` with `f ⬝ᵥ u = 0` is a transvection or `1`. -/
theorem tvmSL_mem_transvections {u f : n → F} (hfu : f ⬝ᵥ u = 0) (c : F) :
    tvmSL hfu c ∈ ({g : SpecialLinearGroup n F | g.IsTransvection} ∪ {1}) := by
  by_cases h : tvmSL hfu c = 1
  · exact Or.inr h
  refine Or.inl ((isTransvection_iff _).2 ⟨c • u, f, ?_, ?_, ?_, ?_⟩)
  · intro h0
    exact h (Subtype.ext (by
      rw [tvmSL_coe, ← smul_vecMulVec, h0, zero_vecMulVec, add_zero, coe_one]))
  · intro h0
    exact h (Subtype.ext (by
      rw [tvmSL_coe, h0, vecMulVec_zero, smul_zero, add_zero, coe_one]))
  · rw [dotProduct_smul, hfu, smul_zero]
  · rw [tvmSL_coe, smul_vecMulVec]

/-- The set of transvections together with `1` is closed under inverses. -/
theorem inv_mem_transvections {g : SpecialLinearGroup n F}
    (hg : g ∈ ({g : SpecialLinearGroup n F | g.IsTransvection} ∪ {1})) :
    g⁻¹ ∈ ({g : SpecialLinearGroup n F | g.IsTransvection} ∪ {1}) := by
  rcases hg with hg | hg
  · obtain ⟨u, f, -, -, hfu, h⟩ := (isTransvection_iff g).1 hg
    have h1 : g = tvmSL hfu 1 := Subtype.ext (by rw [tvmSL_coe, one_smul, h])
    have h2 : g⁻¹ = tvmSL hfu (-1) := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [h1, tvmSL_mul, add_neg_cancel, tvmSL_zero]
    rw [h2]
    exact tvmSL_mem_transvections hfu (-1)
  · rw [Set.mem_singleton_iff.1 hg, inv_one]
    exact Or.inr rfl

/-! ### Gaussian elimination -/

/-- `M` agrees with the identity in every row and every column outside `S`. -/
private def SuppOn (S : Finset n) (M : Matrix n n F) : Prop :=
  ∀ i j, i ∉ S ∨ j ∉ S → M i j = (1 : Matrix n n F) i j

private theorem SuppOn.mul {S : Finset n} {A B : Matrix n n F} (hA : SuppOn S A)
    (hB : SuppOn S B) : SuppOn S (A * B) := by
  intro i j h
  rcases h with h | h
  · have : (A * B) i j = ((1 : Matrix n n F) * B) i j := by
      simp only [mul_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [hA i k (Or.inl h)]
    rw [this, Matrix.one_mul, hB i j (Or.inl h)]
  · have : (A * B) i j = (A * (1 : Matrix n n F)) i j := by
      simp only [mul_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [hB k j (Or.inr h)]
    rw [this, Matrix.mul_one, hA i j (Or.inr h)]

omit [Fintype n] in
private theorem suppOn_tvm {S : Finset n} {u f : n → F} (c : F) (hu : ∀ i ∉ S, u i = 0)
    (hf : ∀ i ∉ S, f i = 0) : SuppOn S (tvm c u f) := by
  intro i j h
  have h0 : u i * f j = 0 := by
    rcases h with h | h
    · rw [hu i h, zero_mul]
    · rw [hf j h, mul_zero]
  simp [tvm, vecMulVec_apply, h0]

private theorem tvm_mul_apply (c : F) (u f : n → F) (M : Matrix n n F) (i j : n) :
    (tvm c u f * M) i j = M i j + c * u i * (f ⬝ᵥ fun k => M k j) := by
  rw [tvm, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, vecMulVec_mul, Matrix.add_apply,
    Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, ← mul_assoc]
  rfl

private theorem mul_tvm_apply (c : F) (u f : n → F) (M : Matrix n n F) (i j : n) :
    (M * tvm c u f) i j = M i j + c * (M i ⬝ᵥ u) * f j := by
  rw [tvm, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, mul_vecMulVec, Matrix.add_apply,
    Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, ← mul_assoc]
  rfl

/-- One elementary row operation inside `S`. -/
private theorem exists_rowOp {S : Finset n} {g : SpecialLinearGroup n F}
    (hg : SuppOn S g.val) {a b : n} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (c : F) :
    ∃ t ∈ ({g : SpecialLinearGroup n F | g.IsTransvection} ∪ {1}),
      SuppOn S (t * g).val ∧
        ∀ i j, (t * g).val i j = g.val i j + if i = a then c * g.val b j else 0 := by
  have hfu : (Pi.single b (1 : F) : n → F) ⬝ᵥ Pi.single a 1 = 0 := by
    rw [single_one_dotProduct, Pi.single_eq_of_ne hab.symm]
  refine ⟨tvmSL hfu c, tvmSL_mem_transvections hfu c, ?_, fun i j => ?_⟩
  · refine SuppOn.mul (suppOn_tvm c (fun i hi => ?_) (fun i hi => ?_)) hg
    · exact Pi.single_eq_of_ne (fun h : i = a => hi (h ▸ ha)) _
    · exact Pi.single_eq_of_ne (fun h : i = b => hi (h ▸ hb)) _
  · change (tvm c (Pi.single a 1) (Pi.single b 1) * g.val) i j = _
    rw [tvm_mul_apply, single_one_dotProduct, Pi.single_apply]
    split <;> simp

/-- Two row operations make the pivot equal to `1`. -/
private theorem exists_pivot {S : Finset n} {g : SpecialLinearGroup n F}
    (hg : SuppOn S g.val) {p q : n} (hp : p ∈ S) (hq : q ∈ S) (hqp : q ≠ p) :
    ∃ t ∈ ({g : SpecialLinearGroup n F | g.IsTransvection} ∪ {1}) ^ 2,
      SuppOn S (t * g).val ∧ (t * g).val p p = 1 := by
  -- the case where column `p` has a nonzero entry off the diagonal
  have step : ∀ g' : SpecialLinearGroup n F, SuppOn S g'.val → ∀ i ∈ S, i ≠ p →
      g'.val i p ≠ 0 → ∃ t ∈ ({g : SpecialLinearGroup n F | g.IsTransvection} ∪ {1}),
        SuppOn S (t * g').val ∧ (t * g').val p p = 1 := by
    intro g' hg' i hi hip h0
    obtain ⟨t, ht, hs, he⟩ := exists_rowOp hg' hp hi hip.symm ((1 - g'.val p p) / g'.val i p)
    refine ⟨t, ht, hs, ?_⟩
    rw [he, ite_eq_left rfl, div_mul_cancel₀ _ h0, add_sub_cancel]
  rw [pow_two]
  by_cases h : ∃ i ∈ S, i ≠ p ∧ g.val i p ≠ 0
  · obtain ⟨i, hi, hip, h0⟩ := h
    obtain ⟨t, ht, hs, he⟩ := step g hg i hi hip h0
    exact ⟨1 * t, Set.mul_mem_mul (Or.inr rfl) ht, by rwa [one_mul], by rwa [one_mul]⟩
  · have hpp : g.val p p ≠ 0 := by
      intro h0
      have hcol : ∀ i, g.val i p = 0 := by
        intro i
        by_cases hip : i = p
        · rw [hip, h0]
        by_cases hi : i ∈ S
        · by_contra hne
          exact h ⟨i, hi, hip, hne⟩
        · rw [hg i p (Or.inl hi), one_apply_ne hip]
      have := g.det_coe
      rw [det_eq_zero_of_column_eq_zero p hcol] at this
      exact zero_ne_one this
    have hqp0 : g.val q p = 0 := by
      by_contra hne
      exact h ⟨q, hq, hqp, hne⟩
    obtain ⟨t, ht, hs, he⟩ := exists_rowOp hg hq hp hqp 1
    have h0 : (t * g).val q p ≠ 0 := by
      rw [he, ite_eq_left rfl, hqp0, zero_add, one_mul]
      exact hpp
    obtain ⟨t', ht', hs', he'⟩ := step (t * g) hs q hq hqp h0
    exact ⟨t' * t, Set.mul_mem_mul ht' ht, by rwa [mul_assoc], by rwa [mul_assoc]⟩

/-- A matrix of `SL_n` supported on `S` is a product of at most `4 (|S| - 1)` transvections. -/
private theorem mem_pow_of_suppOn (S : Finset n) (g : SpecialLinearGroup n F)
    (hg : SuppOn S g.val) :
    g ∈ ({g : SpecialLinearGroup n F | g.IsTransvection} ∪ {1}) ^ (4 * (S.card - 1)) := by
  set T : Set (SpecialLinearGroup n F) := {g | g.IsTransvection} ∪ {1} with hT
  induction hk : S.card using Nat.strong_induction_on generalizing S g with
  | _ k ih =>
  subst hk
  have h1T : (1 : SpecialLinearGroup n F) ∈ T := Or.inr rfl
  rcases le_or_gt S.card 1 with hS | hS
  · -- `g` is diagonal with at most one entry different from `1`, hence `g = 1`
    have hS' := Finset.card_le_one.1 hS
    have hdiag : g.val = diagonal fun i => g.val i i := by
      ext i j
      by_cases hij : i = j
      · rw [hij, diagonal_apply_eq]
      rw [diagonal_apply_ne _ hij, hg i j ?_, one_apply_ne hij]
      by_contra h
      push Not at h
      exact hij (hS' i h.1 j h.2)
    have hg1 : g = 1 := by
      have hdet : ∏ i, g.val i i = 1 := by rw [← det_diagonal, ← hdiag, g.det_coe]
      refine Subtype.ext ?_
      rw [coe_one, hdiag, ← diagonal_one]
      refine congrArg diagonal (funext fun i => ?_)
      by_cases hi : i ∈ S
      · rw [Finset.prod_eq_single i] at hdet
        · exact hdet
        · intro j _ hji
          have hj : j ∉ S := fun hj => hji (hS' j hj i hi)
          rw [hg j j (Or.inl hj), one_apply_eq]
        · exact fun h => absurd (Finset.mem_univ i) h
      · rw [hg i i (Or.inl hi), one_apply_eq]
    rw [hg1]
    exact Set.one_mem_pow h1T
  · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 hS
    obtain ⟨t, ht, hh, hpp⟩ := exists_pivot hg hp hq hpq.symm
    set h := t * g with hdefh
    -- clear column `p`
    set v : n → F := fun i => if i = p then 0 else -h.val i p with hv
    have hfv : (Pi.single p (1 : F) : n → F) ⬝ᵥ v = 0 := by
      rw [single_one_dotProduct]; simp [hv]
    set a := tvmSL hfv 1 with ha
    set k := a * h with hdefk
    have hk_apply : ∀ i j, k.val i j = h.val i j + v i * h.val p j := by
      intro i j
      change (tvm 1 v (Pi.single p 1) * h.val) i j = _
      rw [tvm_mul_apply, single_one_dotProduct, one_mul]
    have hkS : SuppOn S k.val := by
      refine SuppOn.mul (suppOn_tvm 1 (fun i hi => ?_) (fun i hi => ?_)) hh
      · have hip : i ≠ p := fun e => hi (e ▸ hp)
        simp only [hv, ite_eq_right hip, hh i p (Or.inl hi), one_apply_ne hip, neg_zero]
      · exact Pi.single_eq_of_ne (fun e : i = p => hi (e ▸ hp)) _
    have hkcol : ∀ i, i ≠ p → k.val i p = 0 := by
      intro i hip
      rw [hk_apply, hpp, mul_one]
      simp [hv, hip]
    have hkpp : k.val p p = 1 := by
      rw [hk_apply, hpp]; simp [hv]
    -- clear row `p`
    set w : n → F := fun j => if j = p then 0 else -k.val p j with hw
    have hfw : w ⬝ᵥ (Pi.single p (1 : F) : n → F) = 0 := by
      rw [dotProduct_single_one]; simp [hw]
    set b := tvmSL hfw 1 with hb
    set m := k * b with hdefm
    have hm_apply : ∀ i j, m.val i j = k.val i j + k.val i p * w j := by
      intro i j
      change (k.val * tvm 1 (Pi.single p 1) w) i j = _
      rw [mul_tvm_apply, dotProduct_single_one, one_mul]
    have hmS : SuppOn S m.val := by
      refine SuppOn.mul hkS (suppOn_tvm 1 (fun i hi => ?_) (fun i hi => ?_))
      · exact Pi.single_eq_of_ne (fun e : i = p => hi (e ▸ hp)) _
      · have hip : i ≠ p := fun e => hi (e ▸ hp)
        simp only [hw, ite_eq_right hip, hkS p i (Or.inr hi), one_apply_ne hip.symm, neg_zero]
    have hm : SuppOn (S.erase p) m.val := by
      intro i j hij
      by_cases hip : i = p
      · subst hip
        rw [hm_apply, hkpp, one_mul]
        by_cases hjp : j = i
        · subst hjp
          simp [hw, hkpp]
        · simp [hw, hjp, one_apply_ne (Ne.symm hjp)]
      by_cases hjp : j = p
      · subst hjp
        rw [hm_apply, hkcol i hip, one_apply_ne hip]
        simp
      refine hmS i j (hij.imp (fun hi hiS => ?_) (fun hj hjS => ?_))
      · exact hi (Finset.mem_erase.2 ⟨hip, hiS⟩)
      · exact hj (Finset.mem_erase.2 ⟨hjp, hjS⟩)
    have hcard : (S.erase p).card = S.card - 1 := Finset.card_erase_of_mem hp
    have hmT : m ∈ T ^ (4 * ((S.erase p).card - 1)) :=
      ih _ (by omega) (S.erase p) m hm rfl
    have hg' : g = t⁻¹ * (a⁻¹ * (m * b⁻¹)) := by
      rw [hdefm, mul_inv_cancel_right, hdefk, inv_mul_cancel_left, hdefh, inv_mul_cancel_left]
    have htinv : t⁻¹ ∈ T ^ 2 := by
      rw [pow_two] at ht ⊢
      obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.1 ht
      rw [_root_.mul_inv_rev]
      exact Set.mul_mem_mul (inv_mem_transvections hy) (inv_mem_transvections hx)
    have hainv : a⁻¹ ∈ T := inv_mem_transvections (tvmSL_mem_transvections hfv 1)
    have hbinv : b⁻¹ ∈ T := inv_mem_transvections (tvmSL_mem_transvections hfw 1)
    have hlen : 4 * (S.card - 1) = 2 + (1 + (4 * ((S.erase p).card - 1) + 1)) := by
      have := Finset.card_pos.2 ⟨q, Finset.mem_erase.2 ⟨hpq.symm, hq⟩⟩
      omega
    rw [hg', hlen, pow_add]
    refine Set.mul_mem_mul htinv ?_
    rw [pow_add, pow_one]
    refine Set.mul_mem_mul hainv ?_
    rw [pow_add, pow_one]
    exact Set.mul_mem_mul hmT hbinv

/-- Every element of `SL_n(F)` is a product of at most `4 (n - 1)` transvections. -/
theorem transvections_pow_linear :
    ({g : SpecialLinearGroup n F | g.IsTransvection} ∪ {1}) ^ (4 * (Fintype.card n - 1))
      = Set.univ :=
  Set.eq_univ_of_forall fun g =>
    mem_pow_of_suppOn Finset.univ g fun i j h => by simp at h

/-- Lemma 4.1 of [H]: every element of `SL_n(F)` is a product of at most `n² + n`
transvections. -/
theorem transvections_pow_eq_univ :
    ({g : SpecialLinearGroup n F | g.IsTransvection} ∪ {1}) ^
      (Fintype.card n * Fintype.card n + Fintype.card n) = Set.univ := by
  refine Set.eq_univ_of_univ_subset ?_
  rw [← transvections_pow_linear]
  refine Set.pow_subset_pow_right (Or.inr rfl) ?_
  rcases le_or_gt 3 (Fintype.card n) with h | h
  · have := Nat.mul_le_mul_right (Fintype.card n) h
    omega
  · interval_cases Fintype.card n <;> omega

/-- If `X` contains `1` and all transvections in words of length `L`, then every element of
`SL_n(F)` is a word of length `L (n² + n)`. -/
theorem pow_eq_univ_of_transvections_mem {X : Set (SpecialLinearGroup n F)} {L : ℕ}
    (h1 : (1 : SpecialLinearGroup n F) ∈ X ^ L)
    (hX : ∀ t : SpecialLinearGroup n F, t.IsTransvection → t ∈ X ^ L) :
    X ^ (L * (Fintype.card n * Fintype.card n + Fintype.card n)) = Set.univ := by
  refine Set.eq_univ_of_univ_subset ?_
  rw [← transvections_pow_eq_univ, pow_mul]
  refine Set.pow_subset_pow_left (Set.union_subset (fun t ht => hX t ht) ?_)
  exact Set.singleton_subset_iff.2 h1

/-! ### Conjugacy of transvections -/

/-- A basis `c` of `F^n` with `c a = u`, `f (c b) = 1` and `f (c j) = 0` for `j ≠ b`. -/
private theorem exists_adapted_family {u f : n → F} (hu : u ≠ 0) (hf : f ≠ 0)
    (hfu : f ⬝ᵥ u = 0) {a b : n} (hab : a ≠ b) :
    ∃ c : n → n → F, LinearIndependent F c ∧ c a = u ∧
      ∀ j, f ⬝ᵥ c j = if j = b then 1 else 0 := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hf
  set x : n → F := (f i)⁻¹ • Pi.single i 1 with hx
  have hfx : f ⬝ᵥ x = 1 := by
    simp [hx, dotProduct_smul, inv_mul_cancel₀ hi]
  set φ : (n → F) →ₗ[F] F := dotProductBilin F F f with hφ
  have hφ_apply : ∀ y, φ y = f ⬝ᵥ y := fun _ => rfl
  set K := LinearMap.ker φ with hK
  -- a basis of `ker f` containing `u`
  set u' : K := ⟨u, hfu⟩ with hu'
  have hu'0 : u' ≠ 0 := fun h => hu (congrArg Subtype.val h)
  have hs : LinearIndepOn F id ({u'} : Set K) := LinearIndepOn.singleton hu'0
  set B := Basis.extend hs with hB
  have : Fintype (hs.extend (Set.subset_univ _)) := FiniteDimensional.fintypeBasisIndex B
  set i0 : hs.extend (Set.subset_univ _) := ⟨u', Basis.subset_extend hs rfl⟩ with hi0
  have hBi0 : B i0 = u' := Basis.extend_apply_self hs i0
  -- add `x`
  set v : Option (hs.extend (Set.subset_univ _)) → n → F :=
    fun o => Option.elim o x (fun j => (B j : n → F)) with hv
  have hli : LinearIndependent F v := by
    refine linearIndependent_option.2 ⟨B.linearIndependent.map' K.subtype K.ker_subtype, ?_⟩
    intro h
    have hle : Submodule.span F (Set.range (v ∘ some)) ≤ K :=
      Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact (B j).2)
    have h0 : f ⬝ᵥ x = 0 := hle h
    exact one_ne_zero (hfx.symm.trans h0)
  have hcard : Fintype.card n = Fintype.card (Option (hs.extend (Set.subset_univ _))) := by
    have hsurj : LinearMap.range φ = ⊤ :=
      LinearMap.range_eq_top.2 fun t => ⟨t • x, by
        rw [map_smul, hφ_apply, hfx, smul_eq_mul, mul_one]⟩
    have h := φ.finrank_range_add_finrank_ker
    rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card, ← hK,
      Module.finrank_eq_card_basis B] at h
    rw [Fintype.card_option]
    omega
  -- index it by `n`, with `a ↦ u` and `b ↦ x`
  obtain ⟨e, hea, heb⟩ : ∃ e : n ≃ Option (hs.extend (Set.subset_univ _)),
      e a = some i0 ∧ e b = none := by
    have e0 := Fintype.equivOfCardEq hcard
    set e1 := e0.trans (Equiv.swap (e0 a) (some i0)) with he1
    have h1a : e1 a = some i0 := by simp [he1]
    refine ⟨e1.trans (Equiv.swap (e1 b) none), ?_, by simp⟩
    rw [Equiv.trans_apply, h1a, Equiv.swap_apply_of_ne_of_ne]
    · exact fun h => hab (e1.injective (h1a.trans h))
    · exact Option.some_ne_none _
  refine ⟨v ∘ e, hli.comp e e.injective, ?_, fun j => ?_⟩
  · simp [hv, hea, hBi0, hu']
  · by_cases hj : j = b
    · simp [hj, heb, hv, hfx]
    rw [ite_eq_right hj]
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1
      (show e j ≠ none from fun h => hj (e.injective (h.trans heb.symm)))
    rw [Function.comp_apply, hk]
    exact (B k).2

/-- For `n ≥ 3`, `1 + u fᵀ` is conjugate in `SL_n(F)` to `E_ab(1)`: there is `h ∈ SL_n(F)` with
`h e_a = u` and `fᵀ h = e_bᵀ`. -/
private theorem exists_SL_adapted (hn : 3 ≤ Fintype.card n) {u f : n → F} (hu : u ≠ 0)
    (hf : f ≠ 0) (hfu : f ⬝ᵥ u = 0) {a b : n} (hab : a ≠ b) :
    ∃ h : SpecialLinearGroup n F, h.val *ᵥ Pi.single a 1 = u ∧ f ᵥ* h.val = Pi.single b 1 := by
  obtain ⟨c, hc, hca, hcf⟩ := exists_adapted_family hu hf hfu hab
  set H : Matrix n n F := Matrix.of fun i j => c j i with hH
  have hdet : H.det ≠ 0 :=
    ((isUnit_iff_isUnit_det H).1 (linearIndependent_cols_iff_isUnit.1 hc)).ne_zero
  have hHa : H *ᵥ Pi.single a 1 = u := by
    rw [mulVec_single_one, ← hca]; rfl
  have hHf : f ᵥ* H = Pi.single b 1 := by
    ext j
    rw [Pi.single_apply]
    exact hcf j
  -- rescale a third column to make the determinant `1`
  obtain ⟨d, hda, hdb⟩ : ∃ d : n, d ≠ a ∧ d ≠ b := by
    have h2 : ({a, b} : Finset n).card < (Finset.univ : Finset n).card := by
      rw [Finset.card_pair hab, Finset.card_univ]; omega
    obtain ⟨d, -, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card h2
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    exact ⟨d, hd⟩
  set δ : n → F := Function.update 1 d H.det⁻¹ with hδ
  have hδdet : (H * diagonal δ).det = 1 := by
    rw [det_mul, det_diagonal, hδ, Finset.prod_update_of_mem (Finset.mem_univ d)]
    simp [hdet]
  refine ⟨⟨H * diagonal δ, hδdet⟩, ?_, ?_⟩
  · change (H * diagonal δ) *ᵥ Pi.single a 1 = u
    rw [← mulVec_mulVec, diagonal_mulVec_single, hδ, Function.update_of_ne hda.symm,
      Pi.one_apply, one_mul, hHa]
  · change f ᵥ* (H * diagonal δ) = Pi.single b 1
    rw [← vecMul_vecMul, hHf]
    ext j
    rw [vecMul_diagonal]
    by_cases hj : j = b
    · rw [hj, hδ, Function.update_of_ne hdb.symm, Pi.one_apply, mul_one]
    · rw [Pi.single_eq_of_ne hj, zero_mul]

/-- For `n ≥ 3` any two transvections of `SL_n(F)` are conjugate in `SL_n(F)`. -/
theorem exists_conj_of_isTransvection (hn : 3 ≤ Fintype.card n)
    {s t : SpecialLinearGroup n F} (hs : s.IsTransvection) (ht : t.IsTransvection) :
    ∃ g : SpecialLinearGroup n F, g * s * g⁻¹ = t := by
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (α := n) (by omega)
  have key : ∀ r : SpecialLinearGroup n F, r.IsTransvection →
      ∃ h : SpecialLinearGroup n F,
        r.val * h.val = h.val * (1 + vecMulVec (Pi.single a 1) (Pi.single b 1)) := by
    intro r hr
    obtain ⟨u, f, hu, hf, hfu, h⟩ := (isTransvection_iff r).1 hr
    obtain ⟨g, hga, hgf⟩ := exists_SL_adapted hn hu hf hfu hab
    refine ⟨g, ?_⟩
    rw [h, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, vecMulVec_mul,
      mul_vecMulVec, hga, hgf]
  obtain ⟨h, hh⟩ := key s hs
  obtain ⟨k, hk⟩ := key t ht
  refine ⟨k * h⁻¹, ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  set E : SpecialLinearGroup n F := h⁻¹ * s * h with hE
  have hsE : s = h * E * h⁻¹ := by rw [hE]; group
  have htE : t = k * E * k⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    refine Subtype.ext ?_
    have hEval : E.val = 1 + vecMulVec (Pi.single a 1) (Pi.single b 1) := by
      have : s * h = h * E := by rw [hE]; group
      have h' : h.val * E.val = h.val * (1 + vecMulVec (Pi.single a 1) (Pi.single b 1)) := by
        rw [← hh, ← coe_mul, ← coe_mul, this]
      have hcancel : (h⁻¹).val * h.val = 1 := by
        rw [← coe_mul, inv_mul_cancel, coe_one]
      have := congrArg ((h⁻¹).val * ·) h'
      simpa only [← Matrix.mul_assoc, hcancel, Matrix.one_mul] using this
    rw [coe_mul, coe_mul, hEval, hk]
  rw [hsE, htE]
  group

end Cited.Halasi
