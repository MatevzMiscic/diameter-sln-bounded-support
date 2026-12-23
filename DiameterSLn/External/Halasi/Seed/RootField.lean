import DiameterSLn.External.Halasi.CycleElt
import DiameterSLn.External.Halasi.RootGroupEven

/-!
# The root field of the seed

* `rootField_pair` (**Lemma 13.1**, any size, subgroup membership instead of lengths): for a
  subgroup `H ≤ SL_n(F)`, `t = 1 + u fᵀ` with `t ∈ H`, root set `T = {c | 1 + c u fᵀ ∈ H}`
  containing some `c ∉ {0, 1}`, and a transvection `b ∈ H` with `β = tr(N_b N_t) ≠ 0`, the subfield
  `F_2(T, β)` lies in `T`, and `1 + c N_b ∈ H` for every `c ∈ T`.
* `mem_of_quadratic` (**parity lemma**): `K ≤ F` a subfield, `x ∈ K` with `x^k ≠ x` whenever
  `k² = q`, and `a² + da + e = 0` with `d, e ∈ K`, `d ≠ 0`. Then `a ∈ K`.
* `gauge_rootField` (**Lemma 13.2** in the gauge of `CycleElt`, linear case forced): if
  `GenG = ⟨t_0, t_1, t_2⟩` contains `t_0(c)` for some `c ∉ {0, 1}`, there is a subfield `K`
  containing `x, y, z, a` with `t_i(c) ∈ GenG` for all `i` and all `c ∈ K`.
-/

open Matrix Matrix.SpecialLinearGroup

namespace Cited.Halasi

open CycleElt

/-! ### Lemma 13.1: the root set of a transvection is a field -/

section Pair

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

/-- The block hom of Lemma 10.2 with the linearity of its lower root group:
`ι(E_21(cβ)) = 1 + c N_b` and `ι(E_12(c)) = 1 + c N_s` for every `c`. -/
theorem exists_blockHom_lin {s b : SpecialLinearGroup n F} (hs : s.IsTransvection)
    (hb : b.IsTransvection) (hβ : trace (Nmat b * Nmat s) ≠ 0) :
    ∃ ι : SpecialLinearGroup (Fin 2) F →* SpecialLinearGroup n F,
      (∀ c : F, (ι (E21 (c * trace (Nmat b * Nmat s))) : Matrix n n F) = 1 + c • Nmat b) ∧
      (∀ c : F, (ι (E12 c) : Matrix n n F) = 1 + c • Nmat s) := by
  obtain ⟨us, fs, hus, -, hfus, hs'⟩ := (isTransvection_iff s).1 hs
  obtain ⟨ub, fb, hub, -, hfub, hb'⟩ := (isTransvection_iff b).1 hb
  have hNs : Nmat s = vecMulVec us fs := by simp [Nmat, hs']
  have hNb : Nmat b = vecMulVec ub fb := by simp [Nmat, hb']
  rw [hNs, hNb, trace_N_mul_N] at hβ ⊢
  have hsb : fs ⬝ᵥ ub ≠ 0 := left_ne_zero_of_mul hβ
  have hbs : fb ⬝ᵥ us ≠ 0 := right_ne_zero_of_mul hβ
  refine ⟨sbHom hfus hfub hsb hbs, ?_, ?_⟩
  · intro c
    rw [sbHom, blockHom_E21]
    congr 1
    ext i j
    simp [blockE, blockP, vecMulVec_apply]
    field_simp
  · intro c
    rw [sbHom_E12, tvmSL_coe]

/-- **Lemma 13.1** (any size, membership form). `F` finite, `2 = 0`, `H ≤ SL_n(F)`,
`t = 1 + u fᵀ ∈ H`, `T = {c | 1 + c u fᵀ ∈ H}` with some `c ∈ T ∖ {0, 1}`, and `b ∈ H` a
transvection with `β = tr(N_b N_t) ≠ 0`. Then `F_2(T, β) ⊆ T`, and `1 + c N_b ∈ H` for `c ∈ T`. -/
theorem rootField_pair [Finite F] (h2 : (2 : F) = 0) (H : Subgroup (SpecialLinearGroup n F))
    {u f : n → F} (hfu : f ⬝ᵥ u = 0) (hu : u ≠ 0) (hf : f ≠ 0) (h1 : tvmSL hfu 1 ∈ H)
    {b : SpecialLinearGroup n F} (hb : b.IsTransvection) (hbH : b ∈ H)
    (hβ : trace (Nmat b * vecMulVec u f) ≠ 0)
    (hT : ∃ c, c ≠ 0 ∧ c ≠ 1 ∧ tvmSL hfu c ∈ H) :
    (Subfield.closure (insert (trace (Nmat b * vecMulVec u f)) {c | tvmSL hfu c ∈ H}) : Set F)
        ⊆ {c | tvmSL hfu c ∈ H} ∧
      ∀ c, tvmSL hfu c ∈ H → ∃ g ∈ H, (g : Matrix n n F) = 1 + c • Nmat b := by
  set T : Set F := {c | tvmSL hfu c ∈ H} with hTdef
  set β := trace (Nmat b * vecMulVec u f) with hβdef
  have hs : (tvmSL hfu 1).IsTransvection :=
    (isTransvection_iff _).2 ⟨u, f, hu, hf, hfu, by simp [tvmSL_coe]⟩
  have hNs : Nmat (tvmSL hfu 1) = vecMulVec u f := Nmat_tvmSL hfu
  obtain ⟨ι, hιb, hιs⟩ := exists_blockHom_lin hs hb (by rwa [hNs])
  rw [hNs, ← hβdef] at hιb
  rw [hNs] at hιs
  set L := Subfield.closure (insert β T)
  have hβL : β ∈ L := Subfield.subset_closure (Set.mem_insert _ _)
  have hTL : ∀ c ∈ T, c ∈ L := fun c hc => Subfield.subset_closure (Set.mem_insert_of_mem _ hc)
  set β' : L := ⟨β, hβL⟩
  have haT : ∃ a ∈ T, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨c, hc0, hc1, hcH⟩ := hT
    exact ⟨c, hcH, hc0, hc1⟩
  have hgen := closure_E12_E21_eq_top_even h2 T h1 haT β hβ
  set ψ := ι.comp (Matrix.SpecialLinearGroup.map L.subtype)
  have hψE12 : ∀ x : L, ψ (E12 x) = tvmSL hfu (x : F) := by
    intro x
    apply Subtype.ext
    simp only [ψ, MonoidHom.comp_apply, map_subtype_E12]
    rw [hιs, tvmSL_coe]
  have hψE21 : ∀ x : L, (ψ (E21 x) : Matrix n n F) = 1 + ((x : F) / β) • Nmat b := by
    intro x
    simp only [ψ, MonoidHom.comp_apply, map_subtype_E21]
    rw [← hιb]
    congr 3
    field_simp
  have hle : Subgroup.closure (insert (E21 β') (E12 '' {x : L | (x : F) ∈ T})) ≤ H.comap ψ := by
    rw [Subgroup.closure_le]
    rintro _ (rfl | ⟨x, hx, rfl⟩)
    · change ψ (E21 β') ∈ H
      have : ψ (E21 β') = b := by
        apply Subtype.ext
        rw [hψE21]
        simp [β', div_self hβ, Nmat]
      rw [this]; exact hbH
    · change ψ (E12 x) ∈ H
      rw [hψE12]; exact hx
  rw [hgen] at hle
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · have := hle (Subgroup.mem_top (E12 (⟨c, hc⟩ : L)))
    rw [Subgroup.mem_comap, hψE12] at this
    exact this
  · have hcβ : c * β ∈ L := L.mul_mem (hTL c hc) hβL
    refine ⟨ψ (E21 ⟨c * β, hcβ⟩), hle (Subgroup.mem_top _), ?_⟩
    rw [hψE21]
    congr 2
    field_simp

end Pair

/-! ### The parity lemma -/

section Parity

variable {F : Type*} [Field F]

/-- **Parity lemma**. `F` finite, `2 = 0`, `K ≤ F` a subfield, `x ∈ K` with `x ^ k ≠ x` whenever
`k * k = q`, and `a² + d a + e = 0` with `d, e ∈ K`, `d ≠ 0`. Then `a ∈ K`. Proof: `q = |K| ^
m`; `m` is odd since otherwise `x ^ (|K| ^ (m/2)) = x`. Frobenius `τ = (·)^|K|` maps `a` to a
root, so `τa = a` or `τa = a + d`; the second gives `a = τ^m a = a + d`. And `a ^ |K| = a`
forces `a ∈ K` by counting the roots of `X ^ |K| - X`. -/
theorem mem_of_quadratic [Finite F] (h2 : (2 : F) = 0) (K : Subfield F) {x d e a : F}
    (hxK : x ∈ K) (hx : ∀ k : ℕ, k * k = Nat.card F → x ^ k ≠ x) (hdK : d ∈ K) (heK : e ∈ K)
    (hd : d ≠ 0) (ha : a ^ 2 + d * a + e = 0) : a ∈ K := by
  classical
  let := Fintype.ofFinite F
  let : Fintype K := Fintype.ofFinite K
  have := charP_two h2
  set k := Fintype.card K with hk
  have hk1 : 1 < k := Fintype.one_lt_card
  have hfixKj : ∀ y ∈ K, ∀ j : ℕ, y ^ (k ^ j) = y := fun y hy j => by
    have := congrArg Subtype.val (FiniteField.pow_card_pow j (⟨y, hy⟩ : K))
    simpa using this
  have hfixK : ∀ y ∈ K, y ^ k = y := fun y hy => by simpa using hfixKj y hy 1
  have hadd : ∀ y z : F, (y + z) ^ k = y ^ k + z ^ k := fun y z => by
    rw [← FiniteField.frobeniusAlgHom_apply K F, ← FiniteField.frobeniusAlgHom_apply K F,
      ← FiniteField.frobeniusAlgHom_apply K F, map_add]
  have hq : Fintype.card F = k ^ Module.finrank K F := Module.card_eq_pow_finrank
  have hroot : (a ^ k) ^ 2 + d * a ^ k + e = 0 := by
    have := congrArg (· ^ k) ha
    rw [hadd, hadd, mul_pow, hfixK d hdK, hfixK e heK, zero_pow (by omega), ← pow_mul,
      mul_comm 2 k, pow_mul] at this
    exact this
  have hprod : (a ^ k + a) * (a ^ k + (a + d)) = 0 := by
    linear_combination hroot + ha + (a * a ^ k - e) * h2
  rcases mul_eq_zero.1 hprod with h | h
  · -- `a ^ k = a`: count the roots of `X ^ k - X`.
    have hak : a ^ k = a := eq_of_add_c2 h
    by_contra haK
    have hp0 := FiniteField.X_pow_card_sub_X_ne_zero F hk1
    have hS : insert a (Finset.univ.image (fun c : K => (c : F))) ⊆
        (Polynomial.X ^ k - Polynomial.X : Polynomial F).roots.toFinset := by
      intro y hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0]
      simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X]
      rcases Finset.mem_insert.1 hy with rfl | hy
      · rw [hak, sub_self]
      · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hy
        rw [hfixK _ c.2, sub_self]
    have hc1 := Finset.card_le_card hS
    have hnot : a ∉ Finset.univ.image (fun c : K => (c : F)) := by
      intro h'
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 h'
      exact haK c.2
    rw [Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ Subtype.coe_injective, Finset.card_univ] at hc1
    have hc2 := (Multiset.toFinset_card_le _).trans
      (Polynomial.card_roots' (Polynomial.X ^ k - Polynomial.X : Polynomial F))
    rw [FiniteField.X_pow_card_sub_X_natDegree_eq F hk1] at hc2
    omega
  · -- `a ^ k = a + d`: impossible, by parity of `m = [F : K]`.
    have hak : a ^ k = a + d := eq_of_add_c2 h
    exfalso
    rcases Nat.even_or_odd (Module.finrank K F) with ⟨j, hj⟩ | ⟨j, hj⟩
    · refine hx (k ^ j) ?_ (hfixKj x hxK j)
      rw [Nat.card_eq_fintype_card, hq, hj, pow_add]
    · have heven : ∀ i : ℕ, a ^ (k ^ (2 * i)) = a := by
        intro i
        induction i with
        | zero => simp
        | succ i ih =>
          rw [show 2 * (i + 1) = 2 * i + 2 by ring, pow_add, pow_mul, ih, sq, pow_mul, hak, hadd,
            hak, hfixK d hdK]
          linear_combination d * h2
      have := FiniteField.pow_card a
      rw [hq, hj, pow_succ, pow_mul, heven, hak] at this
      exact hd (by linear_combination this)

end Parity

/-! ### Lemma 13.2 in the gauge -/

section Gauge

variable {F : Type*} [Field F]

theorem gauge_u_ne (i : Fin 3) : (Pi.single i 1 : Fin 3 → F) ≠ 0 := by
  intro h
  have := congrFun h i
  simp at this

theorem gauge_f_ne {x y z a : F} (ha : a ≠ 0) (i : Fin 3) :
    (fun k => gaugeM x y z a k i) ≠ 0 := by
  intro h
  fin_cases i
  · exact ha (by simpa [gaugeM] using congrFun h 2)
  · have := congrFun h 0; simp [gaugeM] at this
  · have := congrFun h 1; simp [gaugeM] at this

/-- `rootField_pair` for `t = t_i` in `GenG`. -/
theorem gauge_pair [Finite F] (h2 : (2 : F) = 0) {x y z a : F} (ha : a ≠ 0) (i : Fin 3)
    {b : SpecialLinearGroup (Fin 3) F} (hb : b.IsTransvection) (hbH : b ∈ GenG x y z a)
    (hβ : trace (Nmat b * Nmat (tg x y z a i 1)) ≠ 0)
    (hT : ∃ c, c ≠ 0 ∧ c ≠ 1 ∧ tg x y z a i c ∈ GenG x y z a) :
    (Subfield.closure (insert (trace (Nmat b * Nmat (tg x y z a i 1)))
        {c | tg x y z a i c ∈ GenG x y z a}) : Set F) ⊆ {c | tg x y z a i c ∈ GenG x y z a} ∧
      ∀ c, tg x y z a i c ∈ GenG x y z a →
        ∃ g ∈ GenG x y z a, (g : Matrix (Fin 3) (Fin 3) F) = 1 + c • Nmat b := by
  rw [Nmat_tg] at hβ ⊢
  exact rootField_pair h2 (GenG x y z a) (gaugeM_dot x y z a i) (gauge_u_ne i) (gauge_f_ne ha i)
    (tg_mem_GenG x y z a i) hb hbH hβ hT

/-- `R_i ⊆ R_j` from the pair `(t_i, t_j)`. -/
theorem gauge_root_subset [Finite F] (h2 : (2 : F) = 0) {x y z a : F} (ha : a ≠ 0) (i j : Fin 3)
    (hβ : trace (Nmat (tg x y z a j 1) * Nmat (tg x y z a i 1)) ≠ 0)
    (hT : ∃ c, c ≠ 0 ∧ c ≠ 1 ∧ tg x y z a i c ∈ GenG x y z a) {c : F}
    (hc : tg x y z a i c ∈ GenG x y z a) : tg x y z a j c ∈ GenG x y z a := by
  obtain ⟨g, hg, hge⟩ := (gauge_pair h2 ha i (tg_isTransvection ha j) (tg_mem_GenG x y z a j)
    hβ hT).2 c hc
  convert hg
  apply Subtype.ext
  rw [hge, Nmat_tg, tg_coe]

theorem trace_tg01 (x y z a : F) : trace (Nmat (tg x y z a 0 1) * Nmat (tg x y z a 1 1)) = x := by
  rw [Nmat_tg, Nmat_tg, trace_N_mul_N]
  simp [gaugeM, dotProduct, Fin.sum_univ_three]

/-- The partner `b' = t_1 t_2 t_1⁻¹` of `t_0`: `tr(N_{b'} N_0) = y + xyz/a - a - xz`. -/
theorem trace_conj_tg {x y z a : F} (ha : a ≠ 0) :
    trace (Nmat (tg x y z a 1 1 * tg x y z a 2 1 * (tg x y z a 1 1)⁻¹) * Nmat (tg x y z a 0 1)) =
      y + x * y * z / a - a - x * z := by
  rw [tg_inv, Nmat, Nmat_tg]
  simp only [coe_mul, tg_coe]
  simp [gaugeM, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three, Pi.single_apply]
  field_simp
  ring

/-- **Lemma 13.2 in the gauge, linear case forced by `hx`.** Over a finite field of
characteristic `2`, if `GenG = ⟨t_0, t_1, t_2⟩` contains `t_0(c)` with `c ∉ {0, 1}`, there is a
subfield `K ∋ x, y, z, a` with `t_i(c) ∈ GenG` for all `i` and `c ∈ K`. -/
theorem gauge_rootField [Finite F] (h2 : (2 : F) = 0) {x y z a : F} (ha : a ≠ 0)
    (hxyz : x * y * z ≠ 0) (hd : triD x y z a ≠ 0)
    (hx : ∀ k : ℕ, k * k = Nat.card F → x ^ k ≠ x)
    (hc : ∃ c, c ≠ 0 ∧ c ≠ 1 ∧ tg x y z a 0 c ∈ GenG x y z a) :
    ∃ K : Subfield F, x ∈ K ∧ y ∈ K ∧ z ∈ K ∧ a ∈ K ∧
      ∀ i : Fin 3, ∀ c ∈ K, tg x y z a i c ∈ GenG x y z a := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hxyz
  have hy0 : y ≠ 0 := by rintro rfl; simp at hxyz
  have hz0 : z ≠ 0 := by rintro rfl; simp at hxyz
  set G := GenG x y z a
  -- `R_0 ⊆ R_1`, `R_0 ⊆ R_2`, `R_1 ⊆ R_0`.
  have h01 : ∀ c, tg x y z a 0 c ∈ G → tg x y z a 1 c ∈ G := fun c =>
    gauge_root_subset h2 ha 0 1 (by rw [trace_tg_one_zero]; exact hx0) hc
  have h02 : ∀ c, tg x y z a 0 c ∈ G → tg x y z a 2 c ∈ G := fun c =>
    gauge_root_subset h2 ha 0 2 (by rw [trace_tg_two_zero _ _ _ _ ha]; exact hy0) hc
  have hc1 : ∃ c, c ≠ 0 ∧ c ≠ 1 ∧ tg x y z a 1 c ∈ G := by
    obtain ⟨c, h0, h1, h⟩ := hc
    exact ⟨c, h0, h1, h01 c h⟩
  have h10 : ∀ c, tg x y z a 1 c ∈ G → tg x y z a 0 c ∈ G := fun c =>
    gauge_root_subset h2 ha 1 0 (by rw [trace_tg01]; exact hx0) hc1
  -- `K = F_2(R_0, x) = R_0`.
  have hK := (gauge_pair h2 ha 0 (tg_isTransvection ha 1) (tg_mem_GenG x y z a 1)
    (by rw [trace_tg_one_zero]; exact hx0) hc).1
  rw [trace_tg_one_zero] at hK
  set K := Subfield.closure (insert x {c | tg x y z a 0 c ∈ G})
  have hKR : ∀ c, c ∈ K ↔ tg x y z a 0 c ∈ G := fun c =>
    ⟨fun h => hK h, fun h => Subfield.subset_closure (Set.mem_insert_of_mem _ h)⟩
  have hxK : x ∈ K := Subfield.subset_closure (Set.mem_insert _ _)
  have hyK : y ∈ K := by
    have := (gauge_pair h2 ha 0 (tg_isTransvection ha 2) (tg_mem_GenG x y z a 2)
      (by rw [trace_tg_two_zero _ _ _ _ ha]; exact hy0) hc).1
    rw [trace_tg_two_zero _ _ _ _ ha] at this
    exact (hKR y).2 (this (Subfield.subset_closure (Set.mem_insert _ _)))
  have hzK : z ∈ K := by
    have := (gauge_pair h2 ha 1 (tg_isTransvection ha 2) (tg_mem_GenG x y z a 2)
      (by rw [trace_tg_two_one]; exact hz0) hc1).1
    rw [trace_tg_two_one] at this
    exact (hKR z).2 (h10 z (this (Subfield.subset_closure (Set.mem_insert _ _))))
  -- `d ∈ K`, via the partner `b' = t_1 t_2 t_1⁻¹`.
  have hdK : triD x y z a ∈ K := by
    have hdw : triD x y z a = (y + x * y * z / a - a - x * z) + y + x * z := by
      unfold triD; linear_combination (a - y) * h2
    by_cases hw : y + x * y * z / a - a - x * z = 0
    · rw [hdw, hw, zero_add]
      exact K.add_mem hyK (K.mul_mem hxK hzK)
    · set b' := tg x y z a 1 1 * tg x y z a 2 1 * (tg x y z a 1 1)⁻¹
      have hb' : b'.IsTransvection := isTransvection_conj _ _ (tg_isTransvection ha 2)
      have hb'G : b' ∈ G := G.mul_mem (G.mul_mem (tg_mem_GenG x y z a 1)
        (tg_mem_GenG x y z a 2)) (G.inv_mem (tg_mem_GenG x y z a 1))
      have := (gauge_pair h2 ha 0 hb' hb'G (by rw [trace_conj_tg ha]; exact hw) hc).1
      rw [trace_conj_tg ha] at this
      have hwK := (hKR _).2 (this (Subfield.subset_closure (Set.mem_insert _ _)))
      rw [hdw]
      exact K.add_mem (K.add_mem hwK hyK) (K.mul_mem hxK hzK)
  -- `a ∈ K` by the parity lemma.
  have haK : a ∈ K := by
    have hda : triD x y z a * a = a ^ 2 + x * y * z := by unfold triD; field_simp
    refine mem_of_quadratic h2 K hxK hx hdK (K.mul_mem (K.mul_mem hxK hyK) hzK) hd ?_
    linear_combination hda + (a ^ 2 + x * y * z) * h2
  refine ⟨K, hxK, hyK, hzK, haK, fun i c hcK => ?_⟩
  have h0 := (hKR c).1 hcK
  fin_cases i
  · exact h0
  · exact h01 c h0
  · exact h02 c h0

end Gauge

end Cited.Halasi
