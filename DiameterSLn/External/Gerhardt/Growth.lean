import DiameterSLn.External.Gerhardt.LieDense
import DiameterSLn.External.Gerhardt.LieBracket

/-!
# Growth lemmas: one row of the Lie algebra plus irreducibility gives density

Notation: for `u ∈ V = F^N` and a functional `φ` (a row vector, `φ(v) = φ ⬝ᵥ v`), `u ⊗ φ = vecMulVec
u φ` (`v ↦ φ(v) u`). For subspaces `U, C` put `𝔩(U, C) = {X ∈ sl(V) : X C = 0, X U ⊆ U}` (`leviAlg U
C`; `≅ sl(U)` when `V = U ⊕ C`).

* **G3, Lie growth** (`lieGrowth_traceZero_mem`). Let `L ⊆ Mat_N(F)` be a subspace with
  `[L, L] ⊆ L` and `Ad(h) L ⊆ L` for `h ∈ H`, `H ≤ SL_N(F)` irreducible. If `u₀ ⊗ u₀^⊥ ⊆ L` for
  some `u₀ ≠ 0`, then `L` contains every trace-zero matrix. *Proof.* `𝒰 = {u : u ⊗ u^⊥ ⊆ L}` is
  `H`-stable (`Ad(g)(u ⊗ φ) = gu ⊗ φ g⁻¹`) and closed under scalars; for independent `u, u' ∈ 𝒰`,
  `v = u + u'`, `φ(v) = 0`, `φ(u) = a ≠ 0`: with `ρ(u) = 0, ρ(u') = 1, ρ'(u) = 1, ρ'(u') = 0`,
  `ψ = φ + aρ ∈ u'^⊥`, `χ = φ − aρ' ∈ u^⊥`, one has
  `[u' ⊗ ψ, u ⊗ χ] = a v ⊗ φ − a² u' ⊗ ρ' + a² u ⊗ ρ`. So `𝒰 = V`, and the `u ⊗ φ`, `φ(u) = 0`,
  span `sl(V)`.
* **Density** (`isZariskiDense_of_row_le_lieSub`): G3 for `L = lieSub H` (T2, T3) and T6.
* **G2, group growth, Lie version** (`isZariskiDense_of_rowTransvections_le_zclSub`,
  `isZariskiDense_of_Q_le_zclSub`): if `H` is irreducible and `H̄ = zclSub H` contains
  `Q(U₀) = {g : (g − 1) V ⊆ U₀}` for some `U₀ ≠ 0` (it suffices: all `1 + u₀ ⊗ φ`, `φ(u₀) = 0`,
  for one `u₀ ≠ 0`), then `H` is Zariski dense. The line `t ↦ 1 + t u₀ ⊗ φ` gives `u₀ ⊗ φ ∈ L`.
* **G4, two Levis** (`row_mem_of_twoLevi`, `inf_sup_span_le`): if `L ⊇ 𝔩(U, C) + 𝔩(U', C')` and
  `u₀ ∈ U ∩ U'` with `(C + Fu₀) ∩ (C' + Fu₀) = Fu₀`, then `u₀ ⊗ u₀^⊥ ⊆ L`; sufficient:
  `C ∩ C' = 0`, `u₀ ∉ C + C'`.
* **G5, irreducibility for free** (`le_or_le_of_leviAlg`): if `V = U ⊕ C`, `dim U ≥ 2` and
  `L ⊇ 𝔩(U, C)`, every `L`-stable `Y` satisfies `Y ⊆ C` or `Y ⊇ U`.
* **The combination** (`isZariskiDense_of_twoLevi`): if `lieSub H ⊇ 𝔩(U, C), 𝔩(gU, gC)` for some
  `g ∈ H` with `C ∩ gC = 0`, `U ∩ gU ⊄ C + gC`, `dim U ≥ 2`, and no proper subspace `⊇ U` is
  `H`-stable, then `H` is Zariski dense. (`H`-stable subspaces are `lieSub H`-stable:
  `mulVec_mem_of_lieSub`.)
-/

open MvPolynomial Matrix BDH BDH.StarAux

namespace Cited.Gerhardt

section Linear

variable {F : Type*} [Field F] {n : Type*} [Fintype n] [DecidableEq n]

/-- `H ≤ SL_N(F)` acts **irreducibly** on `F^N`: the only `H`-stable subspaces are `0` and `F^N`. -/
def IsIrredSub (H : Subgroup (SpecialLinearGroup n F)) : Prop :=
  ∀ W : Submodule F (n → F), (∀ g ∈ H, ∀ w ∈ W, (g : Matrix n n F) *ᵥ w ∈ W) → W = ⊥ ∨ W = ⊤

/-- The Levi-type subalgebra `𝔩(U, C) = {X ∈ sl(V) : X C = 0, X U ⊆ U}`. -/
def leviAlg (U C : Submodule F (n → F)) : Set (Matrix n n F) :=
  {X | X.trace = 0 ∧ (∀ c ∈ C, X *ᵥ c = 0) ∧ ∀ u ∈ U, X *ᵥ u ∈ U}

namespace LieGrowthAux

/-- A functional on `F^n` is the dot product with the vector of its values on the basis. -/
theorem dotProduct_dual (f : Module.Dual F (n → F)) (x : n → F) :
    (fun j => f (Pi.single j 1)) ⬝ᵥ x = f x := by
  conv_rhs => rw [LinearMap.pi_apply_eq_sum_univ f x]
  simp only [dotProduct, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]
  congr 2
  funext j
  simp [Pi.single_apply, eq_comm]

/-- Separation: for `x ∉ p` there is `ρ` with `ρ(x) = 1` and `ρ(p) = 0`. -/
theorem exists_sep {p : Submodule F (n → F)} {x : n → F} (hx : x ∉ p) :
    ∃ ρ : n → F, ρ ⬝ᵥ x = 1 ∧ ∀ y ∈ p, ρ ⬝ᵥ y = 0 := by
  obtain ⟨f, hf, hp⟩ := p.exists_dual_map_eq_bot_of_notMem hx inferInstance
  refine ⟨(f x)⁻¹ • fun j => f (Pi.single j 1), ?_, fun y hy => ?_⟩
  · rw [smul_dotProduct, dotProduct_dual, smul_eq_mul, inv_mul_cancel₀ hf]
  · have : f y ∈ p.map f := Submodule.mem_map_of_mem hy
    rw [hp, Submodule.mem_bot] at this
    rw [smul_dotProduct, dotProduct_dual, this, smul_zero]

/-- The dot product with `φ`, as a functional. -/
def dotL (φ : n → F) : Module.Dual F (n → F) where
  toFun x := φ ⬝ᵥ x
  map_add' := dotProduct_add φ
  map_smul' c x := dotProduct_smul c φ x

omit [DecidableEq n] in
theorem vecMulVec_mulVec' (u φ x : n → F) : vecMulVec u φ *ᵥ x = (φ ⬝ᵥ x) • u := by
  rw [vecMulVec_mulVec, op_smul_eq_smul]

omit [DecidableEq n] in
/-- `vecMulVec u φ = 0` if `N ≤ 1` and `φ(u) = 0`. -/
theorem vecMulVec_eq_zero_of_card (hn : Fintype.card n ≤ 1) {u φ : n → F} (h : φ ⬝ᵥ u = 0) :
    vecMulVec u φ = 0 := by
  have hs : Subsingleton n := Fintype.card_le_one_iff_subsingleton.1 hn
  ext i j
  rw [Subsingleton.elim j i, vecMulVec_apply, Matrix.zero_apply]
  have : φ ⬝ᵥ u = φ i * u i := by
    rw [dotProduct, Finset.sum_eq_single i (fun b _ hb => absurd (Subsingleton.elim b i) hb)
      (by simp)]
  rw [this] at h
  rw [mul_comm, h]

/-- `𝒰 = {u : u ⊗ u^⊥ ⊆ L}`. -/
def rowSub (L : Submodule F (Matrix n n F)) (hB : ∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L) :
    Submodule F (n → F) where
  carrier := {u | ∀ φ : n → F, φ ⬝ᵥ u = 0 → vecMulVec u φ ∈ L}
  zero_mem' φ _ := by rw [zero_vecMulVec]; exact L.zero_mem
  smul_mem' c u hu φ hφ := by
    rw [smul_vecMulVec]
    by_cases hc : c = 0
    · rw [hc, zero_smul]; exact L.zero_mem
    · refine L.smul_mem c (hu φ ?_)
      rw [dotProduct_smul, smul_eq_mul] at hφ
      exact (mul_eq_zero.1 hφ).resolve_left hc
  add_mem' {u u'} hu hu' φ hφ := by
    set a := φ ⬝ᵥ u with ha_def
    have ha' : φ ⬝ᵥ u' = -a := by
      rw [dotProduct_add] at hφ; linear_combination hφ
    by_cases ha : a = 0
    · rw [add_vecMulVec]
      exact L.add_mem (hu φ ha) (hu' φ (by rw [ha', ha, neg_zero]))
    by_cases hdep : u' ∈ F ∙ u
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hdep
      rw [dotProduct_smul, smul_eq_mul, ← ha_def] at ha'
      have hc : c = -1 := mul_right_cancel₀ ha (by linear_combination ha')
      rw [hc, neg_one_smul, add_neg_cancel, zero_vecMulVec]
      exact L.zero_mem
    have hu0 : u ≠ 0 := by
      rintro rfl; exact ha (by rw [ha_def, dotProduct_zero])
    have hdep' : u ∉ F ∙ u' := by
      intro h
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 h
      have hb0 : b ≠ 0 := by rintro rfl; exact hu0 (by rw [← hb, zero_smul])
      exact hdep (Submodule.mem_span_singleton.2 ⟨b⁻¹, by rw [← hb, smul_smul,
        inv_mul_cancel₀ hb0, one_smul]⟩)
    obtain ⟨ρ, hρu', hρ⟩ := exists_sep hdep
    have hρu : ρ ⬝ᵥ u = 0 := hρ u (Submodule.mem_span_singleton_self u)
    obtain ⟨ρ', hρ'u, hρ'⟩ := exists_sep hdep'
    have hρ'u' : ρ' ⬝ᵥ u' = 0 := hρ' u' (Submodule.mem_span_singleton_self u')
    set ψ := φ + a • ρ
    set χ := φ - a • ρ'
    have hψu' : ψ ⬝ᵥ u' = 0 := by
      simp only [ψ, add_dotProduct, smul_dotProduct, hρu', ha', smul_eq_mul]; ring
    have hχu : χ ⬝ᵥ u = 0 := by
      simp only [χ, sub_dotProduct, smul_dotProduct, hρ'u, ← ha_def, smul_eq_mul]; ring
    have hψu : ψ ⬝ᵥ u = a := by
      simp only [ψ, add_dotProduct, smul_dotProduct, hρu, ← ha_def, smul_eq_mul]; ring
    have hχu' : χ ⬝ᵥ u' = -a := by
      simp only [χ, sub_dotProduct, smul_dotProduct, hρ'u', ha', smul_eq_mul]; ring
    have hbr := hB _ (hu' ψ hψu') _ (hu χ hχu)
    have key : vecMulVec u' ψ * vecMulVec u χ - vecMulVec u χ * vecMulVec u' ψ =
        a • vecMulVec (u + u') φ - (a * a) • vecMulVec u' ρ' + (a * a) • vecMulVec u ρ := by
      rw [vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec, hψu, hχu']
      ext i j
      simp only [ψ, χ, vecMulVec_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [key] at hbr
    have h2 : a • vecMulVec (u + u') φ ∈ L := by
      have := L.add_mem (L.sub_mem hbr (L.smul_mem (a * a) (hu ρ hρu)))
        (L.smul_mem (a * a) (hu' ρ' hρ'u'))
      convert this using 1
      abel
    have := L.smul_mem a⁻¹ h2
    rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at this

omit [Fintype n] in
theorem single_eq_vecMulVec (i j : n) :
    single i j (1 : F) = vecMulVec (Pi.single i 1) (Pi.single j 1) := by
  ext a b
  rw [single_apply, vecMulVec_apply]
  rcases eq_or_ne a i with rfl | ha
  · rcases eq_or_ne b j with rfl | hb
    · simp
    · simp [Ne.symm hb]
  · simp [Ne.symm ha]

/-- The rank-one matrices `u ⊗ φ`, `φ(u) = 0`, span `sl_N`. -/
theorem traceZero_mem_of_rows (L : Submodule F (Matrix n n F))
    (hrow : ∀ u φ : n → F, φ ⬝ᵥ u = 0 → vecMulVec u φ ∈ L) :
    ∀ Y : Matrix n n F, Y.trace = 0 → Y ∈ L := by
  have hE : ∀ i j, i ≠ j → single i j (1 : F) ∈ L := by
    intro i j hij
    rw [single_eq_vecMulVec]
    exact hrow _ _ (by rw [dotProduct_single, Pi.single_eq_of_ne hij, zero_mul])
  have hH : ∀ i j, single i i (1 : F) - single j j 1 ∈ L := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    have h1 := hrow (Pi.single i 1 + Pi.single j 1) (Pi.single i 1 - Pi.single j 1) (by
      simp [dotProduct_add, hij, Ne.symm hij])
    have := L.sub_mem (L.add_mem h1 (hE i j hij)) (hE j i (Ne.symm hij))
    rw [add_vecMulVec, vecMulVec_sub, vecMulVec_sub, ← single_eq_vecMulVec,
      ← single_eq_vecMulVec, ← single_eq_vecMulVec, ← single_eq_vecMulVec] at this
    convert this using 1
    abel
  rcases isEmpty_or_nonempty n with hn | ⟨⟨k⟩⟩
  · intro Y _
    rw [Subsingleton.elim Y 0]; exact L.zero_mem
  intro Y hY
  let T : n → n → Matrix n n F := fun i j =>
    if i = j then single i i 1 - single k k 1 else single i j 1
  have hTmem : ∀ i j, T i j ∈ L := by
    intro i j
    by_cases hij : i = j
    · subst hij; simpa [T] using hH i k
    · simpa [T, hij] using hE i j hij
  have hT : ∀ i j, Y i j • T i j =
      Y i j • single i j 1 - if i = j then Y i i • single k k 1 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [T, smul_sub]
    · simp [T, hij]
  have hYsum : Y = ∑ i, ∑ j, Y i j • T i j := by
    simp only [hT, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.sum_smul, show ∑ i, Y i i = Y.trace from rfl, hY, zero_smul, sub_zero]
    conv_lhs => rw [matrix_eq_sum_single Y]
    simp [smul_single]
  rw [hYsum]
  exact L.sum_mem fun i _ => L.sum_mem fun j _ => L.smul_mem _ (hTmem i j)

end LieGrowthAux

open LieGrowthAux

/-- **Lemma G3 (Lie growth).** Let `L ⊆ Mat_N(F)` be a subspace closed under brackets and under
`Ad(h)`, `h ∈ H`, with `H ≤ SL_N(F)` irreducible. If `u₀ ⊗ u₀^⊥ ⊆ L` for some `u₀ ≠ 0`, then `L`
contains every trace-zero matrix. -/
theorem lieGrowth_traceZero_mem (L : Submodule F (Matrix n n F))
    (H : Subgroup (SpecialLinearGroup n F))
    (hB : ∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L)
    (hAd : ∀ g ∈ H, ∀ X ∈ L,
      (g : Matrix n n F) * X * ((g⁻¹ : SpecialLinearGroup n F) : Matrix n n F) ∈ L)
    (hH : IsIrredSub H) {u₀ : n → F} (hu₀ : u₀ ≠ 0)
    (hrow : ∀ φ : n → F, φ ⬝ᵥ u₀ = 0 → vecMulVec u₀ φ ∈ L) :
    ∀ X : Matrix n n F, X.trace = 0 → X ∈ L := by
  have hstab : ∀ g ∈ H, ∀ u ∈ rowSub L hB, (g : Matrix n n F) *ᵥ u ∈ rowSub L hB := by
    intro g hg u hu φ hφ
    have h1 := hAd g hg _ (hu (φ ᵥ* (g : Matrix n n F)) (by rwa [← dotProduct_mulVec]))
    have hgg : (g : Matrix n n F) * ((g⁻¹ : SpecialLinearGroup n F) : Matrix n n F) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    rw [mul_vecMulVec, vecMulVec_mul, vecMul_vecMul, hgg, vecMul_one] at h1
    exact h1
  rcases hH _ hstab with h | h
  · exact absurd ((Submodule.eq_bot_iff _).1 h u₀ hrow) hu₀
  · exact traceZero_mem_of_rows L fun u φ hφ =>
      (show u ∈ rowSub L hB from h ▸ Submodule.mem_top) φ hφ

/-- **Lemma G4 (two Levis).** If `L ⊇ 𝔩(U, C) + 𝔩(U', C')` and `u₀ ∈ U ∩ U'` satisfies
`(C + Fu₀) ∩ (C' + Fu₀) = Fu₀` (the inclusion `⊆` suffices), then `u₀ ⊗ u₀^⊥ ⊆ L`. -/
theorem row_mem_of_twoLevi (L : Submodule F (Matrix n n F)) {U C U' C' : Submodule F (n → F)}
    (hL : leviAlg U C ⊆ L) (hL' : leviAlg U' C' ⊆ L) {u₀ : n → F} (hu : u₀ ∈ U) (hu' : u₀ ∈ U')
    (hint : (C ⊔ F ∙ u₀) ⊓ (C' ⊔ F ∙ u₀) ≤ F ∙ u₀) :
    ∀ φ : n → F, φ ⬝ᵥ u₀ = 0 → vecMulVec u₀ φ ∈ L := by
  intro φ hφ
  have hmem : dotL φ ∈ ((C ⊔ F ∙ u₀) ⊓ (C' ⊔ F ∙ u₀)).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hint hw)
    change φ ⬝ᵥ (c • u₀) = 0
    rw [dotProduct_smul, hφ, smul_zero]
  rw [Subspace.dualAnnihilator_inf_eq, Submodule.mem_sup] at hmem
  obtain ⟨α, hα, β, hβ, hαβ⟩ := hmem
  rw [Submodule.mem_dualAnnihilator] at hα hβ
  -- a functional killing `C + Fu₀` gives an element of `𝔩(U, C)`
  have hlevi : ∀ {U C : Submodule F (n → F)}, u₀ ∈ U → ∀ α : Module.Dual F (n → F),
      (∀ w ∈ C ⊔ F ∙ u₀, α w = 0) → vecMulVec u₀ (fun j => α (Pi.single j 1)) ∈ leviAlg U C := by
    intro U C hu α hα
    refine ⟨?_, fun c hc => ?_, fun v _ => ?_⟩
    · rw [trace_vecMulVec, dotProduct_comm, dotProduct_dual]
      exact hα _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u₀))
    · rw [vecMulVec_mulVec', dotProduct_dual, hα c (Submodule.mem_sup_left hc), zero_smul]
    · rw [vecMulVec_mulVec']; exact U.smul_mem _ hu
  have hφ' : φ = (fun j => α (Pi.single j 1)) + fun j => β (Pi.single j 1) := by
    funext j
    have := congrArg (fun f : Module.Dual F (n → F) => f (Pi.single j 1)) hαβ
    simp only [LinearMap.add_apply] at this
    rw [Pi.add_apply, this]
    change φ j = φ ⬝ᵥ Pi.single j 1
    rw [dotProduct_single, mul_one]
  rw [hφ', vecMulVec_add]
  exact L.add_mem (hL (hlevi hu α hα)) (hL' (hlevi hu' β hβ))

omit [Fintype n] [DecidableEq n] in
/-- The sufficient condition of G4: `C ∩ C' = 0` and `u₀ ∉ C + C'` give
`(C + Fu₀) ∩ (C' + Fu₀) ⊆ Fu₀`. -/
theorem inf_sup_span_le {C C' : Submodule F (n → F)} {u₀ : n → F} (hCC' : C ⊓ C' = ⊥)
    (hu : u₀ ∉ C ⊔ C') : (C ⊔ F ∙ u₀) ⊓ (C' ⊔ F ∙ u₀) ≤ F ∙ u₀ := by
  rintro x ⟨hx, hx'⟩
  obtain ⟨c, hc, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨c', hc', y', hy', hxe⟩ := Submodule.mem_sup.1 hx'
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy'
  have hdiff : c - c' = (b - a) • u₀ := by rw [sub_smul]; linear_combination hxe.symm
  by_cases hab : b - a = 0
  · rw [hab, zero_smul, sub_eq_zero] at hdiff
    subst hdiff
    have : c ∈ C ⊓ C' := ⟨hc, hc'⟩
    rw [hCC', Submodule.mem_bot] at this
    rw [this, zero_add]
    exact Submodule.mem_span_singleton.2 ⟨a, rfl⟩
  · exact absurd (by
      have : u₀ = (b - a)⁻¹ • (c + -c') := by
        rw [← sub_eq_add_neg, hdiff, smul_smul, inv_mul_cancel₀ hab, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.add_mem_sup hc (C'.neg_mem hc'))) hu

/-- **Lemma G5 (irreducibility for free).** If `V = U ⊕ C`, `dim U ≥ 2` and `L ⊇ 𝔩(U, C)`, then
every `L`-stable subspace `Y` satisfies `Y ⊆ C` or `Y ⊇ U`. -/
theorem le_or_le_of_leviAlg (L : Set (Matrix n n F)) {U C : Submodule F (n → F)}
    (hUC : IsCompl U C) (hU : 2 ≤ Module.finrank F U) (hL : leviAlg U C ⊆ L)
    {Y : Submodule F (n → F)} (hY : ∀ X ∈ L, ∀ y ∈ Y, X *ᵥ y ∈ Y) : Y ≤ C ∨ U ≤ Y := by
  by_cases hYC : Y ≤ C
  · exact Or.inl hYC
  right
  obtain ⟨y, hyY, hyC⟩ := Set.not_subset.1 hYC
  have hy : y ∈ U ⊔ C := by rw [hUC.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨u, huU, c, hcC, rfl⟩ := Submodule.mem_sup.1 hy
  have hu0 : u ≠ 0 := by rintro rfl; exact hyC (by rw [zero_add]; exact hcC)
  -- every `u' ∈ U ∖ Fu` lies in `Y`
  have hout : ∀ u' ∈ U, u' ∉ F ∙ u → u' ∈ Y := by
    intro u' hu'U hu'
    have hsep : u ∉ C ⊔ F ∙ u' := by
      intro h
      obtain ⟨c₁, hc₁, w, hw, hcw⟩ := Submodule.mem_sup.1 h
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hw
      have hc₁U : c₁ ∈ U := by
        have : c₁ = u - b • u' := by rw [← hcw]; abel
        rw [this]; exact U.sub_mem huU (U.smul_mem b hu'U)
      have hc₁0 : c₁ = 0 := by
        have : c₁ ∈ U ⊓ C := ⟨hc₁U, hc₁⟩
        rwa [hUC.inf_eq_bot, Submodule.mem_bot] at this
      rw [hc₁0, zero_add] at hcw
      have hb0 : b ≠ 0 := by rintro rfl; exact hu0 (by rw [← hcw, zero_smul])
      exact hu' (Submodule.mem_span_singleton.2 ⟨b⁻¹, by rw [← hcw, smul_smul,
        inv_mul_cancel₀ hb0, one_smul]⟩)
    obtain ⟨ρ, hρu, hρ⟩ := exists_sep hsep
    have hX : vecMulVec u' ρ ∈ leviAlg U C := by
      refine ⟨?_, fun c' hc' => ?_, fun v _ => ?_⟩
      · rw [trace_vecMulVec, dotProduct_comm]
        exact hρ _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u'))
      · rw [vecMulVec_mulVec', hρ c' (Submodule.mem_sup_left hc'), zero_smul]
      · rw [vecMulVec_mulVec']; exact U.smul_mem _ hu'U
    have := hY _ (hL hX) _ hyY
    rwa [vecMulVec_mulVec', dotProduct_add, hρu, hρ c (Submodule.mem_sup_left hcC), add_zero,
      one_smul] at this
  -- some `w ∈ U ∖ Fu`, as `dim U ≥ 2`
  obtain ⟨w, hwU, hw⟩ : ∃ w ∈ U, w ∉ F ∙ u := by
    by_contra hc
    push Not at hc
    have := Submodule.finrank_mono (show U ≤ F ∙ u from hc)
    rw [finrank_span_singleton hu0] at this
    omega
  intro u' hu'U
  by_cases hu' : u' ∈ F ∙ u
  · have h1 : u' + w ∈ Y := hout _ (U.add_mem hu'U hwU) fun h => hw (by
      have := (F ∙ u).sub_mem h hu'
      rwa [add_sub_cancel_left] at this)
    have := Y.sub_mem h1 (hout w hwU hw)
    rwa [add_sub_cancel_right] at this
  · exact hout u' hu'U hu'

end Linear

section Dense

variable {F : Type} [Field F] {n : Type} [Fintype n] [DecidableEq n]

open Cited.LieDimAux LieGrowthAux

/-- **Density from one row.** If `H ≤ SL_N(F)` (`F` algebraically closed) is irreducible and its
Lie algebra contains `u₀ ⊗ u₀^⊥` for some `u₀ ≠ 0`, then `H` is Zariski dense (G3, T2, T3, T6). -/
theorem isZariskiDense_of_row_le_lieSub [IsAlgClosed F] (H : Subgroup (SpecialLinearGroup n F))
    (hH : IsIrredSub H) {u₀ : n → F} (hu₀ : u₀ ≠ 0)
    (hrow : ∀ φ : n → F, φ ⬝ᵥ u₀ = 0 → matPt (vecMulVec u₀ φ) ∈ lieSub H) :
    IsZariskiDense H := by
  let L := (lieSub H).comap (matPtLin (K := F) (n := n))
  have hmem : ∀ X, X ∈ L ↔ matPt X ∈ lieSub H := fun X => Iff.rfl
  have hall := lieGrowth_traceZero_mem L H
    (fun X hX Y hY => (hmem _).2 (lieBracket_mem_tangentSpace H ((hmem X).1 hX) ((hmem Y).1 hY)))
    (fun g hg X hX => (hmem _).2 (conj_mem_lieSub H (le_zclSub H hg) ((hmem X).1 hX)))
    hH hu₀ (fun φ hφ => (hmem _).2 (hrow φ hφ))
  exact isZariskiDense_of_traceZero_le_lieSub H fun X hX => (hmem X).1 (hall X hX)

/-- `truncExp (t X) = 1 + t X` for `X² = 0`, `N ≥ 2`. -/
theorem truncExp_of_sq_eq_zero {X : Matrix n n F} (hX : X * X = 0) (hn : 2 ≤ Fintype.card n)
    (t : F) : truncExp (t • X) = 1 + t • X := by
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card n = k + 2 := ⟨Fintype.card n - 2, by omega⟩
  rw [truncExp, hk, Finset.sum_range_succ', Finset.sum_range_succ']
  have : ∀ i, (t • X) ^ (i + 1 + 1) = 0 := fun i => by
    rw [pow_succ, pow_succ, Matrix.mul_assoc, smul_mul_smul, hX, smul_zero, Matrix.mul_zero]
  simp only [this, smul_zero, Finset.sum_const_zero, zero_add, pow_one, pow_zero,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
  abel

/-- **Lemma G2 (group growth), Lie version, row form.** If `H ≤ SL_N(F)` (`F` algebraically
closed) is irreducible and its Zariski closure contains all transvections `1 + u₀ ⊗ φ`,
`φ(u₀) = 0`, for one `u₀ ≠ 0` (i.e. `Q(Fu₀) ⊆ H̄`), then `H` is Zariski dense. -/
theorem isZariskiDense_of_rowTransvections_le_zclSub [IsAlgClosed F]
    (H : Subgroup (SpecialLinearGroup n F)) (hH : IsIrredSub H) {u₀ : n → F} (hu₀ : u₀ ≠ 0)
    (hQ : ∀ φ : n → F, φ ⬝ᵥ u₀ = 0 → ∀ g : SpecialLinearGroup n F,
      (g : Matrix n n F) = 1 + vecMulVec u₀ φ → g ∈ zclSub H) :
    IsZariskiDense H := by
  refine isZariskiDense_of_row_le_lieSub H hH hu₀ fun φ hφ => ?_
  by_cases hn : 2 ≤ Fintype.card n
  · have hX : vecMulVec u₀ φ * vecMulVec u₀ φ = 0 := by
      rw [vecMulVec_mul_vecMulVec, hφ, zero_smul, vecMulVec_zero]
    rw [← lieSub_zclSub]
    refine mem_tangentSpace_of_curve (zclSub H) _ hn fun t => ?_
    have hdet : (1 + vecMulVec u₀ (t • φ)).det = 1 := by
      rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, smul_dotProduct, hφ,
        smul_zero, add_zero]
    refine ⟨⟨_, hdet⟩, hQ (t • φ) (by rw [smul_dotProduct, hφ, smul_zero]) _ rfl, ?_⟩
    rw [truncExp_of_sq_eq_zero hX hn, ← vecMulVec_smul]
  · rw [vecMulVec_eq_zero_of_card (by omega) hφ]
    exact (lieSub H).zero_mem

/-- **Lemma G2 (group growth), Lie version** If `H ≤ SL_N(F)` (`F` algebraically
closed) is irreducible and `H̄ = zclSub H` contains `Q(U₀) = {g ∈ SL_N : (g − 1) V ⊆ U₀}` for some
`U₀ ≠ 0`, then `H̄ = SL_N`, i.e. `H` is Zariski dense. -/
theorem isZariskiDense_of_Q_le_zclSub [IsAlgClosed F]
    (H : Subgroup (SpecialLinearGroup n F)) (hH : IsIrredSub H) {U₀ : Submodule F (n → F)}
    (hU₀ : U₀ ≠ ⊥)
    (hQ : ∀ g : SpecialLinearGroup n F, (∀ v, ((g : Matrix n n F) - 1) *ᵥ v ∈ U₀) →
      g ∈ zclSub H) :
    IsZariskiDense H := by
  obtain ⟨u₀, hu₀U, hu₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU₀
  refine isZariskiDense_of_rowTransvections_le_zclSub H hH hu₀ fun φ _ g hg => hQ g fun v => ?_
  rw [hg, add_sub_cancel_left, LieGrowthAux.vecMulVec_mulVec']
  exact U₀.smul_mem _ hu₀U

/-- `H`-stable subspaces are stable under the Lie algebra of `H` (the stabiliser of `Y` is cut
out by the linear equations `ρ(g y) = 0`, `y ∈ Y`, `ρ(Y) = 0`). -/
theorem mulVec_mem_of_lieSub (H : Subgroup (SpecialLinearGroup n F)) {Y : Submodule F (n → F)}
    (hY : ∀ g ∈ H, ∀ y ∈ Y, (g : Matrix n n F) *ᵥ y ∈ Y) {X : Matrix n n F}
    (hX : matPt X ∈ lieSub H) {y : n → F} (hy : y ∈ Y) : X *ᵥ y ∈ Y := by
  by_contra hXy
  obtain ⟨ρ, hρ1, hρ⟩ := LieGrowthAux.exists_sep hXy
  let f : MvPolynomial (n × n) F := ∑ p : n × n, C (ρ p.1 * y p.2) * MvPolynomial.X p
  have heval : ∀ M : Matrix n n F, eval (matPt M) f = ρ ⬝ᵥ (M *ᵥ y) := by
    intro M
    simp only [f, map_sum, map_mul, eval_C, eval_X, matPt, dotProduct, mulVec, Finset.mul_sum,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hf : f ∈ vanishingIdeal F (sgSet H) := by
    refine mem_vanishingIdeal'.2 fun x hx => ?_
    obtain ⟨g, hg, rfl⟩ := (mem_sgSet_iff H x).1 hx
    rw [heval]
    exact hρ _ (hY g hg y hy)
  have hd : differential f (matPt (1 : Matrix n n F)) (matPt X) = ρ ⬝ᵥ (X *ᵥ y) := by
    simp only [f, differential_sum', differential_mul', differential_C', differential_X',
      eval_C, mul_zero, add_zero, matPt, dotProduct, mulVec, Finset.mul_sum,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have h0 : differential f (matPt (1 : Matrix n n F)) (matPt X) = 0 := by
    have := hX
    simp only [lieSub, tangentSpace, Submodule.mem_iInf, LinearMap.mem_ker] at this
    exact this f hf
  rw [hd, hρ1] at h0
  exact one_ne_zero h0

/-- **§6.1, the combination** (G5, G4, G3, T2, T3, T6). Let `F` be algebraically closed,
`H ≤ SL_N(F)`, `V = U ⊕ C` with `dim U ≥ 2`, and `g ∈ H`. If `lieSub H ⊇ 𝔩(U, C)` and
`lieSub H ⊇ 𝔩(gU, gC)`, `C ∩ gC = 0`, `U ∩ gU ⊄ C + gC`, and no proper subspace containing `U` is
`H`-stable, then `H` is Zariski dense. -/
theorem isZariskiDense_of_twoLevi [IsAlgClosed F] (H : Subgroup (SpecialLinearGroup n F))
    {U C : Submodule F (n → F)} (hUC : IsCompl U C) (hU : 2 ≤ Module.finrank F U)
    {g : SpecialLinearGroup n F} (hg : g ∈ H)
    (hL : ∀ X ∈ leviAlg U C, matPt X ∈ lieSub H)
    (hL' : ∀ X ∈ leviAlg (U.map (mulVecLin (g : Matrix n n F)))
      (C.map (mulVecLin (g : Matrix n n F))), matPt X ∈ lieSub H)
    (hCg : C ⊓ C.map (mulVecLin (g : Matrix n n F)) = ⊥)
    (hUg : ¬ (U ⊓ U.map (mulVecLin (g : Matrix n n F)) ≤
      C ⊔ C.map (mulVecLin (g : Matrix n n F))))
    (hstab : ∀ Y : Submodule F (n → F), (∀ h ∈ H, ∀ y ∈ Y, (h : Matrix n n F) *ᵥ y ∈ Y) →
      U ≤ Y → Y = ⊤) :
    IsZariskiDense H := by
  -- irreducibility (G5)
  have hirr : IsIrredSub H := by
    intro Y hY
    rcases le_or_le_of_leviAlg {X | matPt X ∈ lieSub H} hUC hU hL
        (fun X hX y hy => mulVec_mem_of_lieSub H hY hX hy) with hYC | hUY
    · left
      rw [← le_bot_iff, ← hCg]
      intro y hy
      refine ⟨hYC hy, ⟨(g⁻¹ : SpecialLinearGroup n F) *ᵥ y, hYC (hY _ (H.inv_mem hg) y hy), ?_⟩⟩
      change (g : Matrix n n F) *ᵥ (((g⁻¹ : SpecialLinearGroup n F) : Matrix n n F) *ᵥ y) = y
      have hgg : (g : Matrix n n F) * ((g⁻¹ : SpecialLinearGroup n F) : Matrix n n F) = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.SpecialLinearGroup.coe_one]
      rw [mulVec_mulVec, hgg, one_mulVec]
    · exact Or.inr (hstab Y hY hUY)
  -- a row (G4)
  obtain ⟨u₀, ⟨hu, hu'⟩, hu₀⟩ := Set.not_subset.1 hUg
  have hu₀0 : u₀ ≠ 0 := by rintro rfl; exact hu₀ (Submodule.zero_mem _)
  let L := (lieSub H).comap (matPtLin (K := F) (n := n))
  have hrow := row_mem_of_twoLevi L (fun X hX => hL X hX) (fun X hX => hL' X hX) hu hu'
    (inf_sup_span_le hCg hu₀)
  exact isZariskiDense_of_row_le_lieSub H hirr hu₀0 hrow

end Dense

end Cited.Gerhardt
