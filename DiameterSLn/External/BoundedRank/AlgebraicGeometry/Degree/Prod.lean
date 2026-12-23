import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.Prod.Open
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.Prod.FactorCount
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.LinearSection

/-!
# The degree of a product

* `BDH.exists_good_section`: for `C` irreducible of dimension `r` there are `M` with the
  leading-form condition `(x)^D ⊆ in(I(C)) + (M x)` and `b` with
  `dim_K K[x] / (I(C) + (M x − b)) ≤ deg C` (factor count, §1.5 step 6: `M` is chosen generic for
  the openness of the leading-form condition (`BDH.exists_ne_zero_lead_open`) and for
  separability (`BDH.exists_ne_zero_isSeparable_proj`), then `b` generic for
  `BDH.exists_finrank_fibre_le_card`).
* `BDH.irredDegree_prodSet_le`: for `C`, `D` irreducible, the line from the block section
  `(diag(M₁, M₂), (b₁, b₂))` to a generic section of `C × D`, the line family
  (`BDH.exists_lineFamily`) and the PID count (`BDH.finrank_torsion_le_finrank_fibre`,
  `BDH.exists_ne_zero_finrank_fibre_eq`) give `N ≤ ρ ≤ dim (block fibre) ≤ deg C · deg D` for every
  natural `N ≤ deg (C × D)`.
* `BDH.degreeProdThm`: reduction to irreducible factors (`BDH.varietyDegree_prodSet_le_of_irred`).
-/

open MvPolynomial Module

namespace BDH

section Factor

variable {K : Type} [Field K] [IsAlgClosed K] {ι : Type} [Fintype ι]

/-- **A good section of an irreducible factor**. -/
theorem exists_good_section {C : Set (ι → K)} (hC : IsIrreducibleVariety C) {r : ℕ}
    (hr : vdim C = r) :
    ∃ (M : Fin r → ι → K) (D : ℕ) (b : Fin r → K),
      (Ideal.span (Set.range (X : ι → MvPolynomial ι K))) ^ D ≤
        leadIdeal (vanishingIdeal K C) ⊔ Ideal.span (Set.range (linForm M)) ∧
      Module.Finite K (MvPolynomial ι K ⧸ (vanishingIdeal K C ⊔ esolIdeal M b)) ∧
      (finrank K (MvPolynomial ι K ⧸ (vanishingIdeal K C ⊔ esolIdeal M b)) : ℕ∞) ≤
        irredDegree C := by
  classical
  have := hC.2
  obtain ⟨M₀, D, -, hD₀, -⟩ := exists_linear_noether (IsIrreducibleVariety.nonempty hC) hr
  obtain ⟨hA, hA₀, hAopen⟩ := exists_ne_zero_lead_open (vanishingIdeal K C) hD₀
  obtain ⟨hS, hS0, hSsep⟩ := exists_ne_zero_isSeparable_proj hC hr
  have hA0 : hA ≠ 0 := fun h => hA₀ (by rw [h, map_zero])
  obtain ⟨m, hm⟩ := exists_eval_ne_zero_of_poly_ne_zero (mul_ne_zero hA0 hS0)
  rw [map_mul] at hm
  set M : Fin r → ι → K := fun i j => m (i, j) with hMdef
  have hMm : (fun p : Fin r × ι => M p.1 p.2) = m := rfl
  have hD : (Ideal.span (Set.range (X : ι → MvPolynomial ι K))) ^ D ≤
      leadIdeal (vanishingIdeal K C) ⊔ Ideal.span (Set.range (linForm M)) :=
    hAopen M (by rw [hMm]; exact left_ne_zero_of_mul hm)
  obtain ⟨hind, hsep, hfd, -⟩ := hSsep M (by rw [hMm]; exact right_ne_zero_of_mul hm)
  obtain ⟨g, hg0, hg⟩ := exists_finrank_fibre_le_card (vanishingIdeal K C) M hD hind hsep hfd
  obtain ⟨b, hb⟩ := exists_eval_ne_zero_of_poly_ne_zero hg0
  obtain ⟨S, hS, hcard⟩ := hg b hb
  -- finiteness of the fibre algebra (the line family at `t = 0`)
  obtain ⟨c, hc0, hfam⟩ := exists_lineFamily (vanishingIdeal K C) M M hD
  have hfin := ((hfam b b).2.2 0 hc0).1
  have he : fibreIdeal (vanishingIdeal K C) M M b b 0 = vanishingIdeal K C ⊔ esolIdeal M b := by
    simp [fibreIdeal]
  rw [he] at hfin
  -- the rows of `M` are independent
  have hM : LinearIndependent K M := by
    let φ : (ι → K) →ₗ[K] FractionRing (MvPolynomial ι K ⧸ vanishingIdeal K C) :=
      Fintype.linearCombination K (SepAux.coordFF (vanishingIdeal K C))
    have hcomp : φ ∘ M = projForm (vanishingIdeal K C) M := by
      funext i
      rw [projForm_eq_sum]
      simp [φ, Fintype.linearCombination_apply]
    exact LinearIndependent.of_comp φ (hcomp ▸ hind.linearIndependent)
  obtain ⟨hCfin, -⟩ := encard_inter_Esol_le_finrank C M b
  refine ⟨M, D, b, hD, hfin, ?_⟩
  have hSsub : (S : Set (ι → K)) ⊆ C ∩ Esol M b := by
    intro x hx
    obtain ⟨hxI, hxE⟩ := hS x hx
    refine ⟨?_, hxE⟩
    rw [← hC.1]
    exact mem_zeroLocus_iff.2 fun f hf => by rw [aeval_eq_eval]; exact hxI f hf
  calc (finrank K (MvPolynomial ι K ⧸ (vanishingIdeal K C ⊔ esolIdeal M b)) : ℕ∞)
      ≤ (S.card : ℕ∞) := by exact_mod_cast hcard
    _ = (S : Set (ι → K)).encard := (Set.encard_coe_eq_coe_finsetCard S).symm
    _ ≤ (C ∩ Esol M b).encard := Set.encard_le_encard hSsub
    _ ≤ irredDegree C := le_irredDegree_of_esol hr hM hCfin

end Factor

section Line

variable {K : Type*} [Field K] {σ : Type*}

/-- Evaluating a polynomial along a line of parameters. -/
theorem eval_aeval_polynomial (g : σ → Polynomial K) (P : MvPolynomial σ K) (t : K) :
    (aeval g P).eval t = eval (fun v => (g v).eval t) P := by
  have : (Polynomial.evalRingHom t).comp (aeval g : MvPolynomial σ K →ₐ[K] Polynomial K).toRingHom
      = eval (fun v => (g v).eval t) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun v => ?_)
    · simp
    · simp
  exact congrArg (fun f => f P) this

end Line

section Assembly

variable {K : Type} [Field K] [IsAlgClosed K] {ι κ : Type} [Fintype ι] [Fintype κ]

/-- **The degree of a product of irreducible varieties**. -/
theorem irredDegree_prodSet_le {X : Set (ι → K)} {Y : Set (κ → K)} (hX : IsIrreducibleVariety X)
    (hY : IsIrreducibleVariety Y) :
    irredDegree (prodSet X Y) ≤ irredDegree X * irredDegree Y := by
  classical
  obtain ⟨r₁, -, hr₁⟩ := exists_vdim_eq_nat (IsIrreducibleVariety.nonempty hX)
  obtain ⟨r₂, -, hr₂⟩ := exists_vdim_eq_nat (IsIrreducibleVariety.nonempty hY)
  set Z := prodSet X Y with hZdef
  have hZ : IsIrreducibleVariety Z := irredProdThm K ι κ X Y hX hY
  have hrZ : vdim Z = ((r₁ + r₂ : ℕ) : WithBot ℕ∞) := by
    rw [hZdef, dimProdThm K ι κ X Y hX.1 hY.1, hr₁, hr₂]
    push_cast
    rfl
  obtain ⟨M₁, D₁, b₁, hD₁, hfin₁, hle₁⟩ := exists_good_section hX hr₁
  obtain ⟨M₂, D₂, b₂, hD₂, hfin₂, hle₂⟩ := exists_good_section hY hr₂
  set Mb := blockMat M₁ M₂ with hMb
  set bb := Fin.append b₁ b₂ with hbb
  have hDb := pow_span_X_le_blockMat (map_vanishingIdeal_inl_le X Y)
    (map_vanishingIdeal_inr_le X Y) M₁ M₂ hD₁ hD₂
  obtain ⟨-, hblock⟩ := finrank_block_le X Y M₁ M₂ b₁ b₂
  refine enat_le_of_forall_natCast_le fun N hN => ?_
  obtain ⟨hZp, hZp0, hZgen⟩ := exists_generic_section_ge hZ hrZ hN
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_of_poly_ne_zero hZp0
  set Mg := parM z with hMg
  set bg := parB z with hbg
  obtain ⟨c, hc0, hfam⟩ := exists_lineFamily (vanishingIdeal K Z) Mb Mg hDb
  obtain ⟨-, hNfin, hfib⟩ := hfam bb bg
  have hc : c ≠ 0 := fun h => hc0 (by rw [h, Polynomial.eval_zero])
  obtain ⟨p, hp0, hp⟩ := exists_ne_zero_finrank_fibre_eq c
    (N := LineFamily c (vanishingIdeal K Z) Mb Mg bb bg) hc
  -- `h_Z` along the line
  set g : (Fin (r₁ + r₂) × (ι ⊕ κ)) ⊕ Fin (r₁ + r₂) → Polynomial K :=
    fun v => Sum.elim (fun q => lineMat Mb Mg q.1 q.2) (fun i => lineVec bb bg i) v with hgdef
  set q : Polynomial K := aeval g hZp with hqdef
  have hq : ∀ t : K,
      q.eval t = eval (parPt ((1 - t) • Mb + t • Mg) ((1 - t) • bb + t • bg)) hZp := by
    intro t
    rw [hqdef, eval_aeval_polynomial]
    have : (fun v => (g v).eval t) =
        parPt ((1 - t) • Mb + t • Mg) ((1 - t) • bb + t • bg) := by
      funext v
      rcases v with ⟨i, j⟩ | i
      · simp [hgdef, lineMat, parPt]
        ring
      · simp [hgdef, lineVec, parPt]
        ring
    rw [this]
  have hq0 : q ≠ 0 := by
    intro h
    have := hq 1
    rw [h, Polynomial.eval_zero] at this
    apply hz
    rw [← parPt_parM_parB z, ← hMg, ← hbg, this]
    simp
  -- a good point `t` on the line
  have hcpq : c * p * q ≠ 0 := mul_ne_zero (mul_ne_zero hc hp0) hq0
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (c * p * q).roots.toFinset
  have hevt : (c * p * q).eval t ≠ 0 := by
    intro h
    exact ht (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hcpq).2 h))
  rw [Polynomial.eval_mul, Polynomial.eval_mul] at hevt
  have hct : c.eval t ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hevt)
  have hpt : p.eval t ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hevt)
  have hqt : q.eval t ≠ 0 := right_ne_zero_of_mul hevt
  rw [hq] at hqt
  obtain ⟨-, -, hNle⟩ := hZgen _ _ hqt
  obtain ⟨hfint, hfrt⟩ := hfib t hct
  have hpts := (encard_inter_Esol_le_finrank Z ((1 - t) • Mb + t • Mg)
    ((1 - t) • bb + t • bg)).2
  have hρt := hp t hct hpt
  have hρ0 := finrank_torsion_le_finrank_fibre c
    (N := LineFamily c (vanishingIdeal K Z) Mb Mg bb bg) hc 0 hc0
  rw [(hfib 0 hc0).2] at hρ0
  have he0 : fibreIdeal (vanishingIdeal K Z) Mb Mg bb bg 0 =
      vanishingIdeal K Z ⊔ esolIdeal Mb bb := by
    simp [fibreIdeal]
  rw [he0] at hρ0
  rw [hfrt] at hρt
  calc (N : ℕ∞) ≤ (Z ∩ Esol ((1 - t) • Mb + t • Mg) ((1 - t) • bb + t • bg)).encard := hNle
    _ ≤ (finrank K (MvPolynomial (ι ⊕ κ) K ⧸ fibreIdeal (vanishingIdeal K Z) Mb Mg bb bg t) :
        ℕ∞) := hpts
    _ ≤ ((finrank K (MvPolynomial ι K ⧸ (vanishingIdeal K X ⊔ esolIdeal M₁ b₁)) *
          finrank K (MvPolynomial κ K ⧸ (vanishingIdeal K Y ⊔ esolIdeal M₂ b₂)) : ℕ) : ℕ∞) := by
        exact_mod_cast (hρt.symm ▸ hρ0).trans hblock
    _ ≤ irredDegree X * irredDegree Y := by
        push_cast
        exact mul_le_mul' hle₁ hle₂

end Assembly

/-- **The degree of a product** (`DegreeProdThm`). -/
theorem degreeProdThm : DegreeProdThm := by
  intro K _ _ ι κ _ _ X Y hX hY
  exact varietyDegree_prodSet_le_of_irred (fun C D hC hD => irredDegree_prodSet_le hC hD) hX hY

end BDH
