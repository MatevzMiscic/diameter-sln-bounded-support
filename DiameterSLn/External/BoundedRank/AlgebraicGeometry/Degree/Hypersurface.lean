import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.LinearSection

/-!
# The degree of a hypersurface (HYP)

* `BDH.varietyDegree_zeroSet_le`: `deg (zeroSet P) ≤ max 1 (totalDegree P)`.

Proof. For `P = 0` the zero set is the whole space, of degree `1`. Otherwise every component `C`
of `zeroSet P` has dimension `|ι| - 1` (Krull's principal ideal theorem,
`vdim_le_vdim_add_one_of_isIrredComponent_inter_zeroSet` with `X = 𝔸^ι`, and
`vdim_lt_of_ssubset`). For naturals `N C ≤ deg C`, a line `L = Esol M b` (`|ι| - 1` equations)
generic for all components (GS2, `exists_generic_section_ge`) and for their pairwise
intersections (GE, `exists_ne_zero_inter_esol_empty`) meets `zeroSet P` in the disjoint union of
the finite sets `C ∩ L`, which has at least `∑ N C` points. Restricted to the line, `P` is a
univariate polynomial of degree `≤ totalDegree P`, nonzero because `zeroSet P ∩ L` is finite, so
it has at most `totalDegree P` roots.
-/

open MvPolynomial Module

namespace BDH

variable {K : Type} [Field K] {ι : Type} [Fintype ι]

omit [Fintype ι] in
private theorem isIrreducibleVariety_univ_hyp [Infinite K] :
    IsIrreducibleVariety (Set.univ : Set (ι → K)) := by
  refine ⟨isZariskiClosed_univ, ?_⟩
  have : vanishingIdeal K (Set.univ : Set (ι → K)) = ⊥ := by
    ext p
    simp only [mem_vanishingIdeal_iff, Set.mem_univ, true_implies, Ideal.mem_bot, aeval_eq_eval]
    constructor
    · intro h
      exact MvPolynomial.funext fun x => by simp [h x]
    · rintro rfl x
      simp
  rw [this]
  exact Ideal.isPrime_bot

omit [Fintype ι] in
/-- Evaluating the restriction of `P` to the line `t ↦ p + t v`. -/
private theorem eval_aeval_line (P : MvPolynomial ι K) (p v : ι → K) (t : K) :
    (aeval (fun i => Polynomial.C (p i) + Polynomial.C (v i) * Polynomial.X) P).eval t =
      eval (p + t • v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf =>
    rw [map_mul, Polynomial.eval_mul, hf, aeval_X, MvPolynomial.eval_mul, eval_X]
    congr 1
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
      Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

omit [Fintype ι] in
/-- A line meets a hypersurface in finitely many points only if it meets it in at most
`totalDegree P` points. -/
private theorem encard_zeroSet_inter_line_le [Infinite K] (P : MvPolynomial ι K)
    (L : AffineSubspace K (ι → K))
    (hL : (L : Set (ι → K)).Nonempty → finrank K L.direction = 1)
    (hfin : (zeroSet P ∩ L).Finite) :
    (zeroSet P ∩ L).encard ≤ P.totalDegree := by
  classical
  rcases (L : Set (ι → K)).eq_empty_or_nonempty with hLe | hLne
  · rw [hLe, Set.inter_empty, Set.encard_empty]
    exact zero_le
  obtain ⟨p, hp⟩ := hLne
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.1 (hL ⟨p, hp⟩)
  set Q := aeval (fun i => Polynomial.C (p i) + Polynomial.C ((v : ι → K) i) * Polynomial.X) P
  have hmemL : ∀ t : K, p + t • (v : ι → K) ∈ (L : Set (ι → K)) := fun t => by
    rw [add_comm]
    exact AffineSubspace.vadd_mem_of_mem_direction (L.direction.smul_mem t v.2) hp
  have hinj : Function.Injective fun t : K => p + t • (v : ι → K) := by
    intro s t hst
    have h1 : s • (v : ι → K) = t • (v : ι → K) := add_left_cancel hst
    have hv0' : (v : ι → K) ≠ 0 := fun h => hv0 (Subtype.ext h)
    exact smul_left_injective K hv0' h1
  have hQ0 : Q ≠ 0 := by
    intro hQ
    apply Set.infinite_of_injective_forall_mem hinj (fun t => ?_) hfin
    refine ⟨?_, hmemL t⟩
    change eval (p + t • (v : ι → K)) P = 0
    rw [← eval_aeval_line P p (v : ι → K) t]
    change Polynomial.eval t Q = 0
    rw [hQ, Polynomial.eval_zero]
  have hsub : zeroSet P ∩ L ⊆ (fun t : K => p + t • (v : ι → K)) '' (Q.roots.toFinset : Set K) := by
    rintro x ⟨hxP, hxL⟩
    obtain ⟨c, hc⟩ := hv ⟨x -ᵥ p, AffineSubspace.vsub_mem_direction hxL hp⟩
    have hx : x = p + c • (v : ι → K) := by
      have := congrArg Subtype.val hc
      simp only [SetLike.val_smul, vsub_eq_sub] at this
      rw [this]; abel
    refine ⟨c, ?_, hx.symm⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ0, Polynomial.IsRoot.def,
      eval_aeval_line, ← hx]
    exact hxP
  have hdeg : Q.natDegree ≤ P.totalDegree * 1 :=
    aeval_natDegree_le P le_rfl _ fun i => by
      rw [add_comm]; exact Polynomial.natDegree_linear_le
  have hc : (zeroSet P ∩ L).encard ≤ (Q.roots.toFinset.card : ℕ∞) := by
    calc (zeroSet P ∩ L).encard
        ≤ ((fun t : K => p + t • (v : ι → K)) '' (Q.roots.toFinset : Set K)).encard :=
          Set.encard_le_encard hsub
      _ ≤ (Q.roots.toFinset : Set K).encard := Set.encard_image_le _ _
      _ = (Q.roots.toFinset.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
  have hcard : Q.roots.toFinset.card ≤ P.totalDegree := by
    have h1 := Multiset.toFinset_card_le Q.roots
    have h2 := Polynomial.card_roots' Q
    omega
  exact hc.trans (by exact_mod_cast hcard)

omit [Fintype ι] in
/-- `encard` of a finite pairwise disjoint union. -/
private theorem encard_biUnion_of_pairwiseDisjoint {α β : Type*} (s : Finset α)
    {X : α → Set β} (hd : (s : Set α).PairwiseDisjoint X) :
    (⋃ i ∈ s, X i).encard = ∑ i ∈ s, (X i).encard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hd' : (s : Set α).PairwiseDisjoint X :=
      hd.subset (by simp)
    rw [Set.encard_union_eq, ih hd']
    rw [Set.disjoint_iUnion₂_right]
    intro i hi
    exact hd (by simp) (by simp [hi]) (fun h => ha (h ▸ hi))

/-- **HYP.** The degree of a hypersurface is at most the total degree of its equation (and at
most `1` for the zero polynomial, whose zero set is the whole space). -/
theorem varietyDegree_zeroSet_le [IsAlgClosed K] (P : MvPolynomial ι K) :
    varietyDegree (zeroSet P) ≤ (max 1 P.totalDegree : ℕ) := by
  classical
  by_cases hP0 : P = 0
  · subst hP0
    have : zeroSet (0 : MvPolynomial ι K) = Set.univ := by ext x; simp [zeroSet]
    rw [this, varietyDegree_univ]
    exact_mod_cast le_max_left _ _
  refine le_trans ?_ (by exact_mod_cast le_max_right 1 P.totalDegree :
    ((P.totalDegree : ℕ) : ℕ∞) ≤ ((max 1 P.totalDegree : ℕ) : ℕ∞))
  set n := Fintype.card ι with hn
  have hZ := isZariskiClosed_zeroSet P
  have hT := finite_setOf_isIrredComponent hZ
  set s := hT.toFinset with hs
  have hmem : ∀ C, C ∈ s ↔ IsIrredComponent C (zeroSet P) := fun C => by
    rw [hs, Set.Finite.mem_toFinset]; rfl
  -- the zero set is a proper subset
  have hne : zeroSet P ≠ Set.univ := by
    obtain ⟨x, hx⟩ := exists_eval_ne_zero_of_poly_ne_zero hP0
    exact fun h => hx (by have : x ∈ zeroSet P := h ▸ Set.mem_univ x; exact this)
  -- components have dimension `n - 1`
  have hdimC : ∀ C, IsIrredComponent C (zeroSet P) → vdim C = ((n - 1 : ℕ) : WithBot ℕ∞) ∧
      1 ≤ n := by
    intro C hC
    have hCne : C ≠ Set.univ := fun h => hne (Set.eq_univ_of_univ_subset (h ▸ hC.2.1))
    have hlt := vdim_lt_of_ssubset isIrreducibleVariety_univ_hyp hC.1.1 (Set.subset_univ C) hCne
    have hle := vdim_le_vdim_add_one_of_isIrredComponent_inter_zeroSet
      isIrreducibleVariety_univ_hyp P (by rwa [Set.univ_inter])
    rw [vdim_univ] at hlt hle
    obtain ⟨d, -, hd⟩ := exists_vdim_eq_nat (IsIrreducibleVariety.nonempty hC.1)
    rw [hd] at hlt hle ⊢
    have h1 : d < n := by exact_mod_cast hlt
    have h2 : n ≤ d + 1 := by exact_mod_cast hle
    refine ⟨?_, by omega⟩
    have : d = n - 1 := by omega
    rw [this]
  -- pairwise intersections have smaller dimension
  have hdimCC : ∀ C C', IsIrredComponent C (zeroSet P) → IsIrredComponent C' (zeroSet P) →
      C ≠ C' → vdim (C ∩ C') < ((n - 1 : ℕ) : WithBot ℕ∞) := by
    intro C C' hC hC' hCC'
    rw [← (hdimC C hC).1]
    refine vdim_lt_of_ssubset hC.1 (isZariskiClosed_inter hC.1.1 hC'.1.1) Set.inter_subset_left
      fun h => hCC' ?_
    have hsub : C ⊆ C' := h ▸ Set.inter_subset_right
    exact (hC.2.2 C' hC'.1 hsub hC'.2.1).symm
  rw [varietyDegree_eq_sum_components hZ, finsum_mem_eq_finite_toFinset_sum _ hT, ← hs]
  refine enat_sum_le_of_forall_natCast_le _ _ _ fun N hN => ?_
  rcases s.eq_empty_or_nonempty with hse | ⟨C₀, hC₀⟩
  · simp [hse]
  -- generic polynomials
  have hgen : ∀ C : Set (ι → K), ∃ h : MvPolynomial ((Fin (n - 1) × ι) ⊕ Fin (n - 1)) K,
      h ≠ 0 ∧ (C ∈ s → ∀ M b, eval (parPt M b) h ≠ 0 →
        LinearIndependent K M ∧ (C ∩ Esol M b).Finite ∧ (N C : ℕ∞) ≤ (C ∩ Esol M b).encard) := by
    intro C
    by_cases hC : C ∈ s
    · have hC' := (hmem C).1 hC
      have hNC := hN C hC
      rw [varietyDegree_of_isIrreducibleVariety hC'.1] at hNC
      obtain ⟨h, h0, hh⟩ := exists_generic_section_ge hC'.1 (hdimC C hC').1 hNC
      exact ⟨h, h0, fun _ => hh⟩
    · exact ⟨1, one_ne_zero, fun h => absurd h hC⟩
  have hpair : ∀ q : Set (ι → K) × Set (ι → K),
      ∃ g : MvPolynomial ((Fin (n - 1) × ι) ⊕ Fin (n - 1)) K, g ≠ 0 ∧
        (q.1 ∈ s → q.2 ∈ s → q.1 ≠ q.2 → ∀ M b, eval (parPt M b) g ≠ 0 →
          q.1 ∩ q.2 ∩ Esol M b = ∅) := by
    rintro ⟨C, C'⟩
    by_cases hq : C ∈ s ∧ C' ∈ s ∧ C ≠ C'
    · have hC := (hmem C).1 hq.1
      have hC' := (hmem C').1 hq.2.1
      obtain ⟨g, g0, hg⟩ := exists_ne_zero_inter_esol_empty
        (isZariskiClosed_inter hC.1.1 hC'.1.1) (hdimCC C C' hC hC' hq.2.2)
      exact ⟨g, g0, fun _ _ _ => hg⟩
    · exact ⟨1, one_ne_zero, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hq⟩
  choose h hh0 hh using hgen
  choose g hg0 hg using hpair
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_of_ne_zero (s ×ˢ s) (fun q => h q.1 * g q)
    fun q _ => mul_ne_zero (hh0 _) (hg0 _)
  have hz1 : ∀ C ∈ s, eval z (h C) ≠ 0 := fun C hC =>
    left_ne_zero_of_mul (by simpa using hz (C, C) (Finset.mk_mem_product hC hC))
  have hz2 : ∀ C ∈ s, ∀ C' ∈ s, eval z (g (C, C')) ≠ 0 := fun C hC C' hC' =>
    right_ne_zero_of_mul (by simpa using hz (C, C') (Finset.mk_mem_product hC hC'))
  set M := parM z
  set b := parB z
  have hzMb : parPt M b = z := parPt_parM_parB z
  set L := Esol M b
  have hsec : ∀ C ∈ s, LinearIndependent K M ∧ (C ∩ L).Finite ∧ (N C : ℕ∞) ≤ (C ∩ L).encard :=
    fun C hC => hh C hC M b (hzMb ▸ hz1 C hC)
  have hdisj : (s : Set (Set (ι → K))).PairwiseDisjoint fun C => C ∩ L := by
    intro C hC C' hC' hCC'
    rw [Function.onFun, Set.disjoint_iff_inter_eq_empty]
    have := hg (C, C') hC hC' hCC' M b (hzMb ▸ hz2 C hC C' hC')
    rw [← this]
    ext x; simp only [Set.mem_inter_iff]; tauto
  -- the line
  have hn1 := (hdimC C₀ ((hmem C₀).1 hC₀)).2
  have hL : ((esolSubspace M b : AffineSubspace K (ι → K)) : Set (ι → K)).Nonempty →
      finrank K (esolSubspace M b).direction = 1 := by
    intro hne'
    rw [esol_finrank_direction (hsec C₀ hC₀).1 hne']
    omega
  have hunion : zeroSet P ∩ L = ⋃ C ∈ s, C ∩ L := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hxP, hxL⟩
      rw [eq_sUnion_isIrredComponent hZ] at hxP
      obtain ⟨C, hC, hxC⟩ := hxP
      exact ⟨C, (hmem C).2 hC, hxC, hxL⟩
    · rintro ⟨C, hC, hxC, hxL⟩
      exact ⟨((hmem C).1 hC).2.1 hxC, hxL⟩
  have hfin : (zeroSet P ∩ L).Finite := by
    rw [hunion]
    exact s.finite_toSet.biUnion fun C hC => (hsec C hC).2.1
  have hbound := encard_zeroSet_inter_line_le P (esolSubspace M b) hL hfin
  calc ((∑ C ∈ s, N C : ℕ) : ℕ∞) = ∑ C ∈ s, (N C : ℕ∞) := by push_cast; rfl
    _ ≤ ∑ C ∈ s, (C ∩ L).encard := Finset.sum_le_sum fun C hC => (hsec C hC).2.2
    _ = (zeroSet P ∩ L).encard := by
        rw [hunion, encard_biUnion_of_pairwiseDisjoint s hdisj]
    _ ≤ P.totalDegree := hbound

end BDH
