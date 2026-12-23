import DiameterSLn.External.BoundedRank.Textbook
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.LinearSection

/-!
# Degrees of fibres and images

Both are proved from `DegreeHypersurfaceThm` (passed as a hypothesis, to be discharged by Bézout +
HYP).

* `BDH.degreeFibreThm_of_hyp` (D13): CUT (`exists_hyperplanes_finite`) in the target through `y`
  gives `s ≤ e` hyperplanes `λ_i` with `Y ∩ ⋂ {λ_i = λ_i(y)}` finite, `Y = zcl f(V)`; then
  `V ∩ ⋂ {λ_i ∘ f = λ_i(y)}` is the disjoint union of finitely many fibres, one of which is
  `fib V f y`, and its degree is `≤ deg V · max(1, mdeg f)^s` (`DegreeHypersurfaceThm` `s` times).
* `BDH.degreeImageThm_of_hyp` (D14): reduction to `V` irreducible; for `N ≤ deg Y` a generic
  section `L` of `Y` (`d = dim Y` rows) with `≥ N` points avoiding the bad set `Z'` of
  `genericFibreThm`, then a section `E'` of `V` generic for all components of the fibres over
  `Y ∩ L`; `S = V ∩ E' ∩ f⁻¹(L)` is finite with `≥ N` points and
  `deg S ≤ deg (V ∩ E') · max(1, mdeg f)^d ≤ deg V · max(1, mdeg f)^d`.
-/

open MvPolynomial

namespace BDH

section FibreImage

variable {K : Type} [Field K] {ι κ : Type} [Fintype κ]

/-- The common zeros in `V` of finitely many polynomials. -/
private def zerosIn (V : Set (ι → K)) {s : ℕ} (P : Fin s → MvPolynomial ι K) : Set (ι → K) :=
  {x ∈ V | ∀ i, eval x (P i) = 0}

private theorem zerosIn_zero (V : Set (ι → K)) (P : Fin 0 → MvPolynomial ι K) :
    zerosIn V P = V := by
  ext x
  simp [zerosIn]

private theorem zerosIn_succ (V : Set (ι → K)) {s : ℕ} (P : Fin (s + 1) → MvPolynomial ι K) :
    zerosIn V P = zerosIn V (fun i : Fin s => P i.castSucc) ∩ zeroSet (P (Fin.last s)) := by
  ext x
  simp only [zerosIn, zeroSet, Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.forall_fin_succ']
  tauto

private theorem isZariskiClosed_zerosIn {V : Set (ι → K)} (hV : IsZariskiClosed V) :
    ∀ {s : ℕ} (P : Fin s → MvPolynomial ι K), IsZariskiClosed (zerosIn V P)
  | 0, P => by rw [zerosIn_zero]; exact hV
  | s + 1, P => by
    rw [zerosIn_succ]
    exact isZariskiClosed_inter (isZariskiClosed_zerosIn hV _) (isZariskiClosed_zeroSet _)

/-- `DegreeHypersurfaceThm` applied `s` times. -/
private theorem varietyDegree_zerosIn_le [Fintype ι] [IsAlgClosed K] (hHyp : DegreeHypersurfaceThm)
    {V : Set (ι → K)} (hV : IsZariskiClosed V) {D : ℕ} :
    ∀ {s : ℕ} (P : Fin s → MvPolynomial ι K), (∀ i, (P i).totalDegree ≤ D) →
      varietyDegree (zerosIn V P) ≤ varietyDegree V * ((max 1 D : ℕ) : ℕ∞) ^ s
  | 0, P, _ => by rw [zerosIn_zero, pow_zero, mul_one]
  | s + 1, P, hP => by
    rw [zerosIn_succ, pow_succ, ← mul_assoc]
    refine (hHyp K ι _ _ (isZariskiClosed_zerosIn hV _)).trans ?_
    have h1 := varietyDegree_zerosIn_le hHyp hV (fun i : Fin s => P i.castSucc) (fun i => hP _)
    have h2 : ((max 1 (P (Fin.last s)).totalDegree : ℕ) : ℕ∞) ≤ ((max 1 D : ℕ) : ℕ∞) := by
      exact_mod_cast max_le_max le_rfl (hP _)
    exact mul_le_mul' h1 h2

/-- The polynomial `∑ⱼ aⱼ fⱼ - c`. -/
private noncomputable def linComp (f : PolyMap K ι κ) (a : κ → K) (c : K) : MvPolynomial ι K :=
  ∑ j, MvPolynomial.C (a j) * f j - MvPolynomial.C c

private theorem eval_linComp (f : PolyMap K ι κ) (a : κ → K) (c : K) (x : ι → K) :
    eval x (linComp f a c) = ∑ j, a j * f.eval x j - c := by
  simp [linComp, PolyMap.eval]

private theorem totalDegree_linComp_le (f : PolyMap K ι κ) (a : κ → K) (c : K) :
    (linComp f a c).totalDegree ≤ f.mdeg := by
  refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact Finset.le_sup (f := fun j => (f j).totalDegree) (Finset.mem_univ j)

/-- The preimage in `V` of a linear section of the target: closed, and its degree is at most
`deg V · max(1, mdeg f)^s`. -/
private theorem preimage_esol [Fintype ι] [IsAlgClosed K] (hHyp : DegreeHypersurfaceThm)
    {V : Set (ι → K)} (hV : IsZariskiClosed V) (f : PolyMap K ι κ) {s : ℕ} (M : Fin s → κ → K)
    (b : Fin s → K) :
    IsZariskiClosed {x ∈ V | f.eval x ∈ Esol M b} ∧
      varietyDegree {x ∈ V | f.eval x ∈ Esol M b} ≤
        varietyDegree V * ((max 1 f.mdeg : ℕ) : ℕ∞) ^ s := by
  have hset : {x ∈ V | f.eval x ∈ Esol M b} = zerosIn V (fun i => linComp f (M i) (b i)) := by
    ext x
    simp only [zerosIn, eval_linComp, sub_eq_zero, Set.mem_ofPred_eq, mem_Esol]
  rw [hset]
  exact ⟨isZariskiClosed_zerosIn hV _,
    varietyDegree_zerosIn_le hHyp hV _ fun i => totalDegree_linComp_le f _ _⟩

private theorem one_le_mdeg_pos (f : PolyMap K ι κ) :
    (1 : ℕ∞) ≤ ((max 1 f.mdeg : ℕ) : ℕ∞) := by
  exact_mod_cast le_max_left 1 f.mdeg

end FibreImage

/-- **D13** (`DegreeFibreThm` from `DegreeHypersurfaceThm`). -/
theorem degreeFibreThm_of_hyp (hHyp : DegreeHypersurfaceThm) : DegreeFibreThm := by
  intro K _ _ ι κ _ _ V f y hV e he
  classical
  set Y := zcl (f.eval '' V) with hYdef
  have hYc : IsZariskiClosed Y := isZariskiClosed_zcl _
  obtain ⟨s, hse, hsn, hcomp⟩ : ∃ s : ℕ, s ≤ e ∧ s ≤ Fintype.card κ ∧
      ∀ C, IsIrredComponent C Y → vdim C ≤ s := by
    rcases le_total e (Fintype.card κ) with h | h
    · exact ⟨e, le_rfl, h, fun C hC => (vdim_mono hC.2.1).trans he⟩
    · refine ⟨Fintype.card κ, h, le_rfl, fun C hC => ?_⟩
      obtain ⟨d, hd, hCd⟩ := exists_vdim_eq_nat (IsIrreducibleVariety.nonempty hC.1)
      rw [hCd]
      exact_mod_cast hd
  obtain ⟨M, -, hfin⟩ := exists_hyperplanes_finite hYc hsn hcomp y
  set b : Fin s → K := fun i => ∑ j, M i j * y j with hb
  set T : Finset (κ → K) := insert y hfin.toFinset with hT
  have hW : {x ∈ V | f.eval x ∈ Esol M b} = ⋃ z ∈ T, fib V f z := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, fib, exists_prop]
    constructor
    · rintro ⟨hxV, hx⟩
      exact ⟨f.eval x, Finset.mem_insert_of_mem
        (hfin.mem_toFinset.2 ⟨subset_zcl _ ⟨x, hxV, rfl⟩, hx⟩), hxV, rfl⟩
    · rintro ⟨z, hz, hxV, rfl⟩
      refine ⟨hxV, ?_⟩
      rcases Finset.mem_insert.1 hz with h | h
      · rw [h]
        exact fun i => rfl
      · exact (hfin.mem_toFinset.1 h).2
  have hdisj : (T : Set (κ → K)).PairwiseDisjoint (fib V f) := by
    intro z₁ _ z₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨_, h1⟩ ⟨_, h2⟩
    exact hne (h1.symm.trans h2)
  have hsum := varietyDegree_biUnion_of_pairwiseDisjoint T
    (fun z _ => isZariskiClosed_fib hV f z) hdisj
  obtain ⟨-, hWdeg⟩ := preimage_esol hHyp hV f M b
  calc varietyDegree (fib V f y) ≤ ∑ z ∈ T, varietyDegree (fib V f z) :=
        Finset.single_le_sum (f := fun z => varietyDegree (fib V f z)) (fun _ _ => bot_le)
          (by rw [hT]; exact Finset.mem_insert_self _ _)
    _ = varietyDegree {x ∈ V | f.eval x ∈ Esol M b} := by rw [hW, hsum]
    _ ≤ varietyDegree V * ((max 1 f.mdeg : ℕ) : ℕ∞) ^ s := hWdeg
    _ ≤ varietyDegree V * ((max 1 f.mdeg : ℕ) : ℕ∞) ^ e :=
        mul_le_mul' le_rfl (pow_le_pow_right₀ (one_le_mdeg_pos f) hse)

/-- **D14**, the irreducible case. -/
private theorem degreeImage_irred (hHyp : DegreeHypersurfaceThm) {K : Type} [Field K]
    [IsAlgClosed K] {ι κ : Type} [Fintype ι] [Fintype κ] {V : Set (ι → K)}
    (hV : IsIrreducibleVariety V) (f : PolyMap K ι κ) {e : ℕ}
    (he : vdim (zcl (f.eval '' V)) ≤ e) :
    varietyDegree (zcl (f.eval '' V)) ≤ varietyDegree V * ((max 1 f.mdeg : ℕ) : ℕ∞) ^ e := by
  classical
  set Y := zcl (f.eval '' V) with hYdef
  have hY : IsIrreducibleVariety Y := isIrreducibleVariety_zcl_image hV f
  obtain ⟨n, -, hn⟩ := exists_vdim_eq_nat (IsIrreducibleVariety.nonempty hV)
  obtain ⟨d, -, hd⟩ := exists_vdim_eq_nat (IsIrreducibleVariety.nonempty hY)
  have hde : d ≤ e := by
    rw [hd] at he
    exact_mod_cast he
  rw [varietyDegree_of_isIrreducibleVariety hY]
  refine enat_le_of_forall_natCast_le fun N hN => ?_
  suffices hsuff : (N : ℕ∞) ≤ varietyDegree V * ((max 1 f.mdeg : ℕ) : ℕ∞) ^ d from
    hsuff.trans (mul_le_mul' le_rfl (pow_le_pow_right₀ (one_le_mdeg_pos f) hde))
  -- the bad set of the generic fibre theorem
  obtain ⟨Z', hZ'c, hYZ', hgen⟩ := genericFibreThm K ι κ V f hV
  have hYZc : IsZariskiClosed (Y ∩ Z') := isZariskiClosed_inter hY.1 hZ'c
  have hlt : vdim (Y ∩ Z') < d := by
    rw [← hd]
    exact vdim_lt_of_ssubset hY hYZc Set.inter_subset_left
      (fun h => hYZ' (h.symm.subset.trans Set.inter_subset_right))
  obtain ⟨h₁, h₁0, hh₁⟩ := exists_ne_zero_inter_esol_empty hYZc hlt
  obtain ⟨h₂, h₂0, hh₂⟩ := exists_generic_section_ge hY hd hN
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_of_poly_ne_zero (mul_ne_zero h₁0 h₂0)
  rw [← parPt_parM_parB z, map_mul] at hz
  set M := parM z
  set b := parB z
  obtain ⟨-, hFfin, hNF⟩ := hh₂ M b (right_ne_zero_of_mul hz)
  have hFZ := hh₁ M b (left_ne_zero_of_mul hz)
  set F := Y ∩ Esol M b with hF
  -- fibres over points of `F`
  have hFgood : ∀ y ∈ F, y ∈ Y ∧ y ∉ Z' := by
    intro y hy
    refine ⟨hy.1, fun hyZ => ?_⟩
    have : y ∈ (Y ∩ Z') ∩ Esol M b := ⟨⟨hy.1, hyZ⟩, hy.2⟩
    rw [hFZ] at this
    exact this
  set e' := n - d with he'
  have hcompdim : ∀ y ∈ F, ∀ C, IsIrredComponent C (fib V f y) → vdim C = e' := by
    intro y hy C hC
    obtain ⟨c, -, hc⟩ := exists_vdim_eq_nat (IsIrreducibleVariety.nonempty hC.1)
    have h := (hgen y (hFgood y hy).1 (hFgood y hy).2).2 C hC
    rw [hc, hd, hn] at h
    have h' : c + d = n := by exact_mod_cast h
    rw [hc, he']
    congr 1
    omega
  -- the components of all fibres over `F`
  set 𝒞 := ⋃ y ∈ F, {C | IsIrredComponent C (fib V f y)} with h𝒞
  have h𝒞fin : 𝒞.Finite :=
    hFfin.biUnion fun y _ => finite_setOf_isIrredComponent (isZariskiClosed_fib hV.1 f y)
  have key : ∀ C ∈ 𝒞, ∃ g : MvPolynomial ((Fin e' × ι) ⊕ Fin e') K, g ≠ 0 ∧
      ∀ M' b', eval (parPt M' b') g ≠ 0 → (C ∩ Esol M' b').Finite ∧ (C ∩ Esol M' b').Nonempty := by
    intro C hC
    simp only [h𝒞, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hC
    obtain ⟨y, hy, hCy⟩ := hC
    have h1 : ((1 : ℕ) : ℕ∞) ≤ irredDegree C := by
      rw [Nat.cast_one]
      exact one_le_irredDegree hCy.1.1 (IsIrreducibleVariety.nonempty hCy.1)
    obtain ⟨g, hg0, hg⟩ := exists_generic_section_ge hCy.1 (hcompdim y hy C hCy) h1
    refine ⟨g, hg0, fun M' b' hM' => ?_⟩
    obtain ⟨-, hfin', hge⟩ := hg M' b' hM'
    refine ⟨hfin', ?_⟩
    rw [Set.nonempty_iff_ne_empty]
    intro hem
    rw [hem, Set.encard_empty, Nat.cast_one] at hge
    exact absurd hge (by simp)
  choose! g hg0 hg using key
  obtain ⟨z', hz'⟩ := exists_eval_ne_zero_of_ne_zero h𝒞fin.toFinset g
    (fun C hC => hg0 C (h𝒞fin.mem_toFinset.1 hC))
  set M' := parM z'
  set b' := parB z'
  have hgood : ∀ C ∈ 𝒞, (C ∩ Esol M' b').Finite ∧ (C ∩ Esol M' b').Nonempty := by
    intro C hC
    refine hg C hC M' b' ?_
    rw [parPt_parM_parB]
    exact hz' C (h𝒞fin.mem_toFinset.2 hC)
  set E' := Esol M' b'
  have hfibfin : ∀ y ∈ F, (fib V f y ∩ E').Finite := by
    intro y hy
    have hfc := isZariskiClosed_fib hV.1 f y
    refine ((finite_setOf_isIrredComponent hfc).biUnion fun C hC =>
      (hgood C (Set.mem_biUnion hy hC)).1).subset ?_
    rintro x ⟨hx, hxE⟩
    obtain ⟨C, hC, hxC⟩ := (eq_sUnion_isIrredComponent hfc).subset hx
    exact Set.mem_biUnion hC ⟨hxC, hxE⟩
  have hfibne : ∀ y ∈ F, (fib V f y ∩ E').Nonempty := by
    intro y hy
    have hfc := isZariskiClosed_fib hV.1 f y
    obtain ⟨x, hx⟩ := (hgen y (hFgood y hy).1 (hFgood y hy).2).1
    obtain ⟨C, hC, -⟩ := (eq_sUnion_isIrredComponent hfc).subset hx
    obtain ⟨w, hwC, hwE⟩ := (hgood C (Set.mem_biUnion hy hC)).2
    exact ⟨w, hC.2.1 hwC, hwE⟩
  -- the finite set `S = V ∩ E' ∩ f⁻¹(L)`
  have hVE : IsZariskiClosed (V ∩ E') := isZariskiClosed_inter hV.1 (isZariskiClosed_Esol _ _)
  obtain ⟨-, hSdeg⟩ := preimage_esol hHyp hVE f M b
  set S := {x ∈ V ∩ E' | f.eval x ∈ Esol M b} with hS
  have hSsub : S ⊆ ⋃ y ∈ F, fib V f y ∩ E' := by
    rintro x ⟨⟨hxV, hxE⟩, hxL⟩
    exact Set.mem_biUnion (x := f.eval x) ⟨subset_zcl _ ⟨x, hxV, rfl⟩, hxL⟩ ⟨⟨hxV, rfl⟩, hxE⟩
  have hSfin : S.Finite := (hFfin.biUnion hfibfin).subset hSsub
  choose! σ hσ using hfibne
  have hσinj : Set.InjOn σ F := by
    intro y₁ hy₁ y₂ hy₂ h
    have e1 := (hσ y₁ hy₁).1.2
    have e2 := (hσ y₂ hy₂).1.2
    rw [← e1, ← e2, h]
  have hσS : σ '' F ⊆ S := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨⟨hxV, hfx⟩, hxE⟩ := hσ y hy
    refine ⟨⟨hxV, hxE⟩, ?_⟩
    rw [hfx]
    exact hy.2
  calc (N : ℕ∞) ≤ F.encard := hNF
    _ = (σ '' F).encard := (hσinj.encard_image).symm
    _ ≤ S.encard := Set.encard_le_encard hσS
    _ = varietyDegree S := (varietyDegree_of_finite hSfin).symm
    _ ≤ varietyDegree (V ∩ E') * ((max 1 f.mdeg : ℕ) : ℕ∞) ^ d := hSdeg
    _ ≤ varietyDegree V * ((max 1 f.mdeg : ℕ) : ℕ∞) ^ d :=
        mul_le_mul' (varietyDegree_inter_esol_le hV.1 M' b') le_rfl

/-- **D14** (`DegreeImageThm` from `DegreeHypersurfaceThm`). -/
theorem degreeImageThm_of_hyp (hHyp : DegreeHypersurfaceThm) : DegreeImageThm := by
  intro K _ _ ι κ _ _ V f hV e he
  classical
  have hfin := finite_setOf_isIrredComponent hV
  set T := hfin.toFinset with hT
  have hYeq : zcl (f.eval '' V) = ⋃ C ∈ T, zcl (f.eval '' C) := by
    apply Set.Subset.antisymm
    · apply zcl_subset_of_subset (isZariskiClosed_biUnion T fun C _ => isZariskiClosed_zcl _)
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨C, hC, hxC⟩ := (eq_sUnion_isIrredComponent hV).subset hx
      exact Set.mem_biUnion (hfin.mem_toFinset.2 hC) (subset_zcl _ ⟨x, hxC, rfl⟩)
    · exact Set.iUnion₂_subset fun C hC =>
        zcl_mono (Set.image_mono (hfin.mem_toFinset.1 hC).2.1)
  rw [hYeq]
  refine (varietyDegree_biUnion_le T fun C _ => isZariskiClosed_zcl _).trans ?_
  rw [varietyDegree_eq_sum_components hV, finsum_mem_eq_finite_toFinset_sum _ hfin,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun C hC => ?_
  have hC' := hfin.mem_toFinset.1 hC
  exact degreeImage_irred hHyp hC'.1 f
    ((vdim_mono (zcl_mono (Set.image_mono hC'.2.1))).trans he)

end BDH
