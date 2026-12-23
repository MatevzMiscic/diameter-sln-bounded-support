import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.Semicont
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.GenericEmpty
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.Cut
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Hyperplane

/-!
# Generic sections and linear sections

* `BDH.exists_ne_zero_le_ncard_section` (**SG**, D5): for `C` irreducible of dimension `r` and a
  finite nonempty section `C ∩ Esol M₀ b₀`, a generic `(M, b)` gives a finite section with at
  least as many points. Proof: SG′ (`exists_ne_zero_le_ncard_fib`) for the incidence variety
  `𝔸^(Fin r × ι) × C` and `Φ (M, x) = (M, M x)`; the fibre over `(M, b)` is `C ∩ Esol M b`.
* `BDH.exists_generic_section_ge` (**GS2**, D6): for `N ≤ deg C`, a generic `(M, b)` has
  independent rows and gives a finite section with `≥ N` points.
* `BDH.varietyDegree_inter_hyperplane_le` (**LS1**, D7): `deg (V ∩ H) ≤ deg V` for `V` closed and
  `H` an affine hyperplane; `BDH.varietyDegree_inter_esol_le`,
  `BDH.varietyDegree_inter_affineSubspace_le` (**LSk**).
-/

open MvPolynomial Module

namespace BDH

variable {K : Type} [Field K] {ι : Type} [Fintype ι]

/-! ### Independence of rows is an open condition -/

/-- If the rows of a matrix of polynomials are independent at `z₀`, they are independent outside
the zeros of a polynomial that does not vanish at `z₀`. (A right inverse `B` at `z₀` gives the
polynomial `det (P B)`.) -/
theorem exists_poly_linearIndependent {σ : Type} {m : ℕ} (P : Fin m → ι → MvPolynomial σ K)
    (z₀ : σ → K) (h₀ : LinearIndependent K fun i j => eval z₀ (P i j)) :
    ∃ h : MvPolynomial σ K, eval z₀ h ≠ 0 ∧
      ∀ z, eval z h ≠ 0 → LinearIndependent K fun i j => eval z (P i j) := by
  classical
  choose x hx using fun k : Fin m => esolLin_surjective h₀ (Pi.single k 1)
  let Q : Matrix (Fin m) (Fin m) (MvPolynomial σ K) := Matrix.of fun i k => ∑ j, P i j * C (x k j)
  have hev : ∀ z, eval z Q.det = (Matrix.of fun i k => ∑ j, eval z (P i j) * x k j).det := by
    intro z
    rw [RingHom.map_det]
    congr 1
    ext i k
    simp [Q]
  refine ⟨Q.det, ?_, fun z hz => ?_⟩
  · rw [hev]
    have h1 : (Matrix.of fun i k => ∑ j, eval z₀ (P i j) * x k j) = 1 := by
      ext i k
      have := congrFun (hx k) i
      simp only [esolLin_apply] at this
      rw [Matrix.of_apply, this, Matrix.one_apply, Pi.single_apply]
    rw [h1, Matrix.det_one]
    exact one_ne_zero
  · rw [hev] at hz
    have hrows := Matrix.linearIndependent_rows_of_det_ne_zero hz
    refine LinearIndependent.of_comp (esolLin x) ?_
    convert hrows using 1
    ext i k
    simp [mul_comm]

/-! ### D5: semicontinuity of the number of points of sections (SG) -/

/-- The incidence map `(M, x) ↦ (M, M x)`. -/
noncomputable def secMap (r : ℕ) : PolyMap K ((Fin r × ι) ⊕ ι) ((Fin r × ι) ⊕ Fin r) :=
  Sum.elim (fun p => X (Sum.inl p)) (fun i => ∑ j, X (Sum.inl (i, j)) * X (Sum.inr j))

/-- The point `(M, x)` of `𝔸^(Fin r × ι) × 𝔸^ι`. -/
def secPt {r : ℕ} (M : Fin r → ι → K) (x : ι → K) : (Fin r × ι) ⊕ ι → K :=
  Sum.elim (fun p => M p.1 p.2) x

omit [Field K] [Fintype ι] in
theorem secPt_injective {r : ℕ} (M : Fin r → ι → K) : Function.Injective (secPt M) := by
  intro x y h
  funext j
  exact congrFun h (Sum.inr j)

theorem secMap_eval {r : ℕ} (M : Fin r → ι → K) (x : ι → K) :
    (secMap (K := K) r).eval (secPt M x) = parPt M (fun i => ∑ j, M i j * x j) := by
  ext (p | i) <;> simp [secMap, PolyMap.eval, parPt, secPt]

/-- The fibre of the incidence map over `(M, b)` is `C ∩ Esol M b`. -/
theorem fib_secMap {r : ℕ} (C : Set (ι → K)) (M : Fin r → ι → K) (b : Fin r → K) :
    fib (prodSet (Set.univ : Set (Fin r × ι → K)) C) (secMap r) (parPt M b) =
      secPt M '' (C ∩ Esol M b) := by
  ext z
  constructor
  · rintro ⟨⟨-, hz⟩, hzΦ⟩
    have hM : ∀ p, z (Sum.inl p) = M p.1 p.2 := fun p => by
      have := congrFun hzΦ (Sum.inl p)
      simpa [secMap, PolyMap.eval] using this
    refine ⟨fun j => z (Sum.inr j), ⟨hz, fun i => ?_⟩, ?_⟩
    · have := congrFun hzΦ (Sum.inr i)
      simpa [secMap, PolyMap.eval, hM] using this
    · ext (p | j)
      · exact (hM p).symm
      · rfl
  · rintro ⟨x, ⟨hxC, hxE⟩, rfl⟩
    refine ⟨⟨Set.mem_univ _, by simpa [secPt] using hxC⟩, ?_⟩
    rw [secMap_eval]
    congr 1
    funext i
    exact hxE i

variable [IsAlgClosed K]

omit [Fintype ι] in
private theorem isIrreducibleVariety_univ_aux {σ : Type} :
    IsIrreducibleVariety (Set.univ : Set (σ → K)) := by
  refine ⟨isZariskiClosed_univ, ?_⟩
  have : vanishingIdeal K (Set.univ : Set (σ → K)) = ⊥ := by
    ext p
    simp only [mem_vanishingIdeal_iff, Set.mem_univ, true_implies, Ideal.mem_bot, aeval_eq_eval]
    constructor
    · intro h
      exact MvPolynomial.funext fun x => by simp [h x]
    · rintro rfl x
      simp
  rw [this]
  exact Ideal.isPrime_bot

/-- **SG (sections).** Let `C` be irreducible of dimension `r` and `C ∩ Esol M₀ b₀` finite and
nonempty. Then outside the zeros of some `h ≠ 0` on the parameter space, `C ∩ Esol M b` is finite
with at least as many points. -/
theorem exists_ne_zero_le_ncard_section {C : Set (ι → K)} (hC : IsIrreducibleVariety C) {r : ℕ}
    (hr : vdim C = r) {M₀ : Fin r → ι → K} {b₀ : Fin r → K} (hfin : (C ∩ Esol M₀ b₀).Finite)
    (hne : (C ∩ Esol M₀ b₀).Nonempty) :
    ∃ h : MvPolynomial ((Fin r × ι) ⊕ Fin r) K, h ≠ 0 ∧ ∀ M b, eval (parPt M b) h ≠ 0 →
      (C ∩ Esol M b).Finite ∧ (C ∩ Esol M₀ b₀).ncard ≤ (C ∩ Esol M b).ncard := by
  have hX : IsIrreducibleVariety (prodSet (Set.univ : Set (Fin r × ι → K)) C) :=
    irredProdThm K _ _ _ _ isIrreducibleVariety_univ_aux hC
  have hdim : vdim (prodSet (Set.univ : Set (Fin r × ι → K)) C) =
      (Fintype.card ((Fin r × ι) ⊕ Fin r) : WithBot ℕ∞) := by
    rw [dimProdThm K _ _ _ _ isZariskiClosed_univ hC.1, vdim_univ, hr]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    norm_cast
  obtain ⟨h, h0, hgen⟩ := exists_ne_zero_le_ncard_fib hX hdim (secMap r) (y₀ := parPt M₀ b₀)
    (by rw [fib_secMap]; exact hfin.image _) (by rw [fib_secMap]; exact hne.image _)
  refine ⟨h, h0, fun M b hMb => ?_⟩
  obtain ⟨hf, hc⟩ := hgen _ hMb
  rw [fib_secMap, fib_secMap, Set.ncard_image_of_injective _ (secPt_injective _),
    Set.ncard_image_of_injective _ (secPt_injective _)] at hc
  rw [fib_secMap] at hf
  exact ⟨Set.Finite.of_finite_image hf (secPt_injective _).injOn, hc⟩

/-! ### D6: generic sections with many points (GS2) -/

/-- **GS2.** Let `C` be irreducible of dimension `r` and `N ≤ deg C` a natural number. Then for
`(M, b)` outside the zeros of some `h ≠ 0` on the parameter space, the rows of `M` are independent
and `C ∩ Esol M b` is finite with at least `N` points. -/
theorem exists_generic_section_ge {C : Set (ι → K)} (hC : IsIrreducibleVariety C) {r : ℕ}
    (hr : vdim C = r) {N : ℕ} (hN : (N : ℕ∞) ≤ irredDegree C) :
    ∃ h : MvPolynomial ((Fin r × ι) ⊕ Fin r) K, h ≠ 0 ∧ ∀ M b, eval (parPt M b) h ≠ 0 →
      LinearIndependent K M ∧ (C ∩ Esol M b).Finite ∧ (N : ℕ∞) ≤ (C ∩ Esol M b).encard := by
  obtain ⟨M₀, b₀, hM₀, hfin, hne, hN₀⟩ : ∃ (M₀ : Fin r → ι → K) (b₀ : Fin r → K),
      LinearIndependent K M₀ ∧ (C ∩ Esol M₀ b₀).Finite ∧ (C ∩ Esol M₀ b₀).Nonempty ∧
        (N : ℕ∞) ≤ (C ∩ Esol M₀ b₀).encard := by
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · obtain ⟨y, hy⟩ := IsIrreducibleVariety.nonempty hC
      obtain ⟨M, b, hM, hf, hyE⟩ := exists_finite_nonempty_section hC.1 hr hy
      exact ⟨M, b, hM, hf, ⟨y, hyE⟩, by simp⟩
    · rw [irredDegree_eq_iSup_esol hr] at hN
      have hlt := lt_of_lt_of_le (by exact_mod_cast Nat.sub_lt hNpos one_pos :
        ((N - 1 : ℕ) : ℕ∞) < N) hN
      simp only [lt_iSup_iff] at hlt
      obtain ⟨M, b, hM, hf, hlt⟩ := hlt
      have hle : (N : ℕ∞) ≤ (C ∩ Esol M b).encard := by
        have := Order.add_one_le_of_lt hlt
        have e : ((N - 1 : ℕ) : ℕ∞) + 1 = (N : ℕ∞) := by
          exact_mod_cast Nat.sub_add_cancel hNpos
        rwa [e] at this
      refine ⟨M, b, hM, hf, ?_, hle⟩
      exact Set.one_le_encard_iff_nonempty.1 ((by exact_mod_cast hNpos : (1 : ℕ∞) ≤ N).trans hle)
  obtain ⟨h₁, h₁0, hgen⟩ := exists_ne_zero_le_ncard_section hC hr hfin hne
  obtain ⟨h₂, h₂0, hind⟩ := exists_poly_linearIndependent
    (fun (i : Fin r) (j : ι) => (X (Sum.inl (i, j)) : MvPolynomial ((Fin r × ι) ⊕ Fin r) K))
    (parPt M₀ b₀) (by simpa using hM₀)
  refine ⟨h₁ * h₂, mul_ne_zero h₁0 (fun h => h₂0 (by simp [h])), fun M b hMb => ?_⟩
  rw [map_mul] at hMb
  obtain ⟨hf, hc⟩ := hgen M b (left_ne_zero_of_mul hMb)
  refine ⟨by simpa using hind _ (right_ne_zero_of_mul hMb), hf, ?_⟩
  calc (N : ℕ∞) ≤ (C ∩ Esol M₀ b₀).encard := hN₀
    _ = ((C ∩ Esol M₀ b₀).ncard : ℕ∞) := hfin.cast_ncard_eq.symm
    _ ≤ ((C ∩ Esol M b).ncard : ℕ∞) := by exact_mod_cast hc
    _ = (C ∩ Esol M b).encard := hf.cast_ncard_eq

/-! ### D7: linear sections do not increase the degree (LS1, LSk) -/

omit [IsAlgClosed K] in
theorem isZariskiClosed_hyperplane' (a : ι → K) (b : K) : IsZariskiClosed (hyperplane a b) := by
  rw [isZariskiClosed_iff]
  refine ⟨{∑ j, MvPolynomial.C (a j) * X j - MvPolynomial.C b}, fun x => ?_⟩
  simp [hyperplane, sub_eq_zero]

/-- Subadditivity of the degree over finite unions. -/
theorem varietyDegree_biUnion_le {α : Type*} (s : Finset α) {X : α → Set (ι → K)}
    (hX : ∀ i ∈ s, IsZariskiClosed (X i)) :
    varietyDegree (⋃ i ∈ s, X i) ≤ ∑ i ∈ s, varietyDegree (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [varietyDegree_empty]
  | insert a s ha ih =>
    have hX' : ∀ i ∈ s, IsZariskiClosed (X i) := fun i hi => hX i (Finset.mem_insert_of_mem hi)
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (varietyDegree_union_le (hX a (Finset.mem_insert_self _ _))
      (isZariskiClosed_biUnion s hX')).trans (add_le_add le_rfl (ih hX'))

omit [IsAlgClosed K] in
/-- A nonzero vector extends to `s + 1 ≤ |ι|` independent vectors. -/
private theorem exists_cons_linearIndependent {a : ι → K} (ha : a ≠ 0) {s : ℕ}
    (hs : s + 1 ≤ Fintype.card ι) :
    ∃ M : Fin s → ι → K, LinearIndependent K (Fin.cons a M : Fin (s + 1) → ι → K) := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (K ∙ a)
  have hfr : finrank K (K ∙ a) + finrank K W = Fintype.card ι := by
    rw [Submodule.finrank_add_eq_of_isCompl hW, finrank_fintype_fun_eq_card]
  rw [finrank_span_singleton ha] at hfr
  let bW := Module.finBasis K W
  let e : Fin s → Fin (finrank K W) := Fin.castLE (by omega)
  refine ⟨fun i => (bW (e i) : ι → K), ?_⟩
  rw [linearIndependent_finCons]
  refine ⟨?_, fun hmem => ha ?_⟩
  · exact (bW.linearIndependent.comp e (Fin.castLE_injective _)).map' W.subtype
      (Submodule.ker_subtype W)
  · have haW : a ∈ W := by
      refine (Submodule.span_le.2 ?_) hmem
      rintro _ ⟨i, rfl⟩
      exact (bW (e i)).2
    exact (Submodule.disjoint_def.1 hW.disjoint) a (Submodule.mem_span_singleton_self a) haW

/-- **LS1 for irreducible `V`.** -/
private theorem varietyDegree_inter_hyperplane_le_irred {V : Set (ι → K)}
    (hV : IsIrreducibleVariety V) (a : ι → K) (b : K) :
    varietyDegree (V ∩ hyperplane a b) ≤ irredDegree V := by
  classical
  by_cases hVH : V ⊆ hyperplane a b
  · rw [Set.inter_eq_left.2 hVH, varietyDegree_of_isIrreducibleVariety hV]
  set W := V ∩ hyperplane a b with hWdef
  have hWc : IsZariskiClosed W := isZariskiClosed_inter hV.1 (isZariskiClosed_hyperplane' a b)
  rcases W.eq_empty_or_nonempty with hW0 | hWne
  · rw [hW0, varietyDegree_empty]
    exact zero_le
  obtain ⟨r, hrn, hr⟩ := exists_vdim_eq_nat (IsIrreducibleVariety.nonempty hV)
  obtain ⟨C₀, hC₀⟩ : ∃ C, IsIrredComponent C W := by
    obtain ⟨x, hx⟩ := hWne
    rw [eq_sUnion_isIrredComponent hWc] at hx
    obtain ⟨C, hC, -⟩ := hx
    exact ⟨C, hC⟩
  have hdimC : ∀ C, IsIrredComponent C W → vdim C + 1 = r := fun C hC =>
    hr ▸ hyperplaneSectionThm K ι V a b hV hVH C hC
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := by
    obtain ⟨d, -, hd⟩ := exists_vdim_eq_nat (IsIrreducibleVariety.nonempty hC₀.1)
    have h := hdimC C₀ hC₀
    rw [hd] at h
    exact ⟨d, by exact_mod_cast h.symm⟩
  have hdimC' : ∀ C, IsIrredComponent C W → vdim C = s := by
    intro C hC
    obtain ⟨d, -, hd⟩ := exists_vdim_eq_nat (IsIrreducibleVariety.nonempty hC.1)
    have h := hdimC C hC
    rw [hd] at h ⊢
    have : d + 1 = s + 1 := by exact_mod_cast h
    have : d = s := by omega
    rw [this]
  have ha : a ≠ 0 := by
    rintro rfl
    apply hVH
    obtain ⟨x, -, hx⟩ := hWne
    intro y _
    simp only [hyperplane, Set.mem_ofPred_eq, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      at hx ⊢
    exact hx
  obtain ⟨M', hM'⟩ := exists_cons_linearIndependent ha (s := s) hrn
  obtain ⟨hI, hI0, hIgen⟩ := exists_poly_linearIndependent (σ := (Fin s × ι) ⊕ Fin s)
    (Fin.cons (fun j => MvPolynomial.C (a j)) (fun (i : Fin s) (j : ι) => X (Sum.inl (i, j))))
    (parPt M' 0) (by
      convert hM' using 1
      ext i j
      refine Fin.cases ?_ (fun i => ?_) i <;> simp)
  have hfinS := finite_setOf_isIrredComponent hWc
  set S := hfinS.toFinset
  have hS : ∀ D, D ∈ S ↔ IsIrredComponent D W := fun D => Set.Finite.mem_toFinset _
  rw [varietyDegree_eq_sum_components hWc, finsum_mem_eq_finite_toFinset_sum _ hfinS]
  refine enat_sum_le_of_forall_natCast_le _ _ _ fun N hN => ?_
  have h1 : ∀ D : Set (ι → K), ∃ f : MvPolynomial ((Fin s × ι) ⊕ Fin s) K, f ≠ 0 ∧
      (IsIrredComponent D W → ∀ M b', eval (parPt M b') f ≠ 0 →
        (D ∩ Esol M b').Finite ∧ (N D : ℕ∞) ≤ (D ∩ Esol M b').encard) := by
    intro D
    by_cases hD : IsIrredComponent D W
    · have hND : (N D : ℕ∞) ≤ irredDegree D := by
        have := hN D ((hS D).2 hD)
        rwa [varietyDegree_of_isIrreducibleVariety hD.1] at this
      obtain ⟨f, hf0, hf⟩ := exists_generic_section_ge hD.1 (hdimC' D hD) hND
      exact ⟨f, hf0, fun _ M b' hMb => (hf M b' hMb).2⟩
    · exact ⟨1, one_ne_zero, fun h => absurd h hD⟩
  have h2 : ∀ D E : Set (ι → K), ∃ f : MvPolynomial ((Fin s × ι) ⊕ Fin s) K, f ≠ 0 ∧
      (IsIrredComponent D W → IsIrredComponent E W → D ≠ E →
        ∀ M b', eval (parPt M b') f ≠ 0 → (D ∩ E) ∩ Esol M b' = ∅) := by
    intro D E
    by_cases hDE : IsIrredComponent D W ∧ IsIrredComponent E W ∧ D ≠ E
    · obtain ⟨hD, hE, hne⟩ := hDE
      have hlt : vdim (D ∩ E) < s := by
        rw [← hdimC' D hD]
        refine vdim_lt_of_ssubset hD.1 (isZariskiClosed_inter hD.1.1 hE.1.1)
          Set.inter_subset_left fun heq => ?_
        have hDE' : D ⊆ E := heq ▸ Set.inter_subset_right
        exact hne (hD.2.2 E hE.1 hDE' hE.2.1).symm
      obtain ⟨f, hf0, hf⟩ :=
        exists_ne_zero_inter_esol_empty (isZariskiClosed_inter hD.1.1 hE.1.1) hlt
      exact ⟨f, hf0, fun _ _ _ => hf⟩
    · exact ⟨1, one_ne_zero, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hDE⟩
  choose f hf0 hf using h1
  choose g hg0 hg using h2
  have hP0 : hI * ((∏ D ∈ S, f D) * ∏ p ∈ S ×ˢ S, g p.1 p.2) ≠ 0 :=
    mul_ne_zero (fun h => hI0 (by simp [h]))
      (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun D _ => hf0 D)
        (Finset.prod_ne_zero_iff.2 fun p _ => hg0 _ _))
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_of_poly_ne_zero hP0
  set M := parM z
  set b' := parB z
  rw [← parPt_parM_parB z, map_mul, map_mul, map_prod, map_prod] at hz
  have hzI := left_ne_zero_of_mul hz
  have hz2 := right_ne_zero_of_mul hz
  have hzf : ∀ D ∈ S, eval (parPt M b') (f D) ≠ 0 :=
    Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul hz2)
  have hzg : ∀ p ∈ S ×ˢ S, eval (parPt M b') (g p.1 p.2) ≠ 0 :=
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hz2)
  have hind : LinearIndependent K (Fin.cons a M : Fin (s + 1) → ι → K) := by
    have := hIgen _ hzI
    convert this using 1
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [M, parM]
  have hsec : V ∩ Esol (Fin.cons a M : Fin (s + 1) → ι → K) (Fin.cons b b') =
      ⋃ D ∈ S, D ∩ Esol M b' := by
    rw [Esol_cons, ← Set.inter_assoc, ← hWdef]
    conv_lhs => rw [eq_sUnion_isIrredComponent hWc]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_iUnion, hS,
      exists_prop]
    constructor
    · rintro ⟨⟨D, hD, hxD⟩, hxE⟩
      exact ⟨D, hD, hxD, hxE⟩
    · rintro ⟨D, hD, hxD, hxE⟩
      exact ⟨⟨D, hD, hxD⟩, hxE⟩
  have hfinD : ∀ D ∈ S, (D ∩ Esol M b').Finite := fun D hD =>
    (hf D ((hS D).1 hD) M b' (hzf D hD)).1
  have hfinU : (⋃ D ∈ S, D ∩ Esol M b').Finite := S.finite_toSet.biUnion hfinD
  have hclD : ∀ D ∈ S, IsZariskiClosed (D ∩ Esol M b') := fun D hD =>
    isZariskiClosed_inter ((hS D).1 hD).1.1 (isZariskiClosed_Esol _ _)
  have hdisj : (S : Set (Set (ι → K))).PairwiseDisjoint fun D => D ∩ Esol M b' := by
    intro D hD E hE hDE
    rw [Function.onFun, Set.disjoint_iff_inter_eq_empty]
    have := hg D E ((hS D).1 hD) ((hS E).1 hE) hDE M b'
      (hzg (D, E) (Finset.mem_product.2 ⟨hD, hE⟩))
    rw [← this]
    ext x
    simp only [Set.mem_inter_iff]
    tauto
  calc ((∑ D ∈ S, N D : ℕ) : ℕ∞) = ∑ D ∈ S, (N D : ℕ∞) := by push_cast; rfl
    _ ≤ ∑ D ∈ S, (D ∩ Esol M b').encard :=
        Finset.sum_le_sum fun D hD => (hf D ((hS D).1 hD) M b' (hzf D hD)).2
    _ = ∑ D ∈ S, varietyDegree (D ∩ Esol M b') :=
        Finset.sum_congr rfl fun D hD => (varietyDegree_of_finite (hfinD D hD)).symm
    _ = varietyDegree (⋃ D ∈ S, D ∩ Esol M b') :=
        (varietyDegree_biUnion_of_pairwiseDisjoint S hclD hdisj).symm
    _ = (⋃ D ∈ S, D ∩ Esol M b').encard := varietyDegree_of_finite hfinU
    _ = (V ∩ Esol (Fin.cons a M : Fin (s + 1) → ι → K) (Fin.cons b b')).encard := by rw [hsec]
    _ ≤ irredDegree V := le_irredDegree_of_esol hr hind (hsec ▸ hfinU)

/-- **LS1.** A hyperplane section of a closed set has degree at most the degree of the set. -/
theorem varietyDegree_inter_hyperplane_le {V : Set (ι → K)} (hV : IsZariskiClosed V)
    (a : ι → K) (b : K) : varietyDegree (V ∩ hyperplane a b) ≤ varietyDegree V := by
  classical
  have hfin := finite_setOf_isIrredComponent hV
  set S := hfin.toFinset
  have hS : ∀ D, D ∈ S ↔ IsIrredComponent D V := fun D => Set.Finite.mem_toFinset _
  have hcov : V ∩ hyperplane a b = ⋃ D ∈ S, D ∩ hyperplane a b := by
    conv_lhs => rw [eq_sUnion_isIrredComponent hV]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_iUnion, hS,
      exists_prop]
    constructor
    · rintro ⟨⟨D, hD, hxD⟩, hxH⟩
      exact ⟨D, hD, hxD, hxH⟩
    · rintro ⟨D, hD, hxD, hxH⟩
      exact ⟨⟨D, hD, hxD⟩, hxH⟩
  rw [hcov, varietyDegree_eq_sum_components hV, finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine (varietyDegree_biUnion_le S fun D hD =>
    isZariskiClosed_inter ((hS D).1 hD).1.1 (isZariskiClosed_hyperplane' a b)).trans
    (Finset.sum_le_sum fun D hD => ?_)
  rw [varietyDegree_of_isIrreducibleVariety ((hS D).1 hD).1]
  exact varietyDegree_inter_hyperplane_le_irred ((hS D).1 hD).1 a b

/-- **LSk.** A section of a closed set by `r` affine equations has degree at most the degree of
the set. -/
theorem varietyDegree_inter_esol_le {V : Set (ι → K)} (hV : IsZariskiClosed V) :
    ∀ {r : ℕ} (M : Fin r → ι → K) (b : Fin r → K), varietyDegree (V ∩ Esol M b) ≤ varietyDegree V
  | 0, M, b => by rw [Esol_zero, Set.inter_univ]
  | r + 1, M, b => by
    rw [← Fin.cons_self_tail M, ← Fin.cons_self_tail b, Esol_cons,
      Set.inter_comm (hyperplane _ _), ← Set.inter_assoc]
    exact (varietyDegree_inter_hyperplane_le
      (isZariskiClosed_inter hV (isZariskiClosed_Esol _ _)) _ _).trans
      (varietyDegree_inter_esol_le hV _ _)

/-- **LSk** for an arbitrary affine subspace. -/
theorem varietyDegree_inter_affineSubspace_le {V : Set (ι → K)} (hV : IsZariskiClosed V)
    (E : AffineSubspace K (ι → K)) : varietyDegree (V ∩ E) ≤ varietyDegree V := by
  rcases (E : Set (ι → K)).eq_empty_or_nonempty with he | hne
  · rw [he, Set.inter_empty, varietyDegree_empty]
    exact zero_le
  have hle : finrank K E.direction ≤ Fintype.card ι := by
    simpa [finrank_fintype_fun_eq_card] using Submodule.finrank_le E.direction
  obtain ⟨M, b, -, hEq⟩ := exists_esol_of_affineSubspace
    (r := Fintype.card ι - finrank K E.direction) E hne (Nat.sub_le _ _) (by omega)
  rw [hEq]
  exact varietyDegree_inter_esol_le hV M b

end BDH
