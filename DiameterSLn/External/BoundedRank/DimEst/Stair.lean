import DiameterSLn.External.BoundedRank.DimEst.Chain
import DiameterSLn.External.BoundedRank.DimEst.SingProj
import DiameterSLn.External.BoundedRank.DimEst.Slices

/-!
# The staircase (BDH Proposition 4.4 for `SL_n`)

Inputs: Claim A, Proposition 3.2', Lemma 4.2', Lemma 4.3, BDH Lemmas 2.3, 2.4 (fibres), 2.5 (via
`DegreeHypersurfaceThm`), 2.6 (via `HeintzThm`), `DegreeProdThm`, `DimProdThm`, `IrredProdThm`,
`SLIrredDimThm`.
-/

open scoped Pointwise

open MvPolynomial

namespace BDH

namespace StairAux

open StarAux ChainAux Matrix

/-! ### Polynomial degrees -/

private theorem totalDegree_bind₁_le {σ τ R : Type*} [CommSemiring R] (φ : σ → MvPolynomial τ R)
    (p : MvPolynomial σ R) {B : ℕ} (hφ : ∀ i, (φ i).totalDegree ≤ B) :
    (bind₁ φ p).totalDegree ≤ p.totalDegree * B := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun s hs => ?_
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ s.support, (φ i ^ s i).totalDegree ≤ ∑ i ∈ s.support, s i * B :=
        Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hφ i))
    _ = (∑ i ∈ s.support, s i) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ p.totalDegree * B := Nat.mul_le_mul_right _ (le_totalDegree hs)

private theorem totalDegree_matMul_le {σ R : Type*} [CommSemiring R] {n : Type*} [Fintype n]
    {M N : Matrix n n (MvPolynomial σ R)} {p q : ℕ} (hM : ∀ a b, (M a b).totalDegree ≤ p)
    (hN : ∀ a b, (N a b).totalDegree ≤ q) : ∀ a b, ((M * N) a b).totalDegree ≤ p + q := by
  intro a b
  rw [Matrix.mul_apply]
  exact totalDegree_finsetSum_le fun c _ =>
    (totalDegree_mul _ _).trans (add_le_add (hM a c) (hN c b))

/-! ### Products along a staircase -/

/-- `ppM γ a j = a₀ γ₀ a₁ γ₁ ⋯ γ_{j-1} a_j`. -/
private def ppM {M : Type*} [Monoid M] (γ a : ℕ → M) : ℕ → M
  | 0 => a 0
  | j + 1 => ppM γ a j * γ j * a (j + 1)

private theorem ppM_congr {M : Type*} [Monoid M] (γ : ℕ → M) {a b : ℕ → M} :
    ∀ {j : ℕ}, (∀ t ≤ j, a t = b t) → ppM γ a j = ppM γ b j
  | 0, h => h 0 le_rfl
  | j + 1, h => by
    simp only [ppM]
    rw [ppM_congr γ (fun t ht => h t (by omega)), h (j + 1) le_rfl]

private theorem ppM_congr_γ {M : Type*} [Monoid M] {γ γ' : ℕ → M} (a : ℕ → M) :
    ∀ {j : ℕ}, (∀ t < j, γ t = γ' t) → ppM γ a j = ppM γ' a j
  | 0, _ => rfl
  | j + 1, h => by
    simp only [ppM]
    rw [ppM_congr_γ a (fun t ht => h t (by omega)), h j (by omega)]

private theorem map_ppM {M N : Type*} [Monoid M] [Monoid N] (f : M →* N) (γ a : ℕ → M) :
    ∀ j, f (ppM γ a j) = ppM (fun i => f (γ i)) (fun t => f (a t)) j
  | 0 => rfl
  | j + 1 => by simp only [ppM, map_mul, map_ppM f γ a j]

private theorem ppM_eq_one {M : Type*} [Monoid M] {γ a : ℕ → M} (hγ : ∀ i, γ i = 1) (ha : ∀ t, a t = 1) :
    ∀ j, ppM γ a j = 1
  | 0 => ha 0
  | j + 1 => by simp only [ppM, ppM_eq_one hγ ha j, hγ, ha, mul_one]

private theorem ppM_mem_pow {G : Type*} [Monoid G] {A : Set G} {m k : ℕ} {γ a : ℕ → G}
    (ha : ∀ t, a t ∈ A ^ m) :
    ∀ j, (∀ i < j, γ i ∈ A ^ k) → ppM γ a j ∈ A ^ ((j + 1) * m + j * k)
  | 0, _ => by change a 0 ∈ _; simpa using ha 0
  | j + 1, hγ => by
    have h : (j + 1 + 1) * m + (j + 1) * k = ((j + 1) * m + j * k) + k + m := by ring
    rw [h, pow_add, pow_add]
    exact Set.mul_mem_mul (Set.mul_mem_mul (ppM_mem_pow ha j fun i hi => hγ i (by omega))
      (hγ j (by omega))) (ha (j + 1))

private theorem set_pow_finite {G : Type*} [Monoid G] {A : Set G} (hA : A.Finite) :
    ∀ m : ℕ, (A ^ m).Finite
  | 0 => by rw [pow_zero]; exact Set.finite_one
  | m + 1 => by rw [pow_succ]; exact (set_pow_finite hA m).mul hA

/-- `t ↦ min t N` as an element of `Fin (N + 1)`. -/
private def clampF (N t : ℕ) : Fin (N + 1) := ⟨min t N, Nat.lt_succ_of_le (min_le_right _ _)⟩

private theorem clampF_self (N : ℕ) : clampF N N = Fin.last N := Fin.ext (by simp [clampF])

private theorem castSucc_clampF {k t : ℕ} (ht : t ≤ k) : Fin.castSucc (clampF k t) = clampF (k + 1) t :=
  Fin.ext (by simp [clampF]; omega)

/-! ### The counting argument (steps 6–8) -/

section Count

variable {G : Type*} [Group G] [DecidableEq G]

open Classical in
/-- The fibres of `a ↦ a₀ γ₀ ⋯ γ_{k-1} a_k` on good tuples. -/
private theorem count_fibre (γ : ℕ → G) (S : Finset G) (R : ℕ → Set G) (C : ℕ → G → Prop)
    (Nb : ℕ → ℕ)
    (hN : ∀ i y, C i y → (S.filter fun v => y * v⁻¹ * (γ i)⁻¹ ∈ R i).card ≤ Nb i)
    (hR : ∀ b : ℕ → G, (∀ t, b t ∈ S) → ∀ i, ppM γ b i ∈ R i) :
    ∀ k y, ((Fintype.piFinset fun _ : Fin (k + 1) => S).filter fun a =>
        (∀ i < k, C i (ppM γ (a ∘ clampF k) (i + 1))) ∧ ppM γ (a ∘ clampF k) k = y).card ≤
      ∏ i ∈ Finset.range k, Nb i := by
  intro k
  induction k with
  | zero =>
    intro y
    rw [Finset.prod_range_zero]
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at ha hb
    funext t
    have ht : t = clampF 0 0 := Fin.ext (by have := t.2; simp only [clampF]; omega)
    rw [ht]
    exact ha.2.2.trans hb.2.2.symm
  | succ k ih =>
    intro y
    by_cases hC : C k y
    · refine (Finset.card_le_mul_card_image_of_maps_to (f := fun a => a (Fin.last (k + 1)))
        (t := S.filter fun v => y * v⁻¹ * (γ k)⁻¹ ∈ R k) ?_ (∏ i ∈ Finset.range k, Nb i)
        ?_).trans ?_
      · intro a ha
        simp only [Finset.mem_filter, Fintype.mem_piFinset] at ha ⊢
        refine ⟨ha.1 _, ?_⟩
        have h2 := ha.2.2
        simp only [ppM, Function.comp_apply, clampF_self] at h2
        have h3 : ppM γ (a ∘ clampF (k + 1)) k = y * (a (Fin.last (k + 1)))⁻¹ * (γ k)⁻¹ := by
          rw [← h2]; group
        rw [← h3]
        exact hR _ (fun t => ha.1 _) k
      · intro v hv
        refine (Finset.card_le_card_of_injOn (fun a => Fin.init a) ?_ ?_).trans
          (ih (y * v⁻¹ * (γ k)⁻¹))
        · intro a ha
          simp only [Finset.coe_filter, Finset.mem_filter, Fintype.mem_piFinset,
            Set.mem_ofPred_eq] at ha ⊢
          have hcongr : ∀ j ≤ k, ppM γ (Fin.init a ∘ clampF k) j =
              ppM γ (a ∘ clampF (k + 1)) j := fun j hj =>
            ppM_congr γ fun t ht => by
              simp only [Function.comp_apply, Fin.init]
              rw [castSucc_clampF (by omega)]
          refine ⟨fun t => ha.1.1 _, fun i hi => ?_, ?_⟩
          · rw [hcongr (i + 1) (by omega)]
            exact ha.1.2.1 i (by omega)
          · rw [hcongr k le_rfl]
            have h2 := ha.1.2.2
            simp only [ppM, Function.comp_apply, clampF_self, ha.2] at h2
            rw [← h2]; group
        · intro a ha b hb hab
          simp only [Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq] at ha hb
          rw [← Fin.snoc_init_self a, ← Fin.snoc_init_self b]
          simp only at hab
          rw [hab, ha.2, hb.2]
      · rw [Finset.prod_range_succ]
        refine Nat.mul_le_mul_left _ (hN k y hC)
    · have : ((Fintype.piFinset fun _ : Fin (k + 1 + 1) => S).filter fun a =>
          (∀ i < k + 1, C i (ppM γ (a ∘ clampF (k + 1)) (i + 1))) ∧
            ppM γ (a ∘ clampF (k + 1)) (k + 1) = y) = ∅ := by
        refine Finset.filter_false_of_mem fun a _ h => hC ?_
        rw [← h.2]
        exact h.1 k (by omega)
      rw [this, Finset.card_empty]
      exact Nat.zero_le _

open Classical in
/-- The good tuples are at most `|T| ∏ Nb i`. -/
private theorem count_good (γ : ℕ → G) (S : Finset G) (R : ℕ → Set G) (C : ℕ → G → Prop)
    (Nb : ℕ → ℕ)
    (hN : ∀ i y, C i y → (S.filter fun v => y * v⁻¹ * (γ i)⁻¹ ∈ R i).card ≤ Nb i)
    (hR : ∀ b : ℕ → G, (∀ t, b t ∈ S) → ∀ i, ppM γ b i ∈ R i) (k : ℕ) (T : Finset G)
    (hT : ∀ b : ℕ → G, (∀ t, b t ∈ S) → ppM γ b k ∈ T) :
    ((Fintype.piFinset fun _ : Fin (k + 1) => S).filter fun a =>
        ∀ i < k, C i (ppM γ (a ∘ clampF k) (i + 1))).card ≤
      (∏ i ∈ Finset.range k, Nb i) * T.card := by
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun a => ppM γ (a ∘ clampF k) k)
    (fun a ha => ?_) _ (fun y _ => ?_)
  · simp only [Finset.mem_filter, Fintype.mem_piFinset] at ha
    exact hT _ fun t => ha.1 _
  · refine le_trans (le_of_eq ?_) (count_fibre γ S R C Nb hN hR k y)
    rw [Finset.filter_filter]

end Count

/-! ### Copied helpers on closed sets (from `SingProj.lean`, where they are private) -/

section Closed

variable {K : Type} [Field K] {ι κ : Type}

private theorem isZariskiClosed_sUnion'' {S : Set (Set (ι → K))} (hS : S.Finite)
    (h : ∀ A ∈ S, IsZariskiClosed A) : IsZariskiClosed (⋃₀ S) := by
  induction S, hS using Set.Finite.induction_on with
  | empty => rw [Set.sUnion_empty]; exact isZariskiClosed_empty
  | @insert a s _ hs ih =>
    rw [Set.sUnion_insert]
    exact isZariskiClosed_union (h _ (Set.mem_insert _ _))
      (ih fun A hA => h A (Set.mem_insert_of_mem _ hA))

/-- An irreducible variety inside a finite union of closed sets lies in one of them. -/
private theorem irred_subset_sUnion' {C : Set (ι → K)} (hC : IsIrreducibleVariety C)
    {S : Set (Set (ι → K))} (hS : S.Finite) (h : ∀ A ∈ S, IsZariskiClosed A)
    (hCS : C ⊆ ⋃₀ S) : ∃ A ∈ S, C ⊆ A := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := IsIrreducibleVariety.nonempty hC
    simpa using hCS hx
  | @insert a s _ hs ih =>
    rw [Set.sUnion_insert] at hCS
    rcases subset_or_subset_of_subset_union hC (h a (Set.mem_insert _ _))
      (isZariskiClosed_sUnion'' hs fun A hA => h A (Set.mem_insert_of_mem _ hA)) hCS with h1 | h1
    · exact ⟨a, Set.mem_insert _ _, h1⟩
    · obtain ⟨A, hA, hCA⟩ := ih (fun A hA => h A (Set.mem_insert_of_mem _ hA)) h1
      exact ⟨A, Set.mem_insert_of_mem _ hA, hCA⟩

private theorem zcl_image_subset_components' [Finite ι] [IsAlgClosed K] {W : Set (ι → K)}
    (hW : IsZariskiClosed W) (f : PolyMap K ι κ) :
    zcl (f.eval '' W) ⊆ ⋃₀ ((fun D => zcl (f.eval '' D)) '' {D | IsIrredComponent D W}) := by
  refine zcl_subset_of_subset (isZariskiClosed_sUnion''
    ((finite_setOf_isIrredComponent hW).image _)
    (by rintro _ ⟨D, -, rfl⟩; exact isZariskiClosed_zcl _)) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [eq_sUnion_isIrredComponent hW] at hx
  obtain ⟨D, hD, hxD⟩ := hx
  exact ⟨_, ⟨D, hD, rfl⟩, subset_zcl _ ⟨x, hxD, rfl⟩⟩

/-- `dim closure f(W) ≤ dim W` for `W` closed. -/
private theorem vdim_zcl_image_le_closed [IsAlgClosed K] [Fintype ι] [Fintype κ] (hGen : GenericFibreThm)
    {W : Set (ι → K)} (hW : IsZariskiClosed W) (f : PolyMap K ι κ) :
    vdim (zcl (f.eval '' W)) ≤ vdim W := by
  rw [vdim_le_iff_components (isZariskiClosed_zcl _)]
  intro G hG
  obtain ⟨_, ⟨D, hD, rfl⟩, hGA⟩ := irred_subset_sUnion' hG.1
    ((finite_setOf_isIrredComponent hW).image _)
    (by rintro _ ⟨D, -, rfl⟩; exact isZariskiClosed_zcl _)
    (hG.2.1.trans (zcl_image_subset_components' hW f))
  exact (vdim_mono hGA).trans ((vdim_zcl_image_le hGen hD.1 f).trans (vdim_mono hD.2.1))

private theorem isIrreducibleVariety_univ' [Infinite K] :
    IsIrreducibleVariety (Set.univ : Set (ι → K)) := by
  refine ⟨isZariskiClosed_univ, ?_⟩
  have : vanishingIdeal K (Set.univ : Set (ι → K)) = ⊥ := by
    ext p
    simp only [mem_vanishingIdeal_iff, Set.mem_univ, true_implies, Submodule.mem_bot]
    constructor
    · intro h
      exact MvPolynomial.funext fun x => by simpa [aeval_eq_eval] using h x
    · rintro rfl x; simp
  rw [this]; exact Ideal.isPrime_bot

private theorem vdim_le_card [Fintype ι] (S : Set (ι → K)) : vdim S ≤ (Fintype.card ι : WithBot ℕ∞) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [vdim_eq_bot_iff.2 rfl]; exact bot_le
  · obtain ⟨d, hd, h⟩ := exists_vdim_eq_nat hS
    rw [h]; exact_mod_cast hd

private theorem vdim_nat' [Fintype ι] {S : Set (ι → K)} (h : S.Nonempty) : ∃ d : ℕ, vdim S = d := by
  obtain ⟨d, -, hd⟩ := exists_vdim_eq_nat h
  exact ⟨d, hd⟩

end Closed

/-! ### Cartesian powers -/

section Pow

variable {K : Type} [Field K] {ι : Type}

/-- The coordinate map `(𝔸^ι)^j × 𝔸^ι → (𝔸^ι)^(j+1)` (new block last). -/
private noncomputable def snocMap (j : ℕ) : PolyMap K ((Fin j × ι) ⊕ ι) (Fin (j + 1) × ι) :=
  fun q => if h : (q.1 : ℕ) < j then X (Sum.inl (⟨q.1, h⟩, q.2)) else X (Sum.inr q.2)

private theorem snocMap_eval (j : ℕ) (z : (Fin j × ι) ⊕ ι → K) (q : Fin (j + 1) × ι) :
    (snocMap j).eval z q =
      if h : (q.1 : ℕ) < j then z (Sum.inl (⟨q.1, h⟩, q.2)) else z (Sum.inr q.2) := by
  simp only [PolyMap.eval, snocMap]
  split_ifs <;> simp

private theorem mdeg_snocMap_le [Fintype ι] (j : ℕ) : (snocMap (K := K) (ι := ι) j).mdeg ≤ 1 := by
  refine Finset.sup_le fun q _ => ?_
  simp only [snocMap]
  split_ifs <;> exact (totalDegree_X _).le

private theorem powSet_succ_eq (j : ℕ) (V : Set (ι → K)) :
    powSet (j + 1) V = (snocMap j).eval '' prodSet (powSet j V) V := by
  ext z
  constructor
  · intro hz
    refine ⟨Sum.elim (fun q => z (Fin.castSucc q.1, q.2)) (fun p => z (Fin.last j, p)),
      ⟨fun i => by simpa using hz (Fin.castSucc i), by simpa using hz (Fin.last j)⟩, ?_⟩
    funext ⟨t, p⟩
    rw [snocMap_eval]
    split_ifs with h
    · rfl
    · have : t = Fin.last j := Fin.ext (by have := t.2; simp at h; simp; omega)
      subst this; rfl
  · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩ i
    by_cases h : (i : ℕ) < j
    · have : (fun p => (snocMap j).eval w (i, p)) = fun p => w (Sum.inl (⟨i, h⟩, p)) := by
        funext p; rw [snocMap_eval, dite_eq_left h]
      rw [this]; exact hw1 ⟨i, h⟩
    · have : (fun p => (snocMap j).eval w (i, p)) = fun p => w (Sum.inr p) := by
        funext p; rw [snocMap_eval, dite_eq_right h]
      rw [this]; exact hw2

variable [IsAlgClosed K] [Fintype ι]

private theorem powSet_spec (hT : TextbookFacts) {V : Set (ι → K)} (hV : IsIrreducibleVariety V) :
    ∀ j, IsIrreducibleVariety (powSet j V) ∧
      varietyDegree (powSet j V) ≤ varietyDegree V ^ j
  | 0 => by
    have h : powSet 0 V = Set.univ := by ext z; simp [powSet]
    rw [h, varietyDegree_univ, pow_zero]
    exact ⟨isIrreducibleVariety_univ', le_rfl⟩
  | j + 1 => by
    obtain ⟨ih1, ih2⟩ := powSet_spec hT hV j
    obtain ⟨-, -, -, -, hImg, -, hDP, -, hIP, -⟩ := hT
    have hcl : zcl ((snocMap j).eval '' prodSet (powSet j V) V) = powSet (j + 1) V := by
      rw [← powSet_succ_eq]; exact zcl_eq_of_closed (isZariskiClosed_powSet hV.1 _)
    refine ⟨?_, ?_⟩
    · rw [← hcl]
      exact isIrreducibleVariety_zcl_image (hIP K _ _ _ _ ih1 hV) _
    · have h := hImg K _ _ _ (snocMap j) (isZariskiClosed_prodSet ih1.1 hV.1) _
        (vdim_le_card _)
      rw [hcl, max_eq_left (mdeg_snocMap_le j), Nat.cast_one, one_pow, mul_one] at h
      refine h.trans ((hDP K _ _ _ _ ih1.1 hV.1).trans ?_)
      rw [pow_succ]
      gcongr

private theorem powSet_nonempty {V : Set (ι → K)} (hV : V.Nonempty) (j : ℕ) : (powSet j V).Nonempty := by
  obtain ⟨v, hv⟩ := hV
  exact ⟨fun q => v q.2, fun _ => hv⟩

end Pow

/-! ### The staircase polynomials `X₀ γ₀ X₁ ⋯ γ_{j-1} X_j` -/

section Stair

variable {L : Type} [Field L] {n : Type} [Fintype n] [DecidableEq n]

/-- The `t`-th block of variables of `𝔸^(ℕ × (n × n))` as a matrix. -/
private noncomputable def Xblk (t : ℕ) : Matrix n n (MvPolynomial (ℕ × (n × n)) L) :=
  Matrix.of fun a b => X (t, (a, b))

/-- `stairPoly γ j = X₀ γ₀ X₁ ⋯ γ_{j-1} X_j`. -/
private noncomputable def stairPoly (γ : ℕ → Matrix n n L) :
    ℕ → Matrix n n (MvPolynomial (ℕ × (n × n)) L)
  | 0 => Xblk 0
  | j + 1 => stairPoly γ j * Cmat (γ j) * Xblk (j + 1)

private theorem stairPoly_map (γ : ℕ → Matrix n n L) (w : ℕ × (n × n) → L) :
    ∀ j, (stairPoly γ j).map (eval w) = ppM γ (fun t => toMat fun p => w (t, p)) j
  | 0 => by ext a b; simp [stairPoly, Xblk, ppM, toMat]
  | j + 1 => by
    simp only [stairPoly, ppM]
    rw [Matrix.map_mul, Matrix.map_mul, stairPoly_map γ w j, Cmat_map]
    congr 1
    ext a b; simp [Xblk, toMat]

private theorem stairPoly_deg (γ : ℕ → Matrix n n L) :
    ∀ j a b, (stairPoly γ j a b).totalDegree ≤ j + 1
  | 0, a, b => by simp [stairPoly, Xblk, totalDegree_X]
  | j + 1, a, b => by
    have hX : ∀ a b, ((Xblk (j + 1) : Matrix n n (MvPolynomial (ℕ × (n × n)) L)) a b).totalDegree
        ≤ 1 := fun a b => by simp [Xblk, totalDegree_X]
    have hC : ∀ a b, ((Cmat (γ j) : Matrix n n (MvPolynomial (ℕ × (n × n)) L)) a b).totalDegree
        ≤ 0 := fun a b => by simp [Cmat, totalDegree_C]
    have := totalDegree_matMul_le (totalDegree_matMul_le (stairPoly_deg γ j) hC) hX a b
    simp only [stairPoly]
    exact this.trans (by omega)

private theorem stairPoly_congr {γ γ' : ℕ → Matrix n n L} :
    ∀ {j}, (∀ i < j, γ i = γ' i) → stairPoly γ j = stairPoly γ' j
  | 0, _ => rfl
  | j + 1, h => by
    simp only [stairPoly]
    rw [stairPoly_congr (fun i hi => h i (by omega)), h j (by omega)]

/-- The staircase map on `(𝔸^(n×n))^(N+1)`. -/
private noncomputable def stairMap (γ : ℕ → Matrix n n L) (N j : ℕ) :
    PolyMap L (Fin (N + 1) × (n × n)) (n × n) :=
  pmat ((stairPoly γ j).map (rename fun q : ℕ × (n × n) => (clampF N q.1, q.2)))

/-- The blocks of a point of `(𝔸^(n×n))^(N+1)`, extended constantly. -/
private def blkF {N : ℕ} (z : Fin (N + 1) × (n × n) → L) (t : ℕ) : Matrix n n L :=
  toMat fun p => z (clampF N t, p)

private theorem stairMap_eval (γ : ℕ → Matrix n n L) (N j : ℕ) (z : Fin (N + 1) × (n × n) → L) :
    (stairMap γ N j).eval z = matPt (ppM γ (blkF z) j) := by
  simp only [stairMap, pmat_eval, Matrix.map_map]
  have : ((eval z) ∘ (rename fun q : ℕ × (n × n) => (clampF N q.1, q.2))) =
      eval (z ∘ fun q : ℕ × (n × n) => (clampF N q.1, q.2)) :=
    funext fun p => by simp [eval_rename]
  rw [this, stairPoly_map]
  rfl

private theorem stairMap_mdeg (γ : ℕ → Matrix n n L) (N j : ℕ) : (stairMap γ N j).mdeg ≤ j + 1 :=
  Finset.sup_le fun q _ => (totalDegree_rename_le _ _).trans (stairPoly_deg γ j q.1 q.2)

private theorem stairMap_deg (γ : ℕ → Matrix n n L) (N j : ℕ) (q : n × n) :
    (stairMap γ N j q).totalDegree ≤ j + 1 :=
  (totalDegree_rename_le _ _).trans (stairPoly_deg γ j q.1 q.2)

private theorem stairMap_congr {γ γ' : ℕ → Matrix n n L} {N j : ℕ} (h : ∀ i < j, γ i = γ' i) :
    stairMap γ N j = stairMap γ' N j := by
  simp only [stairMap, stairPoly_congr h]

/-- `W γ V j = closure (V γ₀ V γ₁ ⋯ γ_{j-1} V)`, the `(j+1)`-st variety of the staircase. -/
private noncomputable def stairVar (γ : ℕ → Matrix n n L) (V : Set (n × n → L)) (j : ℕ) :
    Set (n × n → L) :=
  zcl ((stairMap γ j j).eval '' powSet (j + 1) V)

private theorem stairVar_congr {γ γ' : ℕ → Matrix n n L} (V : Set (n × n → L)) {j : ℕ}
    (h : ∀ i < j, γ i = γ' i) : stairVar γ V j = stairVar γ' V j := by
  simp only [stairVar, stairMap_congr h]

private theorem blkF_succ_castSucc {j : ℕ} (z : Fin (j + 1 + 1) × (n × n) → L) {t : ℕ} (ht : t ≤ j) :
    blkF (N := j) (fun q => z (Fin.castSucc q.1, q.2)) t = blkF z t := by
  simp only [blkF, castSucc_clampF ht]

private theorem stairMap_image_zero (γ : ℕ → Matrix n n L) (V : Set (n × n → L)) :
    (stairMap γ 0 0).eval '' powSet 1 V = V := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [stairMap_eval]
    exact hz (clampF 0 0)
  · intro hx
    refine ⟨fun q => x q.2, fun _ => hx, ?_⟩
    rw [stairMap_eval]
    rfl

private theorem stairMap_image_succ (γ : ℕ → Matrix n n L) (V : Set (n × n → L)) (j : ℕ) :
    (stairMap γ (j + 1) (j + 1)).eval '' powSet (j + 1 + 1) V =
      mulSet ((stairMap γ j j).eval '' powSet (j + 1) V) (γ j) V := by
  have heval : ∀ z : Fin (j + 1 + 1) × (n × n) → L, (stairMap γ (j + 1) (j + 1)).eval z =
      matPt (toMat ((stairMap γ j j).eval fun q => z (Fin.castSucc q.1, q.2)) * γ j *
        toMat fun p => z (Fin.last (j + 1), p)) := by
    intro z
    rw [stairMap_eval, stairMap_eval, toMat_matPt']
    simp only [ppM]
    rw [ppM_congr γ fun t ht => (blkF_succ_castSucc z ht).symm]
    congr 2
    simp only [blkF, clampF_self]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, ⟨_, fun i => by simpa using hz (Fin.castSucc i), rfl⟩, _, hz _, heval z⟩
  · rintro ⟨a, ⟨z', hz', rfl⟩, b, hb, rfl⟩
    set z : Fin (j + 1 + 1) × (n × n) → L :=
      fun q => if h : (q.1 : ℕ) < j + 1 then z' (⟨q.1, h⟩, q.2) else b q.2 with hzdef
    have h1 : (fun q : Fin (j + 1) × (n × n) => z (Fin.castSucc q.1, q.2)) = z' := by
      funext q; simp [hzdef]; intro h; have := q.1.2; omega
    have h2 : (fun p => z (Fin.last (j + 1), p)) = b := by
      funext p; simp [hzdef]
    refine ⟨z, fun i => ?_, ?_⟩
    · induction i using Fin.lastCases with
      | last => rw [h2]; exact hb
      | cast i =>
        have : (fun p => z (Fin.castSucc i, p)) = fun p => z' (i, p) := by
          funext p; exact congrFun h1 (i, p)
        rw [this]; exact hz' i
    · rw [heval, h1, h2]

end Stair

/-! ### One step: `f : V_i × V → V_{i+1}`, `(x, v) ↦ x g v`, and its fibres -/

section Step

variable {L : Type} [Field L] {n : Type} [Fintype n] [DecidableEq n]

/-- The multiplication map `(x, v) ↦ x g v`. -/
private noncomputable def fmul (g : Matrix n n L) : PolyMap L ((n × n) ⊕ (n × n)) (n × n) :=
  pmat (XlM * Cmat g * XrM)

private theorem fmul_eval (g : Matrix n n L) (z : (n × n) ⊕ (n × n) → L) :
    (fmul g).eval z =
      matPt (toMat (fun p => z (Sum.inl p)) * g * toMat (fun p => z (Sum.inr p))) := by
  rw [fmul, pmat_eval, Matrix.map_mul, Matrix.map_mul, XlM_map, XrM_map, Cmat_map]

private theorem fmul_image (g : Matrix n n L) (W V : Set (n × n → L)) :
    (fmul g).eval '' prodSet W V = mulSet W g V :=
  (mulSet_eq_image W V g).symm

private theorem fmul_mdeg_le (g : Matrix n n L) : (fmul g).mdeg ≤ 2 := by
  refine Finset.sup_le fun q _ => ?_
  have hl : ∀ a b, ((XlM : Matrix n n (MvPolynomial ((n × n) ⊕ (n × n)) L)) a b).totalDegree
      ≤ 1 := fun a b => by simp [XlM, totalDegree_X]
  have hr : ∀ a b, ((XrM : Matrix n n (MvPolynomial ((n × n) ⊕ (n × n)) L)) a b).totalDegree
      ≤ 1 := fun a b => by simp [XrM, totalDegree_X]
  have hC : ∀ a b, ((Cmat g : Matrix n n (MvPolynomial ((n × n) ⊕ (n × n)) L)) a b).totalDegree
      ≤ 0 := fun a b => by simp [Cmat, totalDegree_C]
  exact (totalDegree_matMul_le (totalDegree_matMul_le hl hC) hr q.1 q.2).trans (by omega)

private theorem fmul_mdeg_pos [Nonempty n] {g h : Matrix n n L} (hg : h * g = 1) : 1 ≤ (fmul g).mdeg := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty n)
  by_contra hcon
  have h0 : (fmul g (i₀, i₀)).totalDegree = 0 := by
    have : (fmul g (i₀, i₀)).totalDegree ≤ (fmul g).mdeg :=
      Finset.le_sup (f := fun j => (fmul g j).totalDegree) (Finset.mem_univ _)
    omega
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  have e1 := congrArg (eval (Sum.elim (matPt h) (matPt 1))) h0
  have e0 := congrArg (eval (0 : (n × n) ⊕ (n × n) → L)) h0
  have v1 : eval (Sum.elim (matPt h) (matPt 1)) (fmul g (i₀, i₀)) = 1 := by
    have := congrFun (fmul_eval g (Sum.elim (matPt h) (matPt 1))) (i₀, i₀)
    simp only [PolyMap.eval] at this
    rw [this]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [show (toMat fun p => matPt h p) = h from rfl, show (toMat fun p => matPt 1 p) = 1 from rfl,
      hg, Matrix.mul_one]
    simp [matPt]
  have v0 : eval (0 : (n × n) ⊕ (n × n) → L) (fmul g (i₀, i₀)) = 0 := by
    have := congrFun (fmul_eval g 0) (i₀, i₀)
    simp only [PolyMap.eval] at this
    rw [this]
    simp [matPt, toMat, Matrix.mul_apply]
  rw [eval_C] at e1 e0
  rw [v1] at e1
  rw [v0] at e0
  exact one_ne_zero (e1.trans e0.symm)

/-- The map `w ↦ y · adj(w) · g'` (`= y w⁻¹ g⁻¹` on `SL_n` when `g' = g⁻¹`). -/
private noncomputable def adjPM (y : n × n → L) (g' : Matrix n n L) : PolyMap L (n × n) (n × n) :=
  pmat (Cmat (toMat y) * adjugate Xmat * Cmat g')

private theorem adjPM_eval (y : n × n → L) (g' : Matrix n n L) (w : n × n → L) :
    (adjPM y g').eval w = matPt (toMat y * adjugate (toMat w) * g') := by
  rw [adjPM, pmat_eval, Matrix.map_mul, Matrix.map_mul, Cmat_map, Cmat_map]
  congr 3
  rw [← Xmat_map w, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, RingHom.map_adjugate]

/-- `F(y) = V ∩ g⁻¹ W⁻¹ y` (BDH's `F_i`). -/
private def Fset (W V : Set (n × n → L)) (y : n × n → L) (g' : Matrix n n L) : Set (n × n → L) :=
  {w | w ∈ V ∧ (adjPM y g').eval w ∈ W}

/-- The second projection `𝔸^(n×n) × 𝔸^(n×n) → 𝔸^(n×n)`. -/
private noncomputable def proj2 : PolyMap L ((n × n) ⊕ (n × n)) (n × n) := fun p => X (Sum.inr p)

private theorem proj2_eval (z : (n × n) ⊕ (n × n) → L) : (proj2 (L := L) (n := n)).eval z =
    fun p => z (Sum.inr p) := funext fun p => by simp [proj2, PolyMap.eval]

private theorem proj2_mdeg : (proj2 (L := L) (n := n)).mdeg ≤ 1 :=
  Finset.sup_le fun _ _ => (totalDegree_X _).le

/-- The map `w ↦ (y adj(w) g', w)`. -/
private noncomputable def secMap (y : n × n → L) (g' : Matrix n n L) :
    PolyMap L (n × n) ((n × n) ⊕ (n × n)) :=
  fun q => Sum.elim (fun p => adjPM y g' p) (fun p => X p) q

private theorem secMap_eval (y : n × n → L) (g' : Matrix n n L) (w : n × n → L) :
    (secMap y g').eval w = Sum.elim ((adjPM y g').eval w) w := by
  funext q
  rcases q with p | p <;> simp [secMap, PolyMap.eval]

private theorem det_toMat_of_mem {x : n × n → L} (hx : x ∈ SLvar n L) : (toMat x).det = 1 := hx

private theorem proj2_image_fib {W V : Set (n × n → L)} (hVG : V ⊆ SLvar n L) {g g' : Matrix n n L}
    (hgg' : g * g' = 1) (hg'g : g' * g = 1) (y : n × n → L) :
    proj2.eval '' fib (prodSet W V) (fmul g) y = Fset W V y g' ∧
      fib (prodSet W V) (fmul g) y ⊆ (secMap y g').eval '' Fset W V y g' := by
  -- for `z` in the fibre, the first coordinate is `y adj(v) g'`
  have key : ∀ z ∈ fib (prodSet W V) (fmul g) y,
      (adjPM y g').eval (fun p => z (Sum.inr p)) = fun p => z (Sum.inl p) := by
    rintro z ⟨⟨hzW, hzV⟩, hzy⟩
    rw [adjPM_eval, ← hzy, fmul_eval, toMat_matPt]
    have hdet := det_toMat_of_mem (hVG hzV)
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (toMat _) (adjugate _), Matrix.mul_adjugate, hdet, one_smul,
      Matrix.one_mul, hgg', Matrix.mul_one, matPt_toMat]
  refine ⟨?_, ?_⟩
  · ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [proj2_eval]
      refine ⟨hz.1.2, ?_⟩
      rw [key z hz]
      exact hz.1.1
    · rintro ⟨hwV, hwW⟩
      refine ⟨Sum.elim ((adjPM y g').eval w) w, ⟨⟨hwW, hwV⟩, ?_⟩, by rw [proj2_eval]; rfl⟩
      rw [fmul_eval]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [show (toMat fun p => (adjPM y g').eval w p) = toMat ((adjPM y g').eval w) from rfl,
        adjPM_eval, toMat_matPt, show (toMat fun p => w p) = toMat w from rfl]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc g' g, hg'g, Matrix.one_mul, Matrix.adjugate_mul,
        det_toMat_of_mem (hVG hwV), one_smul, Matrix.mul_one, matPt_toMat]
  · intro z hz
    refine ⟨fun p => z (Sum.inr p), ⟨hz.1.2, ?_⟩, ?_⟩
    · rw [key z hz]; exact hz.1.1
    · rw [secMap_eval, key z hz]
      funext q
      rcases q with p | p <;> rfl

end Step

/-! ### Dimension and degree of `F(y)` (§3.6, step 7) -/

section FsetSpec

variable {L : Type} [Field L] [IsAlgClosed L] {n : Type} [Fintype n] [DecidableEq n]

private theorem fset_spec (hT : TextbookFacts) {W V : Set (n × n → L)} (hWc : IsZariskiClosed W)
    (hV : IsIrreducibleVariety V) (hVG : V ⊆ SLvar n L)
    (hX : IsIrreducibleVariety (prodSet W V)) {g g' : Matrix n n L} (hgg' : g * g' = 1)
    (hg'g : g' * g = 1) {dX e : ℕ} (hdX : vdim (prodSet W V) = dX)
    (he : vdim (zcl ((fmul g).eval '' prodSet W V)) = e) {Z : Set (n × n → L)}
    (hZ : IsZariskiClosed Z) (hZe : vdim Z < e)
    (hZf : ∀ x ∈ prodSet W V, (dX : WithBot ℕ∞) <
      vdim (fib (prodSet W V) (fmul g) ((fmul g).eval x)) + e → (fmul g).eval x ∈ Z)
    {y : n × n → L} (hy : y ∈ (fmul g).eval '' prodSet W V) (hyZ : y ∉ Z) :
    IsZariskiClosed (Fset W V y g') ∧ vdim (Fset W V y g') = ((dX - e : ℕ) : WithBot ℕ∞) ∧
      varietyDegree (Fset W V y g') ≤ varietyDegree (prodSet W V) * 2 ^ e := by
  have hGF : GenericFibreThm := hT.2.1
  have hImg : DegreeImageThm := hT.2.2.2.2.1
  have hDF : DegreeFibreThm := hT.2.2.2.2.2.1
  have hFc : IsZariskiClosed (Fset W V y g') :=
    isZariskiClosed_inter' hV.1 (isZariskiClosed_preimage _ hWc)
  obtain ⟨hπ, hsec⟩ := proj2_image_fib (W := W) hVG hgg' hg'g y
  have hfibc : IsZariskiClosed (fib (prodSet W V) (fmul g) y) := isZariskiClosed_fib hX.1 _ _
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨-, h2, -⟩ := singular_locus_spec hT hX (fmul g) hdX he hZ hZe hZf
  obtain ⟨hne, hcomp⟩ := h2 x hx hyZ
  have hfibdim : vdim (fib (prodSet W V) (fmul g) ((fmul g).eval x)) = ((dX - e : ℕ) :
      WithBot ℕ∞) := by
    apply le_antisymm
    · rw [vdim_le_iff_components hfibc]
      intro C hC
      have h3 := hcomp C hC
      obtain ⟨c, hc⟩ := vdim_nat' (IsIrreducibleVariety.nonempty hC.1)
      rw [hc] at h3 ⊢
      have h4 : c + e = dX := by exact_mod_cast h3
      exact_mod_cast (by omega : c ≤ dX - e)
    · obtain ⟨z, hz⟩ := hne
      have hz' := hz
      rw [eq_sUnion_isIrredComponent hfibc] at hz'
      obtain ⟨C, hC, hzC⟩ := hz'
      have h3 := hcomp C hC
      obtain ⟨c, hc⟩ := vdim_nat' ⟨z, hzC⟩
      rw [hc] at h3
      have h4 : c + e = dX := by exact_mod_cast h3
      refine le_trans ?_ (vdim_mono hC.2.1)
      rw [hc]
      exact_mod_cast (by omega : dX - e ≤ c)
  have hzclπ : zcl (proj2.eval '' fib (prodSet W V) (fmul g) ((fmul g).eval x)) =
      Fset W V ((fmul g).eval x) g' := by
    rw [hπ]; exact zcl_eq_of_closed hFc
  refine ⟨hFc, ?_, ?_⟩
  · rw [← hfibdim]
    apply le_antisymm
    · have := vdim_zcl_image_le_closed hGF hfibc proj2
      rwa [hzclπ] at this
    · refine (vdim_mono hsec).trans ((vdim_mono (subset_zcl' _)).trans ?_)
      exact vdim_zcl_image_le_closed hGF hFc _
  · have h1 := hImg L _ _ _ proj2 hfibc _ (vdim_le_card _)
    rw [hzclπ, max_eq_left proj2_mdeg, Nat.cast_one, one_pow, mul_one] at h1
    refine h1.trans ?_
    have h5 := hDF L _ _ (prodSet W V) (fmul g) ((fmul g).eval x) hX.1 e he.le
    refine h5.trans ?_
    gcongr
    exact_mod_cast max_le (by norm_num) (fmul_mdeg_le g)

end FsetSpec

/-! ### The varieties `V_j` of the staircase -/

section StairVar

variable {L : Type} [Field L] {n : Type} [Fintype n] [DecidableEq n]

private theorem mulSet_mono_left {S S' : Set (n × n → L)} (h : S ⊆ S') (g : Matrix n n L)
    (V : Set (n × n → L)) : mulSet S g V ⊆ mulSet S' g V := by
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact ⟨a, h ha, b, hb, rfl⟩

private theorem mulSet_zcl_subset (S V : Set (n × n → L)) (g : Matrix n n L) :
    mulSet (zcl S) g V ⊆ zcl (mulSet S g V) := by
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have hcl := isZariskiClosed_preimage (conjPM 1 (g * toMat b))
    (isZariskiClosed_zcl (mulSet S g V))
  have hsub : S ⊆ {x | (conjPM 1 (g * toMat b)).eval x ∈ zcl (mulSet S g V)} := by
    intro a' ha'
    simp only [Set.mem_ofPred_eq, conjPM_eval, Matrix.one_mul]
    exact subset_zcl' _ ⟨a', ha', b, hb, by rw [Matrix.mul_assoc]⟩
  have := zcl_subset' hcl hsub ha
  simpa [conjPM_eval, Matrix.mul_assoc] using this

private theorem stairVar_zero (γ : ℕ → Matrix n n L) {V : Set (n × n → L)} (hV : IsZariskiClosed V) :
    stairVar γ V 0 = V := by
  rw [stairVar, stairMap_image_zero]; exact zcl_eq_of_closed hV

private theorem stairVar_succ (γ : ℕ → Matrix n n L) (V : Set (n × n → L)) (j : ℕ) :
    stairVar γ V (j + 1) = zcl (mulSet (stairVar γ V j) (γ j) V) := by
  rw [stairVar, stairMap_image_succ]
  refine Set.Subset.antisymm (zcl_mono (mulSet_mono_left (subset_zcl' _) _ _)) ?_
  exact zcl_subset' (isZariskiClosed_zcl _) (mulSet_zcl_subset _ _ _)

private theorem stairMap_mem_SLvar {V : Set (n × n → L)} (hVG : V ⊆ SLvar n L) {γ : ℕ → Matrix n n L}
    (hγ : ∀ i, (γ i).det = 1) {N j : ℕ} {z : Fin (N + 1) × (n × n) → L}
    (hz : z ∈ powSet (N + 1) V) : (stairMap γ N j).eval z ∈ SLvar n L := by
  rw [stairMap_eval, mem_SLvar_iff, toMat_matPt']
  have := map_ppM (Matrix.detMonoidHom (n := n) (R := L)) γ (blkF z) j
  rw [Matrix.coe_detMonoidHom] at this
  rw [this]
  exact ppM_eq_one (fun i => hγ i) (fun t => hVG (hz (clampF N t))) j

variable [IsAlgClosed L]

private theorem stairVar_spec (hT : TextbookFacts) {V : Set (n × n → L)} (hV : IsIrreducibleVariety V)
    (hVG : V ⊆ SLvar n L) {γ : ℕ → Matrix n n L} (hγ : ∀ i, (γ i).det = 1) (j : ℕ) :
    IsIrreducibleVariety (stairVar γ V j) ∧ stairVar γ V j ⊆ SLvar n L ∧
      (stairVar γ V j).Nonempty ∧
      ∀ e : ℕ, vdim (stairVar γ V j) ≤ e →
        varietyDegree (stairVar γ V j) ≤ varietyDegree V ^ (j + 1) * ((j + 1 : ℕ) : ℕ∞) ^ e := by
  have hImg : DegreeImageThm := hT.2.2.2.2.1
  obtain ⟨hPirr, hPdeg⟩ := powSet_spec hT hV (j + 1)
  refine ⟨isIrreducibleVariety_zcl_image hPirr _, ?_, ?_, fun e he => ?_⟩
  · refine zcl_subset' isZariskiClosed_SLvar ?_
    rintro _ ⟨z, hz, rfl⟩
    exact stairMap_mem_SLvar hVG hγ hz
  · obtain ⟨z, hz⟩ := powSet_nonempty (IsIrreducibleVariety.nonempty hV) (j + 1)
    exact ⟨_, subset_zcl' _ ⟨z, hz, rfl⟩⟩
  · refine (hImg L _ _ _ (stairMap γ j j) hPirr.1 e he).trans ?_
    gcongr
    exact_mod_cast max_le (by omega) (stairMap_mdeg γ j j)

end StairVar

/-! ### Small facts on degrees -/

section DegFacts

variable {K : Type} [Field K] [IsAlgClosed K] {ι : Type} [Fintype ι]

private theorem one_le_varietyDegree (hT : TextbookFacts) {V : Set (ι → K)} (hV : IsZariskiClosed V)
    (hne : V.Nonempty) : 1 ≤ varietyDegree V := by
  have hImg : DegreeImageThm := hT.2.2.2.2.1
  let f : PolyMap K ι Empty := fun e => e.elim
  have himg : zcl (f.eval '' V) = Set.univ := by
    have : f.eval '' V = Set.univ := by
      obtain ⟨v, hv⟩ := hne
      exact Set.eq_univ_of_forall fun y => ⟨v, hv, Subsingleton.elim _ _⟩
    rw [this]; exact zcl_eq_of_closed isZariskiClosed_univ
  have h := hImg K ι Empty V f hV 0 (by rw [himg]; exact (vdim_le_card _).trans (by simp))
  rw [himg, varietyDegree_univ, pow_zero, mul_one] at h
  exact h

private theorem isZariskiClosed_biUnion {α : Type*} (s : Finset α) (Z : α → Set (ι → K))
    (h : ∀ i ∈ s, IsZariskiClosed (Z i)) : IsZariskiClosed (⋃ i ∈ s, Z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isZariskiClosed_empty
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact isZariskiClosed_union (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem varietyDegree_biUnion_le {α : Type*} (s : Finset α) (Z : α → Set (ι → K))
    (h : ∀ i ∈ s, IsZariskiClosed (Z i)) :
    varietyDegree (⋃ i ∈ s, Z i) ≤ ∑ i ∈ s, varietyDegree (Z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [varietyDegree_empty]
  | insert a s has ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert has]
    refine (varietyDegree_union_le (h a (Finset.mem_insert_self _ _))
      (isZariskiClosed_biUnion s Z fun i hi => h i (Finset.mem_insert_of_mem hi))).trans ?_
    gcongr
    exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

private theorem varietyDegree_zeroSet_le (hT : TextbookFacts) (P : MvPolynomial ι K) {B : ℕ}
    (hB : 1 ≤ B) (hP : P.totalDegree ≤ B) : varietyDegree (zeroSet P) ≤ B := by
  have hDH : DegreeHypersurfaceThm := hT.2.2.2.1
  have h := hDH K ι Set.univ P isZariskiClosed_univ
  rw [Set.univ_inter, varietyDegree_univ, one_mul] at h
  exact h.trans (by exact_mod_cast max_le hB hP)

end DegFacts

/-! ### Arithmetic -/

private theorem bernoulli_nat (x : ℕ) : ∀ e : ℕ, x ^ (e + 1) + (e + 1) * x ^ e ≤ (x + 1) ^ (e + 1)
  | 0 => by simp
  | e + 1 => by
    have ih := bernoulli_nat x e
    have h1 : (x + 1) ^ (e + 1 + 1) = (x + 1) ^ (e + 1) * (x + 1) := pow_succ _ _
    have h2 : x ^ (e + 1 + 1) = x ^ (e + 1) * x := pow_succ _ _
    have h3 : x ^ (e + 1) = x ^ e * x := pow_succ _ _
    rw [h1, h2]
    nlinarith [Nat.zero_le (x ^ e), Nat.zero_le x]

/-- `δ ∑_{i<k} (i+1)^(δ-1) < (k+1)^δ`. -/
private theorem sum_pow_lt (δ : ℕ) (hδ : 1 ≤ δ) :
    ∀ k : ℕ, δ * ∑ i ∈ Finset.range k, (i + 1) ^ (δ - 1) < (k + 1) ^ δ
  | 0 => by simp
  | k + 1 => by
    have ih := sum_pow_lt δ hδ k
    have hb := bernoulli_nat (k + 1) (δ - 1)
    rw [Nat.sub_add_cancel hδ] at hb
    rw [Finset.sum_range_succ, mul_add]
    omega

/-- The degree bound of `E` (§3.6, step 4). -/
private theorem degE_arith {δ k D : ℕ} (hδ : 2 ≤ δ) (hk : k + 1 ≤ δ) (hD : 1 ≤ D) (dn : ℕ → ℕ)
    (hdn : ∀ i < k, dn i ≤ δ - 1) :
    ∑ i ∈ Finset.range k, (i + 2) * (2 ^ (δ - 1) * D ^ (i + 2) * (i + 1) ^ dn i) <
      2 ^ δ * (k + 1) ^ δ * D ^ (k + 1) := by
  have hterm : ∀ i ∈ Finset.range k, (i + 2) * (2 ^ (δ - 1) * D ^ (i + 2) * (i + 1) ^ dn i) ≤
      (2 ^ (δ - 1) * D ^ (k + 1)) * ((k + 1) * (i + 1) ^ (δ - 1)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have h1 : D ^ (i + 2) ≤ D ^ (k + 1) := Nat.pow_le_pow_right hD (by omega)
    have h2 : (i + 1) ^ dn i ≤ (i + 1) ^ (δ - 1) :=
      Nat.pow_le_pow_right (by omega) (hdn i hi)
    have h3 : i + 2 ≤ k + 1 := by omega
    calc (i + 2) * (2 ^ (δ - 1) * D ^ (i + 2) * (i + 1) ^ dn i)
        ≤ (k + 1) * (2 ^ (δ - 1) * D ^ (k + 1) * (i + 1) ^ (δ - 1)) := by gcongr
      _ = _ := by ring
  have hsum := sum_pow_lt δ (by omega) k
  have hkδ : (k + 1) * ∑ i ∈ Finset.range k, (i + 1) ^ (δ - 1) <
      (k + 1) ^ δ := lt_of_le_of_lt (Nat.mul_le_mul_right _ hk) hsum
  have hpos : 0 < 2 ^ (δ - 1) * D ^ (k + 1) := by positivity
  calc ∑ i ∈ Finset.range k, (i + 2) * (2 ^ (δ - 1) * D ^ (i + 2) * (i + 1) ^ dn i)
      ≤ ∑ i ∈ Finset.range k, (2 ^ (δ - 1) * D ^ (k + 1)) * ((k + 1) * (i + 1) ^ (δ - 1)) :=
        Finset.sum_le_sum hterm
    _ = (2 ^ (δ - 1) * D ^ (k + 1)) * ((k + 1) * ∑ i ∈ Finset.range k, (i + 1) ^ (δ - 1)) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ < (2 ^ (δ - 1) * D ^ (k + 1)) * (k + 1) ^ δ := Nat.mul_lt_mul_of_pos_left hkδ hpos
    _ ≤ 2 ^ δ * (k + 1) ^ δ * D ^ (k + 1) := by
        have : 2 ^ (δ - 1) ≤ 2 ^ δ := Nat.pow_le_pow_right (by norm_num) (by omega)
        calc 2 ^ (δ - 1) * D ^ (k + 1) * (k + 1) ^ δ = 2 ^ (δ - 1) * (k + 1) ^ δ * D ^ (k + 1) :=
              by ring
          _ ≤ _ := by gcongr

/-- The degree bound of `F_j` (§3.6, step 7). -/
private theorem degF_arith {δ k D i a b : ℕ} (hδ : 2 ≤ δ) (hi : i < k) (hD : 1 ≤ D) (ha : a ≤ δ - 1)
    (hb : b ≤ δ) :
    D ^ (i + 1) * (i + 1) ^ a * D * 2 ^ b < 2 ^ δ * (k + 1) ^ (δ - 1) * D ^ (i + 1 + 1) := by
  have h1 : (i + 1) ^ a ≤ k ^ (δ - 1) :=
    (Nat.pow_le_pow_right (by omega) ha).trans (Nat.pow_le_pow_left (by omega) _)
  have h2 : k ^ (δ - 1) < (k + 1) ^ (δ - 1) := Nat.pow_lt_pow_left (by omega) (by omega)
  have h3 : 2 ^ b ≤ 2 ^ δ := Nat.pow_le_pow_right (by norm_num) hb
  have hpos : 0 < D ^ (i + 1 + 1) * 2 ^ δ := by positivity
  calc D ^ (i + 1) * (i + 1) ^ a * D * 2 ^ b = (D ^ (i + 1 + 1)) * (i + 1) ^ a * 2 ^ b := by ring
    _ ≤ D ^ (i + 1 + 1) * k ^ (δ - 1) * 2 ^ δ := by gcongr
    _ = (D ^ (i + 1 + 1) * 2 ^ δ) * k ^ (δ - 1) := by ring
    _ < (D ^ (i + 1 + 1) * 2 ^ δ) * (k + 1) ^ (δ - 1) := Nat.mul_lt_mul_of_pos_left h2 hpos
    _ = _ := by ring

/-- `∑_{i<k} (d_i + d - d_{i+1}) + d_k = d_0 + k d`. -/
private theorem telescope (dn : ℕ → ℕ) (d : ℕ) (h : ∀ i, dn (i + 1) ≤ dn i + d) :
    ∀ k, ∑ i ∈ Finset.range k, (dn i + d - dn (i + 1)) + dn k = dn 0 + k * d
  | 0 => by simp
  | k + 1 => by
    have ih := telescope dn d h k
    have := h k
    rw [Finset.sum_range_succ]
    rw [add_mul, one_mul]
    omega

/-! ### Group elements on the staircase -/

section Group

variable {n : Type} [Fintype n] [DecidableEq n] {F : Type} [Field F] (L : Type) [Field L]
  [Algebra F L]

/-- The matrices `g_j ∈ SL_n(L)` of the staircase. -/
private noncomputable def gmat (gs : ℕ → Matrix.SpecialLinearGroup n F) (j : ℕ) : Matrix n n L :=
  ((slMap n F L (gs j) : Matrix.SpecialLinearGroup n L) : Matrix n n L)

variable {L}

private theorem gmat_det (gs : ℕ → Matrix.SpecialLinearGroup n F) (j : ℕ) : (gmat L gs j).det = 1 :=
  (slMap n F L (gs j)).2

private theorem toMat_slPt (g : Matrix.SpecialLinearGroup n F) :
    toMat (slPt L g) = ((slMap n F L g : Matrix.SpecialLinearGroup n L) : Matrix n n L) := rfl

private theorem slPt_mul (a b : Matrix.SpecialLinearGroup n F) :
    slPt L (a * b) = matPt (toMat (slPt L a) * toMat (slPt L b)) := by
  simp only [slPt, map_mul, Matrix.SpecialLinearGroup.coe_mul]
  rfl

private theorem adjugate_toMat_slPt (v : Matrix.SpecialLinearGroup n F) :
    adjugate (toMat (slPt L v)) = toMat (slPt L v⁻¹) := by
  simp only [toMat_slPt, map_inv, Matrix.SpecialLinearGroup.coe_inv]

private theorem toMat_slPt_ppM (gs b : ℕ → Matrix.SpecialLinearGroup n F) :
    ∀ j, toMat (slPt L (ppM gs b j)) = ppM (gmat L gs) (fun t => toMat (slPt L (b t))) j
  | 0 => rfl
  | j + 1 => by
    simp only [ppM]
    rw [← toMat_slPt_ppM gs b j, slPt_mul, slPt_mul, toMat_matPt', toMat_matPt']
    rfl

private theorem stairMap_eval_pt (gs : ℕ → Matrix.SpecialLinearGroup n F) (N j : ℕ)
    (a : Fin (N + 1) → Matrix.SpecialLinearGroup n F) :
    (stairMap (gmat L gs) N j).eval (fun q => slPt L (a q.1) q.2) =
      slPt L (ppM gs (a ∘ clampF N) j) := by
  rw [stairMap_eval, ← matPt_toMat' (slPt L _), toMat_slPt_ppM]
  rfl

variable [IsAlgClosed L]

/-- The chain `V_1 ⊊ V_2 ⊊ ⋯` (§3.6, step 1), from Claim A. -/
private theorem exists_chain (hT : TextbookFacts) (hn : 2 ≤ Fintype.card n)
    {A : Set (Matrix.SpecialLinearGroup n F)} (h1 : 1 ∈ A)
    (hA : AdIrred (slMap n F L '' (Submonoid.closure A : Set (Matrix.SpecialLinearGroup n F))))
    {V : Set (n × n → L)} (hV : IsIrreducibleVariety V) (hVG : V ⊆ SLvar n L) {d : ℕ}
    (hd : vdim V = d) (hd0 : 0 < d) :
    ∀ J : ℕ, ∃ gs : ℕ → Matrix.SpecialLinearGroup n F, ∀ j < J,
      gs j ∈ A ^ (slDim n - 1) ∧
      (vdim (stairVar (gmat L gs) V j) < slDim n →
        vdim (stairVar (gmat L gs) V j) < vdim (stairVar (gmat L gs) V (j + 1))) := by
  have hδ2 : 2 ≤ slDim n := by
    have : 4 ≤ Fintype.card n ^ 2 := by nlinarith
    simp only [slDim]; omega
  intro J
  induction J with
  | zero => exact ⟨fun _ => 1, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ J ih =>
    obtain ⟨gs, hgs⟩ := ih
    obtain ⟨hWirr, hWG, hWne, -⟩ := stairVar_spec hT hV hVG (gmat_det gs) J
    obtain ⟨dJ, hdJ⟩ := vdim_nat' hWne
    obtain ⟨g, hgA, hg⟩ : ∃ g ∈ A ^ (slDim n - 1),
        vdim (stairVar (gmat L gs) V J) < slDim n →
          vdim (stairVar (gmat L gs) V J) < vdim (zcl (mulSet (stairVar (gmat L gs) V J)
            ((slMap n F L g : Matrix.SpecialLinearGroup n L) : Matrix n n L) V)) := by
      by_cases hlt : dJ < slDim n
      · obtain ⟨g, hgA, hg⟩ :=
          exists_mem_pow_vdim_lt_of_adIrred hT hn h1 hA hWirr hWG hV hVG hdJ hlt hd hd0
        exact ⟨g, Set.pow_subset_pow_right h1 (by omega) hgA, fun _ => hg⟩
      · refine ⟨1, Set.one_mem_pow h1, fun h => absurd ?_ hlt⟩
        rw [hdJ] at h; exact_mod_cast h
    refine ⟨Function.update gs J g, fun j hj => ?_⟩
    have hag : ∀ i < J, gmat L (Function.update gs J g) i = gmat L gs i := fun i hi => by
      simp only [gmat, Function.update_of_ne (Nat.ne_of_lt hi)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [stairVar_congr V (fun i hi => hag i (by omega)),
        stairVar_congr V (j := j + 1) (fun i hi => hag i (by omega)),
        Function.update_of_ne (Nat.ne_of_lt hj)]
      exact hgs j hj
    · have hgj : gmat L (Function.update gs j g) j =
          ((slMap n F L g : Matrix.SpecialLinearGroup n L) : Matrix n n L) := by
        simp [gmat]
      rw [Function.update_self, stairVar_succ, stairVar_congr V (fun i hi => hag i hi), hgj]
      exact ⟨hgA, hg⟩

end Group

private theorem stairMap_extend {L : Type} [Field L] {n : Type} [Fintype n] [DecidableEq n]
    (γ : ℕ → Matrix n n L) {N j : ℕ} (hjN : j ≤ N) (z : Fin (N + 1) × (n × n) → L)
    (z' : Fin (j + 1) × (n × n) → L)
    (h : ∀ (t : Fin (j + 1)) p, z (Fin.castLE (by omega) t, p) = z' (t, p)) :
    (stairMap γ N j).eval z = (stairMap γ j j).eval z' := by
  rw [stairMap_eval, stairMap_eval]
  congr 1
  refine ppM_congr γ fun t ht => ?_
  simp only [blkF]
  congr 1
  funext p
  have : clampF N t = Fin.castLE (by omega) (clampF j t) := Fin.ext (by simp [clampF]; omega)
  rw [this, h]

/-- The proof of Proposition 4.4' (see `BDH.exists_stair`). -/
private theorem stair_main (hT : TextbookFacts) (hH : HeintzThm) {n : Type} [Fintype n]
    [DecidableEq n] (hn : 2 ≤ Fintype.card n) {F L : Type} [Field F] [Field L] [IsAlgClosed L]
    [Algebra F L] {A : Set (Matrix.SpecialLinearGroup n F)}
    (hAfin : A.Finite) (h1 : 1 ∈ A)
    (hA : AdIrred (slMap n F L '' (Submonoid.closure A : Set (Matrix.SpecialLinearGroup n F)))) {V : Set (n × n → L)}
    (hV : IsIrreducibleVariety V) (hVG : V ⊆ SLvar n L) {d D : ℕ} (hd : vdim V = d)
    (hd0 : 0 < d) (hdδ : d < slDim n) (hD : varietyDegree V = D) {m : ℕ} :
    ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ℓ ≤ slDim n - d + 1 ∧
      ∃ (Fs : ℕ → Set (n × n → L)) (u : ℕ → ℕ) (E : Set (n × n → L)),
        (∀ j ∈ Finset.Icc 1 (ℓ - 1), IsZariskiClosed (Fs j) ∧ Fs j ⊆ V ∧ Fs j ≠ V ∧
          vdim (Fs j) = u j ∧
          varietyDegree (Fs j) < ((2 ^ slDim n * ℓ ^ (slDim n - 1) * D ^ (j + 1) : ℕ) : ℕ∞)) ∧
        ∑ j ∈ Finset.Icc 1 (ℓ - 1), u j + slDim n = ℓ * d ∧
        IsZariskiClosed E ∧ ¬ V ⊆ E ∧
        varietyDegree E < ((2 ^ slDim n * ℓ ^ slDim n * D ^ ℓ : ℕ) : ℕ∞) ∧
        (ptsIn L (A ^ m) V).ncard ^ ℓ ≤
          (A ^ (ℓ * m + (ℓ - 1) * (slDim n - 1))).ncard *
              ∏ j ∈ Finset.Icc 1 (ℓ - 1), (ptsIn L (A ^ m) (Fs j)).ncard +
            ℓ * (ptsIn L (A ^ m) (V ∩ E)).ncard * (ptsIn L (A ^ m) V).ncard ^ (ℓ - 1) := by
  classical
  have hGF : GenericFibreThm := hT.2.1
  obtain ⟨-, -, -, -, -, -, hDP, hDimP, hIP, hSL, -, -⟩ := id hT
  have hne_n : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  set δ := slDim n with hδdef
  have hδ3 : 3 ≤ δ := by
    simp only [hδdef, slDim]
    have : 4 ≤ Fintype.card n ^ 2 := by nlinarith
    omega
  have hVne := IsIrreducibleVariety.nonempty hV
  have hD1 : 1 ≤ D := by
    have := one_le_varietyDegree hT hV.1 hVne
    rw [hD] at this; exact_mod_cast this
  -- Step 1: the chain
  obtain ⟨gs, hgs⟩ := exists_chain hT hn h1 hA hV hVG hd hd0 δ
  set γ := gmat L gs with hγdef
  have hγdet : ∀ i, (γ i).det = 1 := gmat_det gs
  obtain ⟨W, hWdef⟩ : ∃ W, W = stairVar γ V := ⟨_, rfl⟩
  rw [← hWdef] at hgs
  have hWs : ∀ j, IsIrreducibleVariety (W j) ∧ W j ⊆ SLvar n L ∧ (W j).Nonempty ∧
      ∀ e : ℕ, vdim (W j) ≤ e → varietyDegree (W j) ≤ varietyDegree V ^ (j + 1) *
        ((j + 1 : ℕ) : ℕ∞) ^ e := fun j => hWdef ▸ stairVar_spec hT hV hVG hγdet j
  have hWsucc : ∀ j, W (j + 1) = zcl (mulSet (W j) (γ j) V) := fun j => by
    rw [hWdef]; exact stairVar_succ γ V j
  choose dn hdn using fun j => vdim_nat' (hWs j).2.2.1
  have hSLd : vdim (SLvar n L) = δ := (hSL L n).2
  have hdnδ : ∀ j, dn j ≤ δ := fun j => by
    have := vdim_mono (hWs j).2.1; rw [hdn j, hSLd] at this; exact_mod_cast this
  have hW0 : W 0 = V := by rw [hWdef]; exact stairVar_zero γ hV.1
  have hdn0 : dn 0 = d := by
    have := hdn 0; rw [hW0, hd] at this; exact_mod_cast this.symm
  have hXirr : ∀ i, IsIrreducibleVariety (prodSet (W i) V) := fun i =>
    hIP L _ _ _ _ (hWs i).1 hV
  have hXdim : ∀ i, vdim (prodSet (W i) V) = ((dn i + d : ℕ) : WithBot ℕ∞) := fun i => by
    rw [hDimP L _ _ _ _ (hWs i).1.1 hV.1, hdn i, hd]; push_cast; rfl
  have hfimg : ∀ i, zcl ((fmul (γ i)).eval '' prodSet (W i) V) = W (i + 1) := fun i => by
    rw [fmul_image, hWsucc]
  have hfe : ∀ i, vdim (zcl ((fmul (γ i)).eval '' prodSet (W i) V)) = dn (i + 1) := fun i => by
    rw [hfimg, hdn]
  have hdn_le : ∀ i, dn (i + 1) ≤ dn i + d := fun i => by
    have := vdim_zcl_image_le hGF (hXirr i) (fmul (γ i))
    rw [hfe, hXdim] at this; exact_mod_cast this
  have hgrow : ∀ j < δ, dn j < δ → dn j < dn (j + 1) := fun j hj hlt => by
    have := (hgs j hj).2 (by rw [hdn j]; exact_mod_cast hlt)
    rw [hdn, hdn] at this; exact_mod_cast this
  have hex : ∃ j, dn j = δ := by
    by_contra hne
    push Not at hne
    have hle : ∀ j ≤ δ - d, d + j ≤ dn j := by
      intro j
      induction j with
      | zero => intro; omega
      | succ j ih =>
        intro hj
        have h2 := ih (by omega)
        have h3 := hgrow j (by omega) (lt_of_le_of_ne (hdnδ j) (hne j))
        omega
    have := hle (δ - d) le_rfl
    have := hdnδ (δ - d)
    have := hne (δ - d)
    omega
  set k := Nat.find hex with hkdef
  have hk : dn k = δ := Nat.find_spec hex
  have hkmin : ∀ j < k, dn j < δ := fun j hj => lt_of_le_of_ne (hdnδ j) (Nat.find_min hex hj)
  have hdk : ∀ j ≤ k, d + j ≤ dn j := by
    intro j
    induction j with
    | zero => intro; omega
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hkmin j (by omega)
      have := hgrow j (by omega) h2
      omega
  have hk1 : 1 ≤ k := by
    by_contra h
    have h0 : k = 0 := by omega
    rw [h0, hdn0] at hk; omega
  have hkd : k ≤ δ - d := by have := hdk k le_rfl; omega
  refine ⟨k + 1, by omega, by omega, ?_⟩
  simp only [Nat.add_sub_cancel]
  -- Step 2: the maps `f_i`, the loci `Z_i` and the hypersurfaces `Z_i'`
  set g' : ℕ → Matrix n n L := fun i =>
    ((slMap n F L (gs i)⁻¹ : Matrix.SpecialLinearGroup n L) : Matrix n n L) with hg'def
  have hgg' : ∀ i, γ i * g' i = 1 := fun i => by
    simp only [hγdef, gmat, hg'def, map_inv]; exact sl_mul_inv _
  have hg'g : ∀ i, g' i * γ i = 1 := fun i => by
    simp only [hγdef, gmat, hg'def, map_inv]; exact sl_inv_mul _
  have hmdeg : ∀ i, 1 ≤ (fmul (γ i)).mdeg := fun i => fmul_mdeg_pos (hg'g i)
  choose Z hZc hZsub hZdim hZdeg hZf using fun i =>
    exists_singular_locus hT (hXirr i) (fmul (γ i)) (hmdeg i) (hXdim i) (hfe i)
  have hspec := fun i =>
    singular_locus_spec hT (hXirr i) (fmul (γ i)) (hXdim i) (hfe i) (hZc i) (hZdim i) (hZf i)
  choose x0 hx0 hx0Z using fun i => (hspec i).1
  set B : ℕ → ℕ := fun i => 2 ^ (δ - 1) * D ^ (i + 2) * (i + 1) ^ dn i with hBdef
  have hB1 : ∀ i, 1 ≤ B i := fun i => by
    have : 0 < B i := by simp only [hBdef]; positivity
    omega
  have hWdeg : ∀ i, varietyDegree (W i) ≤ ((D ^ (i + 1) * (i + 1) ^ dn i : ℕ) : ℕ∞) := fun i => by
    have := (hWs i).2.2.2 (dn i) (by rw [hdn])
    rw [hD] at this; push_cast; exact this
  have hXdeg : ∀ i, varietyDegree (prodSet (W i) V) ≤
      ((D ^ (i + 1) * (i + 1) ^ dn i * D : ℕ) : ℕ∞) := fun i => by
    refine (hDP L _ _ _ _ (hWs i).1.1 hV.1).trans ?_
    rw [hD, Nat.cast_mul (D ^ (i + 1) * (i + 1) ^ dn i)]
    exact mul_le_mul_left (hWdeg i) _
  have hZdegB : ∀ i, varietyDegree (Z i) ≤ (B i : ℕ∞) := fun i => by
    refine (hZdeg i).trans ?_
    have hm2 : ((fmul (γ i)).mdeg : ℕ∞) ^ (dn (i + 1) - 1) ≤ (2 : ℕ∞) ^ (δ - 1) := by
      calc ((fmul (γ i)).mdeg : ℕ∞) ^ (dn (i + 1) - 1) ≤ (2 : ℕ∞) ^ (dn (i + 1) - 1) := by
            gcongr; exact_mod_cast fmul_mdeg_le _
        _ ≤ 2 ^ (δ - 1) := pow_le_pow_right₀ (by norm_num) (by have := hdnδ (i + 1); omega)
    calc ((fmul (γ i)).mdeg : ℕ∞) ^ (dn (i + 1) - 1) * varietyDegree (prodSet (W i) V)
        ≤ (2 : ℕ∞) ^ (δ - 1) * ((D ^ (i + 1) * (i + 1) ^ dn i * D : ℕ) : ℕ∞) :=
          mul_le_mul' hm2 (hXdeg i)
      _ = (B i : ℕ∞) := by simp only [hBdef]; push_cast; ring
  choose P hPdeg hPZ hPx using fun i =>
    exists_eval_ne_zero_of_varietyDegree_le hH (hZc i) (hZdegB i) (hx0Z i)
  -- Step 3: the closed set `Z ⊆ (Mat_n)^ℓ`, the union of the pull-backs of the `Z_i'`
  set Q : ℕ → MvPolynomial (Fin (k + 1) × (n × n)) L :=
    fun i => bind₁ (stairMap γ k (i + 1)) (P i) with hQdef
  have hQeval : ∀ i z, eval z (Q i) = eval ((stairMap γ k (i + 1)).eval z) (P i) :=
    fun i z => eval_bind₁' _ _ _
  have hQdeg : ∀ i, (Q i).totalDegree ≤ (i + 2) * B i := fun i => by
    refine (totalDegree_bind₁_le _ _ (B := i + 2) fun q => stairMap_deg γ k (i + 1) q).trans ?_
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (hPdeg i)
  set Zb : Set (Fin (k + 1) × (n × n) → L) := ⋃ i ∈ Finset.range k, zeroSet (Q i) with hZbdef
  have hZbc : IsZariskiClosed Zb :=
    isZariskiClosed_biUnion _ _ fun i _ => isZariskiClosed_zeroSet _
  -- Step 4: its degree
  have hZbdeg : varietyDegree Zb ≤ ((∑ i ∈ Finset.range k, (i + 2) * B i : ℕ) : ℕ∞) := by
    refine (varietyDegree_biUnion_le _ _ fun i _ => isZariskiClosed_zeroSet _).trans ?_
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun i _ =>
      varietyDegree_zeroSet_le hT (Q i) (Nat.mul_pos (by omega) (hB1 i)) (hQdeg i)
  -- `V^ℓ ⊄ Z`
  have hnot : ¬ powSet (k + 1) V ⊆ Zb := by
    intro hsub
    obtain ⟨hPirr, -⟩ := powSet_spec hT hV (k + 1)
    obtain ⟨_, ⟨i, hi, rfl⟩, hsub'⟩ := irred_subset_sUnion' hPirr
      ((Finset.range k).finite_toSet.image fun i => zeroSet (Q i))
      (by rintro _ ⟨i, -, rfl⟩; exact isZariskiClosed_zeroSet _)
      (fun z hz => by
        obtain ⟨i, hi, hz'⟩ := Set.mem_iUnion₂.1 (hsub hz)
        exact ⟨_, ⟨i, hi, rfl⟩, hz'⟩)
    rw [Finset.coe_range, Set.mem_Iio] at hi
    obtain ⟨v0, hv0⟩ := hVne
    have hvan : W (i + 1) ⊆ zeroSet (P i) := by
      rw [hWdef]
      refine zcl_subset' (isZariskiClosed_zeroSet _) ?_
      rintro _ ⟨z', hz', rfl⟩
      set z : Fin (k + 1) × (n × n) → L := fun q =>
        if h : (q.1 : ℕ) < i + 1 + 1 then z' (⟨q.1, h⟩, q.2) else v0 q.2 with hzdef
      have hz : z ∈ powSet (k + 1) V := fun t => by
        by_cases h : (t : ℕ) < i + 1 + 1
        · have e : (fun p => z (t, p)) = fun p => z' (⟨t, h⟩, p) :=
            funext fun p => by simp only [hzdef]; exact dite_eq_left h
          rw [e]; exact hz' _
        · have e : (fun p => z (t, p)) = v0 :=
            funext fun p => by simp only [hzdef]; exact dite_eq_right h
          rw [e]; exact hv0
      have h2 := hsub' hz
      simp only [zeroSet, Set.mem_ofPred_eq] at h2 ⊢
      rw [hQeval, stairMap_extend γ (by omega) z z' fun t p => by
        simp only [hzdef, Fin.val_castLE]; exact dite_eq_left t.2] at h2
      exact h2
    exact hPx i (hvan (by rw [← hfimg]; exact subset_zcl' _ ⟨x0 i, hx0 i, rfl⟩))
  -- Step 5: Lemma 4.3
  set S := ptsIn L (A ^ m) V with hSdef
  have hAm : (A ^ m).Finite := set_pow_finite hAfin m
  have hSfin : S.Finite := hAm.subset fun g hg => hg.1
  set S1 := slPt L '' S with hS1def
  have hS1fin : S1.Finite := hSfin.image _
  have hS1V : S1 ⊆ V := by rintro _ ⟨g, hg, rfl⟩; exact hg.2
  obtain ⟨E, hEc, hVE, hEdeg, hEcount⟩ :=
    exists_ncard_powSet_inter_le hT hZbc hV hnot hS1fin hS1V
  -- Steps 6–7: the maximising points `y_i` and the sets `F_i`
  set cnt : ℕ → (n × n → L) → ℕ :=
    fun i y => (ptsIn L (A ^ m) (Fset (W i) V y (g' i))).ncard with hcntdef
  have hmax : ∀ i, ∃ y ∈ (fmul (γ i)).eval '' prodSet (W i) V, y ∉ Z i ∧
      ∀ y' ∈ (fmul (γ i)).eval '' prodSet (W i) V, y' ∉ Z i → cnt i y' ≤ cnt i y := by
    intro i
    set M : Set ℕ :=
      {c | ∃ y ∈ (fmul (γ i)).eval '' prodSet (W i) V, y ∉ Z i ∧ cnt i y = c} with hM
    have hMne : M.Nonempty := ⟨_, _, ⟨x0 i, hx0 i, rfl⟩, hx0Z i, rfl⟩
    have hMbdd : BddAbove M := ⟨(A ^ m).ncard, by
      rintro _ ⟨y, -, -, rfl⟩; exact Set.ncard_le_ncard (fun g hg => hg.1) hAm⟩
    obtain ⟨y, hy, hyZ, hyc⟩ := Nat.sSup_mem hMne hMbdd
    refine ⟨y, hy, hyZ, fun y' hy' hy'Z => ?_⟩
    rw [hyc]
    exact le_csSup hMbdd ⟨y', hy', hy'Z, rfl⟩
  choose ys hys hysZ hysmax using hmax
  have hFspec := fun i => fset_spec hT (hWs i).1.1 hV hVG (hXirr i) (hgg' i) (hg'g i) (hXdim i)
    (hfe i) (hZc i) (hZdim i) (hZf i) (hys i) (hysZ i)
  have hIcc : Finset.Icc 1 k = Finset.Ico 1 (k + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  refine ⟨fun j => Fset (W (j - 1)) V (ys (j - 1)) (g' (j - 1)), fun j => dn (j - 1) + d - dn j,
    E, ?_, ?_, hEc, hVE, ?_, ?_⟩
  · intro j hj
    rw [Finset.mem_Icc] at hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hi : i < k := by omega
    simp only [Nat.add_sub_cancel]
    obtain ⟨hc, hdim, hdeg⟩ := hFspec i
    refine ⟨hc, fun w hw => hw.1, fun heq => ?_, hdim, ?_⟩
    · have h1 : vdim (Fset (W i) V (ys i) (g' i)) = vdim V := by rw [heq]
      rw [hdim, hd] at h1
      have h2 : dn i + d - dn (i + 1) = d := by exact_mod_cast h1
      have h3 := hgrow i (by omega) (hkmin i hi)
      omega
    · refine lt_of_le_of_lt (hdeg.trans (mul_le_mul_left (hXdeg i) _)) ?_
      have := degF_arith (D := D) (k := k) (a := dn i) (b := dn (i + 1)) (by omega) hi hD1
        (by have := hkmin i hi; omega) (hdnδ _)
      calc ((D ^ (i + 1) * (i + 1) ^ dn i * D : ℕ) : ℕ∞) * 2 ^ dn (i + 1)
          = ((D ^ (i + 1) * (i + 1) ^ dn i * D * 2 ^ dn (i + 1) : ℕ) : ℕ∞) := by push_cast; ring
        _ < _ := by exact_mod_cast this
  · have htel := telescope dn d hdn_le k
    rw [hk, hdn0] at htel
    have hsum : ∑ j ∈ Finset.Icc 1 k, (dn (j - 1) + d - dn j) =
        ∑ i ∈ Finset.range k, (dn i + d - dn (i + 1)) := by
      rw [hIcc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show 1 + i - 1 = i by omega, show 1 + i = i + 1 by omega]
    beta_reduce
    rw [hsum, htel]; ring
  · refine lt_of_le_of_lt (hEdeg.trans hZbdeg) ?_
    exact_mod_cast degE_arith (by omega) (by omega) hD1 dn fun i hi => by
      have := hkmin i hi; omega
  · -- Step 8: the count
    set Sf := hSfin.toFinset with hSfdef
    have hSf : ∀ g, g ∈ Sf ↔ g ∈ S := fun g => Set.Finite.mem_toFinset _
    have hR : ∀ b : ℕ → Matrix.SpecialLinearGroup n F, (∀ t, b t ∈ Sf) →
        ∀ i, ppM gs b i ∈ {x | slPt L x ∈ W i} := by
      intro b hb i
      have hz : (fun q : Fin (i + 1) × (n × n) => slPt L (b q.1) q.2) ∈ powSet (i + 1) V :=
        fun t => ((hSf _).1 (hb t)).2
      have h2 : (stairMap γ i i).eval (fun q : Fin (i + 1) × (n × n) => slPt L (b q.1) q.2) ∈
          W i := by
        rw [hWdef]; exact subset_zcl' _ ⟨_, hz, rfl⟩
      have h3 : slPt L (ppM gs ((fun t : Fin (i + 1) => b t) ∘ clampF i) i) ∈ W i := by
        convert h2 using 1
        exact (stairMap_eval_pt gs i i (fun t : Fin (i + 1) => b t)).symm
      change slPt L (ppM gs b i) ∈ W i
      convert h3 using 2
      exact ppM_congr gs fun t ht => by simp [clampF, min_eq_left ht]
    have hadj : ∀ i (y v : Matrix.SpecialLinearGroup n F),
        (adjPM (slPt L y) (g' i)).eval (slPt L v) = slPt L (y * v⁻¹ * (gs i)⁻¹) := by
      intro i y v
      rw [adjPM_eval, adjugate_toMat_slPt, slPt_mul, slPt_mul, toMat_matPt']
      rfl
    have hN : ∀ i y, eval (slPt L y) (P i) ≠ 0 →
        (Sf.filter fun v => y * v⁻¹ * (gs i)⁻¹ ∈ {x | slPt L x ∈ W i}).card ≤ cnt i (ys i) := by
      intro i y hC
      by_cases hemp : ∃ v ∈ Sf, y * v⁻¹ * (gs i)⁻¹ ∈ {x | slPt L x ∈ W i}
      · obtain ⟨v, hv, hvR⟩ := hemp
        have hset : ((Sf.filter fun v => y * v⁻¹ * (gs i)⁻¹ ∈ {x | slPt L x ∈ W i} :
            Finset _) : Set (Matrix.SpecialLinearGroup n F)) =
            ptsIn L (A ^ m) (Fset (W i) V (slPt L y) (g' i)) := by
          ext w
          simp only [Finset.coe_filter, hSf, Set.mem_ofPred_eq, ptsIn, Fset, hadj, hSdef]
          tauto
        rw [← Set.ncard_coe_finset, hset]
        refine hysmax i _ ⟨Sum.elim (slPt L (y * v⁻¹ * (gs i)⁻¹)) (slPt L v),
          ⟨hvR, ((hSf v).1 hv).2⟩, ?_⟩ fun hyZ => hC (hPZ i _ hyZ)
        rw [fmul_eval]
        change matPt (toMat (slPt L (y * v⁻¹ * (gs i)⁻¹)) * gmat L gs i * toMat (slPt L v)) =
          slPt L y
        rw [show gmat L gs i = toMat (slPt L (gs i)) from rfl]
        conv_rhs => rw [show y = y * v⁻¹ * (gs i)⁻¹ * gs i * v by group, slPt_mul, slPt_mul,
          toMat_matPt']
      · rw [Finset.filter_false_of_mem fun v hv h => hemp ⟨v, hv, h⟩, Finset.card_empty]
        exact Nat.zero_le _
    set T := (set_pow_finite hAfin ((k + 1) * m + k * (δ - 1))).toFinset with hTdef
    have hTmem : ∀ b : ℕ → Matrix.SpecialLinearGroup n F, (∀ t, b t ∈ Sf) → ppM gs b k ∈ T :=
      fun b hb => by
        rw [Set.Finite.mem_toFinset]
        exact ppM_mem_pow (fun t => ((hSf _).1 (hb t)).1) k fun i hi => (hgs i (by omega)).1
    have hgood := count_good gs Sf (fun i => {x | slPt L x ∈ W i})
      (fun i y => eval (slPt L y) (P i) ≠ 0) (fun i => cnt i (ys i)) hN hR k T hTmem
    have hptinj : Function.Injective fun (a : Fin (k + 1) → Matrix.SpecialLinearGroup n F)
        (q : Fin (k + 1) × (n × n)) => slPt L (a q.1) q.2 :=
      fun a b h => funext fun t => slPt_injective (L := L) (funext fun p => congrFun h (t, p))
    have hpowfin : (powSet (k + 1) S1).Finite := by
      refine (Set.Finite.pi (t := fun q : Fin (k + 1) × (n × n) =>
        (fun s : n × n → L => s q.2) '' S1) fun q => hS1fin.image _).subset ?_
      intro z hz q _
      exact ⟨_, hz q.1, rfl⟩
    have hbad : ((Fintype.piFinset fun _ : Fin (k + 1) => Sf).filter fun a =>
        ¬ ∀ i < k, eval (slPt L (ppM gs (a ∘ clampF k) (i + 1))) (P i) ≠ 0).card ≤
        (powSet (k + 1) S1 ∩ Zb).ncard := by
      rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ hptinj]
      refine Set.ncard_le_ncard ?_ (hpowfin.subset Set.inter_subset_left)
      rintro _ ⟨a, ha, rfl⟩
      simp only [Finset.coe_filter, Fintype.mem_piFinset, Set.mem_ofPred_eq] at ha
      refine ⟨fun t => ⟨a t, (hSf _).1 (ha.1 t), rfl⟩, ?_⟩
      push Not at ha
      obtain ⟨i, hi, hCi⟩ := ha.2
      refine Set.mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hi, ?_⟩
      change eval _ (Q i) = 0
      rw [hQeval]
      convert hCi using 3
      exact stairMap_eval_pt (L := L) gs k (i + 1) a
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := Fintype.piFinset fun _ : Fin (k + 1) => Sf)
      (fun a => ∀ i < k, eval (slPt L (ppM gs (a ∘ clampF k) (i + 1))) (P i) ≠ 0)
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hsplit
    have hScard : Sf.card = S.ncard := (Set.ncard_eq_toFinset_card S hSfin).symm
    have hTcard : T.card = (A ^ ((k + 1) * m + k * (δ - 1))).ncard :=
      (Set.ncard_eq_toFinset_card _ _).symm
    have hS1card : S1.ncard = S.ncard := Set.ncard_image_of_injective _ (slPt_injective (L := L))
    have hS1E : (S1 ∩ E).ncard = (ptsIn L (A ^ m) (V ∩ E)).ncard := by
      have : S1 ∩ E = slPt L '' ptsIn L (A ^ m) (V ∩ E) := by
        ext x
        constructor
        · rintro ⟨⟨g, hg, rfl⟩, hx⟩; exact ⟨g, ⟨hg.1, hg.2, hx⟩, rfl⟩
        · rintro ⟨g, hg, rfl⟩; exact ⟨⟨g, ⟨hg.1, hg.2.1⟩, rfl⟩, hg.2.2⟩
      rw [this, Set.ncard_image_of_injective _ (slPt_injective (L := L))]
    have hprod : ∏ i ∈ Finset.range k, cnt i (ys i) = ∏ j ∈ Finset.Icc 1 k,
        (ptsIn L (A ^ m) (Fset (W (j - 1)) V (ys (j - 1)) (g' (j - 1)))).ncard := by
      rw [hIcc, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [show 1 + i - 1 = i by omega]
    have hE' := hEcount
    rw [Nat.add_sub_cancel, hS1card, hS1E] at hE'
    beta_reduce
    rw [← hprod, ← hTcard, ← hScard]
    rw [← hScard] at hE'
    have hgood' : ((Fintype.piFinset fun _ : Fin (k + 1) => Sf).filter fun a =>
        ∀ i < k, eval (slPt L (ppM gs (a ∘ clampF k) (i + 1))) (P i) ≠ 0).card ≤
        (∏ i ∈ Finset.range k, cnt i (ys i)) * T.card := by convert hgood
    nlinarith [hsplit, hgood', hbad, hE']

end StairAux

/-- **Proposition 4.4' for an `AdIrred` hypothesis**: as `BDH.exists_stair`, with "`A` generates
`SL_n(F)`, `|F| ≥ 3`" replaced by `AdIrred` of the image of the monoid generated by `A`. Let `G =
SL_n ⊆ Mat_n`, `n ≥ 2`, `δ = n² - 1`, `F` a field with `|F| ≥ 3`, `L` an algebraically closed
extension, `A ⊆ SL_n(F)` finite with `1 ∈ A` generating `SL_n(F)` as a monoid, `V ⊆ SL_n(L)`
irreducible with `0 < d = dim V < δ` and `D = deg V`. For every `m ≥ 1` there are `2 ≤ ℓ ≤ δ - d +
1`, proper closed subsets `F_1, …, F_{ℓ-1} ⊊ V` and a closed `E ⊆ Mat_n(L)` with `V ⊄ E` such that,
with `k = δ - 1`, `|A^m ∩ V|^ℓ ≤ |A^(ℓm + (ℓ-1)k)| ∏_j |A^m ∩ F_j| + ℓ |A^m ∩ V ∩ E| |A^m ∩
V|^(ℓ-1)`, `∑_j dim F_j = ℓd - δ`, `deg F_j < 2^δ ℓ^(δ-1) D^(j+1)` and `deg E < 2^δ ℓ^δ D^ℓ`.

Encoding: `F_j = Fs j` and `dim F_j = u j` for `j ∈ {1, …, ℓ - 1}`; `∑ u_j + δ = ℓ d`. -/
theorem exists_stair_of_adIrred (hT : TextbookFacts) (hH : HeintzThm) {n : Type} [Fintype n]
    [DecidableEq n] (hn : 2 ≤ Fintype.card n) {F L : Type} [Field F] [Field L] [IsAlgClosed L]
    [Algebra F L] {A : Set (Matrix.SpecialLinearGroup n F)}
    (hAfin : A.Finite) (h1 : 1 ∈ A)
    (hA : AdIrred (slMap n F L '' (Submonoid.closure A : Set (Matrix.SpecialLinearGroup n F)))) {V : Set (n × n → L)}
    (hV : IsIrreducibleVariety V) (hVG : V ⊆ SLvar n L) {d D : ℕ} (hd : vdim V = d)
    (hd0 : 0 < d) (hdδ : d < slDim n) (hD : varietyDegree V = D) {m : ℕ} (hm : 1 ≤ m) :
    ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ℓ ≤ slDim n - d + 1 ∧
      ∃ (Fs : ℕ → Set (n × n → L)) (u : ℕ → ℕ) (E : Set (n × n → L)),
        (∀ j ∈ Finset.Icc 1 (ℓ - 1), IsZariskiClosed (Fs j) ∧ Fs j ⊆ V ∧ Fs j ≠ V ∧
          vdim (Fs j) = u j ∧
          varietyDegree (Fs j) < ((2 ^ slDim n * ℓ ^ (slDim n - 1) * D ^ (j + 1) : ℕ) : ℕ∞)) ∧
        ∑ j ∈ Finset.Icc 1 (ℓ - 1), u j + slDim n = ℓ * d ∧
        IsZariskiClosed E ∧ ¬ V ⊆ E ∧
        varietyDegree E < ((2 ^ slDim n * ℓ ^ slDim n * D ^ ℓ : ℕ) : ℕ∞) ∧
        (ptsIn L (A ^ m) V).ncard ^ ℓ ≤
          (A ^ (ℓ * m + (ℓ - 1) * (slDim n - 1))).ncard *
              ∏ j ∈ Finset.Icc 1 (ℓ - 1), (ptsIn L (A ^ m) (Fs j)).ncard +
            ℓ * (ptsIn L (A ^ m) (V ∩ E)).ncard * (ptsIn L (A ^ m) V).ncard ^ (ℓ - 1) :=
  StairAux.stair_main hT hH hn hAfin h1 hA hV hVG hd hd0 hdδ hD

/-- **Proposition 4.4'**. Let `G = SL_n ⊆ Mat_n`, `n ≥ 2`, `δ = n² - 1`, `F` a field with `|F| ≥
3`, `L` an algebraically closed extension, `A ⊆ SL_n(F)` finite with `1 ∈ A` generating
`SL_n(F)` as a monoid, `V ⊆ SL_n(L)` irreducible with `0 < d = dim V < δ` and `D = deg V`. For
every `m ≥ 1` there are `2 ≤ ℓ ≤ δ - d + 1`, proper closed subsets `F_1, …, F_{ℓ-1} ⊊ V` and a
closed `E ⊆ Mat_n(L)` with `V ⊄ E` such that, with `k = δ - 1`, `|A^m ∩ V|^ℓ ≤ |A^(ℓm +
(ℓ-1)k)| ∏_j |A^m ∩ F_j| + ℓ |A^m ∩ V ∩ E| |A^m ∩ V|^(ℓ-1)`, `∑_j dim F_j = ℓd - δ`, `deg F_j
< 2^δ ℓ^(δ-1) D^(j+1)` and `deg E < 2^δ ℓ^δ D^ℓ`.

Encoding: `F_j = Fs j` and `dim F_j = u j` for `j ∈ {1, …, ℓ - 1}`; `∑ u_j + δ = ℓ d`. -/
theorem exists_stair (hT : TextbookFacts) (hH : HeintzThm) {n : Type} [Fintype n]
    [DecidableEq n] (hn : 2 ≤ Fintype.card n) {F L : Type} [Field F] [Field L] [IsAlgClosed L]
    [Algebra F L] (hF : 3 ≤ ENat.card F) {A : Set (Matrix.SpecialLinearGroup n F)}
    (hAfin : A.Finite) (h1 : 1 ∈ A) (hA : Submonoid.closure A = ⊤) {V : Set (n × n → L)}
    (hV : IsIrreducibleVariety V) (hVG : V ⊆ SLvar n L) {d D : ℕ} (hd : vdim V = d)
    (hd0 : 0 < d) (hdδ : d < slDim n) (hD : varietyDegree V = D) {m : ℕ} (hm : 1 ≤ m) :
    ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ℓ ≤ slDim n - d + 1 ∧
      ∃ (Fs : ℕ → Set (n × n → L)) (u : ℕ → ℕ) (E : Set (n × n → L)),
        (∀ j ∈ Finset.Icc 1 (ℓ - 1), IsZariskiClosed (Fs j) ∧ Fs j ⊆ V ∧ Fs j ≠ V ∧
          vdim (Fs j) = u j ∧
          varietyDegree (Fs j) < ((2 ^ slDim n * ℓ ^ (slDim n - 1) * D ^ (j + 1) : ℕ) : ℕ∞)) ∧
        ∑ j ∈ Finset.Icc 1 (ℓ - 1), u j + slDim n = ℓ * d ∧
        IsZariskiClosed E ∧ ¬ V ⊆ E ∧
        varietyDegree E < ((2 ^ slDim n * ℓ ^ slDim n * D ^ ℓ : ℕ) : ℕ∞) ∧
        (ptsIn L (A ^ m) V).ncard ^ ℓ ≤
          (A ^ (ℓ * m + (ℓ - 1) * (slDim n - 1))).ncard *
              ∏ j ∈ Finset.Icc 1 (ℓ - 1), (ptsIn L (A ^ m) (Fs j)).ncard +
            ℓ * (ptsIn L (A ^ m) (V ∩ E)).ncard * (ptsIn L (A ^ m) V).ncard ^ (ℓ - 1) :=
  exists_stair_of_adIrred hT hH hn hAfin h1 (adIrred_image_closure_of_eq_top hn hF hA) hV hVG hd
    hd0 hdδ hD hm

end BDH
