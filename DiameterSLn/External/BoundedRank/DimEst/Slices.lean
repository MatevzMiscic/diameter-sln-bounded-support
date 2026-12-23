import DiameterSLn.External.BoundedRank.DimEst.VarBasic
import DiameterSLn.External.BoundedRank.Textbook

/-!
# Points of a power `S^ℓ` on a subvariety (BDH Lemma 4.3)

Inputs: `DegreeHypersurfaceThm` (slices: intersection with coordinate hyperplanes),
`DegreeImageThm` (coordinate projection, `mdeg ≤ 1`). Nothing else: `IrredProdThm` is not needed
(the point `v⃗ ∈ V^(ℓ-1)` comes from a point of `V^ℓ \ Y`), irreducibility of `V` is used only
for `V ≠ ∅` (case `ℓ = 0`), and `S₁ ⊆ V` is not used.
-/

open MvPolynomial

namespace BDH

section SliceHelpers

variable {K : Type} [Field K]

/-- The preimage of a closed set under a polynomial map is closed. -/
private theorem isZariskiClosed_preimage_polyMap {ι κ : Type} {Y : Set (κ → K)}
    (hY : IsZariskiClosed Y) (g : PolyMap K ι κ) : IsZariskiClosed (g.eval ⁻¹' Y) := by
  obtain ⟨P, hP⟩ := isZariskiClosed_iff.1 hY
  refine isZariskiClosed_iff.2 ⟨bind₁ g '' P, fun x => ?_⟩
  have key : ∀ f : MvPolynomial κ K, eval x (bind₁ g f) = eval (g.eval x) f := by
    intro f
    rw [← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
    erw [aeval_bind₁]
    rfl
  simp only [Set.mem_preimage, hP, Set.forall_mem_image, key]

/-- A closed set cut by one more polynomial is closed. -/
private theorem isZariskiClosed_inter_zeroSet {ι : Type} {X : Set (ι → K)}
    (hX : IsZariskiClosed X) (Q : MvPolynomial ι K) : IsZariskiClosed (X ∩ zeroSet Q) := by
  obtain ⟨P, hP⟩ := isZariskiClosed_iff.1 hX
  refine isZariskiClosed_iff.2 ⟨insert Q P, fun x => ?_⟩
  simp only [Set.mem_inter_iff, hP, zeroSet, Set.mem_ofPred_eq, Set.forall_mem_insert]
  tauto

/-- Abstract degree bound for slices: cut a closed `Y` by polynomials of degree `≤ 1`, then
project by a polynomial map of `mdeg ≤ 1` onto a closed set `T`; then `deg T ≤ deg Y`. Uses only
`DegreeHypersurfaceThm` and `DegreeImageThm`. -/
private theorem varietyDegree_le_of_linear_cut_proj [IsAlgClosed K] (hHyp : DegreeHypersurfaceThm)
    (hImg : DegreeImageThm) {κ τ ι : Type} [Fintype κ] [Finite τ] [Fintype ι]
    {Y : Set (κ → K)} (hY : IsZariskiClosed Y) (Q : τ → MvPolynomial κ K)
    (hQ : ∀ t, (Q t).totalDegree ≤ 1) (f : PolyMap K κ ι) (hf : f.mdeg ≤ 1) {T : Set (ι → K)}
    (hTc : IsZariskiClosed T) (himg : f.eval '' {x ∈ Y | ∀ t, eval x (Q t) = 0} = T) :
    varietyDegree T ≤ varietyDegree Y := by
  classical
  have := Fintype.ofFinite τ
  have step : ∀ s : Finset τ, IsZariskiClosed {x ∈ Y | ∀ t ∈ s, eval x (Q t) = 0} ∧
      varietyDegree {x ∈ Y | ∀ t ∈ s, eval x (Q t) = 0} ≤ varietyDegree Y := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h0 : {x ∈ Y | ∀ t ∈ (∅ : Finset τ), eval x (Q t) = 0} = Y := by ext; simp
      rw [h0]
      exact ⟨hY, le_rfl⟩
    | insert t s _ ih =>
      have heq : {x ∈ Y | ∀ t' ∈ insert t s, eval x (Q t') = 0} =
          {x ∈ Y | ∀ t' ∈ s, eval x (Q t') = 0} ∩ zeroSet (Q t) := by
        ext x
        simp only [Finset.mem_insert, forall_eq_or_imp, Set.mem_ofPred_eq, Set.mem_inter_iff,
          zeroSet]
        tauto
      rw [heq]
      refine ⟨isZariskiClosed_inter_zeroSet ih.1 _, ?_⟩
      have h := hHyp K κ _ (Q t) ih.1
      have h1 : max 1 (Q t).totalDegree = 1 := max_eq_left (hQ t)
      rw [h1, Nat.cast_one, mul_one] at h
      exact h.trans ih.2
  obtain ⟨hc, hd⟩ := step Finset.univ
  have hset : {x ∈ Y | ∀ t ∈ (Finset.univ : Finset τ), eval x (Q t) = 0} =
      {x ∈ Y | ∀ t, eval x (Q t) = 0} := by simp
  rw [hset] at hc hd
  have hzcl : zcl (f.eval '' {x ∈ Y | ∀ t, eval x (Q t) = 0}) = T := by
    rw [himg]; exact hTc
  have hdim : vdim (zcl (f.eval '' {x ∈ Y | ∀ t, eval x (Q t) = 0})) ≤
      (Fintype.card ι : WithBot ℕ∞) := by
    rw [hzcl]
    refine (ringKrullDim_quotient_le _).trans ?_
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_eq_fintype_card]
  have h := hImg K κ ι _ f hc _ hdim
  rw [max_eq_left hf, Nat.cast_one, one_pow, mul_one, hzcl] at h
  exact h.trans hd

end SliceHelpers

section Blocks

variable {K : Type} {ι : Type} {ℓ : ℕ}

/-- The point `(a, b)` of `(𝔸^ι)^(ℓ+1)` with first block `a` and remaining blocks `b`. -/
private def consPt (a : ι → K) (b : Fin ℓ × ι → K) : Fin (ℓ + 1) × ι → K :=
  fun p => Fin.cases (motive := fun _ => K) (a p.2) (fun i => b (i, p.2)) p.1

/-- The first block of a point of `(𝔸^ι)^(ℓ+1)`. -/
private def headPt (z : Fin (ℓ + 1) × ι → K) : ι → K := fun j => z (0, j)

/-- The remaining blocks of a point of `(𝔸^ι)^(ℓ+1)`. -/
private def tailPt (z : Fin (ℓ + 1) × ι → K) : Fin ℓ × ι → K := fun p => z (p.1.succ, p.2)

@[simp] private theorem consPt_zero (a : ι → K) (b : Fin ℓ × ι → K) (j : ι) :
    consPt a b (0, j) = a j := rfl

@[simp] private theorem consPt_succ (a : ι → K) (b : Fin ℓ × ι → K) (i : Fin ℓ) (j : ι) :
    consPt a b (i.succ, j) = b (i, j) := rfl

@[simp] private theorem headPt_consPt (a : ι → K) (b : Fin ℓ × ι → K) :
    headPt (consPt a b) = a := rfl

@[simp] private theorem tailPt_consPt (a : ι → K) (b : Fin ℓ × ι → K) :
    tailPt (consPt a b) = b := rfl

private theorem consPt_headPt_tailPt (z : Fin (ℓ + 1) × ι → K) :
    consPt (headPt z) (tailPt z) = z := by
  funext ⟨i, j⟩
  cases i using Fin.cases <;> rfl

private theorem consPt_injective :
    Function.Injective (fun p : (ι → K) × (Fin ℓ × ι → K) => consPt p.1 p.2) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have h1 := congrArg headPt h
  have h2 := congrArg tailPt h
  simp only [headPt_consPt, tailPt_consPt] at h1 h2
  rw [h1, h2]

private theorem consPt_mem_powSet {S : Set (ι → K)} {a : ι → K} {b : Fin ℓ × ι → K} :
    consPt a b ∈ powSet (ℓ + 1) S ↔ a ∈ S ∧ b ∈ powSet ℓ S := by
  simp only [powSet, Set.mem_ofPred_eq, Fin.forall_fin_succ]
  rfl

/-- `S^(ℓ+1)` is the image of `S × S^ℓ`. -/
private theorem powSet_succ (S : Set (ι → K)) :
    powSet (ℓ + 1) S =
      (fun p : (ι → K) × (Fin ℓ × ι → K) => consPt p.1 p.2) '' (S ×ˢ powSet ℓ S) := by
  ext z
  constructor
  · intro hz
    refine ⟨(headPt z, tailPt z), ?_, consPt_headPt_tailPt z⟩
    rw [← consPt_headPt_tailPt z, consPt_mem_powSet] at hz
    exact hz
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    exact consPt_mem_powSet.2 hab

private theorem powSet_finite_ncard {S : Set (ι → K)} (hS : S.Finite) :
    ∀ ℓ : ℕ, (powSet ℓ S).Finite ∧ (powSet ℓ S).ncard = S.ncard ^ ℓ
  | 0 => by
    have : Subsingleton (Fin 0 × ι → K) := inferInstance
    have h : powSet 0 S = Set.univ := by
      ext z; simp [powSet]
    have hne : Nonempty (Fin 0 × ι → K) := ⟨fun p => p.1.elim0⟩
    refine ⟨Set.toFinite _, ?_⟩
    rw [h, Set.ncard_univ, pow_zero]
    have : Unique (Fin 0 × ι → K) := ⟨⟨fun p => p.1.elim0⟩, fun z => Subsingleton.elim _ _⟩
    exact Nat.card_unique
  | ℓ + 1 => by
    obtain ⟨hf, hc⟩ := powSet_finite_ncard hS ℓ
    rw [powSet_succ]
    refine ⟨(hS.prod hf).image _, ?_⟩
    rw [Set.ncard_image_of_injective _ consPt_injective, Set.ncard_prod, hc, pow_succ, mul_comm]

end Blocks

variable {K : Type} [Field K] {ι : Type} {ℓ : ℕ}

/-- The slice `Y₍₁₎ = {x : (x, b) ∈ Y}` (first block free). -/
private def sliceHead (Y : Set (Fin (ℓ + 1) × ι → K)) (b : Fin ℓ × ι → K) : Set (ι → K) :=
  {a | consPt a b ∈ Y}

/-- The slice `Y_a = {x⃗ : (a, x⃗) ∈ Y}` (first block fixed). -/
private def sliceTail (Y : Set (Fin (ℓ + 1) × ι → K)) (a : ι → K) : Set (Fin ℓ × ι → K) :=
  {b | consPt a b ∈ Y}

/-- The polynomial map `a ↦ (a, b)`. -/
private noncomputable def consLeftMap (b : Fin ℓ × ι → K) : PolyMap K ι (Fin (ℓ + 1) × ι) :=
  fun p => Fin.cases (motive := fun _ => MvPolynomial ι K) (X p.2) (fun i => C (b (i, p.2))) p.1

/-- The polynomial map `b ↦ (a, b)`. -/
private noncomputable def consRightMap (a : ι → K) : PolyMap K (Fin ℓ × ι) (Fin (ℓ + 1) × ι) :=
  fun p => Fin.cases (motive := fun _ => MvPolynomial (Fin ℓ × ι) K) (C (a p.2))
    (fun i => X (i, p.2)) p.1

private theorem consLeftMap_eval (b : Fin ℓ × ι → K) (a : ι → K) :
    (consLeftMap b).eval a = consPt a b := by
  funext ⟨i, j⟩
  cases i using Fin.cases <;> simp [consLeftMap, PolyMap.eval, consPt]

private theorem consRightMap_eval (a : ι → K) (b : Fin ℓ × ι → K) :
    (consRightMap a).eval b = consPt a b := by
  funext ⟨i, j⟩
  cases i using Fin.cases <;> simp [consRightMap, PolyMap.eval, consPt]

private theorem isZariskiClosed_sliceHead {Y : Set (Fin (ℓ + 1) × ι → K)} (hY : IsZariskiClosed Y)
    (b : Fin ℓ × ι → K) : IsZariskiClosed (sliceHead Y b) := by
  have h : sliceHead Y b = (consLeftMap b).eval ⁻¹' Y := by
    ext a; simp [sliceHead, consLeftMap_eval]
  rw [h]; exact isZariskiClosed_preimage_polyMap hY _

private theorem isZariskiClosed_sliceTail {Y : Set (Fin (ℓ + 1) × ι → K)} (hY : IsZariskiClosed Y)
    (a : ι → K) : IsZariskiClosed (sliceTail Y a) := by
  have h : sliceTail Y a = (consRightMap a).eval ⁻¹' Y := by
    ext b; simp [sliceTail, consRightMap_eval]
  rw [h]; exact isZariskiClosed_preimage_polyMap hY _

private theorem totalDegree_X_sub_C_le {σ : Type} (s : σ) (c : K) :
    (X s - C c : MvPolynomial σ K).totalDegree ≤ 1 :=
  (totalDegree_sub_C_le _ _).trans (totalDegree_X s).le

private theorem mdeg_X_le {σ κ : Type} [Fintype κ] (g : κ → σ) :
    PolyMap.mdeg (K := K) (fun k => (X (g k) : MvPolynomial σ K)) ≤ 1 :=
  Finset.sup_le fun k _ => (totalDegree_X (g k)).le

variable [IsAlgClosed K] [Fintype ι]

private theorem varietyDegree_sliceHead_le (hT : TextbookFacts)
    {Y : Set (Fin (ℓ + 1) × ι → K)} (hY : IsZariskiClosed Y) (b : Fin ℓ × ι → K) :
    varietyDegree (sliceHead Y b) ≤ varietyDegree Y := by
  obtain ⟨-, -, -, hHyp, hImg, -⟩ := hT
  refine varietyDegree_le_of_linear_cut_proj hHyp hImg hY
    (fun t : Fin ℓ × ι => X (t.1.succ, t.2) - C (b t)) (fun t => totalDegree_X_sub_C_le _ _)
    (fun j => X (0, j)) (mdeg_X_le _) (isZariskiClosed_sliceHead hY b) ?_
  have hproj : ∀ x : Fin (ℓ + 1) × ι → K,
      PolyMap.eval (fun j : ι => (X ((0 : Fin (ℓ + 1)), j) : MvPolynomial _ K)) x = headPt x :=
    fun x => funext fun j => by simp [PolyMap.eval, headPt]
  ext a
  simp only [Set.mem_image, Set.mem_ofPred_eq, map_sub, eval_X, eval_C, sub_eq_zero, hproj]
  constructor
  · rintro ⟨x, ⟨hx, hxb⟩, rfl⟩
    have : tailPt x = b := funext fun t => hxb t
    change consPt (headPt x) b ∈ Y
    rwa [← this, consPt_headPt_tailPt]
  · intro ha
    exact ⟨consPt a b, ⟨ha, fun t => rfl⟩, rfl⟩

private theorem varietyDegree_sliceTail_le (hT : TextbookFacts)
    {Y : Set (Fin (ℓ + 1) × ι → K)} (hY : IsZariskiClosed Y) (a : ι → K) :
    varietyDegree (sliceTail Y a) ≤ varietyDegree Y := by
  obtain ⟨-, -, -, hHyp, hImg, -⟩ := hT
  refine varietyDegree_le_of_linear_cut_proj hHyp hImg hY
    (fun j : ι => X ((0 : Fin (ℓ + 1)), j) - C (a j)) (fun t => totalDegree_X_sub_C_le _ _)
    (fun t : Fin ℓ × ι => X (t.1.succ, t.2)) (mdeg_X_le _) (isZariskiClosed_sliceTail hY a) ?_
  have hproj : ∀ x : Fin (ℓ + 1) × ι → K,
      PolyMap.eval (fun t : Fin ℓ × ι => (X (t.1.succ, t.2) : MvPolynomial _ K)) x =
      tailPt x := fun x => funext fun t => by simp [PolyMap.eval, tailPt]
  ext b
  simp only [Set.mem_image, Set.mem_ofPred_eq, map_sub, eval_X, eval_C, sub_eq_zero, hproj]
  constructor
  · rintro ⟨x, ⟨hx, hxa⟩, rfl⟩
    have : headPt x = a := funext fun j => hxa j
    change consPt a (tailPt x) ∈ Y
    rwa [← this, consPt_headPt_tailPt]
  · intro hb
    exact ⟨consPt a b, ⟨hb, fun j => rfl⟩, rfl⟩

/-- **Lemma 4.3** (BDH `le:lioflov`). Let `Y ⊆ (𝔸^ι)^ℓ` be closed, `V ⊆ 𝔸^ι` irreducible with `V^ℓ
⊄ Y`, and `S₁ ⊆ V` finite. There is a closed `E ⊆ 𝔸^ι` with `V ⊄ E` and `deg E ≤ deg Y` such
that `|S₁^ℓ ∩ Y| ≤ ℓ · |S₁ ∩ E| · |S₁|^(ℓ-1)`. -/
theorem exists_ncard_powSet_inter_le (hT : TextbookFacts) {K : Type} [Field K] [IsAlgClosed K]
    {ι : Type} [Fintype ι] {ℓ : ℕ} {Y : Set (Fin ℓ × ι → K)} (hY : IsZariskiClosed Y)
    {V : Set (ι → K)} (hV : IsIrreducibleVariety V) (hVY : ¬ powSet ℓ V ⊆ Y)
    {S₁ : Set (ι → K)} (hS₁ : S₁.Finite) (hS₁V : S₁ ⊆ V) :
    ∃ E : Set (ι → K), IsZariskiClosed E ∧ ¬ V ⊆ E ∧ varietyDegree E ≤ varietyDegree Y ∧
      (powSet ℓ S₁ ∩ Y).ncard ≤ ℓ * (S₁ ∩ E).ncard * S₁.ncard ^ (ℓ - 1) := by
  classical
  have hVne : V.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    exact hV.2.ne_top vanishingIdeal_empty
  induction ℓ with
  | zero =>
    have hY0 : Y = ∅ := by
      obtain ⟨z, -, hz⟩ := Set.not_subset.1 hVY
      ext w
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hw
      exact hz (Subsingleton.elim w z ▸ hw)
    refine ⟨∅, isZariskiClosed_iff.2 ⟨{1}, by simp⟩, fun h => ?_, ?_, by simp [hY0]⟩
    · obtain ⟨v, hv⟩ := hVne
      exact h hv
    · simp [varietyDegree, vanishingIdeal_empty, Ideal.minimalPrimes_top]
  | succ ℓ ih =>
    obtain ⟨z, hzV, hzY⟩ := Set.not_subset.1 hVY
    rw [← consPt_headPt_tailPt z, consPt_mem_powSet] at hzV
    rw [← consPt_headPt_tailPt z] at hzY
    obtain ⟨ha, hb⟩ := hzV
    set b := tailPt z with hbdef
    set Y1 := sliceHead Y b with hY1def
    set 𝓔 : Set (Set (ι → K)) :=
      {E | IsZariskiClosed E ∧ ¬ V ⊆ E ∧ varietyDegree E ≤ varietyDegree Y} with h𝓔
    have hY1 : Y1 ∈ 𝓔 :=
      ⟨isZariskiClosed_sliceHead hY b, fun h => hzY (h ha), varietyDegree_sliceHead_le hT hY b⟩
    set M : Set ℕ := {n | ∃ E ∈ 𝓔, (S₁ ∩ E).ncard = n} with hMdef
    have hMbdd : BddAbove M := ⟨S₁.ncard, by
      rintro n ⟨E, -, rfl⟩
      exact Set.ncard_inter_le_ncard_left _ _ hS₁⟩
    have hMne : M.Nonempty := ⟨_, Y1, hY1, rfl⟩
    obtain ⟨E, hE, hEm⟩ := Nat.sSup_mem hMne hMbdd
    set m := sSup M with hmdef
    have hle : ∀ E' ∈ 𝓔, (S₁ ∩ E').ncard ≤ m := fun E' h => le_csSup hMbdd ⟨E', h, rfl⟩
    refine ⟨E, hE.1, hE.2.1, hE.2.2, ?_⟩
    rw [hEm]
    obtain ⟨hPf, hPc⟩ := powSet_finite_ncard hS₁ ℓ
    set N := S₁.ncard with hN
    -- the bound for the points with first coordinate `a`
    have hterm : ∀ a ∈ S₁, (powSet ℓ S₁ ∩ sliceTail Y a).ncard ≤
        if a ∈ Y1 then N ^ ℓ else ℓ * m * N ^ (ℓ - 1) := by
      intro a _
      split_ifs with haY
      · rw [← hPc]
        exact Set.ncard_le_ncard Set.inter_subset_left hPf
      · have hnot : ¬ powSet ℓ V ⊆ sliceTail Y a := fun h => haY (h hb)
        obtain ⟨Ea, hEa1, hEa2, hEa3, hEa4⟩ := ih (isZariskiClosed_sliceTail hY a) hnot
        have h := hle Ea ⟨hEa1, hEa2, hEa3.trans (varietyDegree_sliceTail_le hT hY a)⟩
        exact hEa4.trans (by gcongr)
    -- decomposition according to the first coordinate
    set s := hS₁.toFinset with hs
    set P := hPf.toFinset with hP
    have hcard : (powSet (ℓ + 1) S₁ ∩ Y).ncard =
        ∑ a ∈ s, (powSet ℓ S₁ ∩ sliceTail Y a).ncard := by
      have h1 : powSet (ℓ + 1) S₁ ∩ Y =
          (fun p : (ι → K) × (Fin ℓ × ι → K) => consPt p.1 p.2) ''
            ↑((s ×ˢ P).filter (fun p => consPt p.1 p.2 ∈ Y)) := by
        rw [powSet_succ]
        ext w
        constructor
        · rintro ⟨⟨p, hp, rfl⟩, hw⟩
          refine ⟨p, ?_, rfl⟩
          simp only [Finset.coe_filter, Finset.mem_product, Set.Finite.mem_toFinset, hs, hP]
          exact ⟨hp, hw⟩
        · rintro ⟨p, hp, rfl⟩
          simp only [Finset.coe_filter, Finset.mem_product, Set.Finite.mem_toFinset, hs, hP,
            Set.mem_ofPred_eq] at hp
          exact ⟨⟨p, hp.1, rfl⟩, hp.2⟩
      rw [h1, Set.ncard_image_of_injective _ consPt_injective, Set.ncard_coe_finset,
        Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.card_filter, ← Set.ncard_coe_finset]
      congr 1
      ext c
      simp [hP, sliceTail]
    have hs1 : (s.filter (· ∈ Y1)).card ≤ m := by
      rw [← Set.ncard_coe_finset]
      refine le_trans (le_of_eq ?_) (hle Y1 hY1)
      congr 1
      ext c
      simp [hs]
    have hs2 : (s.filter (· ∉ Y1)).card ≤ N := by
      rw [hN, Set.ncard_eq_toFinset_card S₁ hS₁]
      exact Finset.card_filter_le _ _
    calc (powSet (ℓ + 1) S₁ ∩ Y).ncard
        = ∑ a ∈ s, (powSet ℓ S₁ ∩ sliceTail Y a).ncard := hcard
      _ ≤ ∑ a ∈ s, (if a ∈ Y1 then N ^ ℓ else ℓ * m * N ^ (ℓ - 1)) :=
          Finset.sum_le_sum fun a ha => hterm a (by simpa [hs] using ha)
      _ = (s.filter (· ∈ Y1)).card * N ^ ℓ + (s.filter (· ∉ Y1)).card * (ℓ * m * N ^ (ℓ - 1)) := by
          rw [Finset.sum_ite]
          simp
      _ ≤ m * N ^ ℓ + N * (ℓ * m * N ^ (ℓ - 1)) := by gcongr
      _ ≤ (ℓ + 1) * m * N ^ (ℓ + 1 - 1) := by
          rcases ℓ with _ | k
          · simp
          · simp only [Nat.add_sub_cancel]
            apply le_of_eq
            ring

end BDH
