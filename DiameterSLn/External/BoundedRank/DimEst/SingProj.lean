import DiameterSLn.External.BoundedRank.DimEst.VarBasic
import DiameterSLn.External.BoundedRank.Textbook

/-!
# Fibres of excess dimension (BDH Proposition 3.2)

Notation: `X ⊆ 𝔸^ι` irreducible, `f : X → 𝔸^κ`, `Y = closure f(X)`, `dim X = dX`, `dim Y = e`,
so `u = dX - e` and "`dim f⁻¹(y) > u`" is written `dX < dim f⁻¹(y) + e`.

Inputs: `FibreDimLowerThm` (I1), `GenericFibreThm` (I2), `HyperplaneSectionThm` (I3),
`DegreeHypersurfaceThm` (I4, for hyperplanes), `DegreeImageThm` (Lemma 2.3), `DimProdThm` and
`IrredProdThm` (for `Y' × 𝔸¹` in Step 1).
-/

open MvPolynomial

namespace BDH

/-! ### Arithmetic in `WithBot ℕ∞` -/

section Arith

private theorem wb_cases (v : WithBot ℕ∞) : v = ⊥ ∨ v = ⊤ ∨ ∃ n : ℕ, v = n := by
  induction v using WithBot.recBotCoe with
  | bot => exact Or.inl rfl
  | coe v =>
    induction v using ENat.recTopCoe with
    | top => exact Or.inr (Or.inl rfl)
    | coe n => exact Or.inr (Or.inr ⟨n, rfl⟩)

private theorem wb_nat_lt_top (n : ℕ) : (n : WithBot ℕ∞) < ⊤ := by
  have : (n : WithBot ℕ∞) = ((n : ℕ∞) : WithBot ℕ∞) := rfl
  rw [this, ← WithBot.coe_top, WithBot.coe_lt_coe]
  exact ENat.natCast_lt_top n

private theorem wb_nat_ne_top (n : ℕ) : (n : WithBot ℕ∞) ≠ ⊤ := (wb_nat_lt_top n).ne

private theorem wb_top_add_nat (n : ℕ) : (⊤ : WithBot ℕ∞) + n = ⊤ := by
  have : (n : WithBot ℕ∞) = ((n : ℕ∞) : WithBot ℕ∞) := rfl
  rw [this, ← WithBot.coe_top, ← WithBot.coe_add, top_add]

private theorem wb_nat_add_nat (m n : ℕ) :
    (m : WithBot ℕ∞) + n = ((m + n : ℕ) : WithBot ℕ∞) := by
  push_cast; rfl

private theorem wb_add_le_iff {v : WithBot ℕ∞} {k n : ℕ} (hk : k ≤ n) :
    v + k ≤ n ↔ v ≤ ((n - k : ℕ) : WithBot ℕ∞) := by
  rcases wb_cases v with rfl | rfl | ⟨m, rfl⟩
  · simp
  · simp [wb_nat_ne_top]
  · norm_cast; omega

private theorem wb_lt_add_iff {v : WithBot ℕ∞} {e dX : ℕ} (h : e ≤ dX) :
    (dX : WithBot ℕ∞) < v + e ↔ ((dX - e + 1 : ℕ) : WithBot ℕ∞) ≤ v := by
  rcases wb_cases v with rfl | rfl | ⟨m, rfl⟩
  · simp
  · simp [wb_nat_lt_top]
  · norm_cast; omega

private theorem wb_cancel_one {a c : WithBot ℕ∞} {k : ℕ}
    (h : a + ((k + 1 : ℕ) : WithBot ℕ∞) ≤ c + 1) : a + k ≤ c := by
  rcases wb_cases a with rfl | rfl | ⟨m, rfl⟩ <;> rcases wb_cases c with rfl | rfl | ⟨n, rfl⟩ <;>
    simp only [WithBot.bot_add, wb_top_add_nat, ← Nat.cast_one (R := WithBot ℕ∞),
      wb_nat_add_nat, bot_le, le_top, top_le_iff, le_bot_iff, wb_nat_ne_top,
      WithBot.natCast_ne_bot, Nat.cast_le] at h ⊢ <;> omega

end Arith

/-! ### Elementary facts on closed sets -/

section Closed

variable {K : Type} [Field K] {ι κ : Type}

/-- The preimage of a closed set under a polynomial map is closed (copied from `Slices.lean`). -/
private theorem isZariskiClosed_preimage_polyMap' {Y : Set (κ → K)}
    (hY : IsZariskiClosed Y) (g : PolyMap K ι κ) : IsZariskiClosed (g.eval ⁻¹' Y) := by
  obtain ⟨P, hP⟩ := isZariskiClosed_iff.1 hY
  refine isZariskiClosed_iff.2 ⟨bind₁ g '' P, fun x => ?_⟩
  have key : ∀ f : MvPolynomial κ K, eval x (bind₁ g f) = eval (g.eval x) f := by
    intro f
    rw [← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
    erw [aeval_bind₁]
    rfl
  simp only [Set.mem_preimage, hP, Set.forall_mem_image, key]

private theorem vdim_nat [Fintype ι] {S : Set (ι → K)} (h : S.Nonempty) :
    ∃ n : ℕ, vdim S = n := by
  obtain ⟨n, -, hn⟩ := exists_vdim_eq_nat h
  exact ⟨n, hn⟩

/-- An irreducible variety inside the union of two closed sets lies in one of them. -/
private theorem irred_subset_union {C A B : Set (ι → K)} (hC : IsIrreducibleVariety C)
    (hA : IsZariskiClosed A) (hB : IsZariskiClosed B) (h : C ⊆ A ∪ B) : C ⊆ A ∨ C ⊆ B := by
  by_contra hne
  rw [not_or] at hne
  obtain ⟨hCA, hCB⟩ := hne
  obtain ⟨c, hcC, hcA⟩ := Set.not_subset.1 hCA
  obtain ⟨d, hdC, hdB⟩ := Set.not_subset.1 hCB
  have hcA' : c ∉ zeroLocus K (vanishingIdeal K A) := by rw [hA]; exact hcA
  have hdB' : d ∉ zeroLocus K (vanishingIdeal K B) := by rw [hB]; exact hdB
  rw [mem_zeroLocus_iff] at hcA' hdB'
  push Not at hcA' hdB'
  obtain ⟨p, hpA, hpc⟩ := hcA'
  obtain ⟨q, hqB, hqd⟩ := hdB'
  have hpq : p * q ∈ vanishingIdeal K C := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    rcases h hx with hxA | hxB
    · rw [map_mul, mem_vanishingIdeal_iff.1 hpA x hxA, zero_mul]
    · rw [map_mul, mem_vanishingIdeal_iff.1 hqB x hxB, mul_zero]
  rcases hC.2.mem_or_mem hpq with hp | hq
  · exact hpc (mem_vanishingIdeal_iff.1 hp c hcC)
  · exact hqd (mem_vanishingIdeal_iff.1 hq d hdC)

private theorem isZariskiClosed_sUnion' {S : Set (Set (ι → K))} (hS : S.Finite)
    (h : ∀ A ∈ S, IsZariskiClosed A) : IsZariskiClosed (⋃₀ S) := by
  induction S, hS using Set.Finite.induction_on with
  | empty => rw [Set.sUnion_empty]; exact isZariskiClosed_empty
  | @insert a s _ hs ih =>
    rw [Set.sUnion_insert]
    exact isZariskiClosed_union (h _ (Set.mem_insert _ _))
      (ih fun A hA => h A (Set.mem_insert_of_mem _ hA))

/-- An irreducible variety inside a finite union of closed sets lies in one of them. -/
private theorem irred_subset_sUnion {C : Set (ι → K)} (hC : IsIrreducibleVariety C)
    {S : Set (Set (ι → K))} (hS : S.Finite) (h : ∀ A ∈ S, IsZariskiClosed A)
    (hCS : C ⊆ ⋃₀ S) : ∃ A ∈ S, C ⊆ A := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := IsIrreducibleVariety.nonempty hC
    simpa using hCS hx
  | @insert a s _ hs ih =>
    rw [Set.sUnion_insert] at hCS
    rcases irred_subset_union hC (h a (Set.mem_insert _ _))
      (isZariskiClosed_sUnion' hs fun A hA => h A (Set.mem_insert_of_mem _ hA)) hCS with h1 | h1
    · exact ⟨a, Set.mem_insert _ _, h1⟩
    · obtain ⟨A, hA, hCA⟩ := ih (fun A hA => h A (Set.mem_insert_of_mem _ hA)) h1
      exact ⟨A, Set.mem_insert_of_mem _ hA, hCA⟩

/-- The closure of the image of a closed set lies in the union of the closures of the images of
its components. -/
private theorem zcl_image_subset_components [Finite ι] [IsAlgClosed K] {W : Set (ι → K)}
    (hW : IsZariskiClosed W) (f : PolyMap K ι κ) :
    zcl (f.eval '' W) ⊆ ⋃₀ ((fun D => zcl (f.eval '' D)) '' {D | IsIrredComponent D W}) := by
  refine zcl_subset_of_subset (isZariskiClosed_sUnion' ((finite_setOf_isIrredComponent hW).image _)
    (by rintro _ ⟨D, -, rfl⟩; exact isZariskiClosed_zcl _)) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [eq_sUnion_isIrredComponent hW] at hx
  obtain ⟨D, hD, hxD⟩ := hx
  exact ⟨_, ⟨D, hD, rfl⟩, subset_zcl _ ⟨x, hxD, rfl⟩⟩

/-- Bound the dimension of a closed set through its components (additive form). -/
private theorem vdim_add_le_of_components [Fintype ι] [IsAlgClosed K] {W : Set (ι → K)}
    (hW : IsZariskiClosed W) (k : ℕ) (c : WithBot ℕ∞)
    (h : ∀ C, IsIrredComponent C W → vdim C + k ≤ c) : vdim W + k ≤ c := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [vdim_eq_bot_iff.2 rfl, WithBot.bot_add]; exact bot_le
  · have hx' := hx
    rw [eq_sUnion_isIrredComponent hW] at hx'
    obtain ⟨C0, hC0, -⟩ := hx'
    obtain ⟨m, hm⟩ := vdim_nat (IsIrreducibleVariety.nonempty hC0.1)
    have h0 := h C0 hC0
    rw [hm] at h0
    rcases wb_cases c with rfl | rfl | ⟨n, rfl⟩
    · simp only [le_bot_iff, wb_nat_add_nat, WithBot.natCast_ne_bot] at h0
    · exact le_top
    · have hk : k ≤ n := by
        rw [wb_nat_add_nat, Nat.cast_le] at h0; omega
      rw [wb_add_le_iff hk, vdim_le_iff_components hW]
      intro C hC
      exact (wb_add_le_iff hk).1 (h C hC)

private theorem isIrreducibleVariety_univ [Infinite K] :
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

private theorem exists_eval_ne_zero_of_ne_zero [Infinite K] {Q : MvPolynomial ι K} (hQ : Q ≠ 0) :
    ∃ a, eval a Q ≠ 0 := by
  by_contra h
  push Not at h
  exact hQ (MvPolynomial.funext fun x => by simp [h x])

/-- The linear form `x ↦ ∑ aᵢ xᵢ`. -/
private noncomputable def linForm [Fintype ι] (a : ι → K) : MvPolynomial ι K :=
  ∑ i, C (a i) * X i

private theorem eval_linForm [Fintype ι] (a x : ι → K) : eval x (linForm a) = ∑ i, a i * x i := by
  simp [linForm, map_sum]

private theorem hyperplane_eq_zeroSet [Fintype ι] (a : ι → K) (b : K) :
    hyperplane a b = zeroSet (linForm a - C b) := by
  ext x
  simp [hyperplane, zeroSet, eval_linForm, sub_eq_zero]

private theorem totalDegree_linForm_sub_le [Fintype ι] (a : ι → K) (b : K) :
    (linForm a - C b).totalDegree ≤ 1 := by
  refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  simp only [totalDegree_C, zero_add]
  exact (totalDegree_X i).le

private theorem isZariskiClosed_hyperplane [Fintype ι] (a : ι → K) (b : K) :
    IsZariskiClosed (hyperplane a b) := by
  rw [hyperplane_eq_zeroSet]; exact isZariskiClosed_zeroSet _

end Closed

/-! ### Dimension estimates from the textbook facts -/

section DimFacts

variable {K : Type} [Field K] [IsAlgClosed K] {ι κ : Type} [Fintype ι] [Fintype κ]

/-- `dim closure f(D) ≤ dim D` for `D` irreducible (from (I2)). -/
private theorem vdim_zcl_image_le_irred (hGen : GenericFibreThm) {D : Set (ι → K)}
    (hD : IsIrreducibleVariety D) (f : PolyMap K ι κ) : vdim (zcl (f.eval '' D)) ≤ vdim D := by
  obtain ⟨Z', -, hnot, hgen⟩ := hGen K ι κ D f hD
  obtain ⟨y, hy, hyZ⟩ := Set.not_subset.1 hnot
  obtain ⟨⟨x, hx⟩, hcomp⟩ := hgen y hy hyZ
  have hx' := hx
  rw [eq_sUnion_isIrredComponent (isZariskiClosed_fib hD.1 f y)] at hx'
  obtain ⟨C, hC, -⟩ := hx'
  rw [← hcomp C hC]
  obtain ⟨n, hn⟩ := vdim_nat (IsIrreducibleVariety.nonempty hC.1)
  rw [hn]
  exact le_add_of_nonneg_left (by exact_mod_cast Nat.zero_le n)

/-- `dim closure f(W) ≤ dim W` for `W` closed. -/
private theorem vdim_zcl_image_le (hGen : GenericFibreThm) {W : Set (ι → K)}
    (hW : IsZariskiClosed W) (f : PolyMap K ι κ) : vdim (zcl (f.eval '' W)) ≤ vdim W := by
  rw [vdim_le_iff_components (isZariskiClosed_zcl _)]
  intro G hG
  obtain ⟨_, ⟨D, hD, rfl⟩, hGA⟩ := irred_subset_sUnion hG.1
    ((finite_setOf_isIrredComponent hW).image _)
    (by rintro _ ⟨D, -, rfl⟩; exact isZariskiClosed_zcl _)
    (hG.2.1.trans (zcl_image_subset_components hW f))
  exact (vdim_mono hGA).trans ((vdim_zcl_image_le_irred hGen hD.1 f).trans (vdim_mono hD.2.1))

/-- A hyperplane containing no component of `W` cuts the dimension by at least one (from (I3)). -/
private theorem vdim_inter_hyperplane (hHyp : HyperplaneSectionThm) {W : Set (ι → K)}
    (hW : IsZariskiClosed W) (a : ι → K) (b : K)
    (h : ∀ C, IsIrredComponent C W → ¬ C ⊆ hyperplane a b) :
    vdim (W ∩ hyperplane a b) + 1 ≤ vdim W := by
  have hcl : IsZariskiClosed (W ∩ hyperplane a b) :=
    isZariskiClosed_inter hW (isZariskiClosed_hyperplane a b)
  have := vdim_add_le_of_components hcl 1 (vdim W) ?_
  · simpa using this
  intro C' hC'
  obtain ⟨C, hC, hC'C⟩ :=
    exists_isIrredComponent_superset hC'.1 (hC'.2.1.trans Set.inter_subset_left)
  have hC'comp : IsIrredComponent C' (C ∩ hyperplane a b) :=
    ⟨hC'.1, Set.subset_inter hC'C (hC'.2.1.trans Set.inter_subset_right),
      fun C'' h1 h2 h3 => hC'.2.2 C'' h1 h2 (h3.trans (Set.inter_subset_inter_left _ hC.2.1))⟩
  have := hHyp K ι C a b hC.1 (h C hC) C' hC'comp
  rw [Nat.cast_one, this]
  exact vdim_mono hC.2.1

end DimFacts

/-! ### Step 1 of the proof of Proposition 3.2': the slicing lemma -/

section Step1

variable {K : Type} [Field K] {ι κ : Type}

/-- Substituting `y` for the first block of variables gives a univariate polynomial. -/
private noncomputable def sliceUni (y : κ → K) (p : MvPolynomial (κ ⊕ Unit) K) : Polynomial K :=
  eval₂ Polynomial.C (Sum.elim (fun j => Polynomial.C (y j)) (fun _ => Polynomial.X)) p

private theorem eval_sliceUni (y : κ → K) (p : MvPolynomial (κ ⊕ Unit) K) (t : K) :
    (sliceUni y p).eval t = eval (Sum.elim y (fun _ => t)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [sliceUni]
  | add p q hp hq => simp only [sliceUni] at hp hq ⊢; simp [hp, hq]
  | mul_X p i hp =>
    simp only [sliceUni] at hp ⊢
    rcases i with j | u <;> simp [hp]

/-- If a closed set contains `(y, b)` for infinitely many `b`, it contains `{y} × 𝔸¹`. -/
private theorem slice_univ_of_infinite {Z' : Set (κ ⊕ Unit → K)}
    (hZ' : IsZariskiClosed Z') (y : κ → K)
    (hinf : {b : K | Sum.elim y (fun _ => b) ∈ Z'}.Infinite) (b : K) :
    Sum.elim y (fun _ => b) ∈ Z' := by
  obtain ⟨P, hP⟩ := isZariskiClosed_iff.1 hZ'
  rw [hP]
  intro p hp
  have h0 : sliceUni y p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (hinf.mono fun t ht => ?_)
    rw [Set.mem_ofPred_eq, hP] at ht
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, eval_sliceUni]
    exact ht p hp
  rw [← eval_sliceUni, h0, Polynomial.eval_zero]

/-- The map `(f, a · x) : 𝔸^ι → 𝔸^κ × 𝔸¹`. -/
private noncomputable def addLin [Fintype ι] (f : PolyMap K ι κ) (a : ι → K) :
    PolyMap K ι (κ ⊕ Unit) :=
  Sum.elim f (fun _ => linForm a)

private theorem addLin_eval_inl [Fintype ι] (f : PolyMap K ι κ) (a x : ι → K) (j : κ) :
    (addLin f a).eval x (Sum.inl j) = f.eval x j := rfl

private theorem addLin_eval_inr [Fintype ι] (f : PolyMap K ι κ) (a x : ι → K) (u : Unit) :
    (addLin f a).eval x (Sum.inr u) = ∑ i, a i * x i := eval_linForm a x

/-- The map `y ↦ (y, b)`. -/
private noncomputable def sliceMap (b : K) : PolyMap K κ (κ ⊕ Unit) :=
  Sum.elim X (fun _ => C b)

private theorem sliceMap_eval (b : K) (y : κ → K) :
    (sliceMap b).eval y = Sum.elim y (fun _ => b) := by
  funext s
  rcases s with j | u <;> simp [sliceMap, PolyMap.eval]

private theorem linForm_sub_ne_zero [Fintype ι] {p q : ι → K} (h : p ≠ q) :
    linForm (p - q) ≠ 0 := by
  classical
  intro h0
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have := congrArg (eval (Pi.single i 1)) h0
  rw [eval_linForm, map_zero] at this
  have h' : p i - q i = 0 := by simpa [Pi.single_apply] using this
  exact hi (sub_eq_zero.1 h')

private theorem eval_linForm_sub [Fintype ι] (p q a : ι → K) :
    eval a (linForm (p - q)) = ∑ i, a i * p i - ∑ i, a i * q i := by
  rw [eval_linForm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]; ring

/-- **Step 1 (slicing lemma).** Let `E` be irreducible with `dim E ≥ dim Y' + 1`,
`Y' = closure f(E)`. There is a nonzero polynomial `Q` (in the coefficients `a` of a hyperplane)
such that for `Q(a) ≠ 0` and all but finitely many `b`, some component `E'` of
`E ∩ {a · x = b}` has `dim E' = dim E - 1` and `closure f(E') = Y'`. -/
private theorem step1 (hT : TextbookFacts) [IsAlgClosed K] [Fintype ι] [Fintype κ]
    {E : Set (ι → K)} (hE : IsIrreducibleVariety E) (f : PolyMap K ι κ)
    (hdim : vdim (zcl (f.eval '' E)) + 1 ≤ vdim E) :
    ∃ Q : MvPolynomial ι K, Q ≠ 0 ∧ ∀ a : ι → K, eval a Q ≠ 0 →
      ∃ F : Finset K, ∀ b ∉ F, ∃ E' : Set (ι → K), IsIrreducibleVariety E' ∧
        E' ⊆ E ∩ hyperplane a b ∧ vdim E' + 1 = vdim E ∧
        zcl (f.eval '' E') = zcl (f.eval '' E) := by
  classical
  obtain ⟨hFib, hGen, hHyp, -, -, -, -, hDimProd, hIrrProd, -, -, -⟩ := hT
  set Y' := zcl (f.eval '' E) with hY'
  have hY'cl : IsZariskiClosed Y' := isZariskiClosed_zcl _
  have hY'irr : IsIrreducibleVariety Y' := isIrreducibleVariety_zcl_image hE f
  obtain ⟨nY, hnY⟩ := vdim_nat (IsIrreducibleVariety.nonempty hY'irr)
  obtain ⟨nE, hnE⟩ := vdim_nat (IsIrreducibleVariety.nonempty hE)
  -- a generic fibre `E_{y₀}`, pure of dimension `dim E - dim Y' ≥ 1`
  obtain ⟨Z0, -, hnot0, hgen0⟩ := hGen K ι κ E f hE
  obtain ⟨y0, hy0, hy0Z⟩ := Set.not_subset.1 hnot0
  obtain ⟨hfibne, hpure⟩ := hgen0 y0 hy0 hy0Z
  set F0 := fib E f y0 with hF0
  have hF0cl : IsZariskiClosed F0 := isZariskiClosed_fib hE.1 f y0
  have hcompfin := finite_setOf_isIrredComponent hF0cl
  have : Fintype {D // IsIrredComponent D F0} := @Fintype.ofFinite _ hcompfin.to_subtype
  -- every component of `E_{y₀}` has two distinct points
  have htwo : ∀ D : {D // IsIrredComponent D F0}, ∃ p q, p ∈ D.1 ∧ q ∈ D.1 ∧ p ≠ q := by
    intro D
    obtain ⟨p, hp⟩ := IsIrreducibleVariety.nonempty D.2.1
    by_contra hcon
    push Not at hcon
    have hsub : D.1 ⊆ {p} := fun q hq => (hcon p q hp hq).symm
    have h1 := (vdim_mono hsub).trans (vdim_singleton p).le
    have h2 := hpure D.1 D.2
    obtain ⟨nD, hnD⟩ := vdim_nat (IsIrreducibleVariety.nonempty D.2.1)
    rw [hnD, hnY, hnE] at h2
    rw [hnD] at h1
    rw [hnY, hnE] at hdim
    simp only [wb_nat_add_nat, ← Nat.cast_one (R := WithBot ℕ∞), Nat.cast_le, Nat.cast_inj]
      at h1 h2 hdim
    have h1' : nD ≤ 0 := by exact_mod_cast h1
    omega
  choose p q hp hq hpq using htwo
  refine ⟨∏ D, linForm (p D - q D), Finset.prod_ne_zero_iff.2 fun D _ =>
    linForm_sub_ne_zero (hpq D), fun a ha => ?_⟩
  rw [MvPolynomial.eval_prod, Finset.prod_ne_zero_iff] at ha
  have hne : ∀ D, ∑ i, a i * p D i ≠ ∑ i, a i * q D i := fun D h =>
    ha D (Finset.mem_univ _) (by rw [eval_linForm_sub, h, sub_self])
  set Ψ := addLin f a with hΨ
  -- the claim `closure Ψ(E) = Y' × 𝔸¹`
  have hprodirr : IsIrreducibleVariety (prodSet Y' (Set.univ : Set (Unit → K))) :=
    hIrrProd K κ Unit Y' Set.univ hY'irr isIrreducibleVariety_univ
  have hΓ : zcl (Ψ.eval '' E) = prodSet Y' (Set.univ : Set (Unit → K)) := by
    have hsub : zcl (Ψ.eval '' E) ⊆ prodSet Y' Set.univ :=
      zcl_subset_of_subset (isZariskiClosed_prodSet hY'cl isZariskiClosed_univ) (by
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨?_, Set.mem_univ _⟩
        have : (fun j => Ψ.eval x (Sum.inl j)) = f.eval x := rfl
        rw [this]
        exact subset_zcl _ ⟨x, hx, rfl⟩)
    by_contra hneq
    have hlt := vdim_lt_of_ssubset hprodirr (isZariskiClosed_zcl _) hsub hneq
    rw [hDimProd K κ Unit Y' Set.univ hY'cl isZariskiClosed_univ, vdim_univ,
      Fintype.card_unit] at hlt
    obtain ⟨x0, hx0⟩ := hfibne
    set F1 := fib E Ψ (Ψ.eval x0) with hF1
    have hF1cl : IsZariskiClosed F1 := isZariskiClosed_fib hE.1 Ψ _
    have hx0F : x0 ∈ F1 := ⟨hx0.1, rfl⟩
    rw [eq_sUnion_isIrredComponent hF1cl] at hx0F
    obtain ⟨C, hC, -⟩ := hx0F
    have hI1 := hFib K ι (κ ⊕ Unit) E Ψ hE x0 hx0.1 C hC
    have hCsub : C ⊆ F0 := fun x hx => by
      obtain ⟨hxE, hxeq⟩ := hC.2.1 hx
      refine ⟨hxE, ?_⟩
      rw [← hx0.2]
      funext j
      exact congrFun hxeq (Sum.inl j)
    obtain ⟨D, hD, hCD⟩ := exists_isIrredComponent_superset hC.1 hCsub
    have hDdim := hpure D hD
    have hCD_eq : C = D := by
      by_contra hne'
      have hlt' := vdim_lt_of_ssubset hD.1 hC.1.1 hCD hne'
      obtain ⟨nC, hnC⟩ := vdim_nat (IsIrreducibleVariety.nonempty hC.1)
      obtain ⟨nD, hnD⟩ := vdim_nat (IsIrreducibleVariety.nonempty hD.1)
      obtain ⟨nG, hnG⟩ := vdim_nat (S := zcl (Ψ.eval '' E))
        (((IsIrreducibleVariety.nonempty hE).image _).mono (subset_zcl _))
      rw [hnC, hnD] at hlt'
      rw [hnD, hnY, hnE] at hDdim
      rw [hnE, hnC, hnG] at hI1
      rw [hnG, hnY] at hlt
      simp only [wb_nat_add_nat, Nat.cast_le, Nat.cast_lt, Nat.cast_inj] at hlt' hDdim hI1 hlt
      omega
    subst hCD_eq
    have hpC := (hC.2.1 (hp ⟨C, hD⟩)).2
    have hqC := (hC.2.1 (hq ⟨C, hD⟩)).2
    apply hne ⟨C, hD⟩
    have h1 := congrFun hpC (Sum.inr ())
    have h2 := congrFun hqC (Sum.inr ())
    rw [hΨ, addLin_eval_inr, addLin_eval_inr] at h1 h2
    rw [h1, h2]
  -- generic fibres of `Ψ`
  obtain ⟨Z', hZ'cl, hΓZ', hgen'⟩ := hGen K ι (κ ⊕ Unit) E Ψ hE
  rw [hΓ] at hΓZ' hgen'
  set Bad := {b : K | ∀ y ∈ Y', Sum.elim y (fun _ => b) ∈ Z'} with hBad
  have hBadfin : Bad.Finite := by
    by_contra hinf
    apply hΓZ'
    intro z hz
    have hz' : Sum.elim (fun j => z (Sum.inl j)) (fun _ => z (Sum.inr ())) = z := by
      funext s; rcases s with j | u
      · rfl
      · rfl
    rw [← hz']
    exact slice_univ_of_infinite hZ'cl _ (Set.Infinite.mono (fun b hb => by
      simp only [hBad, Set.mem_ofPred_eq] at hb; exact hb _ hz.1) hinf) _
  obtain ⟨x1, hx1⟩ := IsIrreducibleVariety.nonempty hE
  refine ⟨hBadfin.toFinset ∪ {∑ i, a i * x1 i}, fun b hb => ?_⟩
  rw [Finset.mem_union, not_or, Set.Finite.mem_toFinset, Finset.mem_singleton] at hb
  obtain ⟨hbBad, hbx1⟩ := hb
  have hEH : ¬ E ⊆ hyperplane a b := fun h => hbx1 (h hx1).symm
  set EH := E ∩ hyperplane a b with hEH_def
  have hEHcl : IsZariskiClosed EH := isZariskiClosed_inter hE.1 (isZariskiClosed_hyperplane a b)
  -- `Y' ⊆ (Y' slice of Z' at b) ∪ closure f(E ∩ H)`
  set Sl := (sliceMap b).eval ⁻¹' Z' with hSl
  have hSlcl : IsZariskiClosed Sl := isZariskiClosed_preimage_polyMap' hZ'cl _
  have hcov : Y' ⊆ Sl ∪ zcl (f.eval '' EH) := by
    intro y hy
    by_cases hyZ : Sum.elim y (fun _ => b) ∈ Z'
    · left; rw [hSl, Set.mem_preimage, sliceMap_eval]; exact hyZ
    · right
      have hmem : Sum.elim y (fun _ => b) ∈ prodSet Y' (Set.univ : Set (Unit → K)) :=
        ⟨hy, Set.mem_univ _⟩
      obtain ⟨⟨x, hxE, hxeq⟩, -⟩ := hgen' _ hmem hyZ
      refine subset_zcl _ ⟨x, ⟨hxE, ?_⟩, ?_⟩
      · have := congrFun hxeq (Sum.inr ())
        rw [hΨ, addLin_eval_inr] at this
        exact this
      · funext j
        exact congrFun hxeq (Sum.inl j)
  have hY'sub : Y' ⊆ zcl (f.eval '' EH) := by
    rcases irred_subset_union hY'irr hSlcl (isZariskiClosed_zcl _) hcov with h | h
    · exfalso
      apply hbBad
      intro y hy
      have := h hy
      rw [hSl, Set.mem_preimage, sliceMap_eval] at this
      exact this
    · exact h
  obtain ⟨_, ⟨D, hD, rfl⟩, hY'D⟩ := irred_subset_sUnion hY'irr
    ((finite_setOf_isIrredComponent hEHcl).image _)
    (by rintro _ ⟨D, -, rfl⟩; exact isZariskiClosed_zcl _)
    (hY'sub.trans (zcl_image_subset_components hEHcl f))
  refine ⟨D, hD.1, hD.2.1, hHyp K ι E a b hE hEH D hD, le_antisymm ?_ hY'D⟩
  exact zcl_mono (Set.image_mono (hD.2.1.trans Set.inter_subset_left))

end Step1

/-! ### Steps 2 and 3 of the proof of Proposition 3.2' -/

section Steps

variable {K : Type} [Field K] [IsAlgClosed K] {ι κ : Type} [Fintype ι] [Fintype κ]

/-- **Step 3 (choice of `L`), as an induction on the number `k` of hyperplanes.** Given finitely
many irreducible `E_i ⊆ W` with `closure f(E_i) = Y_i` and `dim E_i ≥ dim Y_i + k`, there is a
closed `W' ⊆ W` (the section of `W` by `k` generic hyperplanes) with `dim W' + k ≤ dim W`,
`deg W' ≤ deg W` and `Y_i ⊆ closure f(W')` for all `i`. -/
private theorem step3 (hT : TextbookFacts) (f : PolyMap K ι κ) {σ : Type} [Fintype σ]
    (Y : σ → Set (κ → K)) (k : ℕ) :
    ∀ (W : Set (ι → K)) (E : σ → Set (ι → K)), IsZariskiClosed W →
      (∀ i, IsIrreducibleVariety (E i)) → (∀ i, E i ⊆ W) →
      (∀ i, zcl (f.eval '' E i) = Y i) → (∀ i, vdim (Y i) + k ≤ vdim (E i)) →
      ∃ W' : Set (ι → K), IsZariskiClosed W' ∧ W' ⊆ W ∧ vdim W' + k ≤ vdim W ∧
        varietyDegree W' ≤ varietyDegree W ∧ ∀ i, Y i ⊆ zcl (f.eval '' W') := by
  classical
  induction k with
  | zero =>
    intro W E hW _ hEW hEY _
    refine ⟨W, hW, le_rfl, by simp, le_rfl, fun i => ?_⟩
    rw [← hEY i]
    exact zcl_mono (Set.image_mono (hEW i))
  | succ k ih =>
    intro W E hW hE hEW hEY hdim
    have hHyp : HyperplaneSectionThm := hT.2.2.1
    have hDeg : DegreeHypersurfaceThm := hT.2.2.2.1
    have h1 : ∀ i, vdim (zcl (f.eval '' E i)) + 1 ≤ vdim (E i) := fun i => by
      rw [hEY i]
      refine le_trans ?_ (hdim i)
      exact add_le_add_right
        (by exact_mod_cast Nat.le_add_left 1 k : (1 : WithBot ℕ∞) ≤ ((k + 1 : ℕ) : WithBot ℕ∞)) _
    choose Q hQ0 hQ using fun i => step1 hT (hE i) f (h1 i)
    obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_ne_zero
      (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => hQ0 i)
    rw [MvPolynomial.eval_prod, Finset.prod_ne_zero_iff] at ha
    choose F hF using fun i => hQ i a (ha i (Finset.mem_univ _))
    have hcomp := finite_setOf_isIrredComponent hW
    have : Fintype {C // IsIrredComponent C W} := @Fintype.ofFinite _ hcomp.to_subtype
    choose c hc using fun C : {C // IsIrredComponent C W} => IsIrreducibleVariety.nonempty C.2.1
    obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset
      ((Finset.univ.biUnion F) ∪ Finset.univ.image (fun C => ∑ j, a j * c C j))
    rw [Finset.mem_union, not_or, Finset.mem_biUnion, Finset.mem_image] at hb
    push Not at hb
    obtain ⟨hbF, hbc⟩ := hb
    choose E' hE'irr hE'sub hE'dim hE'Y using fun i => hF i b (hbF i (Finset.mem_univ _))
    set W1 := W ∩ hyperplane a b with hW1
    have hW1cl : IsZariskiClosed W1 := isZariskiClosed_inter hW (isZariskiClosed_hyperplane a b)
    have hW1dim : vdim W1 + 1 ≤ vdim W := by
      refine vdim_inter_hyperplane hHyp hW a b fun C hC hCH => ?_
      exact hbc ⟨C, hC⟩ (Finset.mem_univ _) (hCH (hc ⟨C, hC⟩))
    have hW1deg : varietyDegree W1 ≤ varietyDegree W := by
      have := hDeg K ι W (linForm a - C b) hW
      rwa [max_eq_left (totalDegree_linForm_sub_le a b), Nat.cast_one, mul_one,
        ← hyperplane_eq_zeroSet] at this
    obtain ⟨W', hW'cl, hW'sub, hW'dim, hW'deg, hW'Y⟩ := ih W1 E' hW1cl hE'irr
      (fun i => (hE'sub i).trans (Set.inter_subset_inter_left _ (hEW i)))
      (fun i => (hE'Y i).trans (hEY i))
      (fun i => wb_cancel_one (by rw [hE'dim i]; exact hdim i))
    refine ⟨W', hW'cl, hW'sub.trans Set.inter_subset_left, ?_, hW'deg.trans hW1deg, hW'Y⟩
    calc vdim W' + ((k + 1 : ℕ) : WithBot ℕ∞) = vdim W' + k + 1 := by
          push_cast; rw [add_assoc]
      _ ≤ vdim W1 + 1 := add_le_add_left hW'dim _
      _ ≤ vdim W := hW1dim

/-- **Step 2 (the dominating pieces).** Let `B` be the set of `y ∈ f(X)` with
`dim f⁻¹(y) > dX - e` and `G` a component of its closure. Some component `E` of `X ∩ f⁻¹(G)`
dominates `G` with `dim E ≥ dim G + (dX - e + 1)`. -/
private theorem step2 (hT : TextbookFacts) {X : Set (ι → K)} (hX : IsIrreducibleVariety X)
    (f : PolyMap K ι κ) {dX e : ℕ} (hed : e ≤ dX) {G : Set (κ → K)}
    (hG : IsIrredComponent G
      (zcl {y | ∃ x ∈ X, f.eval x = y ∧ (dX : WithBot ℕ∞) < vdim (fib X f y) + e})) :
    ∃ E : Set (ι → K), IsIrreducibleVariety E ∧ E ⊆ X ∧ zcl (f.eval '' E) = G ∧
      vdim G + ((dX - e + 1 : ℕ) : WithBot ℕ∞) ≤ vdim E := by
  have hGen : GenericFibreThm := hT.2.1
  set B := {y | ∃ x ∈ X, f.eval x = y ∧ (dX : WithBot ℕ∞) < vdim (fib X f y) + e} with hB
  have hBcl : IsZariskiClosed (zcl B) := isZariskiClosed_zcl B
  have hcompfin := finite_setOf_isIrredComponent hBcl
  -- `B ∩ G` is dense in `G`
  have hGBG : G ⊆ zcl (B ∩ G) := by
    have hsub : G ⊆ ⋃₀ ((fun G' => zcl (B ∩ G')) '' {G' | IsIrredComponent G' (zcl B)}) := by
      refine hG.2.1.trans (zcl_subset_of_subset (isZariskiClosed_sUnion' (hcompfin.image _)
        (by rintro _ ⟨G', -, rfl⟩; exact isZariskiClosed_zcl _)) ?_)
      intro y hy
      have hy' := subset_zcl B hy
      rw [eq_sUnion_isIrredComponent hBcl] at hy'
      obtain ⟨G', hG', hyG'⟩ := hy'
      exact ⟨_, ⟨G', hG', rfl⟩, subset_zcl _ ⟨hy, hyG'⟩⟩
    obtain ⟨_, ⟨G', hG', rfl⟩, hGG'⟩ := irred_subset_sUnion hG.1 (hcompfin.image _)
      (by rintro _ ⟨G', -, rfl⟩; exact isZariskiClosed_zcl _) hsub
    have hG'G : G ⊆ G' := hGG'.trans (zcl_subset_of_subset hG'.1.1 Set.inter_subset_right)
    have := hG.2.2 G' hG'.1 hG'G hG'.2.1
    rw [this] at hGG'
    exact hGG'
  -- the components of `X ∩ f⁻¹(G)`
  set XG := X ∩ f.eval ⁻¹' G with hXG
  have hXGcl : IsZariskiClosed XG :=
    isZariskiClosed_inter hX.1 (isZariskiClosed_preimage_polyMap' hG.1.1 f)
  have hXGfin := finite_setOf_isIrredComponent hXGcl
  let BC : Set (ι → K) → Set (κ → K) := fun C => {y | y ∈ B ∩ G ∧ ∃ Φ : Set (ι → K),
    IsIrreducibleVariety Φ ∧ Φ ⊆ fib X f y ∧ Φ ⊆ C ∧ (dX : WithBot ℕ∞) < vdim Φ + e}
  have hcov : B ∩ G ⊆ ⋃₀ ((fun C => zcl (BC C)) '' {C | IsIrredComponent C XG}) := by
    rintro y ⟨⟨x, hx, rfl, hlt⟩, hyG⟩
    have hfcl := isZariskiClosed_fib hX.1 f (f.eval x)
    obtain ⟨Φ, hΦ, hΦlt⟩ : ∃ Φ, IsIrredComponent Φ (fib X f (f.eval x)) ∧
        (dX : WithBot ℕ∞) < vdim Φ + e := by
      by_contra hcon
      push Not at hcon
      exact (not_le.2 hlt) (vdim_add_le_of_components hfcl e dX hcon)
    have hΦXG : Φ ⊆ XG := fun x' hx' => by
      obtain ⟨hx'X, hx'eq⟩ := hΦ.2.1 hx'
      exact ⟨hx'X, by rw [Set.mem_preimage, hx'eq]; exact hyG⟩
    obtain ⟨C, hC, hΦC⟩ := exists_isIrredComponent_superset hΦ.1 hΦXG
    exact ⟨_, ⟨C, hC, rfl⟩, subset_zcl _ ⟨⟨⟨x, hx, rfl, hlt⟩, hyG⟩, Φ, hΦ.1, hΦ.2.1, hΦC, hΦlt⟩⟩
  have hcl' : ∀ A ∈ (fun C => zcl (BC C)) '' {C | IsIrredComponent C XG}, IsZariskiClosed A := by
    rintro _ ⟨C, -, rfl⟩; exact isZariskiClosed_zcl _
  obtain ⟨_, ⟨C, hC, rfl⟩, hGC⟩ := irred_subset_sUnion hG.1 (hXGfin.image _) hcl'
    (hGBG.trans (zcl_subset_of_subset (isZariskiClosed_sUnion' (hXGfin.image _) hcl') hcov))
  have hBCimg : BC C ⊆ f.eval '' C := by
    rintro y ⟨-, Φ, hΦ, hΦfib, hΦC, -⟩
    obtain ⟨x, hx⟩ := IsIrreducibleVariety.nonempty hΦ
    exact ⟨x, hΦC hx, (hΦfib hx).2⟩
  have hCY : zcl (f.eval '' C) = G := by
    refine le_antisymm (zcl_subset_of_subset hG.1.1 ?_) (hGC.trans (zcl_mono hBCimg))
    rintro _ ⟨x, hx, rfl⟩
    exact (hC.2.1 hx).2
  refine ⟨C, hC.1, hC.2.1.trans Set.inter_subset_left, hCY, ?_⟩
  obtain ⟨Z', hZ'cl, hnot, hgen⟩ := hGen K ι κ C f hC.1
  obtain ⟨y, hyBC, hyZ⟩ : ∃ y ∈ BC C, y ∉ Z' := by
    by_contra hcon
    push Not at hcon
    exact hnot (hCY ▸ hGC.trans (zcl_subset_of_subset hZ'cl hcon))
  obtain ⟨hyBG, Φ, hΦ, hΦfib, hΦC, hΦlt⟩ := hyBC
  have hyY : y ∈ zcl (f.eval '' C) := by rw [hCY]; exact hyBG.2
  have hΦfibC : Φ ⊆ fib C f y := fun x hx => ⟨hΦC hx, (hΦfib hx).2⟩
  obtain ⟨Φ', hΦ', hΦΦ'⟩ := exists_isIrredComponent_superset hΦ hΦfibC
  have hdim := (hgen y hyY hyZ).2 Φ' hΦ'
  rw [hCY] at hdim
  rw [← hdim, add_comm]
  refine add_le_add_left ?_ _
  exact (wb_lt_add_iff hed).1 (hΦlt.trans_le (add_le_add_left (vdim_mono hΦΦ') _))

end Steps

/-- **Proposition 3.2'** (BDH Prop. 3.2 `pr:singproj`). Let `X` be irreducible, `f` a polynomial map
with `mdeg f ≥ 1`, `Y = closure f(X)`, `dim X = dX`, `dim Y = e`. There is a closed `Z ⊆ Y` with
`dim Z < e` (so `Z = ∅` if `e = 0`) and `deg Z ≤ mdeg(f)^(e - 1) · deg X` containing every `y ∈
f(X)` with `dim f⁻¹(y) > dX - e`. -/
theorem exists_singular_locus (hT : TextbookFacts) {K : Type} [Field K] [IsAlgClosed K]
    {ι κ : Type} [Fintype ι] [Fintype κ] {X : Set (ι → K)} (hX : IsIrreducibleVariety X)
    (f : PolyMap K ι κ) (hf : 1 ≤ f.mdeg) {dX e : ℕ} (hdX : vdim X = dX)
    (he : vdim (zcl (f.eval '' X)) = e) :
    ∃ Z : Set (κ → K), IsZariskiClosed Z ∧ Z ⊆ zcl (f.eval '' X) ∧ vdim Z < e ∧
      varietyDegree Z ≤ (f.mdeg : ℕ∞) ^ (e - 1) * varietyDegree X ∧
      ∀ x ∈ X, (dX : WithBot ℕ∞) < vdim (fib X f (f.eval x)) + e → f.eval x ∈ Z := by
  classical
  have hGen : GenericFibreThm := hT.2.1
  have hImg : DegreeImageThm := hT.2.2.2.2.1
  -- `e ≤ dX`
  have hed : e ≤ dX := by
    have := vdim_zcl_image_le_irred hGen hX f
    rw [he, hdX] at this
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos e with rfl | he1
  · -- `e = 0`: `Z = ∅`
    refine ⟨∅, isZariskiClosed_empty, Set.empty_subset _, ?_, ?_, fun x hx hlt => ?_⟩
    · rw [vdim_eq_bot_iff.2 rfl]; exact WithBot.bot_lt_coe _
    · rw [varietyDegree_empty]; exact zero_le
    · exfalso
      have h1 : vdim (fib X f (f.eval x)) ≤ dX := hdX ▸ vdim_mono (fun x hx => hx.1)
      rw [Nat.cast_zero, add_zero] at hlt
      exact (not_le.2 hlt) h1
  set B := {y | ∃ x ∈ X, f.eval x = y ∧ (dX : WithBot ℕ∞) < vdim (fib X f y) + e} with hB
  have hBcl : IsZariskiClosed (zcl B) := isZariskiClosed_zcl B
  let σ := {G // IsIrredComponent G (zcl B)}
  have : Fintype σ := @Fintype.ofFinite _ (finite_setOf_isIrredComponent hBcl).to_subtype
  choose E hEirr hEX hEY hEdim using fun G : σ => step2 hT hX f hed G.2
  obtain ⟨W', hW'cl, hW'X, hW'dim, hW'deg, hW'Y⟩ :=
    step3 hT f (fun G : σ => G.1) (dX - e + 1) X E hX.1 hEirr hEX hEY hEdim
  rw [hdX, wb_add_le_iff (by omega)] at hW'dim
  have hk : dX - (dX - e + 1) = e - 1 := by omega
  rw [hk] at hW'dim
  have hZdim : vdim (zcl (f.eval '' W')) ≤ ((e - 1 : ℕ) : WithBot ℕ∞) :=
    (vdim_zcl_image_le hGen hW'cl f).trans hW'dim
  refine ⟨zcl (f.eval '' W'), isZariskiClosed_zcl _, zcl_mono (Set.image_mono hW'X), ?_, ?_, ?_⟩
  · exact hZdim.trans_lt (by exact_mod_cast (by omega : e - 1 < e))
  · have h := hImg K ι κ W' f hW'cl (e - 1) hZdim
    rw [max_eq_right hf] at h
    calc varietyDegree (zcl (f.eval '' W')) ≤ varietyDegree W' * (f.mdeg : ℕ∞) ^ (e - 1) := h
      _ ≤ varietyDegree X * (f.mdeg : ℕ∞) ^ (e - 1) := by gcongr
      _ = (f.mdeg : ℕ∞) ^ (e - 1) * varietyDegree X := mul_comm _ _
  · intro x hx hlt
    have hy : f.eval x ∈ zcl B := subset_zcl B ⟨x, hx, rfl, hlt⟩
    rw [eq_sUnion_isIrredComponent hBcl] at hy
    obtain ⟨G, hG, hyG⟩ := hy
    exact hW'Y ⟨G, hG⟩ hyG

/-- **Lemma 4.2'**. Let `X`, `f`, `dX`, `e` be as in Proposition 3.2' and let `Z` be any closed
set with `dim Z < e` containing every `y ∈ f(X)` with `dim f⁻¹(y) > dX - e` (for instance the
`Z` of Proposition 3.2'). Then (i) `f(X) ⊄ Z`; (ii) for `y ∈ f(X) \ Z` the fibre `f⁻¹(y)` is
nonempty and pure of dimension `dX - e`; (iii) for every finite `S ⊆ X` with `S ⊄ f⁻¹(Z)`
there is `y ∈ f(S) \ Z` with `|S \ f⁻¹(Z)| ≤ |f(S) \ Z| · |S ∩ f⁻¹(y)|` (BDH's maximum over `y
∈ f(S) \ Z`). -/
theorem singular_locus_spec (hT : TextbookFacts) {K : Type} [Field K] [IsAlgClosed K]
    {ι κ : Type} [Finite ι] [Finite κ] {X : Set (ι → K)} (hX : IsIrreducibleVariety X)
    (f : PolyMap K ι κ) {dX e : ℕ} (hdX : vdim X = dX) (he : vdim (zcl (f.eval '' X)) = e)
    {Z : Set (κ → K)} (hZ : IsZariskiClosed Z) (hZe : vdim Z < e)
    (hZf : ∀ x ∈ X, (dX : WithBot ℕ∞) < vdim (fib X f (f.eval x)) + e → f.eval x ∈ Z) :
    (∃ x ∈ X, f.eval x ∉ Z) ∧
    (∀ x ∈ X, f.eval x ∉ Z → (fib X f (f.eval x)).Nonempty ∧
      ∀ C, IsIrredComponent C (fib X f (f.eval x)) → vdim C + e = dX) ∧
    (∀ S : Set (ι → K), S.Finite → S ⊆ X → (∃ x ∈ S, f.eval x ∉ Z) →
      ∃ y ∈ f.eval '' S, y ∉ Z ∧
        {x ∈ S | f.eval x ∉ Z}.ncard ≤ (f.eval '' S \ Z).ncard * (fib S f y).ncard) := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  obtain ⟨hFib, -, -, -, -, -, -, -, -, -, -, -⟩ := hT
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    push Not at h
    have hsub : zcl (f.eval '' X) ⊆ Z :=
      zcl_subset_of_subset hZ (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)
    have := (vdim_mono hsub).trans_lt hZe
    rw [he] at this
    exact lt_irrefl _ this
  · intro x hx hxZ
    refine ⟨⟨x, hx, rfl⟩, fun C hC => ?_⟩
    have h1 := hFib K ι κ X f hX x hx C hC
    rw [hdX, he] at h1
    have h2 : vdim (fib X f (f.eval x)) + e ≤ dX := by
      by_contra h
      exact hxZ (hZf x hx (not_le.1 h))
    have h3 : vdim C + e ≤ dX := (add_le_add_left (vdim_mono hC.2.1) _).trans h2
    exact le_antisymm h3 h1
  · intro S hS hSX hSZ
    set s := hS.toFinset with hs
    set s' := s.filter (fun x => f.eval x ∉ Z) with hs'
    set t := s'.image f.eval with ht
    have hS' : ({x ∈ S | f.eval x ∉ Z} : Set (ι → K)) = s' := by
      ext x; simp [hs', hs]
    have hT' : (f.eval '' S \ Z) = (t : Set (κ → K)) := by
      ext y
      rw [Set.mem_sdiff, Finset.mem_coe, ht, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩; exact ⟨x, by simp [hs', hs, hx, hy], rfl⟩
      · rintro ⟨x, hx, rfl⟩
        simp only [hs', hs, Finset.mem_filter, Set.Finite.mem_toFinset] at hx
        exact ⟨⟨x, hx.1, rfl⟩, hx.2⟩
    have htne : t.Nonempty := by
      obtain ⟨x, hx, hxZ⟩ := hSZ
      exact ⟨f.eval x, Finset.mem_image.2 ⟨x, by simp [hs', hs, hx, hxZ], rfl⟩⟩
    obtain ⟨y, hyt, hymax⟩ := Finset.exists_max_image t (fun y => (fib S f y).ncard) htne
    have hyt' : y ∈ f.eval '' S \ Z := by rw [hT']; exact hyt
    refine ⟨y, hyt'.1, hyt'.2, ?_⟩
    rw [hS', hT', Set.ncard_coe_finset, Set.ncard_coe_finset, mul_comm]
    refine Finset.card_le_mul_card_image s' _ fun b hb => ?_
    refine le_trans ?_ (hymax b hb)
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun x hx => ?_) (hS.subset (fun x hx => hx.1))
    rw [Finset.mem_coe, Finset.mem_filter, hs', Finset.mem_filter, hs,
      Set.Finite.mem_toFinset] at hx
    exact ⟨hx.1.1, hx.2⟩

end BDH
