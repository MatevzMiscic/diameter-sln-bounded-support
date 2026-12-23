import DiameterSLn.External.BajpaiDona.Semisimple
import DiameterSLn.External.BajpaiDona.Varieties
import DiameterSLn.External.BajpaiDona.TupleEst

/-!
# Bajpai–Dona, type A: tori in `Γ_Λ` (LP 7.2–7.7)

`k` algebraically closed (any characteristic), `SL = SL_N(k)`, `N = |n| ≥ 2`, `Γ ≤ SL` finite with
`AdIrred Γ`, `q = qOf n Γ`. The inputs D3 and R2 are hypotheses of every theorem below:

* `hD3 : TorD3Hyp k n Γ` (D3 for tuples, verbatim; discharged by
  `card_centralizer_ge hn Γ hΓ` of `CentLower.lean`, which this file does not import);
* `hq : (N! + 2) · C_* · C_tup < q` (R2).

## Main results

* `exists_sep_tuple` (greedy refinement): a tuple `x⃗ ∈ (Λ ∪ {1})^r`, `1 ≤ r ≤ N - 1`, with the
  same joint-eigenspace partition as `Λ`, hence `C(x⃗) = C(Λ)` (used to feed D3).
* **L7.2, tuple version** `card_nonRegSS_centralizer_lt`:
  `(N! + 2) · #{g ∈ Γ_Λ : g not rss} < |Γ_Λ|`.
* **L7.2, torus version** `card_nonRegSS_torus_lt` (`Θ = Γ ∩ C(γ)`, `γ` rss): the tuple version
  for `Λ = Θ`, since `Γ_Θ = Θ` (`centralizer_eq_of_isToric`).
* **L7.3** `IsMaxToric.spec`: `Λ ⊆ Θ` and `Θ = Γ ∩ C(γ) = Γ_Λ ∩ C(γ)` for some rss `γ ∈ Θ`;
  `isMaxToric_inf_centralizer` (`Γ_Λ ∩ C(γ)` is maximal toric for rss `γ ∈ Γ_Λ`),
  `IsMaxToric.eq_inf_centralizer` (uniqueness of the maximal toric subgroup through `γ`).
* **L7.4 / Cor 7.7** `sum_card_torFinset`, `sum_inv_relIndex_torFinset`.
-/

open Matrix BDH MvPolynomial

set_option linter.unusedSectionVars false

namespace Cited.BajpaiDona

section Toric

variable {K : Type} [Field K] {n : Type} [Fintype n] [DecidableEq n]

local notation "SL" => Matrix.SpecialLinearGroup n K

/-- Elements of a torus `c T c⁻¹` are semisimple. -/
theorem isSemisimple_of_mem_torusSub {c : (Matrix n n K)ˣ} {x : SL} (hx : x ∈ torusSub c) :
    Module.End.IsSemisimple (toLin' x.val) := by
  classical
  set d : n → K := (conjM c x.val).diag
  let P : Polynomial K := ∏ v ∈ Finset.univ.image d, (Polynomial.X - Polynomial.C v)
  have hP : P.Separable := Polynomial.separable_prod_X_sub_C_iff'.2 (fun _ _ _ _ h => h)
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hP.squarefree ?_
  have e1 : toLin' x.val = toLinAlgEquiv' x.val := rfl
  rw [e1, Polynomial.aeval_algHom_apply]
  have hxd : x.val = c.val * diagonal d * c⁻¹.val := (mem_torusSub_iff' c x).1 hx
  have hconj : ∀ Q : Polynomial K, Polynomial.aeval (c.val * diagonal d * c⁻¹.val) Q =
      c.val * Polynomial.aeval (diagonal d) Q * c⁻¹.val := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, Matrix.mul_add, Matrix.add_mul]
    | monomial m a =>
      have hm : (c.val * diagonal d * c⁻¹.val) ^ m = c.val * (diagonal d) ^ m * c⁻¹.val := by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, ih, pow_succ]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc c⁻¹.val c.val, Units.inv_mul, Matrix.one_mul]
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, hm,
        Algebra.algebraMap_eq_smul_one]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_assoc]
  have hD : Polynomial.aeval (diagonal d) P = 0 := by
    have : ∀ Q : Polynomial K, Polynomial.aeval (diagonal d) Q =
        diagonal (fun i => Q.eval (d i)) := by
      intro Q
      induction Q using Polynomial.induction_on' with
      | add p q hp hq => simp [hp, hq]
      | monomial m a =>
        simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial, diagonal_pow,
          Algebra.algebraMap_eq_smul_one, smul_mul, one_mul, ← diagonal_smul]
        rfl
    rw [this]
    ext i j
    simp only [diagonal_apply, Matrix.zero_apply]
    split_ifs
    · simp only [P, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_image_of_mem d (Finset.mem_univ i))
        (by simp)
    · rfl
  have h0 : Polynomial.aeval x.val P = 0 := by
    rw [hxd, hconj, hD]; simp
  rw [h0, map_zero]

/-- **Toric sets** (L7, conventions): pairwise commuting semisimple elements. -/
def IsToric (S : Set SL) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, x * y = y * x) ∧ ∀ x ∈ S, Module.End.IsSemisimple (toLin' x.val)

theorem IsToric.mono {S S' : Set SL} (h : IsToric S) (hS' : S' ⊆ S) : IsToric S' :=
  ⟨fun x hx y hy => h.1 x (hS' hx) y (hS' hy), fun x hx => h.2 x (hS' hx)⟩

/-- A subset of a torus `c T c⁻¹` is toric. -/
theorem isToric_of_subset_torusSub {c : (Matrix n n K)ˣ} {S : Set SL} (h : S ⊆ torusSub c) :
    IsToric S :=
  ⟨fun _ hx _ hy => torusSub_commute (h hx) (h hy),
    fun _ hx => isSemisimple_of_mem_torusSub (h hx)⟩

/-- Over an algebraically closed field, a set is toric iff it lies in a torus `c T c⁻¹`. -/
theorem isToric_iff [IsAlgClosed K] {S : Set SL} :
    IsToric S ↔ ∃ c : (Matrix n n K)ˣ, S ⊆ torusSub c :=
  ⟨fun h => exists_torusSub_of_commute h.1 h.2, fun ⟨_, hc⟩ => isToric_of_subset_torusSub hc⟩

/-- `p'`-form: pairwise commuting elements with `x ^ m = 1`, `(m : K) ≠ 0`, form a toric set. -/
theorem isToric_of_pow {S : Set SL} (hcomm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x)
    (hpow : ∀ x ∈ S, ∃ m : ℕ, (m : K) ≠ 0 ∧ x ^ m = 1) : IsToric S :=
  ⟨hcomm, fun x hx => by
    obtain ⟨m, hm, hxm⟩ := hpow x hx
    exact isSemisimple_of_pow_eq_one hm
      (by simpa using congrArg (fun y : SL => (y : Matrix n n K)) hxm)⟩

/-- The union of two toric sets that commute elementwise is toric. -/
theorem IsToric.union {S S' : Set SL} (h : IsToric S) (h' : IsToric S')
    (hc : ∀ x ∈ S, ∀ y ∈ S', x * y = y * x) : IsToric (S ∪ S') := by
  refine ⟨?_, fun x hx => hx.elim (h.2 x) (h'.2 x)⟩
  rintro x (hx | hx) y (hy | hy)
  · exact h.1 x hx y hy
  · exact hc x hx y hy
  · exact (hc y hy x hx).symm
  · exact h'.1 x hx y hy

end Toric

/-! ### A separating tuple of length `≤ N - 1` -/

section Greedy

variable {ι n K : Type} [Fintype n]

open Classical in
/-- The number of classes of the partition of `n` cut out by the colourings `f (g s)`. -/
noncomputable def nCls (f : ι → n → K) {r : ℕ} (g : Fin r → ι) : ℕ :=
  (Finset.univ.image fun i : n => fun s => f (g s) i).card

theorem nCls_le (f : ι → n → K) {r : ℕ} (g : Fin r → ι) : nCls f g ≤ Fintype.card n := by
  classical
  unfold nCls
  exact Finset.card_image_le.trans (by simp)

theorem one_le_nCls [Nonempty n] (f : ι → n → K) {r : ℕ} (g : Fin r → ι) : 1 ≤ nCls f g := by
  classical
  unfold nCls
  exact Finset.card_pos.2 (Finset.univ_nonempty.image _)

theorem nCls_cons_gt (f : ι → n → K) {r : ℕ} (g : Fin r → ι) (a : ι) {i j : n}
    (hij : ∀ s, f (g s) i = f (g s) j) (ha : f a i ≠ f a j) :
    nCls f g < nCls f (Fin.cons a g : Fin (r + 1) → ι) := by
  classical
  unfold nCls
  set A := Finset.univ.image fun i : n => fun s => f ((Fin.cons a g : Fin (r + 1) → ι) s) i
  let res : (Fin (r + 1) → K) → (Fin r → K) := fun v s => v s.succ
  have hA : (Finset.univ.image fun i : n => fun s => f (g s) i) = A.image res := by
    rw [Finset.image_image]
    congr 1
  rw [hA]
  refine lt_of_le_of_ne (Finset.card_image_le) fun h => ?_
  have hinj := Finset.card_image_iff.1 h
  have hi : (fun s => f ((Fin.cons a g : Fin (r + 1) → ι) s) i) ∈ A :=
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hj : (fun s => f ((Fin.cons a g : Fin (r + 1) → ι) s) j) ∈ A :=
    Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have := hinj hi hj (funext fun s => by simpa [res] using hij s)
  exact ha (by simpa using congrFun this 0)

/-- **Greedy refinement.** Given colourings `f a : n → K` (`a : ι`) and `a₀` with constant
colouring, there are `1 ≤ r ≤ N - 1` and `g : Fin r → ι` cutting out the same partition of `n`
as the whole family. -/
theorem exists_sep_tuple (hn : 2 ≤ Fintype.card n) (f : ι → n → K) (a₀ : ι)
    (ha₀ : ∀ i j, f a₀ i = f a₀ j) :
    ∃ r, 1 ≤ r ∧ r ≤ Fintype.card n - 1 ∧ ∃ g : Fin r → ι,
      ∀ i j, (∀ s, f (g s) i = f (g s) j) ↔ ∀ a, f a i = f a j := by
  have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  have key : ∀ m : ℕ, ∃ r, ∃ g : Fin r → ι, r + 1 ≤ nCls f g ∧
      (m ≤ nCls f g ∨ ∀ i j, (∀ s, f (g s) i = f (g s) j) → ∀ a, f a i = f a j) := by
    intro m
    induction m with
    | zero => exact ⟨0, Fin.elim0, one_le_nCls f _, Or.inl (Nat.zero_le _)⟩
    | succ m ih =>
      obtain ⟨r, g, hr, hm | hsep⟩ := ih
      · by_cases hsep : ∀ i j, (∀ s, f (g s) i = f (g s) j) → ∀ a, f a i = f a j
        · exact ⟨r, g, hr, Or.inr hsep⟩
        · push Not at hsep
          obtain ⟨i, j, hij, a, ha⟩ := hsep
          have hlt := nCls_cons_gt f g a hij ha
          exact ⟨r + 1, Fin.cons a g, by omega, Or.inl (by omega)⟩
      · exact ⟨r, g, hr, Or.inr hsep⟩
  obtain ⟨r, g, hr, hm | hsep⟩ := key (Fintype.card n + 1)
  · exact absurd (nCls_le f g) (by omega)
  have hrN : r ≤ Fintype.card n - 1 := by have := nCls_le f g; omega
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · refine ⟨1, le_rfl, by omega, fun _ => a₀, fun i j => ⟨fun _ => ?_, fun _ _ => ha₀ i j⟩⟩
    exact hsep i j fun s => s.elim0
  · exact ⟨r, hr0, hrN, g, fun i j => ⟨hsep i j, fun h s => h _⟩⟩

end Greedy

/-! ### L7.2 -/

section L72

variable {k : Type} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n]

local notation "SL" => Matrix.SpecialLinearGroup n k

variable (k n) in
/-- **The input D3** (lower bound for centralisers of tuples), taken as a hypothesis here. It is
`card_centralizer_ge hn Γ hΓ` of `CentLower.lean` (for `N ≥ 2`, `Γ` finite with `AdIrred`). -/
def TorD3Hyp (Γ : Subgroup SL) : Prop :=
  ∀ {r : ℕ}, 1 ≤ r → r ≤ Fintype.card n - 1 → ∀ (xs : Fin r → SpecialLinearGroup n k),
    (∀ i, xs i ∈ Γ) → ∀ d : ℕ,
      (d : WithBot ℕ∞) ≤ vdim (centVar n k (fun i => ((xs i : SpecialLinearGroup n k) :
        Matrix n n k))) →
      qOf n Γ ^ d ≤ (CtupN (Fintype.card n) : ℝ) *
        Nat.card ↥(Γ ⊓ Subgroup.centralizer (Set.range xs))

theorem eigPat_eq_iff {ι : Type} (c : (Matrix n n k)ˣ) (l : ι → Matrix n n k) (i j : n) :
    eigPat c l i = eigPat c l j ↔ ∀ a, conjM c (l a) i i = conjM c (l a) j j :=
  funext_iff

/-- **L7.2 (LP 7.2), tuple version.** Let `Γ ≤ SL_N(k)` be finite with `AdIrred`, assume D3 and
R2 (`(N! + 2) C_* C_tup < q`). For every toric `Λ ⊆ Γ` (including `Λ = ∅`), the non-regular-
semisimple elements of `Γ_Λ = Γ ∩ C(Λ)` number fewer than `|Γ_Λ| / (N! + 2)`. -/
theorem card_nonRegSS_centralizer_lt (hn : 2 ≤ Fintype.card n) (Γ : Subgroup SL) [Finite Γ]
    (hΓ : AdIrred (Γ : Set SL)) (hD3 : TorD3Hyp k n Γ)
    (hq : (((Fintype.card n).factorial + 2 : ℕ) : ℝ) * Cstar (Fintype.card n) *
      CtupN (Fintype.card n) < qOf n Γ)
    {Λ : Set SL} (hΛΓ : Λ ⊆ Γ) (hΛ : IsToric Λ) :
    ((Fintype.card n).factorial + 2) *
        {g : SL | g ∈ Γ ⊓ Subgroup.centralizer Λ ∧ ¬ IsRegSS g.val}.ncard <
      Nat.card ↥(Γ ⊓ Subgroup.centralizer Λ) := by
  classical
  have hne : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨c, hc⟩ := isToric_iff.1 hΛ
  let e : Option Λ → SL := fun a => a.elim 1 Subtype.val
  have he_tor : ∀ a, e a ∈ torusSub c := fun a => by
    cases a with
    | none => exact (torusSub c).one_mem
    | some a => exact hc a.2
  have he_Γ : ∀ a, e a ∈ Γ := fun a => by
    cases a with
    | none => exact Γ.one_mem
    | some a => exact hΛΓ a.2
  let f : Option Λ → n → k := fun a i => conjM c (e a).val i i
  have ha₀ : ∀ i j, f none i = f none j := fun i j => by
    change conjM c (1 : Matrix n n k) i i = conjM c (1 : Matrix n n k) j j
    rw [conjM_one, one_apply_eq, one_apply_eq]
  obtain ⟨r, hr1, hr, g, hsep⟩ := exists_sep_tuple hn f none ha₀
  let xs : Fin r → SL := fun s => e (g s)
  set blkΛ := eigPat c fun a : Λ => a.1.val with hblkΛ
  set blkX := eigPat c fun s => (xs s).val with hblkX
  have hpat : ∀ i j, blkX i = blkX j ↔ blkΛ i = blkΛ j := by
    intro i j
    rw [eigPat_eq_iff, eigPat_eq_iff]
    refine (hsep i j).trans ⟨fun h a => h (some a), fun h a => ?_⟩
    cases a with
    | none => exact ha₀ i j
    | some a => exact h a
  have hrange : Set.range xs ⊆ torusSub c := by
    rintro _ ⟨s, rfl⟩; exact he_tor _
  have hCx : Subgroup.centralizer (Set.range xs) = Subgroup.centralizer Λ := by
    rw [centralizer_eq_blockSub hrange, centralizer_eq_blockSub hc]
    refine blockSub_congr (fun i j => ?_) c
    rw [← hpat i j, eigPat_eq_iff, eigPat_eq_iff]
    constructor
    · intro h s; exact h ⟨xs s, s, rfl⟩
    · rintro h ⟨_, s, rfl⟩; exact h s
  -- the centraliser variety of the tuple is the block group of `Λ`
  have hl : ∀ s, (conjM c (xs s).val).IsDiag := fun s =>
    (mem_torusSub_iff c (xs s)).1 (he_tor _)
  have hcent : centVar n k (fun s => ((xs s : SL) : Matrix n n k)) = blockGroup blkX c.val := by
    rw [← centralizerVar_eq_blockGroup c hl]
    ext x
    simp only [centVar, Set.mem_ofPred_eq]
    exact and_congr Iff.rfl (forall_congr' fun s => eq_comm)
  set E := Fintype.card (BlkPos blkΛ) with hEdef
  have hEX : Fintype.card (BlkPos blkX) = E :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun p => hpat p.1 p.2)
  have hNE : Fintype.card n ≤ E := Fintype.card_le_of_injective
    (fun i : n => (⟨(i, i), rfl⟩ : BlkPos blkΛ)) fun i j h => by
      simpa using congrArg (fun p : BlkPos blkΛ => p.1.1) h
  have hEN : E ≤ Fintype.card n ^ 2 := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_prod, sq]
  have hc' : IsUnit (c.val).det := isUnit_det_units c
  have hdimX : vdim (centVar n k (fun s => ((xs s : SL) : Matrix n n k))) =
      ((E - 1 : ℕ) : WithBot ℕ∞) := by
    rw [hcent, vdim_blockGroup blkX hc', hEX]
  -- D3
  have hD := hD3 hr1 hr xs (fun s => he_Γ _) (E - 1) hdimX.ge
  rw [hCx] at hD
  -- D1
  set X := blockNonRSSVar blkΛ c.val
  have hX := ncard_ptsIn_le_Cstar hn Γ hΓ (isZariskiClosed_blockNonRSSVar blkΛ c.val)
    (blockNonRSSVar_subset_SLvar blkΛ c.val) (d := E - 1 - 1)
    (vdim_blockNonRSSVar_le' blkΛ hc')
    (by unfold slDim; omega) (varietyDegree_blockNonRSSVar_le_Dstar blkΛ (by omega) c.val)
  have hsub : {g : SL | g ∈ Γ ⊓ Subgroup.centralizer Λ ∧ ¬ IsRegSS g.val} ⊆
      ptsIn k (Γ : Set SL) X := by
    rintro g ⟨hg, hrss⟩
    refine ⟨hg.1, ?_⟩
    have hgb : g ∈ blockSub blkΛ c := by
      rw [← centralizer_eq_blockSub hc]; exact hg.2
    simp only [slPt, slMap_self_apply]
    exact ⟨(mem_blockSub_iff_matPt blkΛ c g).1 hgb, by rwa [toMat_matPt]⟩
  have hfin : (ptsIn k (Γ : Set SL) X).Finite :=
    (Set.toFinite (Γ : Set SL)).subset fun g hg => hg.1
  have hB := Set.ncard_le_ncard hsub hfin
  -- arithmetic
  set q := qOf n Γ
  set B := {g : SL | g ∈ Γ ⊓ Subgroup.centralizer Λ ∧ ¬ IsRegSS g.val}.ncard
  set A := Nat.card ↥(Γ ⊓ Subgroup.centralizer Λ)
  set F := (Fintype.card n).factorial
  have hC1 : (1 : ℝ) ≤ Cstar (Fintype.card n) := by exact_mod_cast one_le_Cstar hn
  have hCt : (Cstar (Fintype.card n) : ℝ) ≤ CtupN (Fintype.card n) := by
    exact_mod_cast Cstar_le_CtupN _
  have hq0 : 0 < q := lt_of_le_of_lt (by positivity) hq
  have hpow : q ^ (E - 1) = q ^ (E - 1 - 1) * q := by
    rw [← pow_succ]; congr 1; omega
  have hp0 : 0 < q ^ (E - 1 - 1) := pow_pos hq0 _
  have hBr : (B : ℝ) ≤ Cstar (Fintype.card n) * q ^ (E - 1 - 1) :=
    (Nat.cast_le.2 hB).trans hX
  have key : ((F + 2 : ℕ) : ℝ) * B * CtupN (Fintype.card n) <
      CtupN (Fintype.card n) * A := by
    calc ((F + 2 : ℕ) : ℝ) * B * CtupN (Fintype.card n)
        ≤ ((F + 2 : ℕ) : ℝ) * (Cstar (Fintype.card n) * q ^ (E - 1 - 1)) *
            CtupN (Fintype.card n) := by gcongr
      _ = ((F + 2 : ℕ) : ℝ) * Cstar (Fintype.card n) * CtupN (Fintype.card n) *
            q ^ (E - 1 - 1) := by ring
      _ < q * q ^ (E - 1 - 1) := mul_lt_mul_of_pos_right hq hp0
      _ = q ^ (E - 1) := by rw [hpow, mul_comm]
      _ ≤ _ := hD
  have hCt0 : (0 : ℝ) < CtupN (Fintype.card n) := by linarith
  have : ((F + 2 : ℕ) : ℝ) * B < A := by
    rw [mul_comm (CtupN (Fintype.card n) : ℝ)] at key
    exact lt_of_mul_lt_mul_right key hCt0.le
  exact_mod_cast this

end L72

/-! ### Maximal toric subgroups and L7.3 -/

section L73

variable {k : Type} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n]

local notation "SL" => Matrix.SpecialLinearGroup n k

/-- `Θ` is a **maximal toric subgroup** of `H` (in the uses `H = Γ_Λ = Γ ⊓ C(Λ)`). -/
def IsMaxToric (H Θ : Subgroup SL) : Prop :=
  Θ ≤ H ∧ IsToric (Θ : Set SL) ∧
    ∀ Θ' : Subgroup SL, Θ ≤ Θ' → Θ' ≤ H → IsToric (Θ' : Set SL) → Θ' ≤ Θ

/-- A toric subgroup containing `γ` centralises `γ`. -/
theorem le_centralizer_of_isToric {Θ : Subgroup SL} (hΘ : IsToric (Θ : Set SL)) {γ : SL}
    (hγ : γ ∈ Θ) : Θ ≤ Subgroup.centralizer {γ} := fun x hx =>
  Subgroup.mem_centralizer_singleton_iff.2 (hΘ.1 x hx γ hγ)

/-- `H ∩ C(γ)` is toric for `γ` regular semisimple. -/
theorem isToric_inf_centralizer {H : Subgroup SL} {γ : SL} (hrss : IsRegSS γ.val) :
    IsToric ((H ⊓ Subgroup.centralizer {γ} : Subgroup SL) : Set SL) := by
  obtain ⟨c, -, hc, -⟩ := exists_centralizer_eq_torusSub hrss
  exact isToric_of_subset_torusSub fun x hx => hc ▸ hx.2

/-- **L7.3, the rss part.** For `γ ∈ H` regular semisimple, `H ∩ C(γ)` is a maximal toric
subgroup of `H`. -/
theorem isMaxToric_inf_centralizer {H : Subgroup SL} {γ : SL} (hγ : γ ∈ H)
    (hrss : IsRegSS γ.val) : IsMaxToric H (H ⊓ Subgroup.centralizer {γ}) := by
  refine ⟨inf_le_left, isToric_inf_centralizer hrss, fun Θ' hle hH hΘ' => ?_⟩
  have hγ' : γ ∈ Θ' := hle ⟨hγ, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩
  exact le_inf hH (le_centralizer_of_isToric hΘ' hγ')

/-- **L7.3, uniqueness.** A maximal toric subgroup of `H` containing a regular semisimple `γ` is
`H ∩ C(γ)`. -/
theorem IsMaxToric.eq_inf_centralizer {H Θ : Subgroup SL} (hΘ : IsMaxToric H Θ) {γ : SL}
    (hγ : γ ∈ Θ) (hrss : IsRegSS γ.val) : Θ = H ⊓ Subgroup.centralizer {γ} :=
  le_antisymm (le_inf hΘ.1 (le_centralizer_of_isToric hΘ.2.1 hγ))
    (hΘ.2.2 _ (le_inf hΘ.1 (le_centralizer_of_isToric hΘ.2.1 hγ)) inf_le_left
      (isToric_inf_centralizer hrss))

/-- For a toric subgroup `Θ` containing a regular semisimple `γ`: `C(Θ) = C(γ)`. -/
theorem centralizer_eq_of_isToric {Θ : Subgroup SL} (hΘ : IsToric (Θ : Set SL)) {γ : SL}
    (hγ : γ ∈ Θ) (hrss : IsRegSS γ.val) :
    Subgroup.centralizer (Θ : Set SL) = Subgroup.centralizer {γ} :=
  centralizer_eq_centralizer_singleton hγ hrss fun s hs => hΘ.1 s hs γ hγ

/-- **L7.2, torus version.** For `γ ∈ Γ` regular semisimple and `Θ = Γ ∩ C(γ)` (`= Γ ∩ T_Θ`),
under the hypotheses of the tuple version: `(N! + 2) · |Θ ∖ rss| < |Θ|`. With the hypothesis
`TorD3Hyp` (constant `C_tup` also for `r = 1`) this needs R2, not R2'. -/
theorem card_nonRegSS_torus_lt (hn : 2 ≤ Fintype.card n) (Γ : Subgroup SL) [Finite Γ]
    (hΓ : AdIrred (Γ : Set SL)) (hD3 : TorD3Hyp k n Γ)
    (hq : (((Fintype.card n).factorial + 2 : ℕ) : ℝ) * Cstar (Fintype.card n) *
      CtupN (Fintype.card n) < qOf n Γ)
    {γ : SL} (hγ : γ ∈ Γ) (hrss : IsRegSS γ.val) :
    ((Fintype.card n).factorial + 2) *
        {g : SL | g ∈ Γ ⊓ Subgroup.centralizer {γ} ∧ ¬ IsRegSS g.val}.ncard <
      Nat.card ↥(Γ ⊓ Subgroup.centralizer {γ}) := by
  have hT := isToric_inf_centralizer (H := Γ) hrss
  have hγΘ : γ ∈ Γ ⊓ Subgroup.centralizer {γ} :=
    ⟨hγ, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩
  have h := card_nonRegSS_centralizer_lt hn Γ hΓ hD3 hq (fun x hx => hx.1) hT
  rwa [centralizer_eq_of_isToric hT hγΘ hrss] at h

/-- **L7.3 (LP 7.3).** Let `Λ ⊆ Γ` be toric and `Θ` a maximal toric subgroup of
`Γ_Λ = Γ ∩ C(Λ)`. Then `Λ ⊆ Θ`, and there is a regular semisimple `γ ∈ Θ` with
`Θ = Γ ∩ C(γ) = Γ_Λ ∩ C(γ)`. In particular `Θ` is maximal toric in `Γ`, and it is the unique
maximal toric subgroup of `Γ_Λ` containing `γ` (`IsMaxToric.eq_inf_centralizer`). -/
theorem IsMaxToric.spec (hn : 2 ≤ Fintype.card n) (Γ : Subgroup SL) [Finite Γ]
    (hΓ : AdIrred (Γ : Set SL)) (hD3 : TorD3Hyp k n Γ)
    (hq : (((Fintype.card n).factorial + 2 : ℕ) : ℝ) * Cstar (Fintype.card n) *
      CtupN (Fintype.card n) < qOf n Γ)
    {Λ : Set SL} (hΛΓ : Λ ⊆ Γ) (hΛ : IsToric Λ) {Θ : Subgroup SL}
    (hΘ : IsMaxToric (Γ ⊓ Subgroup.centralizer Λ) Θ) :
    Λ ⊆ Θ ∧ ∃ γ ∈ Θ, IsRegSS γ.val ∧ Θ = Γ ⊓ Subgroup.centralizer {γ} ∧
      Θ = Γ ⊓ Subgroup.centralizer Λ ⊓ Subgroup.centralizer {γ} := by
  set G := Γ ⊓ Subgroup.centralizer Λ
  have hcomm : ∀ x ∈ Λ, ∀ y ∈ (Θ : Set SL), x * y = y * x := fun x hx y hy =>
    Subgroup.mem_centralizer_iff.1 (hΘ.1 hy).2 x hx
  have hS := hΛ.union hΘ.2.1 hcomm
  have hSΓ : Λ ∪ (Θ : Set SL) ⊆ Γ := Set.union_subset hΛΓ fun x hx => (hΘ.1 hx).1
  have h72 := card_nonRegSS_centralizer_lt hn Γ hΓ hD3 hq hSΓ hS
  -- a regular semisimple element of `Γ ∩ C(Λ ∪ Θ)`
  obtain ⟨γ, hγ, hrss⟩ : ∃ γ ∈ Γ ⊓ Subgroup.centralizer (Λ ∪ (Θ : Set SL)), IsRegSS γ.val := by
    by_contra hno
    push Not at hno
    have he : {g : SL | g ∈ Γ ⊓ Subgroup.centralizer (Λ ∪ (Θ : Set SL)) ∧ ¬ IsRegSS g.val} =
        ((Γ ⊓ Subgroup.centralizer (Λ ∪ (Θ : Set SL)) : Subgroup SL) : Set SL) := by
      ext g; exact ⟨fun h => h.1, fun h => ⟨h, hno g h⟩⟩
    rw [he, ← Nat.card_coe_set_eq] at h72
    exact absurd h72 (not_lt.2 (Nat.le_mul_of_pos_left _ (by omega)))
  have hγG : γ ∈ G := ⟨hγ.1, Subgroup.centralizer_le Set.subset_union_left hγ.2⟩
  have hγc : ∀ x ∈ Λ ∪ (Θ : Set SL), x * γ = γ * x := fun x hx =>
    Subgroup.mem_centralizer_iff.1 hγ.2 x hx
  have hΘ' := isMaxToric_inf_centralizer hγG hrss
  have hle : Θ ≤ G ⊓ Subgroup.centralizer {γ} := fun x hx =>
    ⟨hΘ.1 hx, Subgroup.mem_centralizer_singleton_iff.2 (hγc x (Or.inr hx))⟩
  have hEq : Θ = G ⊓ Subgroup.centralizer {γ} := le_antisymm hle (hΘ.2.2 _ hle hΘ'.1 hΘ'.2.1)
  obtain ⟨c, -, hc, -⟩ := exists_centralizer_eq_torusSub hrss
  have hΛc : Λ ⊆ Subgroup.centralizer {γ} := fun x hx =>
    Subgroup.mem_centralizer_singleton_iff.2 (hγc x (Or.inl hx))
  refine ⟨fun x hx => ?_, γ, hEq ▸ ⟨hγG, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩, hrss,
    ?_, hEq⟩
  · rw [hEq]
    exact ⟨⟨hΛΓ hx, Subgroup.mem_centralizer_iff.2 fun y hy => hΛ.1 y hy x hx⟩, hΛc hx⟩
  · rw [hEq]
    refine le_antisymm (inf_le_inf_right _ inf_le_left) fun x hx => ⟨⟨hx.1, ?_⟩, hx.2⟩
    refine Subgroup.mem_centralizer_iff.2 fun y hy => ?_
    have hy' : y ∈ torusSub c := hc ▸ hΛc hy
    have hx' : x ∈ torusSub c := hc ▸ hx.2
    exact torusSub_commute hy' hx'

/-- **For L7.5.** Under the hypotheses of L7.3, for `s ∈ Γ` with `Λ ∪ {s}` toric: the maximal
toric subgroups of `Γ_{Λ ∪ {s}}` are exactly the maximal toric subgroups of `Γ_Λ` containing `s`. -/
theorem isMaxToric_insert_iff (hn : 2 ≤ Fintype.card n) (Γ : Subgroup SL) [Finite Γ]
    (hΓ : AdIrred (Γ : Set SL)) (hD3 : TorD3Hyp k n Γ)
    (hq : (((Fintype.card n).factorial + 2 : ℕ) : ℝ) * Cstar (Fintype.card n) *
      CtupN (Fintype.card n) < qOf n Γ)
    {Λ : Set SL} (hΛΓ : Λ ⊆ Γ) {s : SL} (hs : s ∈ Γ) (hΛs : IsToric (insert s Λ))
    (Θ : Subgroup SL) :
    IsMaxToric (Γ ⊓ Subgroup.centralizer (insert s Λ)) Θ ↔
      IsMaxToric (Γ ⊓ Subgroup.centralizer Λ) Θ ∧ s ∈ Θ := by
  have hΛ : IsToric Λ := hΛs.mono (Set.subset_insert s Λ)
  have hle : Γ ⊓ Subgroup.centralizer (insert s Λ) ≤ Γ ⊓ Subgroup.centralizer Λ :=
    inf_le_inf_left _ (Subgroup.centralizer_le (Set.subset_insert s Λ))
  constructor
  · intro hΘ
    obtain ⟨hsub, γ, hγ, hrss, hΘγ, -⟩ :=
      hΘ.spec hn Γ hΓ hD3 hq (Set.insert_subset hs hΛΓ) hΛs
    refine ⟨?_, hsub (Set.mem_insert s Λ)⟩
    have hγG : γ ∈ Γ ⊓ Subgroup.centralizer Λ := hle (hΘ.1 hγ)
    have heq : Θ = Γ ⊓ Subgroup.centralizer Λ ⊓ Subgroup.centralizer {γ} := by
      refine le_antisymm (le_inf (hΘ.1.trans hle) (le_centralizer_of_isToric hΘ.2.1 hγ)) ?_
      rw [hΘγ]; exact inf_le_inf_right _ inf_le_left
    rw [heq]; exact isMaxToric_inf_centralizer hγG hrss
  · rintro ⟨hΘ, hsΘ⟩
    obtain ⟨hsub, γ, hγ, hrss, hΘγ, -⟩ := hΘ.spec hn Γ hΓ hD3 hq hΛΓ hΛ
    have hΘle : Θ ≤ Γ ⊓ Subgroup.centralizer (insert s Λ) := fun x hx =>
      ⟨(hΘ.1 hx).1, Subgroup.mem_centralizer_iff.2 fun y hy =>
        hΘ.2.1.1 y (Set.insert_subset hsΘ hsub hy) x hx⟩
    have heq : Θ = Γ ⊓ Subgroup.centralizer (insert s Λ) ⊓ Subgroup.centralizer {γ} := by
      refine le_antisymm (le_inf hΘle (le_centralizer_of_isToric hΘ.2.1 hγ)) ?_
      rw [hΘγ]; exact inf_le_inf_right _ inf_le_left
    rw [heq]; exact isMaxToric_inf_centralizer (hΘle hγ) hrss

/-- **For L7.5.** Elements of `Γ` central in `G_Λ = C(Λ)` lie in every maximal toric subgroup of
`Γ_Λ` (`Γ_Λ ∩ Z(G_Λ) ⊆ Θ`). -/
theorem IsMaxToric.mem_of_mem_centralizer (hn : 2 ≤ Fintype.card n) (Γ : Subgroup SL) [Finite Γ]
    (hΓ : AdIrred (Γ : Set SL)) (hD3 : TorD3Hyp k n Γ)
    (hq : (((Fintype.card n).factorial + 2 : ℕ) : ℝ) * Cstar (Fintype.card n) *
      CtupN (Fintype.card n) < qOf n Γ)
    {Λ : Set SL} (hΛΓ : Λ ⊆ Γ) (hΛ : IsToric Λ) {Θ : Subgroup SL}
    (hΘ : IsMaxToric (Γ ⊓ Subgroup.centralizer Λ) Θ) {z : SL} (hzΓ : z ∈ Γ)
    (hz : z ∈ Subgroup.centralizer (Subgroup.centralizer Λ : Set SL)) : z ∈ Θ := by
  obtain ⟨-, γ, hγ, -, hΘγ, -⟩ := hΘ.spec hn Γ hΓ hD3 hq hΛΓ hΛ
  rw [hΘγ]
  exact ⟨hzΓ, Subgroup.mem_centralizer_singleton_iff.2
    (Subgroup.mem_centralizer_iff.1 hz γ (hΘ.1 hγ).2).symm⟩

end L73

/-! ### Finite-group lemmas: conjugation of subgroups, orbit sums -/

section FinGroup

theorem card_mul_relIndex_of_le {G : Type*} [Group G] {H K : Subgroup G} (h : H ≤ K) :
    Nat.card H * H.relIndex K = Nat.card K := by
  rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv]
  exact (H.subgroupOf K).card_mul_index

open Classical in
/-- If every orbit-sum over `T` is divisible by `m`, so is the sum over `T`. -/
theorem dvd_sum_of_dvd_orbit_sums {A X : Type*} [Group A] [MulAction A X] (F : X → ℕ) (m : ℕ) :
    ∀ T : Finset X, (∀ x ∈ T, m ∣ ∑ y ∈ T.filter (· ∈ MulAction.orbit A x), F y) →
      m ∣ ∑ x ∈ T, F x := by
  classical
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
  intro h
  rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  rw [← Finset.sum_filter_add_sum_filter_not T (· ∈ MulAction.orbit A x)]
  refine dvd_add (h x hx) (ih _ ?_ fun y hy => ?_)
  · refine Finset.filter_ssubset.2 ⟨x, hx, by simp⟩
  · rw [Finset.mem_filter] at hy
    have he : (T.filter (· ∉ MulAction.orbit A x)).filter (· ∈ MulAction.orbit A y) =
        T.filter (· ∈ MulAction.orbit A y) := by
      rw [Finset.filter_filter]
      refine Finset.filter_congr fun z _ => ⟨fun h => h.2, fun hz => ⟨fun hzx => hy.2 ?_, hz⟩⟩
      have h1 := MulAction.orbit_eq_iff.2 hzx
      have h2 := MulAction.orbit_eq_iff.2 hz
      exact MulAction.orbit_eq_iff.1 (h2.symm.trans h1)
    rw [he]
    exact h y hy.1

variable {G : Type*} [Group G]

/-- The conjugate `g Θ g⁻¹` of a subgroup. -/
def conjSub (g : G) (Θ : Subgroup G) : Subgroup G := Θ.map (MulAut.conj g).toMonoidHom

theorem mem_conjSub {g x : G} {Θ : Subgroup G} : x ∈ conjSub g Θ ↔ g⁻¹ * x * g ∈ Θ := by
  rw [conjSub, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]

theorem card_conjSub (g : G) (Θ : Subgroup G) : Nat.card (conjSub g Θ) = Nat.card Θ :=
  Subgroup.card_map_of_injective (MulAut.conj g).injective

/-- Conjugation action of `G` on its subgroups (local; not an instance). -/
@[instance_reducible]
def conjSubAction : MulAction G (Subgroup G) where
  smul := conjSub
  one_smul Θ := by
    ext x; change x ∈ conjSub 1 Θ ↔ _; rw [mem_conjSub]; simp
  mul_smul g h Θ := by
    ext x; change x ∈ conjSub (g * h) Θ ↔ x ∈ conjSub g (conjSub h Θ)
    rw [mem_conjSub, mem_conjSub, mem_conjSub]; simp [mul_assoc]

theorem conjSub_eq_self_iff {g : G} {Θ : Subgroup G} :
    conjSub g Θ = Θ ↔ g ∈ Subgroup.normalizer (Θ : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  constructor
  · intro h y
    have := mem_conjSub (g := g) (x := g * y * g⁻¹) (Θ := Θ)
    rw [h] at this
    rw [this]
    simp [mul_assoc]
  · intro h
    ext x
    rw [mem_conjSub, h (g⁻¹ * x * g)]
    simp [mul_assoc]

end FinGroup

/-! ### L7.4 and Corollary 7.7 -/

section L74

variable {k : Type} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n]

local notation "SL" => Matrix.SpecialLinearGroup n k

/-- **`Tor_Λ`**: the maximal toric subgroups of `Γ_Λ = Γ ∩ C(Λ)`. -/
def torSet (Γ : Subgroup SL) (Λ : Set SL) : Set (Subgroup SL) :=
  {Θ | IsMaxToric (Γ ⊓ Subgroup.centralizer Λ) Θ}

theorem torSet_finite (Γ : Subgroup SL) [Finite Γ] (Λ : Set SL) : (torSet Γ Λ).Finite := by
  refine Set.Finite.of_finite_image (f := fun Θ : Subgroup SL => (Θ : Set SL)) ?_
    (SetLike.coe_injective.injOn)
  refine (Set.toFinite (Γ : Set SL)).finite_subsets.subset ?_
  rintro _ ⟨Θ, hΘ, rfl⟩ x hx
  exact (hΘ.1 hx).1

/-- **`Tor_Λ`** as a `Finset` (for `Γ` finite). -/
noncomputable def torFinset (Γ : Subgroup SL) [Finite Γ] (Λ : Set SL) : Finset (Subgroup SL) :=
  (torSet_finite Γ Λ).toFinset

theorem mem_torFinset {Γ : Subgroup SL} [Finite Γ] {Λ : Set SL} {Θ : Subgroup SL} :
    Θ ∈ torFinset Γ Λ ↔ IsMaxToric (Γ ⊓ Subgroup.centralizer Λ) Θ :=
  Set.Finite.mem_toFinset _

theorem conjSub_inf_centralizer {H : Subgroup SL} {g γ : SL} (hg : g ∈ H) :
    conjSub g (H ⊓ Subgroup.centralizer {γ}) = H ⊓ Subgroup.centralizer {g * γ * g⁻¹} := by
  ext x
  rw [mem_conjSub, Subgroup.mem_inf, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff]
  refine and_congr ⟨fun h => ?_, fun h => H.mul_mem (H.mul_mem (H.inv_mem hg) h) hg⟩ ?_
  · have := H.mul_mem (H.mul_mem hg h) (H.inv_mem hg)
    simpa [mul_assoc] using this
  · constructor
    · intro h
      calc x * (g * γ * g⁻¹) = g * ((g⁻¹ * x * g) * γ) * g⁻¹ := by group
        _ = g * (γ * (g⁻¹ * x * g)) * g⁻¹ := by rw [h]
        _ = g * γ * g⁻¹ * x := by group
    · intro h
      calc g⁻¹ * x * g * γ = g⁻¹ * (x * (g * γ * g⁻¹)) * g := by group
        _ = g⁻¹ * (g * γ * g⁻¹ * x) * g := by rw [h]
        _ = γ * (g⁻¹ * x * g) := by group

/-- `|H| = #(rss in H) + #(non-rss in H)`. -/
theorem card_eq_rss_add_nonRSS (H : Subgroup SL) (hH : (H : Set SL).Finite) :
    Nat.card H = {g : SL | g ∈ H ∧ IsRegSS g.val}.ncard +
      {g : SL | g ∈ H ∧ ¬ IsRegSS g.val}.ncard := by
  rw [show Nat.card ↥H = (H : Set SL).ncard from Nat.card_coe_set_eq (H : Set SL)]
  exact (Set.ncard_inter_add_ncard_sdiff_eq_ncard (H : Set SL) {g : SL | IsRegSS g.val} hH).symm

/-- **Corollary 7.7 (LP 7.7).** Under the hypotheses of L7.2 (`Γ` finite, `AdIrred`, D3, R2),
for every toric `Λ ⊆ Γ`: `∑_{Θ ∈ Tor_Λ} |Θ| = |Γ_Λ|`. -/
theorem sum_card_torFinset (hn : 2 ≤ Fintype.card n) (Γ : Subgroup SL) [Finite Γ]
    (hΓ : AdIrred (Γ : Set SL)) (hD3 : TorD3Hyp k n Γ)
    (hq : (((Fintype.card n).factorial + 2 : ℕ) : ℝ) * Cstar (Fintype.card n) *
      CtupN (Fintype.card n) < qOf n Γ)
    {Λ : Set SL} (hΛΓ : Λ ⊆ Γ) (hΛ : IsToric Λ) :
    ∑ Θ ∈ torFinset Γ Λ, Nat.card Θ = Nat.card ↥(Γ ⊓ Subgroup.centralizer Λ) := by
  classical
  set G := Γ ⊓ Subgroup.centralizer Λ with hGdef
  set Tor := torFinset Γ Λ
  set F := (Fintype.card n).factorial
  have hGfin : (G : Set SL).Finite := (Set.toFinite (Γ : Set SL)).subset fun x hx => hx.1
  have : Finite G := hGfin.to_subtype
  have hTfin : ∀ Θ ∈ Tor, (Θ : Set SL).Finite := fun Θ hΘ =>
    hGfin.subset fun x hx => (mem_torFinset.1 hΘ).1 hx
  set ρ : Subgroup SL → ℕ := fun H => {g : SL | g ∈ H ∧ IsRegSS g.val}.ncard
  set β : Subgroup SL → ℕ := fun H => {g : SL | g ∈ H ∧ ¬ IsRegSS g.val}.ncard
  -- (A) the rss elements of `Γ_Λ` are partitioned by `Tor_Λ`
  have hRfin : {g : SL | g ∈ G ∧ IsRegSS g.val}.Finite := hGfin.subset fun x hx => hx.1
  have hA : ρ G = ∑ Θ ∈ Tor, ρ Θ := by
    change {g : SL | g ∈ G ∧ IsRegSS g.val}.ncard = _
    rw [Set.ncard_eq_toFinset_card _ hRfin,
      Finset.card_eq_sum_card_fiberwise (f := fun γ => G ⊓ Subgroup.centralizer {γ}) (t := Tor)
        fun γ hγ => by
          rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hγ
          rw [Finset.mem_coe]
          exact mem_torFinset.2 (isMaxToric_inf_centralizer hγ.1 hγ.2)]
    refine Finset.sum_congr rfl fun Θ hΘ => ?_
    rw [← Set.ncard_coe_finset]
    congr 1
    ext g
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hgG, hr⟩, heq⟩
      exact ⟨heq ▸ ⟨hgG, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩, hr⟩
    · rintro ⟨hgΘ, hr⟩
      exact ⟨⟨(mem_torFinset.1 hΘ).1 hgΘ, hr⟩,
        ((mem_torFinset.1 hΘ).eq_inf_centralizer hgΘ hr).symm⟩
  -- (B) the bounds of L7.2 for `Γ_Λ` and for each `Θ`
  have hGb : (F + 2) * β G < ρ G + β G := by
    rw [← card_eq_rss_add_nonRSS G hGfin]
    exact card_nonRegSS_centralizer_lt hn Γ hΓ hD3 hq hΛΓ hΛ
  have hΘb : ∀ Θ ∈ Tor, (F + 1) * β Θ ≤ ρ Θ := by
    intro Θ hΘ
    obtain ⟨-, γ, hγΘ, hrss, hΘγ, -⟩ := (mem_torFinset.1 hΘ).spec hn Γ hΓ hD3 hq hΛΓ hΛ
    have h := card_nonRegSS_torus_lt hn Γ hΓ hD3 hq ((mem_torFinset.1 hΘ).1 hγΘ).1 hrss
    rw [← hΘγ, card_eq_rss_add_nonRSS Θ (hTfin Θ hΘ)] at h
    change (F + 2) * β Θ < ρ Θ + β Θ at h
    nlinarith
  have hGb' : (F + 1) * β G ≤ ρ G := by nlinarith
  set S := ∑ Θ ∈ Tor, Nat.card Θ
  have hS : S = ∑ Θ ∈ Tor, ρ Θ + ∑ Θ ∈ Tor, β Θ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun Θ hΘ => card_eq_rss_add_nonRSS Θ (hTfin Θ hΘ)
  have hβ : (F + 1) * ∑ Θ ∈ Tor, β Θ ≤ ∑ Θ ∈ Tor, ρ Θ := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hΘb
  have hGc : Nat.card G = ρ G + β G := card_eq_rss_add_nonRSS G hGfin
  have h1 : (F + 1) * S ≤ (F + 2) * Nat.card G := by nlinarith
  have hρS : ∑ Θ ∈ Tor, ρ Θ ≤ S := by rw [hS]; exact Nat.le_add_right _ _
  have h2 : (F + 1) * Nat.card G ≤ (F + 2) * S := by
    calc (F + 1) * Nat.card G = (F + 1) * ρ G + (F + 1) * β G := by rw [hGc, mul_add]
      _ ≤ (F + 1) * ρ G + ρ G := Nat.add_le_add_left hGb' _
      _ = (F + 2) * ∑ Θ ∈ Tor, ρ Θ := by rw [← hA]; ring
      _ ≤ (F + 2) * S := Nat.mul_le_mul_left _ hρS
  -- (C) `|Γ_Λ|` divides `N! · ∑ |Θ|`: conjugation orbits on `Tor_Λ`
  have hdvd : Nat.card G ∣ F * S := by
    let _ : MulAction SL (Subgroup SL) := conjSubAction
    rw [Finset.mul_sum]
    refine dvd_sum_of_dvd_orbit_sums (A := ↥G) (fun Θ : Subgroup SL => F * Nat.card ↥Θ) _ Tor
      fun Θ hΘ => ?_
    have hΘm := mem_torFinset.1 hΘ
    obtain ⟨-, γ, hγΘ, hrss, -, hΘG⟩ := hΘm.spec hn Γ hΓ hD3 hq hΛΓ hΛ
    have hγG : γ ∈ G := hΘm.1 hγΘ
    have hsmul : ∀ g : ↥G, g • Θ = conjSub (g : SL) Θ := fun _ => rfl
    have horb : ∀ Θ' ∈ MulAction.orbit ↥G Θ, Θ' ∈ Tor ∧ Nat.card Θ' = Nat.card Θ := by
      rintro _ ⟨g, rfl⟩
      refine ⟨?_, card_conjSub (g : SL) Θ⟩
      change conjSub (g : SL) Θ ∈ Tor
      rw [hΘG, conjSub_inf_centralizer g.2]
      exact mem_torFinset.2 (isMaxToric_inf_centralizer
        (G.mul_mem (G.mul_mem g.2 hγG) (G.inv_mem g.2)) (BDH.isRegSS_conj (g : SL) hrss))
    have hsum : ∑ y ∈ Tor.filter (· ∈ MulAction.orbit ↥G Θ), F * Nat.card y =
        (MulAction.orbit ↥G Θ).ncard * (F * Nat.card Θ) := by
      rw [Finset.sum_const_nat fun y hy => by rw [(horb y (Finset.mem_filter.1 hy).2).2]]
      congr 1
      rw [← Set.ncard_coe_finset]
      congr 1
      ext y
      simp only [Finset.coe_filter, Set.mem_ofPred_eq]
      exact ⟨fun h => h.2, fun h => ⟨(horb y h).1, h⟩⟩
    rw [hsum]
    -- orbit-stabiliser
    have hstab : MulAction.stabilizer ↥G Θ =
        (G ⊓ Subgroup.normalizer (Θ : Set SL)).subgroupOf G := by
      ext g
      rw [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf, hsmul, conjSub_eq_self_iff]
      exact ⟨fun h => ⟨g.2, h⟩, fun h => h.2⟩
    have hcardstab : Nat.card (MulAction.stabilizer ↥G Θ) =
        Nat.card ↥(G ⊓ Subgroup.normalizer (Θ : Set SL)) := by
      rw [hstab]
      exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
    have hOS := (MulAction.stabilizer ↥G Θ).card_mul_index
    rw [MulAction.index_stabilizer, hcardstab] at hOS
    have hΘN : Θ ≤ G ⊓ Subgroup.normalizer (Θ : Set SL) :=
      le_inf hΘm.1 (Subgroup.le_normalizer)
    have hrel := card_mul_relIndex_of_le hΘN
    obtain ⟨w, hw⟩ := relIndex_normalizer_dvd_factorial (Γ := G) hγΘ hrss hΘG
    refine ⟨w, ?_⟩
    have hF : F = _ := hw
    rw [← hOS, ← hrel, hF]
    ring
  -- final arithmetic: `N! · S = j · |Γ_Λ|` with `j = N!`
  obtain ⟨j, hj⟩ := hdvd
  have hG0 : 0 < Nat.card G := Nat.card_pos
  have hF0 : 0 < F := Nat.factorial_pos _
  have hj1 : (F + 1) * j ≤ (F + 2) * F := by
    have : (F + 1) * (Nat.card G * j) ≤ (F + 2) * F * Nat.card G := by
      rw [← hj]; nlinarith
    have : Nat.card G * ((F + 1) * j) ≤ Nat.card G * ((F + 2) * F) := by nlinarith
    exact Nat.le_of_mul_le_mul_left this hG0
  have hj2 : (F + 1) * F ≤ (F + 2) * j := by
    have : (F + 1) * F * Nat.card G ≤ (F + 2) * (Nat.card G * j) := by
      rw [← hj]; nlinarith
    have : Nat.card G * ((F + 1) * F) ≤ Nat.card G * ((F + 2) * j) := by nlinarith
    exact Nat.le_of_mul_le_mul_left this hG0
  have hjF : j = F := by
    rcases lt_trichotomy j F with h | h | h
    · have : j + 1 ≤ F := h
      nlinarith
    · exact h
    · have : F + 1 ≤ j := h
      nlinarith
  rw [hjF, mul_comm] at hj
  exact Nat.eq_of_mul_eq_mul_right hF0 hj

/-- **L7.4 (LP 7.4)**, in the form summed over all of `Tor_Λ`:
`∑_{Θ ∈ Tor_Λ} 1 / ([Γ_Λ : N_{Γ_Λ}(Θ)] · [N_{Γ_Λ}(Θ) : Θ]) = 1`. The `Γ_Λ`-conjugacy class of
`Θ` has `[Γ_Λ : N_{Γ_Λ}(Θ)]` members, all with the same `[N : Θ]`, so this is LP's
`∑_{Θ ∈ Tor_Λ^♮} 1 / [N_{Γ_Λ}(Θ) : Θ] = 1`. -/
theorem sum_inv_relIndex_torFinset (hn : 2 ≤ Fintype.card n) (Γ : Subgroup SL) [Finite Γ]
    (hΓ : AdIrred (Γ : Set SL)) (hD3 : TorD3Hyp k n Γ)
    (hq : (((Fintype.card n).factorial + 2 : ℕ) : ℝ) * Cstar (Fintype.card n) *
      CtupN (Fintype.card n) < qOf n Γ)
    {Λ : Set SL} (hΛΓ : Λ ⊆ Γ) (hΛ : IsToric Λ) :
    ∑ Θ ∈ torFinset Γ Λ, (1 : ℚ) /
      (((Γ ⊓ Subgroup.centralizer Λ ⊓ Subgroup.normalizer (Θ : Set SL)).relIndex
          (Γ ⊓ Subgroup.centralizer Λ) : ℚ) *
        (Θ.relIndex (Γ ⊓ Subgroup.centralizer Λ ⊓ Subgroup.normalizer (Θ : Set SL)) : ℚ)) = 1 := by
  set G := Γ ⊓ Subgroup.centralizer Λ
  have hGfin : (G : Set SL).Finite := (Set.toFinite (Γ : Set SL)).subset fun x hx => hx.1
  have : Finite G := hGfin.to_subtype
  have hG0 : (0 : ℚ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have hterm : ∀ Θ ∈ torFinset Γ Λ, (1 : ℚ) /
      (((G ⊓ Subgroup.normalizer (Θ : Set SL)).relIndex G : ℚ) *
        (Θ.relIndex (G ⊓ Subgroup.normalizer (Θ : Set SL)) : ℚ)) = Nat.card Θ / Nat.card G := by
    intro Θ hΘ
    have hΘm := mem_torFinset.1 hΘ
    have hΘN : Θ ≤ G ⊓ Subgroup.normalizer (Θ : Set SL) :=
      le_inf hΘm.1 Subgroup.le_normalizer
    have h1 := Subgroup.relIndex_mul_relIndex Θ _ G hΘN inf_le_left
    have h2 := card_mul_relIndex_of_le hΘm.1
    have h3 : ((G ⊓ Subgroup.normalizer (Θ : Set SL)).relIndex G : ℚ) *
        (Θ.relIndex (G ⊓ Subgroup.normalizer (Θ : Set SL)) : ℚ) = Θ.relIndex G := by
      rw [mul_comm]; exact_mod_cast h1
    rw [h3, eq_div_iff hG0.ne', ← h2]
    have : (Θ.relIndex G : ℚ) ≠ 0 := by
      intro h
      rw [Nat.cast_eq_zero] at h
      rw [h, mul_zero] at h2
      exact Nat.card_pos.ne' h2.symm
    push_cast
    field_simp
    exact mul_comm _ _
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, div_eq_one_iff_eq hG0.ne']
  exact_mod_cast sum_card_torFinset hn Γ hΓ hD3 hq hΛΓ hΛ

/-- **Size of a toric subgroup** (used in L7.6): a toric `Θ ≤ Γ` has `|Θ| ≤ C_* q^(N-1)` (D1 for
the torus `c T c⁻¹ ⊇ Θ`, of dimension `N - 1`). -/
theorem card_le_of_isToric (hn : 2 ≤ Fintype.card n) (Γ : Subgroup SL) [Finite Γ]
    (hΓ : AdIrred (Γ : Set SL)) {Θ : Subgroup SL} (hΘΓ : Θ ≤ Γ) (hΘ : IsToric (Θ : Set SL)) :
    (Nat.card Θ : ℝ) ≤ Cstar (Fintype.card n) * qOf n Γ ^ (Fintype.card n - 1) := by
  have hne : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨c, hc⟩ := isToric_iff.1 hΘ
  have hc' : IsUnit (c.val).det := isUnit_det_units c
  have hdim : vdim (blockGroup (id : n → n) c.val) ≤ ((Fintype.card n - 1 : ℕ) : WithBot ℕ∞) := by
    rw [vdim_blockGroup _ hc', card_blkPos_id]
  have hdeg : varietyDegree (blockGroup (id : n → n) c.val) ≤ Dstar (Fintype.card n) := by
    refine (varietyDegree_blockGroup_le id (by omega) c.val).trans ?_
    have : Fintype.card n ≤ Dstar (Fintype.card n) := by
      unfold Dstar
      calc Fintype.card n ≤ 2 * Fintype.card n := by omega
        _ ≤ _ := Nat.le_self_pow (by positivity) _
    exact_mod_cast this
  have hX := ncard_ptsIn_le_Cstar hn Γ hΓ (isZariskiClosed_blockGroup _ _)
    (fun x hx => hx.1) hdim (Nat.sub_le_sub_right (Nat.le_self_pow two_ne_zero _) 1)
    hdeg
  have hsub : (Θ : Set SL) ⊆ ptsIn k (Γ : Set SL) (blockGroup (id : n → n) c.val) := by
    intro g hg
    refine ⟨hΘΓ hg, ?_⟩
    simp only [slPt, slMap_self_apply]
    exact (mem_blockSub_iff_matPt id c g).1 (hc hg)
  have hfin : (ptsIn k (Γ : Set SL) (blockGroup (id : n → n) c.val)).Finite :=
    (Set.toFinite (Γ : Set SL)).subset fun g hg => hg.1
  rw [show Nat.card ↥Θ = (Θ : Set SL).ncard from Nat.card_coe_set_eq (Θ : Set SL)]
  exact (Nat.cast_le.2 (Set.ncard_le_ncard hsub hfin)).trans hX

end L74

end Cited.BajpaiDona
