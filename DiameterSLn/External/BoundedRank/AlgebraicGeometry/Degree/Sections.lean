import DiameterSLn.External.BoundedRank.DimEst.VarBasic

/-!
# Linear sections and genericity

Infrastructure for the degree facts.

* `BDH.Esol M b`: the solution set `{x | ∀ i, ∑ j, M i j * x j = b i}` of `r` affine equations,
  and `BDH.esolSubspace M b`, the same set as an `AffineSubspace`.
* `BDH.esol_finrank_direction`, `BDH.exists_esol_of_affineSubspace`: affine subspaces of
  codimension `r` are exactly the nonempty `Esol M b` with independent rows.
* `BDH.le_irredDegree_of_esol`, `BDH.irredDegree_eq_iSup_esol`: Heintz's degree through `Esol`.
* `BDH.parPt M b`: the point of the parameter space `𝔸^((Fin r × ι) ⊕ Fin r)` of `(M, b)`;
  `BDH.exists_eval_ne_zero_of_ne_zero`: finitely many nonzero polynomials have a common non-root.
* `ENat` lemmas: `BDH.ENat.le_of_forall_natCast_le`, `BDH.ENat.sum_le_of_forall_natCast_le`.
* Components: `BDH.isIrredComponent_of_union`, `BDH.isIrredComponent_union_iff_of_disjoint`,
  `BDH.varietyDegree_union_of_disjoint`, finite-union versions.
-/

open MvPolynomial Module

namespace BDH

variable {K : Type*} [Field K] {ι : Type*}

/-! ### Solution sets of affine equations -/

section Esol

variable [Fintype ι] {r : ℕ}

/-- The solution set of the `r` affine equations `∑ j, M i j * x j = b i`. -/
def Esol (M : Fin r → ι → K) (b : Fin r → K) : Set (ι → K) :=
  {x | ∀ i, ∑ j, M i j * x j = b i}

@[simp] theorem Esol_zero (M : Fin 0 → ι → K) (b : Fin 0 → K) : Esol M b = Set.univ := by
  ext x; simp [Esol]

/-- Adding one equation: `Esol` of `Fin.cons` is the intersection with a hyperplane. -/
theorem Esol_cons (a : ι → K) (M : Fin r → ι → K) (c : K) (b : Fin r → K) :
    Esol (Fin.cons a M : Fin (r + 1) → ι → K) (Fin.cons c b) = hyperplane a c ∩ Esol M b := by
  ext x; simp [Esol, hyperplane, Fin.forall_fin_succ]

/-- `Esol M b` is Zariski closed. -/
theorem isZariskiClosed_Esol (M : Fin r → ι → K) (b : Fin r → K) : IsZariskiClosed (Esol M b) := by
  rw [isZariskiClosed_iff]
  refine ⟨Set.range fun i => ∑ j, C (M i j) * X j - C (b i), fun x => ?_⟩
  simp [Esol, sub_eq_zero]

/-- The linear map `x ↦ (∑ j, M i j * x j)ᵢ`. -/
def esolLin (M : Fin r → ι → K) : (ι → K) →ₗ[K] (Fin r → K) where
  toFun x i := ∑ j, M i j * x j
  map_add' x y := by ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

@[simp] theorem esolLin_apply (M : Fin r → ι → K) (x : ι → K) (i : Fin r) :
    esolLin M x i = ∑ j, M i j * x j := rfl

theorem mem_Esol {M : Fin r → ι → K} {b : Fin r → K} {x : ι → K} :
    x ∈ Esol M b ↔ ∀ i, ∑ j, M i j * x j = b i := Iff.rfl

theorem Esol_eq_preimage (M : Fin r → ι → K) (b : Fin r → K) :
    Esol M b = esolLin M ⁻¹' {b} := by
  ext x; simp [Esol, funext_iff]

/-- `Esol M b` as an affine subspace. -/
def esolSubspace (M : Fin r → ι → K) (b : Fin r → K) : AffineSubspace K (ι → K) where
  carrier := Esol M b
  smul_vsub_vadd_mem' c p₁ p₂ p₃ h₁ h₂ h₃ := by
    rw [Esol_eq_preimage] at *
    simp only [Set.mem_preimage, Set.mem_singleton_iff, vsub_eq_sub, vadd_eq_add] at *
    rw [map_add, map_smul, map_sub, h₁, h₂, h₃, sub_self, smul_zero, zero_add]

@[simp] theorem coe_esolSubspace (M : Fin r → ι → K) (b : Fin r → K) :
    (esolSubspace M b : Set (ι → K)) = Esol M b := rfl

theorem mem_esolSubspace {M : Fin r → ι → K} {b : Fin r → K} {x : ι → K} :
    x ∈ esolSubspace M b ↔ x ∈ Esol M b := Iff.rfl

/-- The rows of `M` span the whole `Fin r → K` image: `esolLin M` is surjective. -/
theorem esolLin_surjective {M : Fin r → ι → K} (hM : LinearIndependent K M) :
    Function.Surjective (esolLin M) := by
  have he : esolLin M = (Matrix.of M).mulVecLin := by
    ext x i; simp [Matrix.mulVec, dotProduct]
  have hr : (Matrix.of M).rank = r := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact (finrank_span_eq_card hM).trans (Fintype.card_fin r)
  rw [← LinearMap.range_eq_top, he]
  apply Submodule.eq_top_of_finrank_eq
  rw [← Matrix.rank, hr, finrank_fin_fun]

theorem esolSubspace_eq_mk' {M : Fin r → ι → K} {b : Fin r → K} {x₀ : ι → K}
    (hx₀ : x₀ ∈ Esol M b) :
    esolSubspace M b = AffineSubspace.mk' x₀ (LinearMap.ker (esolLin M)) := by
  ext x
  rw [mem_esolSubspace, AffineSubspace.mem_mk', LinearMap.mem_ker, Esol_eq_preimage,
    Set.mem_preimage, Set.mem_singleton_iff, vsub_eq_sub, map_sub]
  have h0 : esolLin M x₀ = b := by
    have := hx₀; rwa [Esol_eq_preimage] at this
  rw [h0, sub_eq_zero]

/-- With independent rows, a nonempty `Esol M b` has direction of dimension `|ι| - r`. -/
theorem esol_finrank_direction {M : Fin r → ι → K} {b : Fin r → K} (hM : LinearIndependent K M)
    (hne : (Esol M b).Nonempty) :
    finrank K (esolSubspace M b).direction = Fintype.card ι - r := by
  obtain ⟨x₀, hx₀⟩ := hne
  rw [esolSubspace_eq_mk' hx₀, AffineSubspace.direction_mk']
  have h := LinearMap.finrank_range_add_finrank_ker (esolLin M)
  rw [LinearMap.range_eq_top.2 (esolLin_surjective hM), finrank_top, finrank_fin_fun,
    finrank_fintype_fun_eq_card] at h
  omega

/-- A linear form on `ι → K` as a row: `φ x = ∑ j, φ (eⱼ) * x j`. -/
private theorem dual_apply_eq_sum [DecidableEq ι] (φ : Module.Dual K (ι → K)) (x : ι → K) :
    φ x = ∑ j, (Pi.basisFun K ι).dualBasis.equivFun φ j * x j := by
  conv_lhs => rw [← (Pi.basisFun K ι).sum_repr x]
  simp [mul_comm]

/-- A nonempty affine subspace of codimension `r` is the solution set of `r` affine equations with
independent rows. -/
theorem exists_esol_of_affineSubspace (E : AffineSubspace K (ι → K))
    (hE : (E : Set (ι → K)).Nonempty) (hr : r ≤ Fintype.card ι)
    (hd : finrank K E.direction = Fintype.card ι - r) :
    ∃ (M : Fin r → ι → K) (b : Fin r → K), LinearIndependent K M ∧
      (E : Set (ι → K)) = Esol M b := by
  classical
  obtain ⟨x₀, hx₀⟩ := hE
  set D := E.direction
  set U := D.dualAnnihilator
  have hU : finrank K U = r := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq D
    rw [finrank_fintype_fun_eq_card] at h
    have h' : finrank K D + finrank K U = Fintype.card ι := h
    omega
  let bU := Module.finBasisOfFinrankEq K U hU
  let e := (Pi.basisFun K ι).dualBasis.equivFun
  let φ : Fin r → Module.Dual K (ι → K) := fun i => (bU i : Module.Dual K (ι → K))
  refine ⟨fun i => e (φ i), fun i => φ i x₀, ?_, ?_⟩
  · have h1 : LinearIndependent K φ := bU.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
    exact h1.map' e.toLinearMap e.ker
  · ext x
    simp only [SetLike.mem_coe, mem_Esol, e, ← dual_apply_eq_sum]
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hx₀, vsub_eq_sub]
    change x - x₀ ∈ D ↔ _
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := D), Submodule.mem_dualCoannihilator]
    constructor
    · intro h i
      have := h _ (bU i).2
      rwa [map_sub, sub_eq_zero] at this
    · intro h ψ hψ
      have hψ' : ψ = ∑ i, bU.repr ⟨ψ, hψ⟩ i • φ i := by
        have := congrArg Subtype.val (bU.sum_repr ⟨ψ, hψ⟩)
        rw [Submodule.coe_sum] at this
        exact this.symm
      rw [hψ']
      simp [map_sub, h]

end Esol

/-! ### Heintz's degree through `Esol` -/

section Degree

variable [Fintype ι]

/-- The index condition of `irredDegree` is `vdim V + dim E = |ι|`. -/
theorem irredDegree_eq_iSup_vdim (V : Set (ι → K)) :
    irredDegree V = ⨆ (E : AffineSubspace K (ι → K))
      (_ : vdim V + (finrank K E.direction : ℕ) = (Fintype.card ι : ℕ))
      (_ : (V ∩ E).Finite), (V ∩ E).encard := rfl

/-- One finite section by `r` independent equations, `r = vdim C`, bounds the degree from below.
(No irreducibility is needed: this is the definition of `irredDegree`.) -/
theorem le_irredDegree_of_esol {C : Set (ι → K)} {r : ℕ} {M : Fin r → ι → K} {b : Fin r → K}
    (hr : vdim C = r) (hM : LinearIndependent K M) (hfin : (C ∩ Esol M b).Finite) :
    (C ∩ Esol M b).encard ≤ irredDegree C := by
  rcases (Esol M b).eq_empty_or_nonempty with he | hne
  · rw [he, Set.inter_empty, Set.encard_empty]
    exact zero_le
  have hrn : r ≤ Fintype.card ι := by
    simpa [finrank_fintype_fun_eq_card] using hM.fintype_card_le_finrank
  rw [irredDegree_eq_iSup_vdim]
  refine le_iSup_of_le (esolSubspace M b) (le_iSup_of_le ?_ (le_iSup_of_le hfin le_rfl))
  rw [hr, esol_finrank_direction hM hne, ← Nat.cast_add, Nat.add_sub_cancel' hrn]

/-- Heintz's degree of a set of dimension `r` as a supremum over sections by `r` independent
affine equations (sections by `⊥` and other empty sections contribute `0`). -/
theorem irredDegree_eq_iSup_esol {C : Set (ι → K)} {r : ℕ} (hr : vdim C = r) :
    irredDegree C = ⨆ (M : Fin r → ι → K) (b : Fin r → K) (_ : LinearIndependent K M)
      (_ : (C ∩ Esol M b).Finite), (C ∩ Esol M b).encard := by
  refine le_antisymm ?_ (iSup_le fun M => iSup_le fun b => iSup_le fun hM => iSup_le fun hfin =>
    le_irredDegree_of_esol hr hM hfin)
  rw [irredDegree_eq_iSup_vdim]
  refine iSup_le fun E => iSup_le fun hE => iSup_le fun hfin => ?_
  rw [hr, ← Nat.cast_add] at hE
  have hE' : r + finrank K E.direction = Fintype.card ι := Nat.cast_injective hE
  rcases (E : Set (ι → K)).eq_empty_or_nonempty with he | hne
  · rw [he, Set.inter_empty, Set.encard_empty]
    exact zero_le
  obtain ⟨M, b, hM, hEq⟩ := exists_esol_of_affineSubspace (r := r) E hne (by omega) (by omega)
  rw [hEq] at hfin ⊢
  exact le_iSup_of_le M (le_iSup_of_le b (le_iSup_of_le hM (le_iSup_of_le hfin le_rfl)))

end Degree

/-! ### The parameter space and genericity -/

section Param

omit [Field K]

variable {r : ℕ}

/-- The point `(M, b)` of the parameter space `𝔸^((Fin r × ι) ⊕ Fin r)`. -/
def parPt (M : Fin r → ι → K) (b : Fin r → K) : (Fin r × ι) ⊕ Fin r → K :=
  Sum.elim (fun p => M p.1 p.2) b

/-- The matrix part of a point of the parameter space. -/
def parM (z : (Fin r × ι) ⊕ Fin r → K) : Fin r → ι → K := fun i j => z (Sum.inl (i, j))

/-- The right-hand side part of a point of the parameter space. -/
def parB (z : (Fin r × ι) ⊕ Fin r → K) : Fin r → K := fun i => z (Sum.inr i)

@[simp] theorem parPt_inl (M : Fin r → ι → K) (b : Fin r → K) (p : Fin r × ι) :
    parPt M b (Sum.inl p) = M p.1 p.2 := rfl

@[simp] theorem parPt_inr (M : Fin r → ι → K) (b : Fin r → K) (i : Fin r) :
    parPt M b (Sum.inr i) = b i := rfl

@[simp] theorem parM_parPt (M : Fin r → ι → K) (b : Fin r → K) : parM (parPt M b) = M := rfl

@[simp] theorem parB_parPt (M : Fin r → ι → K) (b : Fin r → K) : parB (parPt M b) = b := rfl

@[simp] theorem parPt_parM_parB (z : (Fin r × ι) ⊕ Fin r → K) : parPt (parM z) (parB z) = z := by
  ext (⟨i, j⟩ | i) <;> rfl

end Param

/-- A nonzero polynomial over an infinite field does not vanish everywhere. -/
theorem exists_eval_ne_zero_of_poly_ne_zero [Infinite K] {σ : Type*} {p : MvPolynomial σ K}
    (hp : p ≠ 0) : ∃ x : σ → K, eval x p ≠ 0 := by
  by_contra h
  push Not at h
  exact hp (MvPolynomial.funext fun x => by simp [h x])

/-- Finitely many nonzero polynomials over an infinite field have a common non-root. -/
theorem exists_eval_ne_zero_of_ne_zero [Infinite K] {σ α : Type*} (s : Finset α)
    (f : α → MvPolynomial σ K) (hf : ∀ a ∈ s, f a ≠ 0) :
    ∃ x : σ → K, ∀ a ∈ s, eval x (f a) ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_eval_ne_zero_of_poly_ne_zero (Finset.prod_ne_zero_iff.2 hf)
  rw [map_prod] at hx
  exact ⟨x, Finset.prod_ne_zero_iff.1 hx⟩

/-! ### `ℕ∞` -/

/-- Upper bounds in `ℕ∞` are checked on naturals. -/
theorem enat_le_of_forall_natCast_le {a b : ℕ∞} (h : ∀ N : ℕ, (N : ℕ∞) ≤ a → (N : ℕ∞) ≤ b) :
    a ≤ b :=
  ENat.forall_natCast_le_iff_le.1 h

/-- A sum of elements of `ℕ∞` is bounded by `b` if every sum of naturals below the summands is. -/
theorem enat_sum_le_of_forall_natCast_le {α : Type*} (s : Finset α) (a : α → ℕ∞) (b : ℕ∞)
    (h : ∀ N : α → ℕ, (∀ i ∈ s, (N i : ℕ∞) ≤ a i) → ((∑ i ∈ s, N i : ℕ) : ℕ∞) ≤ b) :
    ∑ i ∈ s, a i ≤ b := by
  refine enat_le_of_forall_natCast_le fun m hm => ?_
  let N : α → ℕ := fun i => (min (a i) m).toNat
  have hN : ∀ i, (N i : ℕ∞) = min (a i) m := fun i =>
    ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top m) (min_le_right _ _))
  refine le_trans ?_ (h N fun i _ => (hN i).trans_le (min_le_left _ _))
  rw [Nat.cast_sum]
  simp only [hN]
  by_cases hex : ∃ i ∈ s, (m : ℕ∞) ≤ a i
  · obtain ⟨i, hi, hmi⟩ := hex
    calc (m : ℕ∞) = min (a i) m := (min_eq_right hmi).symm
      _ ≤ _ := Finset.single_le_sum (f := fun i => min (a i) (m : ℕ∞)) (fun _ _ => zero_le) hi
  · push Not at hex
    rw [Finset.sum_congr rfl fun i hi => min_eq_left (hex i hi).le]
    exact hm

/-! ### Components of unions -/

section Components

private theorem mem_of_closed_sec {Z : Set (ι → K)} (hZ : IsZariskiClosed Z) {x : ι → K}
    (h : ∀ f ∈ vanishingIdeal K Z, eval x f = 0) : x ∈ Z := by
  rw [← hZ]
  exact mem_zeroLocus_iff.2 fun f hf => by rw [aeval_eq_eval]; exact h f hf

private theorem mem_vI_sec {S : Set (ι → K)} {f : MvPolynomial ι K} :
    f ∈ vanishingIdeal K S ↔ ∀ x ∈ S, eval x f = 0 := by
  simp [mem_vanishingIdeal_iff, aeval_eq_eval]

/-- An irreducible set inside a union of two closed sets lies in one of them. -/
theorem IsIrreducibleVariety.subset_or_subset_of_subset_union {C X Y : Set (ι → K)}
    (hC : IsIrreducibleVariety C) (hX : IsZariskiClosed X) (hY : IsZariskiClosed Y)
    (hCXY : C ⊆ X ∪ Y) : C ⊆ X ∨ C ⊆ Y := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨x, hxC, hx1⟩ := Set.not_subset.1 hcon.1
  obtain ⟨y, hyC, hy2⟩ := Set.not_subset.1 hcon.2
  obtain ⟨f, hf, hfx⟩ : ∃ f ∈ vanishingIdeal K X, eval x f ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hx1 (mem_of_closed_sec hX hc)
  obtain ⟨g, hg, hgy⟩ : ∃ g ∈ vanishingIdeal K Y, eval y g ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hy2 (mem_of_closed_sec hY hc)
  have hfg : f * g ∈ vanishingIdeal K C := mem_vI_sec.2 fun z hz => by
    rcases hCXY hz with hz | hz
    · simp [mem_vI_sec.1 hf z hz]
    · simp [mem_vI_sec.1 hg z hz]
  rcases hC.2.mem_or_mem hfg with h' | h'
  · exact hfx (mem_vI_sec.1 h' x hxC)
  · exact hgy (mem_vI_sec.1 h' y hyC)

/-- A component of `X ∪ Y` is a component of `X` or of `Y`. -/
theorem isIrredComponent_or_of_union {X Y C : Set (ι → K)} (hX : IsZariskiClosed X)
    (hY : IsZariskiClosed Y) (hC : IsIrredComponent C (X ∪ Y)) :
    IsIrredComponent C X ∨ IsIrredComponent C Y := by
  rcases IsIrreducibleVariety.subset_or_subset_of_subset_union hC.1 hX hY hC.2.1 with h | h
  · exact Or.inl ⟨hC.1, h, fun C' h1 h2 h3 => hC.2.2 C' h1 h2 (h3.trans Set.subset_union_left)⟩
  · exact Or.inr ⟨hC.1, h, fun C' h1 h2 h3 => hC.2.2 C' h1 h2 (h3.trans Set.subset_union_right)⟩

/-- A component of `X` is a component of `X ∪ Y` if `X` and `Y` are disjoint and closed. -/
theorem isIrredComponent_union_of_left {X Y C : Set (ι → K)} (hX : IsZariskiClosed X)
    (hY : IsZariskiClosed Y) (hd : Disjoint X Y) (hC : IsIrredComponent C X) :
    IsIrredComponent C (X ∪ Y) := by
  refine ⟨hC.1, hC.2.1.trans Set.subset_union_left, fun C' h1 h2 h3 => ?_⟩
  rcases IsIrreducibleVariety.subset_or_subset_of_subset_union h1 hX hY h3 with h | h
  · exact hC.2.2 C' h1 h2 h
  · obtain ⟨x, hx⟩ := IsIrreducibleVariety.nonempty hC.1
    exact absurd (h (h2 hx)) (Set.disjoint_left.1 hd (hC.2.1 hx))

/-- The components of a disjoint union of two closed sets. -/
theorem isIrredComponent_union_iff_of_disjoint {X Y C : Set (ι → K)} (hX : IsZariskiClosed X)
    (hY : IsZariskiClosed Y) (hd : Disjoint X Y) :
    IsIrredComponent C (X ∪ Y) ↔ IsIrredComponent C X ∨ IsIrredComponent C Y := by
  refine ⟨isIrredComponent_or_of_union hX hY, ?_⟩
  rintro (h | h)
  · exact isIrredComponent_union_of_left hX hY hd h
  · rw [Set.union_comm]
    exact isIrredComponent_union_of_left hY hX hd.symm h

/-- A finite union of closed sets is closed. -/
theorem isZariskiClosed_biUnion {α : Type*} (s : Finset α) {X : α → Set (ι → K)}
    (hX : ∀ i ∈ s, IsZariskiClosed (X i)) : IsZariskiClosed (⋃ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isZariskiClosed_empty : IsZariskiClosed (∅ : Set (ι → K)))
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact isZariskiClosed_union (hX a (Finset.mem_insert_self _ _))
      (ih fun i hi => hX i (Finset.mem_insert_of_mem hi))

/-- A component of a finite union of closed sets is a component of one of them. -/
theorem exists_isIrredComponent_of_biUnion {α : Type*} (s : Finset α) {X : α → Set (ι → K)}
    (hX : ∀ i ∈ s, IsZariskiClosed (X i)) {C : Set (ι → K)}
    (hC : IsIrredComponent C (⋃ i ∈ s, X i)) : ∃ i ∈ s, IsIrredComponent C (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := IsIrreducibleVariety.nonempty hC.1
    simpa using hC.2.1 hx
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert] at hC
    rcases isIrredComponent_or_of_union (hX a (Finset.mem_insert_self _ _))
      (isZariskiClosed_biUnion s fun i hi => hX i (Finset.mem_insert_of_mem hi)) hC with h | h
    · exact ⟨a, Finset.mem_insert_self _ _, h⟩
    · obtain ⟨i, hi, h'⟩ := ih (fun i hi => hX i (Finset.mem_insert_of_mem hi)) h
      exact ⟨i, Finset.mem_insert_of_mem hi, h'⟩

variable [Fintype ι] [IsAlgClosed K]

/-- The degree of a disjoint union of two closed sets is the sum of their degrees. -/
theorem varietyDegree_union_of_disjoint {X Y : Set (ι → K)} (hX : IsZariskiClosed X)
    (hY : IsZariskiClosed Y) (hd : Disjoint X Y) :
    varietyDegree (X ∪ Y) = varietyDegree X + varietyDegree Y := by
  have hcomp : {C | IsIrredComponent C (X ∪ Y)} =
      {C | IsIrredComponent C X} ∪ {C | IsIrredComponent C Y} := by
    ext C
    exact isIrredComponent_union_iff_of_disjoint hX hY hd
  have hdisj : Disjoint {C | IsIrredComponent C X} {C | IsIrredComponent C Y} := by
    refine Set.disjoint_left.2 fun C h1 h2 => ?_
    obtain ⟨x, hx⟩ := IsIrreducibleVariety.nonempty h1.1
    exact Set.disjoint_left.1 hd (h1.2.1 hx) (h2.2.1 hx)
  rw [varietyDegree_eq_sum_components (isZariskiClosed_union hX hY), hcomp,
    finsum_mem_union hdisj (finite_setOf_isIrredComponent hX) (finite_setOf_isIrredComponent hY),
    ← varietyDegree_eq_sum_components hX, ← varietyDegree_eq_sum_components hY]

/-- The degree of a finite pairwise disjoint union of closed sets is the sum of their degrees. -/
theorem varietyDegree_biUnion_of_pairwiseDisjoint {α : Type*} (s : Finset α)
    {X : α → Set (ι → K)} (hX : ∀ i ∈ s, IsZariskiClosed (X i))
    (hd : (s : Set α).PairwiseDisjoint X) :
    varietyDegree (⋃ i ∈ s, X i) = ∑ i ∈ s, varietyDegree (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (varietyDegree_empty : varietyDegree (∅ : Set (ι → K)) = 0)
  | insert a s ha ih =>
    have hX' : ∀ i ∈ s, IsZariskiClosed (X i) := fun i hi => hX i (Finset.mem_insert_of_mem hi)
    have hd' : (s : Set α).PairwiseDisjoint X :=
      hd.subset (by simp [Finset.coe_insert, Set.subset_insert])
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha,
      varietyDegree_union_of_disjoint (hX a (Finset.mem_insert_self _ _))
        (isZariskiClosed_biUnion s hX') ?_, ih hX' hd']
    rw [Set.disjoint_iUnion₂_right]
    intro i hi
    exact hd (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hi)
      (fun h => ha (h ▸ hi))

end Components

end BDH
