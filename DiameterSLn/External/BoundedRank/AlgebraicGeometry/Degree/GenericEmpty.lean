import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.Sections
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.GenericFibre.Main
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Products

/-!
# Images and generic empty sections (IMGDIM, GE)

* `BDH.vdim_zcl_image_le_of_irred`, `BDH.vdim_zcl_image_le'`: `dim closure f(X) ≤ dim X`, for `X`
  irreducible, resp. closed (from the proved generic fibre theorem `BDH.genericFibreThm`).
* `BDH.exists_ne_zero_inter_esol_empty`: if `dim Z < s`, then `Z ∩ Esol M b = ∅` for `(M, b)`
  outside the zero set of a nonzero polynomial on the parameter space `𝔸^((Fin s × ι) ⊕ Fin s)`.
  Proof: the incidence set `{(M, M z) : z ∈ Z}` is the image of `𝔸^(Fin s × ι) × Z`, of dimension
  `s |ι| + dim Z < s |ι| + s`, so its closure is a proper closed subset of the parameter space.
-/

open MvPolynomial

namespace BDH

variable {K : Type} [Field K] [IsAlgClosed K] {ι κ : Type}

/-! ### D2: the dimension of an image -/

section Image

variable [Finite ι] [Finite κ]

/-- `dim closure f(X) ≤ dim X` for `X` irreducible. -/
theorem vdim_zcl_image_le_of_irred {X : Set (ι → K)} (hX : IsIrreducibleVariety X)
    (f : PolyMap K ι κ) : vdim (zcl (f.eval '' X)) ≤ vdim X := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  obtain ⟨Z', -, hZ', hgen⟩ := genericFibreThm K ι κ X f hX
  obtain ⟨y, hy, hyZ⟩ := Set.not_subset.1 hZ'
  obtain ⟨⟨x, hx⟩, hC⟩ := hgen y hy hyZ
  rw [eq_sUnion_isIrredComponent (isZariskiClosed_fib hX.1 f y)] at hx
  obtain ⟨C, hCc, hxC⟩ := hx
  rw [← hC C hCc]
  obtain ⟨d, -, hd⟩ := exists_vdim_eq_nat (K := K) ⟨x, hxC⟩
  rw [hd]
  exact le_add_of_nonneg_left (by exact_mod_cast Nat.zero_le d)

omit [IsAlgClosed K] [Finite ι] [Finite κ] in
/-- An irreducible set inside a finite union of closed sets lies in one of them. -/
private theorem irred_subset_biUnion {α : Type*} (s : Finset α) {X : α → Set (ι → K)}
    (hX : ∀ i ∈ s, IsZariskiClosed (X i)) {C : Set (ι → K)} (hC : IsIrreducibleVariety C)
    (h : C ⊆ ⋃ i ∈ s, X i) : ∃ i ∈ s, C ⊆ X i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := IsIrreducibleVariety.nonempty hC
    simpa using h hx
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert] at h
    rcases IsIrreducibleVariety.subset_or_subset_of_subset_union hC
      (hX a (Finset.mem_insert_self _ _))
      (isZariskiClosed_biUnion s fun i hi => hX i (Finset.mem_insert_of_mem hi)) h with h' | h'
    · exact ⟨a, Finset.mem_insert_self _ _, h'⟩
    · obtain ⟨i, hi, h''⟩ := ih (fun i hi => hX i (Finset.mem_insert_of_mem hi)) h'
      exact ⟨i, Finset.mem_insert_of_mem hi, h''⟩

/-- **IMGDIM.** `dim closure f(X) ≤ dim X` for `X` closed. -/
theorem vdim_zcl_image_le' {X : Set (ι → K)} (hX : IsZariskiClosed X) (f : PolyMap K ι κ) :
    vdim (zcl (f.eval '' X)) ≤ vdim X := by
  set s := (finite_setOf_isIrredComponent hX).toFinset
  have hsub : zcl (f.eval '' X) ⊆ ⋃ D ∈ s, zcl (f.eval '' D) := by
    refine zcl_subset_of_subset (isZariskiClosed_biUnion s fun D _ => isZariskiClosed_zcl _) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [eq_sUnion_isIrredComponent hX] at hx
    obtain ⟨D, hD, hxD⟩ := hx
    exact Set.mem_biUnion (by simpa [s] using hD) (subset_zcl _ ⟨x, hxD, rfl⟩)
  rw [vdim_le_iff_components (isZariskiClosed_zcl _)]
  intro G hG
  obtain ⟨D, hD, hGD⟩ := irred_subset_biUnion s (fun D _ => isZariskiClosed_zcl _) hG.1
    (hG.2.1.trans hsub)
  have hD' : IsIrredComponent D X := by simpa [s] using hD
  exact (vdim_mono hGD).trans ((vdim_zcl_image_le_of_irred hD'.1 f).trans (vdim_mono hD'.2.1))

end Image

/-! ### D3: generic sections miss small sets -/

variable [Fintype ι]

/-- The incidence map `(M, z) ↦ (M, M z)` from `𝔸^(Fin s × ι) × 𝔸^ι` to the parameter space. -/
private noncomputable def incMap (s : ℕ) : PolyMap K ((Fin s × ι) ⊕ ι) ((Fin s × ι) ⊕ Fin s) :=
  Sum.elim (fun p => X (Sum.inl p)) (fun i => ∑ j, X (Sum.inl (i, j)) * X (Sum.inr j))

omit [IsAlgClosed K] in
private theorem incMap_eval {s : ℕ} (M : Fin s → ι → K) (z : ι → K) :
    (incMap (K := K) s).eval (Sum.elim (fun p => M p.1 p.2) z) =
      parPt M (fun i => ∑ j, M i j * z j) := by
  ext (p | i) <;> simp [incMap, PolyMap.eval, parPt]

/-- **GE.** If `dim Z < s`, a generic system of `s` affine equations has no solution on `Z`. -/
theorem exists_ne_zero_inter_esol_empty {Z : Set (ι → K)} {s : ℕ} (hZ : IsZariskiClosed Z)
    (hdim : vdim Z < s) :
    ∃ h : MvPolynomial ((Fin s × ι) ⊕ Fin s) K, h ≠ 0 ∧
      ∀ (M : Fin s → ι → K) (b : Fin s → K), eval (parPt M b) h ≠ 0 → Z ∩ Esol M b = ∅ := by
  classical
  rcases Z.eq_empty_or_nonempty with rfl | hZne
  · exact ⟨1, one_ne_zero, fun _ _ _ => Set.empty_inter _⟩
  obtain ⟨d, -, hd⟩ := exists_vdim_eq_nat (K := K) hZne
  rw [hd] at hdim
  have hds : d < s := by exact_mod_cast hdim
  set W := prodSet (Set.univ : Set (Fin s × ι → K)) Z with hWdef
  set S := (incMap (K := K) (ι := ι) s).eval '' W with hSdef
  have hW : IsZariskiClosed W := isZariskiClosed_prodSet isZariskiClosed_univ hZ
  have hYW := vdim_zcl_image_le' hW (incMap (K := K) s)
  have hWd := dimProdThm K (Fin s × ι) ι Set.univ Z isZariskiClosed_univ hZ
  rw [vdim_univ, hd] at hWd
  have hYne : zcl S ≠ Set.univ := by
    intro hY
    rw [← hSdef, hY, vdim_univ, hWd] at hYW
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hYW
    have : ((s * Fintype.card ι + s : ℕ) : WithBot ℕ∞) ≤ ((s * Fintype.card ι + d : ℕ) : _) := by
      exact_mod_cast hYW
    have := WithBot.coe_le_coe.1 this
    have : s * Fintype.card ι + s ≤ s * Fintype.card ι + d := by exact_mod_cast this
    omega
  obtain ⟨y, hy⟩ := (Set.ne_univ_iff_exists_notMem _).1 hYne
  rw [zcl, mem_zeroLocus_iff] at hy
  push Not at hy
  obtain ⟨h, hhS, hhy⟩ := hy
  refine ⟨h, fun h0 => hhy (by simp [h0]), fun M b hMb => ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro z ⟨hzZ, hzE⟩
  apply hMb
  have hmem : parPt M b ∈ S := by
    refine ⟨Sum.elim (fun p => M p.1 p.2) z, ⟨Set.mem_univ _, by simpa using hzZ⟩, ?_⟩
    rw [incMap_eval]
    congr 1
    funext i
    exact hzE i
  have := mem_vanishingIdeal_iff.1 hhS _ hmem
  rwa [aeval_eq_eval] at this

end BDH
