import DiameterSLn.External.BoundedRankPrime.Defs
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.Bezout

/-!
# [BDH21] Lemma 3.1 and Remark 3.4: degrees of intersections

BDH.

## Proof

As in BDH. Write `Φ(X) = ∑_{W component of X} deg W · D^{dim W}`.
* (`phi_inter_le`) For `X`, `Y` closed with `deg Y ≤ D`, `Φ(X ∩ Y) ≤ Φ(X)`: every component of
  `X ∩ Y` is a component of `W ∩ Y` for a component `W` of `X`; if `W ⊆ Y` then `W ∩ Y = W`,
  otherwise the components of `W ∩ Y` have dimension `< dim W` and degrees summing to
  `deg (W ∩ Y) ≤ D deg W` (Bézout, `varietyDegree_inter_le_mul`).
* (`phi_le`) `Φ(Z) ≤ D^d deg Z` if `dim Z ≤ d`.
* Noetherianity reduces `⋂ Z_i` to a finite intersection; induction on it.
-/

namespace BDH21

open BDH MvPolynomial

variable {L : Type} [Field L]

section Aux

variable {ι : Type} [Fintype ι]

/-- The weight `D^{dim W}`. -/
private noncomputable def wt (D : ℕ) (W : Set (ι → L)) : ℕ∞ :=
  (D : ℕ∞) ^ ((WithBot.unbotD 0 (vdim W)).toNat)

/-- `Φ(X) = ∑_{W component of X} deg W · D^{dim W}`. -/
private noncomputable def phi (D : ℕ) (X : Set (ι → L)) : ℕ∞ :=
  ∑ᶠ W ∈ {W | IsIrredComponent W X}, varietyDegree W * wt D W

omit [Fintype ι] in
private theorem wt_of_vdim {W : Set (ι → L)} {n : ℕ} (h : vdim W = n) (D : ℕ) :
    wt D W = (D : ℕ∞) ^ n := by
  rw [wt, h]
  rfl

private theorem phi_eq [IsAlgClosed L] (D : ℕ) {X : Set (ι → L)} (hX : IsZariskiClosed X) :
    phi D X = ∑ W ∈ (finite_setOf_isIrredComponent hX).toFinset, varietyDegree W * wt D W :=
  finsum_mem_eq_finite_toFinset_sum _ _

omit [Fintype ι] in
/-- The only component of an irreducible variety is itself. -/
private theorem setOf_isIrredComponent_irred {W : Set (ι → L)} (hW : IsIrreducibleVariety W) :
    {C | IsIrredComponent C W} = {W} := by
  ext C
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hC
    exact (hC.2.2 W hW hC.2.1 le_rfl).symm
  · rintro rfl
    exact ⟨hW, le_rfl, fun C' _ h1 h2 => le_antisymm h2 h1⟩

/-- `Φ(W ∩ Y) ≤ deg W · D^{dim W}` for `W` irreducible and `deg Y ≤ D`. -/
private theorem phi_inter_irred_le (hP : DegreeProdThm) [IsAlgClosed L] {D : ℕ} (hD : 1 ≤ D)
    {W Y : Set (ι → L)} (hW : IsIrreducibleVariety W) (hY : IsZariskiClosed Y)
    (hdeg : varietyDegree Y ≤ D) : phi D (W ∩ Y) ≤ varietyDegree W * wt D W := by
  by_cases hWY : W ⊆ Y
  · rw [Set.inter_eq_left.2 hWY, phi, setOf_isIrredComponent_irred hW, finsum_mem_singleton]
  have hc : IsZariskiClosed (W ∩ Y) := isZariskiClosed_inter hW.1 hY
  obtain ⟨n, -, hn⟩ := exists_vdim_eq_nat (IsIrreducibleVariety.nonempty hW)
  -- the components of `W ∩ Y` have dimension `< n`
  have hlt : ∀ C, IsIrredComponent C (W ∩ Y) → ∃ m : ℕ, m < n ∧ vdim C = m := by
    intro C hC
    have hCne : C ≠ W := fun h => hWY (h ▸ hC.2.1.trans Set.inter_subset_right)
    have hlt := vdim_lt_of_ssubset hW hC.1.1 (hC.2.1.trans Set.inter_subset_left) hCne
    obtain ⟨m, -, hm⟩ := exists_vdim_eq_nat (IsIrreducibleVariety.nonempty hC.1)
    rw [hn, hm] at hlt
    exact ⟨m, by exact_mod_cast hlt, hm⟩
  rcases n with _ | k
  · have hempty : {C | IsIrredComponent C (W ∩ Y)} = ∅ := by
      ext C
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hC
      obtain ⟨m, hm, -⟩ := hlt C hC
      omega
    rw [phi, hempty, finsum_mem_empty]
    exact zero_le
  have hD' : (1 : ℕ∞) ≤ D := by exact_mod_cast hD
  rw [phi_eq D hc, wt_of_vdim hn]
  calc ∑ C ∈ (finite_setOf_isIrredComponent hc).toFinset, varietyDegree C * wt D C
      ≤ ∑ C ∈ (finite_setOf_isIrredComponent hc).toFinset, varietyDegree C * (D : ℕ∞) ^ k := by
        refine Finset.sum_le_sum fun C hC => ?_
        rw [Set.Finite.mem_toFinset] at hC
        obtain ⟨m, hm, hm'⟩ := hlt C hC
        rw [wt_of_vdim hm']
        gcongr
        omega
    _ = varietyDegree (W ∩ Y) * (D : ℕ∞) ^ k := by
        rw [← Finset.sum_mul, varietyDegree_eq_sum_components hc,
          finsum_mem_eq_finite_toFinset_sum _ (finite_setOf_isIrredComponent hc)]
    _ ≤ varietyDegree W * D * (D : ℕ∞) ^ k := by
        gcongr
        exact (varietyDegree_inter_le_mul hP hW.1 hY).trans (by gcongr)
    _ = varietyDegree W * (D : ℕ∞) ^ (k + 1) := by ring

/-- `Φ(X ∩ Y) ≤ Φ(X)` for `X`, `Y` closed with `deg Y ≤ D` (the inductive step of BDH). -/
private theorem phi_inter_le (hP : DegreeProdThm) [IsAlgClosed L] {D : ℕ} (hD : 1 ≤ D)
    {X Y : Set (ι → L)} (hX : IsZariskiClosed X) (hY : IsZariskiClosed Y)
    (hdeg : varietyDegree Y ≤ D) : phi D (X ∩ Y) ≤ phi D X := by
  classical
  have hXY : IsZariskiClosed (X ∩ Y) := isZariskiClosed_inter hX hY
  set S := (finite_setOf_isIrredComponent hX).toFinset with hS
  set T := (finite_setOf_isIrredComponent hXY).toFinset with hT
  let f : Set (ι → L) → ℕ∞ := fun C => varietyDegree C * wt D C
  have hU : X ∩ Y = ⋃ W ∈ S, (W ∩ Y) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, hS, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      exists_prop]
    constructor
    · rintro ⟨hx, hy⟩
      rw [eq_sUnion_isIrredComponent hX] at hx
      obtain ⟨W, hW, hxW⟩ := hx
      exact ⟨W, hW, hxW, hy⟩
    · rintro ⟨W, hW, hxW, hy⟩
      exact ⟨hW.2.1 hxW, hy⟩
  have hcl : ∀ W ∈ S, IsZariskiClosed (W ∩ Y) := fun W hW =>
    isZariskiClosed_inter ((Set.Finite.mem_toFinset _).1 hW).1.1 hY
  -- every component of `X ∩ Y` is a component of some `W ∩ Y`
  have hex : ∀ C ∈ T, ∃ W ∈ S, IsIrredComponent C (W ∩ Y) := by
    intro C hC
    rw [hT, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hU] at hC
    exact exists_isIrredComponent_of_biUnion S hcl hC
  rw [phi_eq D hXY, phi_eq D hX]
  calc ∑ C ∈ T, f C
      ≤ ∑ C ∈ T, ∑ W ∈ S, if IsIrredComponent C (W ∩ Y) then f C else 0 := by
        refine Finset.sum_le_sum fun C hC => ?_
        obtain ⟨W, hW, hCW⟩ := hex C hC
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) hW)
        simp [hCW]
    _ = ∑ W ∈ S, ∑ C ∈ T with IsIrredComponent C (W ∩ Y), f C := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun W _ => (Finset.sum_filter _ _).symm
    _ ≤ ∑ W ∈ S, phi D (W ∩ Y) := by
        refine Finset.sum_le_sum fun W hW => ?_
        rw [phi_eq D (hcl W hW)]
        refine Finset.sum_le_sum_of_subset fun C hC => ?_
        rw [Finset.mem_filter] at hC
        rw [Set.Finite.mem_toFinset]
        exact hC.2
    _ ≤ ∑ W ∈ S, f W := Finset.sum_le_sum fun W hW =>
        phi_inter_irred_le hP hD ((Set.Finite.mem_toFinset _).1 hW).1 hY hdeg

/-- `Φ(Z) ≤ D^d deg Z` if `dim Z ≤ d`. -/
private theorem phi_le [IsAlgClosed L] {D d : ℕ} (hD : 1 ≤ D) {Z : Set (ι → L)}
    (hZ : IsZariskiClosed Z) (hd : vdim Z ≤ d) :
    phi D Z ≤ varietyDegree Z * (D : ℕ∞) ^ d := by
  have hD' : (1 : ℕ∞) ≤ D := by exact_mod_cast hD
  rw [phi_eq D hZ, varietyDegree_eq_sum_components hZ,
    finsum_mem_eq_finite_toFinset_sum _ (finite_setOf_isIrredComponent hZ), Finset.sum_mul]
  refine Finset.sum_le_sum fun W hW => ?_
  rw [Set.Finite.mem_toFinset] at hW
  obtain ⟨m, -, hm⟩ := exists_vdim_eq_nat (IsIrreducibleVariety.nonempty hW.1)
  have hmd : m ≤ d := by
    have := (vdim_mono hW.2.1).trans hd
    rw [hm] at this
    exact_mod_cast this
  rw [wt_of_vdim hm]
  gcongr

omit [Fintype ι] in
/-- Noetherianity: an intersection of closed sets is a finite sub-intersection. -/
private theorem exists_finset_biInter_subset [Finite ι] {I : Type} (Z : I → Set (ι → L))
    (hZ : ∀ i, IsZariskiClosed (Z i)) : ∃ J : Finset I, (⋂ j ∈ J, Z j) ⊆ ⋂ i, Z i := by
  classical
  have hcl : ∀ J : Finset I, IsZariskiClosed (⋂ j ∈ J, Z j) := fun J =>
    StarAux.isZariskiClosed_iInter' _ fun j => StarAux.isZariskiClosed_iInter' _ fun _ => hZ j
  let a : Set (Ideal (MvPolynomial ι L)) :=
    {P | ∃ J : Finset I, P = vanishingIdeal L (⋂ j ∈ J, Z j)}
  obtain ⟨P, ⟨J, rfl⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherianRing (MvPolynomial ι L)) a
      ⟨_, ∅, rfl⟩
  refine ⟨J, Set.subset_iInter fun i => ?_⟩
  have hsub : (⋂ j ∈ insert i J, Z j) ⊆ ⋂ j ∈ J, Z j :=
    Set.biInter_subset_biInter_left (Finset.coe_subset.2 (Finset.subset_insert i J))
  have hle := vanishingIdeal_anti_mono (k := L) hsub
  have heq : vanishingIdeal L (⋂ j ∈ J, Z j) = vanishingIdeal L (⋂ j ∈ insert i J, Z j) :=
    eq_of_le_of_not_lt hle (hmax _ ⟨insert i J, rfl⟩)
  have hJ : (⋂ j ∈ J, Z j) = ⋂ j ∈ insert i J, Z j := by
    rw [← (hcl J : zeroLocus L _ = _), ← (hcl (insert i J) : zeroLocus L _ = _), heq]
  rw [hJ]
  exact Set.biInter_subset_of_mem (Finset.mem_insert_self i J)

end Aux

/-- **Lemma 3.1** (BDH), multiplied by `D^d`. If all `Z_i` (`I` nonempty) are closed, of dimension
`≤ d` and degree `≤ D`, then the components `W` of `⋂ Z_i` satisfy `∑ deg W · D^{dim W} ≤
D^{d+1}`. -/
theorem sum_components_le (hT : TextbookFacts) [IsAlgClosed L] {ι I : Type} [Fintype ι]
    [Nonempty I] (Z : I → Set (ι → L)) (hZ : ∀ i, IsZariskiClosed (Z i)) {d D : ℕ} (hD : 1 ≤ D)
    (hd : ∀ i, vdim (Z i) ≤ d) (hdeg : ∀ i, varietyDegree (Z i) ≤ D) :
    (∑ᶠ W ∈ {W | IsIrredComponent W (⋂ i, Z i)},
      varietyDegree W * (D : ℕ∞) ^ ((WithBot.unbotD 0 (vdim W)).toNat)) ≤ (D : ℕ∞) ^ (d + 1) := by
  classical
  have hP : DegreeProdThm := hT.2.2.2.2.2.2.1
  obtain ⟨i₀⟩ := ‹Nonempty I›
  obtain ⟨J, hJ⟩ := exists_finset_biInter_subset Z hZ
  have hEq : (⋂ i, Z i) = Z i₀ ∩ ⋂ j ∈ J, Z j :=
    Set.Subset.antisymm
      (Set.subset_inter (Set.iInter_subset _ _)
        (Set.subset_iInter₂ fun j _ => Set.iInter_subset _ j))
      (Set.inter_subset_right.trans hJ)
  have key : ∀ J' : Finset I, IsZariskiClosed (Z i₀ ∩ ⋂ j ∈ J', Z j) ∧
      phi D (Z i₀ ∩ ⋂ j ∈ J', Z j) ≤ phi D (Z i₀) := by
    intro J'
    induction J' using Finset.induction_on with
    | empty => simpa using hZ i₀
    | insert b s _ ih =>
      have h : (Z i₀ ∩ ⋂ j ∈ insert b s, Z j) = (Z i₀ ∩ ⋂ j ∈ s, Z j) ∩ Z b := by
        rw [Finset.set_biInter_insert]
        ac_rfl
      rw [h]
      exact ⟨isZariskiClosed_inter ih.1 (hZ b),
        (phi_inter_le hP hD ih.1 (hZ b) (hdeg b)).trans ih.2⟩
  have h1 : phi D (⋂ i, Z i) ≤ phi D (Z i₀) := hEq ▸ (key J).2
  calc _ = phi D (⋂ i, Z i) := rfl
    _ ≤ phi D (Z i₀) := h1
    _ ≤ varietyDegree (Z i₀) * (D : ℕ∞) ^ d := phi_le hD (hZ i₀) (hd i₀)
    _ ≤ (D : ℕ∞) * (D : ℕ∞) ^ d := by gcongr; exact hdeg i₀
    _ = (D : ℕ∞) ^ (d + 1) := by ring

/-- **Remark 3.4** (BDH). An intersection of closed sets of dimension `≤ d` and degree `≤ D` has
degree `≤ D^{d+1}`. -/
theorem varietyDegree_iInter_le (hT : TextbookFacts) [IsAlgClosed L] {ι I : Type} [Fintype ι]
    [Nonempty I] (Z : I → Set (ι → L)) (hZ : ∀ i, IsZariskiClosed (Z i)) {d D : ℕ} (hD : 1 ≤ D)
    (hd : ∀ i, vdim (Z i) ≤ d) (hdeg : ∀ i, varietyDegree (Z i) ≤ D) :
    varietyDegree (⋂ i, Z i) ≤ (D : ℕ∞) ^ (d + 1) := by
  have hcl : IsZariskiClosed (⋂ i, Z i) := StarAux.isZariskiClosed_iInter' Z hZ
  have hD' : (1 : ℕ∞) ≤ D := by exact_mod_cast hD
  refine le_trans ?_ (sum_components_le hT Z hZ hD hd hdeg)
  rw [varietyDegree_eq_sum_components hcl,
    finsum_mem_eq_finite_toFinset_sum _ (finite_setOf_isIrredComponent hcl),
    finsum_mem_eq_finite_toFinset_sum _ (finite_setOf_isIrredComponent hcl)]
  exact Finset.sum_le_sum fun W _ =>
    le_mul_of_one_le_right zero_le (one_le_pow_of_one_le' hD' _)

end BDH21
