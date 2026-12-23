import DiameterSLn.External.Statements.LarsenPink
import DiameterSLn.Paper.Full
import DiameterSLn.Paper.PolyAd
import DiameterSLn.Paper.PolyWords
import DiameterSLn.Paper.Sandwich
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Push

/-!
# Strongly full triples (§6.2)

## Main definitions and results

* `IsStronglyFull`: the conditions (F1), (F2′), (F3′) on the Gram matrix of a triple
  (`def:strongly-full`).
* `isStronglyFull_map_iff`: strong fullness does not depend on the field, by (`eq:F2rank`) and
  Lemma 6.5 (`lem:fieldindep`), as in the paper before Proposition 6.9.
* `isSufficientlyGeneral_of_polyAdDense`: Lemma 6.4 (`lem:fullq`).
-/

open Module Matrix Matrix.SpecialLinearGroup MvPolynomial

section BlockGen

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {s : ℕ} {F : Type*} [Field F]

open Classical in
/-- The generators `1 + E_j Γ` of the block group and their inverses, as a family indexed by
`κ × Bool` (with `1` in place of `1 + E_j Γ` when its determinant is not `1`). -/
noncomputable def blockGen (Γ : Matrix (κ × Fin s) (κ × Fin s) F) (jb : κ × Bool) :
    SpecialLinearGroup (κ × Fin s) F :=
  if h : (1 + blockSingle jb.1 1 * Γ).det = 1 then
    (bif jb.2 then (⟨_, h⟩ : SpecialLinearGroup (κ × Fin s) F)⁻¹ else ⟨_, h⟩)
  else 1

theorem blockGen_inv (Γ : Matrix (κ × Fin s) (κ × Fin s) F) (jb : κ × Bool) :
    ∃ jb', blockGen Γ jb' = (blockGen Γ jb)⁻¹ := by
  obtain ⟨j, b⟩ := jb
  refine ⟨(j, !b), ?_⟩
  by_cases h : (1 + blockSingle j 1 * Γ).det = 1
  · cases b
    · simp only [blockGen, h, dite_true]
      rfl
    · simp only [blockGen, h, dite_true]
      exact (inv_inv _).symm
  · simp only [blockGen, h, dite_false, inv_one]

theorem closure_range_blockGen (Γ : Matrix (κ × Fin s) (κ × Fin s) F) :
    Subgroup.closure (Set.range (blockGen Γ)) = blockGroup Γ := by
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) ((Subgroup.closure_le _).2 ?_)
  · rintro _ ⟨⟨j, b⟩, rfl⟩
    by_cases h : (1 + blockSingle j 1 * Γ).det = 1
    · have hm : (⟨_, h⟩ : SpecialLinearGroup (κ × Fin s) F) ∈ blockGroup Γ :=
        Subgroup.subset_closure ⟨j, rfl⟩
      cases b
      · simp only [blockGen, h, dite_true]
        exact hm
      · simp only [blockGen, h, dite_true]
        exact inv_mem hm
    · simp only [blockGen, h, dite_false]
      exact one_mem _
  · rintro g ⟨j, hg⟩
    have h : (1 + blockSingle j 1 * Γ).det = 1 := hg ▸ g.2
    refine Subgroup.subset_closure ⟨(j, false), ?_⟩
    simp only [blockGen, h, dite_true]
    exact Subtype.ext hg.symm

theorem blockGen_map {K : Type*} [Field K] [Algebra F K] (Γ : Matrix (κ × Fin s) (κ × Fin s) F)
    (jb : κ × Bool) :
    blockGen (Γ.map (algebraMap F K)) jb =
      SpecialLinearGroup.map (algebraMap F K) (blockGen Γ jb) := by
  obtain ⟨j, b⟩ := jb
  have hd : (1 + blockSingle j 1 * Γ.map (algebraMap F K)).det =
      algebraMap F K (1 + blockSingle j 1 * Γ).det := by
    rw [← one_add_blockSingle_mul_map, RingHom.map_det]
    rfl
  by_cases h : (1 + blockSingle j 1 * Γ).det = 1
  · have h' : (1 + blockSingle j 1 * Γ.map (algebraMap F K)).det = 1 := by rw [hd, h, map_one]
    have e : (⟨_, h'⟩ : SpecialLinearGroup (κ × Fin s) K) =
        SpecialLinearGroup.map (algebraMap F K) ⟨_, h⟩ :=
      Subtype.ext (one_add_blockSingle_mul_map _ _ _).symm
    cases b
    · simp only [blockGen, h, h', dite_true]
      exact e
    · simp only [blockGen, h, h', dite_true]
      rw [e]
      exact (map_inv _ _).symm
  · have h' : (1 + blockSingle j 1 * Γ.map (algebraMap F K)).det ≠ 1 := by
      rw [hd]
      intro h1
      exact h ((algebraMap F K).injective (by rw [h1, map_one]))
    simp only [blockGen, h, h', dite_false, map_one]

end BlockGen

section Def

variable {s : ℕ} {F : Type*} [Field F]

/-- **Strongly full triples** (`def:strongly-full`): the Gram matrix `Γ` of a triple of conjugates
of an element of support `s` satisfies (F1) `Γ` is invertible, (F2′) the polynomials of degree at
most `B` in the entries of `End(sl_N(F̄))` vanishing on `Ad(H)` vanish on `PGL_N(F̄)`, where
`H = blockGroup Γ`, and (F3′) `|H| > N K`; here `N = 3 s`, and `B = B(N)`, `K = K(N)`. The
coordinates of `End(sl_N)` are those of the standard basis of `sl_N` determined by the index `o`. -/
structure IsStronglyFull (B K : ℕ) (o : Fin 3 × Fin s)
    (Γ : Matrix (Fin 3 × Fin s) (Fin 3 × Fin s) F) : Prop where
  /-- (F1): `Γ` is invertible. -/
  isUnit : IsUnit Γ
  /-- (F2′): polynomial equations of degree at most `B` on `Ad(H)` hold on `PGL_N(F̄)`. -/
  polyAdDense : IsPolyAdDense o B
    ((blockGroup Γ).map (SpecialLinearGroup.map (algebraMap F (AlgebraicClosure F))))
  /-- (F3′): `|H| > N K(N)`. -/
  lt_card : ((3 * s * K : ℕ) : ℕ∞) < ENat.card (blockGroup Γ)

/-- Strong fullness does not depend on the field (§6.2, before Proposition 6.9). As in the paper,
(F1) and (F3′) are clear, and for (F2′) neither side of (`eq:F2rank`) changes: the matrix
`(μ(Ad(w)))_{w, μ}` over the larger field is the image of the one over `F̄` (`wordMat_map`), so it
has the same rank (`Matrix.rank_map_ringHom`), and `HF(B)` is the same by Lemma 6.5
(`hilbertFn_map`). -/
theorem isStronglyFull_map_iff {K' : Type*} [Field K'] [Algebra F K'] (B K : ℕ)
    (o : Fin 3 × Fin s) (Γ : Matrix (Fin 3 × Fin s) (Fin 3 × Fin s) F) :
    IsStronglyFull B K o (Γ.map (algebraMap F K')) ↔ IsStronglyFull B K o Γ := by
  have e1 := Matrix.isUnit_map_algebraMap_iff (K := K') Γ
  have e3 := card_blockGroup_map (K := K') Γ
  have e2 : IsPolyAdDense o B ((blockGroup (Γ.map (algebraMap F K'))).map
      (SpecialLinearGroup.map (algebraMap K' (AlgebraicClosure K')))) ↔
      IsPolyAdDense o B ((blockGroup Γ).map
        (SpecialLinearGroup.map (algebraMap F (AlgebraicClosure F)))) := by
    let φ : AlgebraicClosure F →+* AlgebraicClosure K' :=
      (IsAlgClosed.lift (M := AlgebraicClosure K') (R := F)).toRingHom
    have hφ : φ.comp (algebraMap F (AlgebraicClosure F)) =
        (algebraMap K' (AlgebraicClosure K')).comp (algebraMap F K') := by
      ext x
      exact (AlgHom.commutes (IsAlgClosed.lift (M := AlgebraicClosure K') (R := F)) x).trans
        (IsScalarTower.algebraMap_apply F K' (AlgebraicClosure K') x)
    -- `H` is generated by the family `gens`, closed under inverses
    set gens : Fin 3 × Bool → SpecialLinearGroup (Fin 3 × Fin s) (AlgebraicClosure F) :=
      fun j => SpecialLinearGroup.map (algebraMap F (AlgebraicClosure F)) (blockGen Γ j) with hgens
    have hinv : ∀ j, ∃ j', gens j' = (gens j)⁻¹ := fun j => by
      obtain ⟨j', hj'⟩ := blockGen_inv Γ j
      exact ⟨j', by simp only [gens, hj', map_inv]⟩
    have hinv' : ∀ j, ∃ j', SpecialLinearGroup.map φ (gens j') =
        (SpecialLinearGroup.map φ (gens j))⁻¹ := fun j => by
      obtain ⟨j', hj'⟩ := hinv j
      exact ⟨j', by rw [hj', map_inv]⟩
    have hH : (blockGroup Γ).map (SpecialLinearGroup.map (algebraMap F (AlgebraicClosure F))) =
        Subgroup.closure (Set.range gens) := by
      rw [← closure_range_blockGen, MonoidHom.map_closure, ← Set.range_comp]
      rfl
    -- over the larger field, `H` is generated by the images of the same generators
    have hH' : (blockGroup (Γ.map (algebraMap F K'))).map
        (SpecialLinearGroup.map (algebraMap K' (AlgebraicClosure K'))) =
        Subgroup.closure (Set.range fun j => SpecialLinearGroup.map φ (gens j)) := by
      rw [← closure_range_blockGen, MonoidHom.map_closure, ← Set.range_comp]
      refine congrArg _ (congrArg Set.range (funext fun j => ?_))
      rw [Function.comp_apply, blockGen_map]
      refine Subtype.ext (Matrix.ext fun a b => ?_)
      change algebraMap K' (AlgebraicClosure K') (algebraMap F K' ((blockGen Γ j).val a b)) =
        φ (algebraMap F (AlgebraicClosure F) ((blockGen Γ j).val a b))
      exact (congrArg (fun f : F →+* AlgebraicClosure K' => f ((blockGen Γ j).val a b)) hφ).symm
    -- (`eq:F2rank`): the matrix is the same, and `HF(B)` is the same by Lemma 6.5
    rw [hH, hH', isPolyAdDense_closure_iff_rank o _ hinv', isPolyAdDense_closure_iff_rank o _ hinv,
      wordMat_map, Matrix.rank_map_ringHom, hilbertFn_map o φ]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨e1.1 h1, e2.1 h2, e3 ▸ h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨e1.2 h1, e2.2 h2, e3.symm ▸ h3⟩⟩

end Def

section FullQ

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (o : ι) {Ω : Type*} [Field Ω]

/-- `|Ad(H)| ≥ |H| / N`: the kernel of `Ad` on `SL_N` has at most `N` elements. -/
theorem natCard_le_mul_natCard_map_adSL (H : Subgroup (SpecialLinearGroup ι Ω)) :
    Nat.card H ≤ Fintype.card ι * Nat.card (H.map (adSL o)) := by
  obtain ⟨hfin, hker⟩ := finite_ker_adSL (F := Ω) o
  let f := (adSL (F := Ω) o).subgroupMap H
  have hsurj : Function.Surjective f := (adSL o).subgroupMap_surjective H
  have hkerle : Nat.card f.ker ≤ Fintype.card ι := by
    refine le_trans (Nat.card_le_card_of_injective
      (fun x : f.ker => (⟨x.1.1, ?_⟩ : (adSL (F := Ω) o).ker)) ?_) hker
    · have := x.2
      rw [MonoidHom.mem_ker] at this ⊢
      exact congrArg Subtype.val this
    · intro a b hab
      have : (a.1.1 : SpecialLinearGroup ι Ω) = b.1.1 :=
        congrArg (fun z : (adSL (F := Ω) o).ker => z.1) hab
      exact Subtype.ext (Subtype.ext this)
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  have h2 : Nat.card (H ⧸ f.ker) = Nat.card (H.map (adSL o)) :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hsurj).toEquiv
  rw [h1, h2, mul_comm]
  exact Nat.mul_le_mul_right _ hkerle


/-- **Lemma 6.4** (`lem:fullq`), assuming Heintz's theorem: a finite subgroup `H ≤ SL_N(Ω)`, for an
algebraically closed field `Ω`, which satisfies (F2′) and (F3′) satisfies the hypotheses of
Theorem 6.1. -/
theorem isSufficientlyGeneral_of_polyAdDense (hHeintz : HeintzThm) {Ω : Type} [Field Ω]
    [IsAlgClosed Ω] {ι : Type} [Fintype ι] [DecidableEq ι] (o : ι) (B K : ℕ)
    (H : Subgroup (SpecialLinearGroup ι Ω)) [Finite H] (hF2 : IsPolyAdDense o B H)
    (hF3 : Fintype.card ι * K < Nat.card H) : IsSufficientlyGeneral B K o H := by
  refine ⟨?_, fun H' hH' hdeg hle => ?_⟩
  · have h1 := natCard_le_mul_natCard_map_adSL o H
    have hN : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨o⟩
    by_contra hK
    push Not at hK
    have := Nat.mul_le_mul_left (Fintype.card ι) hK
    omega
  · by_contra hne
    obtain ⟨x, hxP, hxH'⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hH'.1 hne)
    obtain ⟨g₀, rfl⟩ := hxP
    have hxV : (fun c : SlIndex o × SlIndex o => (adSL o g₀).val c.1 c.2) ∉ entrySet H' := by
      rintro ⟨y, hy, hyx⟩
      refine hxH' ?_
      have : y = adSL o g₀ := Units.ext (Matrix.ext fun i j =>
        congrFun hyx (i, j))
      exact this ▸ hy
    obtain ⟨f, hfdeg, hfV, hfx⟩ :=
      exists_eval_ne_zero_of_varietyDegree_le hHeintz hH'.2 hdeg hxV
    refine hfx ?_
    rw [← adPoint_eq_adSL]
    exact hF2 f hfdeg (fun g hg => by
      rw [adPoint_eq_adSL]
      exact hfV _ ⟨adSL o g, hle ⟨g, hg, rfl⟩, rfl⟩) g₀

end FullQ

section FullQFinite

variable {ι : Type} [Fintype ι] [DecidableEq ι] (o : ι)

/-- **Lemma 6.4** (`lem:fullq`): let `H ≤ SL_N(F)`, for a finite field `F` of characteristic `p`,
satisfy (F2′) and (F3′). Then its image in `SL_N(F̄_p)` under any embedding `ε` of `F` satisfies the
hypotheses of Theorem 6.1. -/
theorem isSufficientlyGeneral_map_of_polyAdDense (hHeintz : HeintzThm) {p : ℕ} [Fact p.Prime]
    {F : Type} [Field F] [Finite F] (B K : ℕ) (H : Subgroup (SpecialLinearGroup ι F))
    (hF2 : IsPolyAdDense o B (H.map (SpecialLinearGroup.map (algebraMap F (AlgebraicClosure F)))))
    (hF3 : ((Fintype.card ι * K : ℕ) : ℕ∞) < ENat.card H)
    (ε : F →+* AlgebraicClosure (ZMod p)) :
    IsSufficientlyGeneral B K o (H.map (SpecialLinearGroup.map ε)) := by
  let _ : Algebra F (AlgebraicClosure (ZMod p)) := ε.toAlgebra
  let ψ : AlgebraicClosure F →+* AlgebraicClosure (ZMod p) :=
    (IsAlgClosed.lift (R := F) (S := AlgebraicClosure F) (M := AlgebraicClosure (ZMod p))).toRingHom
  have hψ : ψ.comp (algebraMap F (AlgebraicClosure F)) = ε :=
    RingHom.ext fun x => AlgHom.commutes
      (IsAlgClosed.lift (R := F) (S := AlgebraicClosure F) (M := AlgebraicClosure (ZMod p))) x
  have hmap : H.map (SpecialLinearGroup.map ε) =
      (H.map (SpecialLinearGroup.map (algebraMap F (AlgebraicClosure F)))).map
        (SpecialLinearGroup.map ψ) := by
    rw [Subgroup.map_map]
    congr 1
    ext g : 1
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    exact (congrArg (fun f : F →+* AlgebraicClosure (ZMod p) => f (g.val i j)) hψ).symm
  have hinj : Function.Injective (SpecialLinearGroup.map (n := ι) ε) := fun a b hab =>
    Subtype.ext (Matrix.map_injective ε.injective (congrArg Subtype.val hab))
  have hfin : Finite H := by
    have : Finite (SpecialLinearGroup ι F) :=
      Finite.of_injective (fun g : SpecialLinearGroup ι F => g.val) Subtype.val_injective
    infer_instance
  have hcard : Nat.card (H.map (SpecialLinearGroup.map ε)) = Nat.card H :=
    Nat.card_congr (H.equivMapOfInjective _ hinj).toEquiv.symm
  have hfinm : Finite (H.map (SpecialLinearGroup.map ε)) := by
    exact Finite.of_equiv H (H.equivMapOfInjective _ hinj).toEquiv
  have hdense : IsPolyAdDense o B (H.map (SpecialLinearGroup.map ε)) := by
    rw [hmap]
    exact (isPolyAdDense_map_iff o ψ B _).2 hF2
  refine isSufficientlyGeneral_of_polyAdDense hHeintz o B K _ hdense ?_
  rw [hcard]
  rw [ENat.card_eq_coe_natCard, Nat.cast_lt] at hF3
  exact hF3

end FullQFinite
