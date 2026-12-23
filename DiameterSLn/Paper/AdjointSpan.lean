import DiameterSLn.Paper.Adjoint
import DiameterSLn.Paper.Classical
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.SplitIfs

/-!
# The adjoint representation in coordinates

## Main definitions

* `Matrix.slBasis`: the standard basis of `sl_n(F)`, consisting of the `E_kl` with `k ≠ l` and the
  `E_kk - E_oo` with `k ≠ o`. The coordinates of a matrix are its entries outside `(o, o)`.
* `Matrix.adMat`: the matrix of `Z ↦ g Z g'` in this basis, over any commutative ring.

## Main results

* `Matrix.adAbsIrreducible_iff_span`: `Ad(H)` is absolutely irreducible if and only if it spans the
  full matrix algebra (`lem:F2-algebra`).
* `Matrix.adAbsIrreducible_map_iff`: absolute irreducibility does not depend on the field.
-/

open Module LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

section BaseChange

variable {F K ι : Type*} [Field F] [Field K] [Algebra F K] [Finite ι]

/-- A set of matrices spans the full matrix space over `F` if and only if it does over a larger
field. -/
theorem Matrix.span_eq_top_iff_map (S : Set (Matrix ι ι F)) :
    Submodule.span F S = ⊤ ↔
      Submodule.span K ((fun Z : Matrix ι ι F => Z.map (algebraMap F K)) '' S) = ⊤ := by
  classical
  cases nonempty_fintype ι
  constructor
  · intro h
    set T := Submodule.span K ((fun Z : Matrix ι ι F => Z.map (algebraMap F K)) '' S)
    have hmem : ∀ Z : Matrix ι ι F, Z.map (algebraMap F K) ∈ T := by
      intro Z
      have hZ : Z ∈ Submodule.span F S := h ▸ Submodule.mem_top
      induction hZ using Submodule.span_induction with
      | mem Z hZ => exact Submodule.subset_span ⟨Z, hZ, rfl⟩
      | zero => rw [Matrix.map_zero _ (map_zero _)]; exact T.zero_mem
      | add X Y _ _ hX hY => rw [Matrix.map_add _ (map_add _)]; exact T.add_mem hX hY
      | smul c X _ hX =>
        have : (c • X).map (algebraMap F K) = algebraMap F K c • X.map (algebraMap F K) := by
          ext i j
          simp
        rw [this]
        exact T.smul_mem _ hX
    refine Submodule.eq_top_iff'.2 fun X => ?_
    rw [Matrix.matrix_eq_sum_single X]
    refine T.sum_mem fun i _ => T.sum_mem fun j _ => ?_
    have h1 := T.smul_mem (X i j) (hmem (Matrix.single i j 1))
    rwa [Matrix.map_single, map_one, Matrix.smul_single, smul_eq_mul, mul_one] at h1
  · intro h
    by_contra hne
    obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have hφsum : ∀ Z, φ Z = ∑ i, ∑ j, Z i j * φ (Matrix.single i j 1) := fun Z => by
      conv_lhs => rw [Matrix.matrix_eq_sum_single Z]
      simp only [map_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
    let ψ : Matrix ι ι K →ₗ[K] K :=
      { toFun X := ∑ i, ∑ j, X i j * algebraMap F K (φ (Matrix.single i j 1))
        map_add' X Y := by simp [add_mul, Finset.sum_add_distrib]
        map_smul' c X := by simp [Finset.mul_sum, mul_assoc] }
    have hψ : Submodule.span K ((fun Z : Matrix ι ι F => Z.map (algebraMap F K)) '' S) ≤
        LinearMap.ker ψ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨Z, hZ, rfl⟩
      have h1 : φ Z = 0 := hφ (Submodule.subset_span hZ)
      change ∑ i, ∑ j, Z.map (algebraMap F K) i j * algebraMap F K (φ (Matrix.single i j 1)) = 0
      rw [← map_zero (algebraMap F K), ← h1, hφsum Z]
      simp
    refine hφ0 (LinearMap.ext fun Z => ?_)
    rw [hφsum Z, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have h1 : ψ (Matrix.single i j 1) = 0 := hψ (h ▸ Submodule.mem_top)
    have h2 : ψ (Matrix.single i j 1) = algebraMap F K (φ (Matrix.single i j 1)) := by
      change ∑ a, ∑ b, (Matrix.single i j (1 : K)) a b * _ = _
      rw [Finset.sum_eq_single i (fun a _ ha => by simp [ha.symm]) (by simp),
        Finset.sum_eq_single j (fun b _ hb => by simp [hb.symm]) (by simp)]
      simp
    rw [(map_eq_zero _).1 (h2.symm.trans h1), mul_zero]

end BaseChange

namespace Matrix

section Coordinates

variable {n : Type*} [DecidableEq n]

/-- The index set of the standard basis of `sl_n`: all positions except `(o, o)`. -/
abbrev SlIndex (o : n) := {p : n × n // p ≠ (o, o)}

/-- The standard basis matrices of `sl_n`: `E_kl` for `k ≠ l` and `E_kk - E_oo`. -/
def slElem (R : Type*) [CommRing R] (o : n) (b : SlIndex o) : Matrix n n R :=
  Matrix.single b.1.1 b.1.2 1 - if b.1.1 = b.1.2 then Matrix.single o o 1 else 0

variable {R R' : Type*} [CommRing R] [CommRing R']

theorem slElem_apply (o : n) (a b : SlIndex o) :
    slElem R o b a.1.1 a.1.2 = if a = b then 1 else 0 := by
  obtain ⟨⟨a1, a2⟩, ha⟩ := a
  obtain ⟨⟨b1, b2⟩, hb⟩ := b
  have h1 : (Matrix.single o o (1 : R)) a1 a2 = 0 := by
    rw [Matrix.single_apply, ite_eq_right]
    rintro ⟨rfl, rfl⟩
    exact ha rfl
  have h2 : (if b1 = b2 then Matrix.single o o (1 : R) else 0) a1 a2 = 0 := by
    split_ifs
    · exact h1
    · rfl
  simp only [slElem, Matrix.sub_apply, h2, sub_zero, Matrix.single_apply, Subtype.mk.injEq,
    Prod.mk.injEq, eq_comm]

theorem slElem_map (f : R →+* R') (o : n) (b : SlIndex o) :
    (slElem R o b).map f = slElem R' o b := by
  rw [slElem, slElem, Matrix.map_sub _ (map_sub f), Matrix.map_single, map_one]
  split_ifs
  · rw [Matrix.map_single, map_one]
  · rw [Matrix.map_zero _ (map_zero f)]

variable [Fintype n]

theorem trace_slElem (o : n) (b : SlIndex o) : (slElem R o b).trace = 0 := by
  rw [slElem, Matrix.trace_sub]
  split_ifs with h
  · rw [h, Matrix.trace_single_eq_same, Matrix.trace_single_eq_same, sub_self]
  · rw [Matrix.trace_single_eq_of_ne _ _ _ h, Matrix.trace_zero, sub_zero]

/-- The matrix of `Z ↦ g Z g'` in the standard basis of `sl_n`. For `g' = g⁻¹` this is the matrix
of `Ad(g)`. -/
def adMat (o : n) (g g' : Matrix n n R) : Matrix (SlIndex o) (SlIndex o) R :=
  Matrix.of fun a b => (g * slElem R o b * g') a.1.1 a.1.2

theorem adMat_map (f : R →+* R') (o : n) (g g' : Matrix n n R) :
    (adMat o g g').map f = adMat o (g.map f) (g'.map f) := by
  ext a b
  change f ((g * slElem R o b * g') a.1.1 a.1.2) = (g.map f * slElem R' o b * g'.map f) _ _
  rw [← slElem_map f, ← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_apply]

variable {F : Type*} [Field F]

/-- The coordinates of a trace-zero matrix are its entries outside `(o, o)`. -/
noncomputable def slEquiv (o : n) : sl n F ≃ₗ[F] (SlIndex o → F) :=
  LinearEquiv.ofBijective
    { toFun Z a := Z.val a.1.1 a.1.2
      map_add' _ _ := rfl
      map_smul' _ _ := rfl } (by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun Z hZ => Subtype.ext ?_
      have h1 : ∀ i j, (i, j) ≠ (o, o) → Z.val i j = 0 := fun i j h => congrFun hZ ⟨(i, j), h⟩
      have h2 : Z.val o o = 0 := by
        have h3 := mem_sl_iff.1 Z.2
        exact (Finset.sum_eq_single (f := fun i => Z.val i i) o (fun i _ hi => h1 i i fun h => hi
          (congrArg Prod.fst h)) fun h => absurd (Finset.mem_univ o) h).symm.trans h3
      ext i j
      by_cases h : (i, j) = (o, o)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact h2
      · exact h1 i j h
    · intro c
      refine ⟨∑ b, c b • ⟨slElem F o b, mem_sl_iff.2 (trace_slElem o b)⟩, funext fun a => ?_⟩
      rw [map_sum, Finset.sum_apply, Finset.sum_eq_single a]
      · change c a * slElem F o a a.1.1 a.1.2 = c a
        rw [slElem_apply, ite_eq_left rfl, mul_one]
      · intro b _ hb
        change c b * slElem F o b a.1.1 a.1.2 = 0
        rw [slElem_apply, ite_eq_right hb.symm, mul_zero]
      · simp)

/-- The standard basis of `sl_n(F)`. -/
noncomputable def slBasis (o : n) : Basis (SlIndex o) F (sl n F) := Basis.ofEquivFun (slEquiv o)

theorem slBasis_repr (o : n) (Z : sl n F) (a : SlIndex o) :
    (slBasis o).repr Z a = Z.val a.1.1 a.1.2 := rfl

theorem coe_slBasis (o : n) (b : SlIndex o) : (slBasis o b : sl n F).val = slElem F o b := by
  have : slBasis o b = (⟨slElem F o b, mem_sl_iff.2 (trace_slElem o b)⟩ : sl n F) := by
    refine (slBasis o).repr.injective (Finsupp.ext fun a => ?_)
    rw [Basis.repr_self, slBasis_repr, Finsupp.single_apply]
    refine Eq.trans ?_ (slElem_apply o a b).symm
    simp only [eq_comm]
  rw [this]

theorem toMatrix_adRep (o : n) (g : GL n F) :
    LinearMap.toMatrix (slBasis o) (slBasis o) (adRep n F g) =
      adMat o g.val (g⁻¹ : GL n F).val := by
  ext a b
  rw [LinearMap.toMatrix_apply, slBasis_repr, coe_adRep_apply, coe_slBasis]
  rfl

end Coordinates

section Span

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

/-- The span of `Ad(H)`, in the coordinates of the standard basis of `sl_n`. -/
def adSpan (o : n) (H : Subgroup (SpecialLinearGroup n F)) :
    Submodule F (Matrix (SlIndex o) (SlIndex o) F) :=
  Submodule.span F ((fun g : SpecialLinearGroup n F => adMat o g.val (g⁻¹).val) '' H)

theorem adSpan_eq_map (o : n) (H : Subgroup (SpecialLinearGroup n F)) :
    adSpan o H = (Submodule.span F (Set.range fun g : H =>
      adRep n F (SpecialLinearGroup.toGL g.1))).map
        (LinearMap.toMatrix (slBasis (F := F) o) (slBasis o)).toLinearMap := by
  rw [Submodule.map_span, adSpan, ← Set.range_comp, Set.image_eq_range]
  congr 2
  funext g
  exact (toMatrix_adRep o (SpecialLinearGroup.toGL g.1)).symm

theorem adSpan_eq_top_iff (o : n) (H : Subgroup (SpecialLinearGroup n F)) :
    adSpan o H = ⊤ ↔ Submodule.span F (Set.range fun g : H =>
      adRep n F (SpecialLinearGroup.toGL g.1)) = ⊤ := by
  rw [adSpan_eq_map]
  exact Submodule.map_eq_top_iff

/-- If `Ad(H)` spans `End(sl_n)`, then it is irreducible, over any field. -/
theorem adIrreducible_of_adSpan_eq_top [Nontrivial n] (o : n)
    {H : Subgroup (SpecialLinearGroup n F)} (h : adSpan o H = ⊤) : AdIrreducible H := by
  rw [adSpan_eq_top_iff] at h
  refine (Representation.isIrreducible_iff _).2 ⟨?_, fun L hL => ?_⟩
  · obtain ⟨i, hi⟩ := exists_ne o
    exact ⟨slBasis o ⟨(i, o), fun h => hi (congrArg Prod.fst h)⟩, 0, (slBasis o).ne_zero _⟩
  · have hall : ∀ T : End F (sl n F), ∀ v ∈ L, T v ∈ L := by
      intro T
      have hT : T ∈ Submodule.span F (Set.range fun g : H =>
        adRep n F (SpecialLinearGroup.toGL g.1)) := h ▸ Submodule.mem_top
      induction hT using Submodule.span_induction with
      | mem T hT => obtain ⟨g, rfl⟩ := hT; exact hL g
      | zero => exact fun v _ => L.zero_mem
      | add A B _ _ hA hB => exact fun v hv => L.add_mem (hA v hv) (hB v hv)
      | smul c A _ hA => exact fun v hv => L.smul_mem c (hA v hv)
    by_cases hL0 : L = ⊥
    · exact Or.inl hL0
    · right
      obtain ⟨v, hv, hv0⟩ := L.ne_bot_iff.1 hL0
      obtain ⟨φ, hφ⟩ := not_forall.1 (mt (forall_dual_apply_eq_zero_iff F v).1 hv0)
      refine Submodule.eq_top_iff'.2 fun w => ?_
      have := hall (φ.smulRight ((φ v)⁻¹ • w)) v hv
      rwa [LinearMap.smulRight_apply, smul_smul, mul_inv_cancel₀ hφ, one_smul] at this

/-- Burnside's theorem for `Ad(H)`. -/
theorem AdIrreducible.adSpan_eq_top [IsAlgClosed F] (o : n)
    {H : Subgroup (SpecialLinearGroup n F)} (h : AdIrreducible H) : adSpan o H = ⊤ := by
  rw [adSpan_eq_top_iff]
  obtain ⟨h1, h2⟩ := (Representation.isIrreducible_iff _).1 h
  let ρ := (adRep n F).comp (SpecialLinearGroup.toGL.comp H.subtype)
  have hA := (Algebra.adjoin F (Set.range ρ)).eq_top_of_irreducible fun L hL =>
    h2 L fun g v hv => hL _ (Algebra.subset_adjoin ⟨g, rfl⟩) v hv
  have h3 : Submonoid.closure (Set.range ρ) = MonoidHom.mrange ρ := by
    rw [← MonoidHom.coe_mrange, Submonoid.closure_eq]
  have h4 := Algebra.adjoin_eq_span F (Set.range ρ)
  rw [hA, h3, Algebra.top_toSubmodule, MonoidHom.coe_mrange] at h4
  exact h4.symm

theorem adSpan_map_eq_top_iff {K : Type*} [Field K] [Algebra F K] (o : n)
    (H : Subgroup (SpecialLinearGroup n F)) :
    adSpan o (H.map (SpecialLinearGroup.map (algebraMap F K))) = ⊤ ↔ adSpan o H = ⊤ := by
  rw [adSpan, adSpan, span_eq_top_iff_map (F := F) (K := K), Subgroup.coe_map, Set.image_image,
    Set.image_image]
  have : ∀ g : SpecialLinearGroup n F,
      adMat o (SpecialLinearGroup.map (algebraMap F K) g).val
        ((SpecialLinearGroup.map (algebraMap F K) g)⁻¹).val =
      (adMat o g.val (g⁻¹).val).map (algebraMap F K) := fun g => by
    rw [adMat_map, ← map_inv]
    rfl
  simp only [this]

/-- `lem:F2-algebra`: `Ad(H)` is absolutely irreducible if and only if it spans `End(sl_n(F))`. -/
theorem adAbsIrreducible_iff_span [Nontrivial n] (o : n) (H : Subgroup (SpecialLinearGroup n F)) :
    AdAbsIrreducible H ↔ adSpan o H = ⊤ := by
  rw [← adSpan_map_eq_top_iff (K := AlgebraicClosure F) o H]
  exact ⟨fun h => h.adSpan_eq_top o, adIrreducible_of_adSpan_eq_top o⟩

theorem AdAbsIrreducible.nontrivial {H : Subgroup (SpecialLinearGroup n F)}
    (h : AdAbsIrreducible H) : Nontrivial n := AdIrreducible.nontrivial h

theorem AdAbsIrreducible.adIrreducible {H : Subgroup (SpecialLinearGroup n F)}
    (h : AdAbsIrreducible H) : AdIrreducible H := by
  have := h.nontrivial
  obtain ⟨o⟩ := (inferInstance : Nonempty n)
  exact adIrreducible_of_adSpan_eq_top o ((adAbsIrreducible_iff_span o H).1 h)

/-- Absolute irreducibility does not depend on the field. -/
theorem adAbsIrreducible_map_iff {K : Type*} [Field K] [Algebra F K]
    (H : Subgroup (SpecialLinearGroup n F)) :
    AdAbsIrreducible (H.map (SpecialLinearGroup.map (algebraMap F K))) ↔ AdAbsIrreducible H := by
  by_cases hn : Nontrivial n
  · obtain ⟨o⟩ := (inferInstance : Nonempty n)
    rw [adAbsIrreducible_iff_span o, adAbsIrreducible_iff_span o, adSpan_map_eq_top_iff]
  · exact ⟨fun h => absurd h.nontrivial hn, fun h => absurd h.nontrivial hn⟩

end Span

end Matrix
