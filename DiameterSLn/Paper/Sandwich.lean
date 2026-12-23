import DiameterSLn.External.Statements.LarsenPink
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.IsPerfect
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Finite subgroups of `PGL_N` (§6.1)

## Main results

* `exists_fixedPGL_eq`: Lemma 6.2 (`lem:fixedpoints`).
* `exists_conj_contains`: Corollary 6.3 (`cor:sandwich`).
-/

open Matrix Matrix.SpecialLinearGroup MvPolynomial
open scoped commutatorElement

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

/-- `SL_N(q')`, the group of matrices fixed by `τ`, is perfect. -/
theorem isPerfect_slFixed (τ : F →+* F) (hn : 3 ≤ Fintype.card n) :
    Group.IsPerfect (slFixed τ : Subgroup (SpecialLinearGroup n F)) := by
  let k : Subfield F := RingHom.eqLocusField τ (RingHom.id F)
  have hk : (slFixed τ : Subgroup (SpecialLinearGroup n F)) =
      (SpecialLinearGroup.map (n := n) k.subtype).range := by
    ext g
    constructor
    · intro hg
      have h1 : g.val.map τ = g.val := hg
      let M : Matrix n n k := Matrix.of fun i j => ⟨g.val i j, congrFun (congrFun h1 i) j⟩
      have hM : M.map k.subtype = g.val := rfl
      have hdet : M.det = 1 := k.subtype.injective (by
        rw [RingHom.map_det, RingHom.mapMatrix_apply, hM, map_one]
        exact g.2)
      exact ⟨⟨M, hdet⟩, Subtype.ext hM⟩
    · rintro ⟨g, rfl⟩
      exact Matrix.ext fun i j => (g.val i j).2
  have := SpecialLinearGroup.isPerfect (n := n) k hn
  rw [hk]
  exact Group.IsPerfect.range _

section Index

variable (o : n) {M : Subgroup (GL n F)}

theorem map_adSL_le : (M.comap toGL).map (adSL o) ≤ M.map (adGL o) := by
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨toGL g, hg, rfl⟩

/-- The derived subgroup of `Ad(M)` is `Ad(L)`, if `L = M ∩ SL_N` is perfect. -/
theorem commutator_map_adGL
    (hL : Group.IsPerfect (M.comap toGL : Subgroup (SpecialLinearGroup n F))) :
    ⁅M.map (adGL o), M.map (adGL o)⁆ = (M.comap toGL).map (adSL o) := by
  refine le_antisymm ?_ ?_
  · rw [← Subgroup.map_commutator]
    rintro _ ⟨x, hx, rfl⟩
    have hxM : x ∈ M := (Subgroup.commutator_le.2 fun a ha b hb => by
      rw [commutatorElement_def]
      exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)) hx
    have hdet : x.val.det = 1 := by
      have h1 : ⁅M, M⁆ ≤ (Matrix.GeneralLinearGroup.det (n := n) (R := F)).ker :=
        Subgroup.commutator_le.2 fun a _ b _ => by
          rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm,
            mul_comm]
      exact congrArg Units.val (MonoidHom.mem_ker.1 (h1 hx))
    have hg : toGL (⟨x.val, hdet⟩ : SpecialLinearGroup n F) = x := Units.ext rfl
    exact ⟨⟨x.val, hdet⟩, by
      change toGL _ ∈ M
      rwa [hg], congrArg (adGL o) hg⟩
  · conv_lhs => rw [← Subgroup.isPerfect_iff.1 hL, Subgroup.map_commutator]
    exact Subgroup.commutator_mono (map_adSL_le o) (map_adSL_le o)

/-- The index of `Ad(L)` in `Ad(M)` is at most `N`, if the scalar matrices in `M` form a finite
group `C` and the determinants of the elements of `M` lie in `C`. -/
theorem relIndex_map_adSL_le (hdet : ∀ x ∈ M, GeneralLinearGroup.scalar n
      (GeneralLinearGroup.det x) ∈ M)
    (hfin : Finite (M.comap (GeneralLinearGroup.scalar n) : Subgroup Fˣ)) :
    ((M.comap toGL).map (adSL o)).relIndex (M.map (adGL o)) ≠ 0 ∧
      ((M.comap toGL).map (adSL o)).relIndex (M.map (adGL o)) ≤ Fintype.card n := by
  set C : Subgroup Fˣ := M.comap (GeneralLinearGroup.scalar n) with hC
  have hN : 0 < Fintype.card n := Fintype.card_pos_iff.2 ⟨o⟩
  let P : Subgroup C := (powMonoidHom (Fintype.card n) : C →* C).range
  have hP : P.index ≠ 0 ∧ P.index ≤ Fintype.card n := by
    refine ⟨Subgroup.index_ne_zero_of_finite, ?_⟩
    rw [IsCyclic.index_powMonoidHom_range]
    exact Nat.gcd_le_right _ hN
  let δ : M →* C := ((GeneralLinearGroup.det (n := n) (R := F)).comp M.subtype).codRestrict C
    fun x => hdet x.1 x.2
  let f : M →* GL (SlIndex o) F := (adGL o).comp M.subtype
  have hf : f.range = M.map (adGL o) := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have hle : P.comap δ ≤ ((M.comap toGL).map (adSL o)).comap f := by
    rintro ⟨x, hx⟩ ⟨z, hz⟩
    have hz' : (z : Fˣ) ^ Fintype.card n = GeneralLinearGroup.det x := congrArg Subtype.val hz
    set y := (GeneralLinearGroup.scalar n (z : Fˣ))⁻¹ * x with hy
    have hyM : y ∈ M := mul_mem (inv_mem z.2) hx
    have hydet : y.val.det = 1 := by
      have h1 : GeneralLinearGroup.det y = 1 := by
        rw [hy, map_mul, map_inv, ← hz']
        refine inv_mul_eq_one.2 (Units.ext ?_)
        simp
      exact congrArg Units.val h1
    have hg : toGL (⟨y.val, hydet⟩ : SpecialLinearGroup n F) = y := Units.ext rfl
    have hs : adGL o (GeneralLinearGroup.scalar n (z : Fˣ)) = 1 :=
      (adGL_eq_one_iff o _).2 ⟨((z : Fˣ) : F), by
        rw [Matrix.smul_one_eq_diagonal]
        rfl⟩
    refine ⟨⟨y.val, hydet⟩, by
      change toGL _ ∈ M
      rwa [hg], ?_⟩
    change adGL o (toGL _) = adGL o x
    rw [hg, hy, map_mul, map_inv, hs, inv_one, one_mul]
  have h1 : ((M.comap toGL).map (adSL o)).relIndex (M.map (adGL o)) ∣ P.index := by
    rw [← hf, ← Subgroup.index_comap]
    refine (Subgroup.index_dvd_of_le hle).trans ?_
    rw [Subgroup.index_comap]
    exact Subgroup.relIndex_dvd_index_of_normal _ _
  exact ⟨fun h0 => hP.1 (Nat.eq_zero_of_zero_dvd (h0 ▸ h1)),
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hP.1) h1).trans hP.2⟩

end Index

section Frobenius

variable {p : ℕ} [Fact p.Prime] [CharP F p] {e : ℕ}

theorem scalar_mem_glFixed {τ : F →+* F} {c : Fˣ} [Nonempty n] :
    GeneralLinearGroup.scalar n c ∈ glFixed τ ↔ τ c = c := by
  have hs : (GeneralLinearGroup.scalar n c).val = Matrix.diagonal fun _ => (c : F) := rfl
  rw [mem_glFixed, hs, Matrix.diagonal_map (map_zero τ)]
  constructor
  · intro h
    obtain ⟨i⟩ := ‹Nonempty n›
    simpa using congrFun (congrFun h i) i
  · intro h
    rw [h]

theorem scalar_mem_guFixed {τ : F →+* F} {c : Fˣ} [Nonempty n] :
    GeneralLinearGroup.scalar n c ∈ guFixed τ ↔ τ c * c = 1 := by
  have hs : (GeneralLinearGroup.scalar n c).val = Matrix.diagonal fun _ => (c : F) := rfl
  rw [mem_guFixed, hs, Matrix.diagonal_map (map_zero τ), Matrix.diagonal_transpose,
    Matrix.diagonal_mul_diagonal]
  constructor
  · intro h
    obtain ⟨i⟩ := ‹Nonempty n›
    simpa using congrFun (congrFun h i) i
  · intro h
    rw [h, Matrix.diagonal_one]

/-- The groups `GL_N(q')` and `GU_N(q')` satisfy the assumptions of `relIndex_map_adSL_le`. -/
theorem relIndex_map_adSL_le_of_eq (o : n) (he : 1 ≤ e) {M : Subgroup (GL n F)}
    (hM : M = glFixed (iterateFrobenius F p e) ∨ M = guFixed (iterateFrobenius F p e)) :
    ((M.comap toGL).map (adSL o)).relIndex (M.map (adGL o)) ≠ 0 ∧
      ((M.comap toGL).map (adSL o)).relIndex (M.map (adGL o)) ≤ Fintype.card n := by
  have : Nonempty n := ⟨o⟩
  have hq : 1 < p ^ e := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  have hfin : ∀ (k : ℕ) (_ : 0 < k) (C : Subgroup Fˣ), (∀ c ∈ C, c ^ k = 1) → Finite C := by
    intro k hk C hC
    have : NeZero k := ⟨hk.ne'⟩
    have h1 : C ≤ rootsOfUnity k F := fun c hc => (mem_rootsOfUnity k c).2 (hC c hc)
    exact Finite.of_injective _ (Subgroup.inclusion_injective h1)
  rcases hM with rfl | rfl
  · refine relIndex_map_adSL_le o (fun x hx => scalar_mem_glFixed.2 ?_)
      (hfin (p ^ e - 1) (Nat.sub_pos_of_lt hq) _ fun c hc => ?_)
    · change iterateFrobenius F p e x.val.det = x.val.det
      rw [RingHom.map_det, RingHom.mapMatrix_apply, mem_glFixed.1 hx]
    · have h1 : (c : F) ^ p ^ e = c := scalar_mem_glFixed.1 hc
      have h2 : c ^ p ^ e = c := Units.ext (by rw [Units.val_pow_eq_pow_val, h1])
      rw [← Nat.sub_add_cancel hq.le, pow_succ] at h2
      exact mul_eq_right.1 h2
  · refine relIndex_map_adSL_le o (fun x hx => scalar_mem_guFixed.2 ?_)
      (hfin (p ^ e + 1) (Nat.succ_pos _) _ fun c hc => ?_)
    · change iterateFrobenius F p e x.val.det * x.val.det = 1
      have h1 := congrArg Matrix.det (mem_guFixed.1 hx)
      rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← RingHom.mapMatrix_apply,
        ← RingHom.map_det] at h1
    · have h1 : (c : F) ^ p ^ e * c = 1 := scalar_mem_guFixed.1 hc
      exact Units.ext (by rw [Units.val_pow_eq_pow_val, pow_succ, h1, Units.val_one])

/-- `SL_N(q')` and `SU_N(q')` are perfect for `N ≥ 4`. -/
theorem isPerfect_comap_toGL [IsAlgClosed F] (hn : 4 ≤ Fintype.card n) (he : 1 ≤ e)
    {M : Subgroup (GL n F)}
    (hM : M = glFixed (iterateFrobenius F p e) ∨ M = guFixed (iterateFrobenius F p e)) :
    Group.IsPerfect (M.comap toGL : Subgroup (SpecialLinearGroup n F)) := by
  rcases hM with rfl | rfl
  · exact isPerfect_slFixed _ (by omega)
  · exact isPerfect_unitary he hn

end Frobenius

/-- The kernel of `Ad` on `SL_N` has at most `N` elements. -/
theorem finite_ker_adSL (o : n) : Finite (adSL (F := F) o).ker ∧
    Nat.card (adSL (F := F) o).ker ≤ Fintype.card n := by
  have : NeZero (Fintype.card n) := ⟨(Fintype.card_pos_iff.2 ⟨o⟩).ne'⟩
  have hker : ∀ g : (adSL (F := F) o).ker, ∃ c : rootsOfUnity (Fintype.card n) F,
      g.1.val = ((c : Fˣ) : F) • (1 : Matrix n n F) := by
    rintro ⟨g, hg⟩
    obtain ⟨c, hc⟩ := (adGL_eq_one_iff o (toGL g)).1 hg
    have hc' : g.val = c • (1 : Matrix n n F) := hc
    have hpow : c ^ Fintype.card n = 1 := by
      have := g.2
      rwa [hc', Matrix.det_smul, Matrix.det_one, mul_one] at this
    exact ⟨rootsOfUnity.mkOfPowEq c hpow, by rw [rootsOfUnity.coe_mkOfPowEq, hc']⟩
  choose c hc using hker
  have hinj : Function.Injective c := fun a b hab =>
    Subtype.ext (Subtype.ext (by rw [hc, hc, hab]))
  refine ⟨Finite.of_injective c hinj, (Nat.card_le_card_of_injective c hinj).trans ?_⟩
  exact card_rootsOfUnity F _

end Matrix

/-- **Lemma 6.2** (`lem:fixedpoints`): for `N ≥ 4`, the fixed points of a Steinberg endomorphism of
`PGL_N(F̄_p)` are `Ad(g⁻¹ M g)` with `M = GL_N(q')` or `GU_N(q')`; and `L = SL_N(q')` or `SU_N(q')`,
respectively, is perfect, with `Ad(L)` the derived subgroup of `Ad(M)`, of index at most `N`. -/
theorem exists_fixedPGL_eq (hSt : SteinbergThm) {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n]
    [DecidableEq n] (o : n) (hn : 4 ≤ Fintype.card n)
    (σ : PGL (AlgebraicClosure (ZMod p)) o →* PGL (AlgebraicClosure (ZMod p)) o)
    (hσ : IsSteinberg p o σ) :
    ∃ (g : SpecialLinearGroup n (AlgebraicClosure (ZMod p))) (e : ℕ)
      (M : Subgroup (GL n (AlgebraicClosure (ZMod p))))
      (L : Subgroup (SpecialLinearGroup n (AlgebraicClosure (ZMod p)))), 1 ≤ e ∧
      ((M = glFixed (iterateFrobenius _ p e) ∧ L = slFixed (iterateFrobenius _ p e)) ∨
        (M = guFixed (iterateFrobenius _ p e) ∧ L =
            SpecialLinearGroup.unitary (iterateFrobenius _ p e))) ∧
      fixedPGL o σ = (M.map (MulAut.conj (toGL g)⁻¹).toMonoidHom).map (adGL o) ∧
      Group.IsPerfect L ∧ ⁅M.map (adGL o), M.map (adGL o)⁆ = L.map (adSL o) ∧
      (L.map (adSL o)).relIndex (M.map (adGL o)) ≠ 0 ∧
      (L.map (adSL o)).relIndex (M.map (adGL o)) ≤ Fintype.card n := by
  obtain ⟨g, e, M, he, hM, hfix⟩ := hSt p n o hn σ hσ
  have hperf := isPerfect_comap_toGL hn he hM
  refine ⟨g, e, M, M.comap toGL, he, ?_, hfix, hperf, commutator_map_adGL o hperf,
    relIndex_map_adSL_le_of_eq o he hM⟩
  rcases hM with rfl | rfl
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- **Corollary 6.3** (`cor:sandwich`): if `N ≥ 4` and the finite group `H ≤ SL_N(F̄_p)` satisfies
the hypotheses of Theorem 6.1, then some conjugate `g H g⁻¹` contains `SL_N(q')` or `SU_N(q')` as a
subgroup of index at most `N ^ 2`. -/
theorem exists_conj_contains {B K : ℕ → ℕ} (hBD : BajpaiDonaThm B K) (hSt : SteinbergThm) {p : ℕ}
    [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n] (o : n) (hn : 4 ≤ Fintype.card n)
    (H : Subgroup (SpecialLinearGroup n (AlgebraicClosure (ZMod p)))) (hfin : Finite H)
    (hH : IsSufficientlyGeneral (B (Fintype.card n)) (K (Fintype.card n)) o H) :
    ∃ (g : SpecialLinearGroup n (AlgebraicClosure (ZMod p))) (e : ℕ)
      (L : Subgroup (SpecialLinearGroup n (AlgebraicClosure (ZMod p)))), 1 ≤ e ∧
      (L = slFixed (iterateFrobenius _ p e) ∨ L =
          SpecialLinearGroup.unitary (iterateFrobenius _ p e)) ∧
      L ≤ H.map (MulAut.conj g).toMonoidHom ∧
      L.relIndex (H.map (MulAut.conj g).toMonoidHom) ≤ Fintype.card n ^ 2 := by
  obtain ⟨σ, hσ, hcomm, hle⟩ := hBD.2.2 p n o (by omega) H hfin hH
  obtain ⟨g, e, M, L, he, hML, hfix, hperf, hder, hne, hidx⟩ := exists_fixedPGL_eq hSt o hn σ hσ
  set H' := H.map (MulAut.conj g).toMonoidHom with hH'
  set a := adSL o g with ha
  -- conjugating by `Ad(g)`
  have hfix' : (fixedPGL o σ).map (MulAut.conj a).toMonoidHom = M.map (adGL o) := by
    rw [hfix, Subgroup.map_map, Subgroup.map_map]
    congr 1
    refine MonoidHom.ext fun x => ?_
    change a * adGL o ((toGL g)⁻¹ * x * ((toGL g)⁻¹)⁻¹) * a⁻¹ = adGL o x
    have h1 : adGL o (toGL g) = a := rfl
    simp only [map_mul, map_inv, h1]
    group
  have hAdH : (H.map (adSL o)).map (MulAut.conj a).toMonoidHom = H'.map (adSL o) := by
    rw [hH', Subgroup.map_map, Subgroup.map_map]
    congr 1
    refine MonoidHom.ext fun x => ?_
    change a * adSL o x * a⁻¹ = adSL o (g * x * g⁻¹)
    rw [map_mul, map_mul, map_inv]
  have hup : H'.map (adSL o) ≤ M.map (adGL o) := by
    rw [← hAdH, ← hfix']
    exact Subgroup.map_mono hle
  have hlow : L.map (adSL o) ≤ H'.map (adSL o) := by
    rw [← hder, ← hAdH, ← hfix', ← Subgroup.map_commutator]
    exact Subgroup.map_mono hcomm
  -- removing the scalars
  have hcentral : ∀ z ∈ (adSL (F := AlgebraicClosure (ZMod p)) o).ker, ∀ x, z * x = x * z := by
    intro z hz x
    obtain ⟨c, hc⟩ := (adGL_eq_one_iff o (toGL z)).1 hz
    have hc' : z.val = c • (1 : Matrix n n _) := hc
    refine Subtype.ext ?_
    change z.val * x.val = x.val * z.val
    rw [hc', Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  have hLH : L ≤ H' := by
    rw [← Subgroup.isPerfect_iff.1 hperf]
    refine Subgroup.commutator_le.2 fun x hx y hy => ?_
    have hdec : ∀ x ∈ L, ∃ h ∈ H', ∃ z, (∀ x, z * x = x * z) ∧ x = h * z := fun x hx => by
      obtain ⟨h, hh, hhx⟩ := hlow ⟨x, hx, rfl⟩
      refine ⟨h, hh, h⁻¹ * x, hcentral _ ?_, (mul_inv_cancel_left h x).symm⟩
      rw [MonoidHom.mem_ker, map_mul, map_inv, hhx, inv_mul_cancel]
    obtain ⟨h, hh, z, hz, rfl⟩ := hdec x hx
    obtain ⟨h', hh', z', hz', rfl⟩ := hdec y hy
    have : ⁅h * z, h' * z'⁆ = ⁅h, h'⁆ := by
      rw [commutatorElement_def, commutatorElement_def, _root_.mul_inv_rev, _root_.mul_inv_rev]
      calc h * z * (h' * z') * (z⁻¹ * h⁻¹) * (z'⁻¹ * h'⁻¹)
          = h * (z * h') * (z' * (z⁻¹ * h⁻¹)) * (z'⁻¹ * h'⁻¹) := by group
        _ = h * h' * h⁻¹ * h'⁻¹ := by
            rw [hz h', hz' (z⁻¹ * h⁻¹)]
            group
    rw [this, commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem hh hh') (inv_mem hh)) (inv_mem hh')
  refine ⟨g, e, L, he, hML.imp And.right And.right, hLH, ?_⟩
  have hfinH' : Finite H' :=
    Finite.of_surjective _ ((MulAut.conj g).toMonoidHom.subgroupMap_surjective H)
  have hfinL : Finite L := Finite.of_injective _ (Subgroup.inclusion_injective hLH)
  obtain ⟨hZfin, hZ⟩ := finite_ker_adSL (F := AlgebraicClosure (ZMod p)) o
  have h1 : Nat.card H' ≤ Nat.card (H'.map (adSL o)) * Fintype.card n := by
    let f := (adSL (F := AlgebraicClosure (ZMod p)) o).comp H'.subtype
    have hf : f.range = H'.map (adSL o) := by rw [MonoidHom.range_comp, Subgroup.range_subtype]
    have h2 := f.ker.card_mul_index
    rw [Subgroup.index_ker, hf, mul_comm] at h2
    rw [← h2]
    refine Nat.mul_le_mul_left _ (le_trans ?_ hZ)
    exact Nat.card_le_card_of_injective
      (fun x : f.ker => (⟨x.1.1, x.2⟩ : (adSL (F := AlgebraicClosure (ZMod p)) o).ker))
      fun x y hxy => Subtype.ext (Subtype.ext (congrArg (fun t => t.1) hxy))
  have h2 : (L.map (adSL o)).relIndex (H'.map (adSL o)) ≤ Fintype.card n :=
    (Subgroup.relIndex_le_of_le_right hup hne).trans hidx
  have h3 := Subgroup.relIndex_mul_relIndex ⊥ _ _ bot_le hlow
  have h4 := Subgroup.relIndex_mul_relIndex ⊥ _ _ bot_le hLH
  rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left, mul_comm] at h3 h4
  have h5 : Nat.card (L.map (adSL o)) ≤ Nat.card L :=
    Nat.card_le_card_of_surjective _ ((adSL o).subgroupMap_surjective L)
  have hL0 : 0 < Nat.card L := Nat.card_pos
  refine Nat.le_of_mul_le_mul_right ?_ hL0
  calc L.relIndex H' * Nat.card L = Nat.card H' := h4
    _ ≤ (L.map (adSL o)).relIndex (H'.map (adSL o)) * Nat.card (L.map (adSL o)) *
        Fintype.card n := by rwa [h3]
    _ ≤ Fintype.card n * Nat.card L * Fintype.card n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul h2 h5)
    _ = Fintype.card n ^ 2 * Nat.card L := by ring
