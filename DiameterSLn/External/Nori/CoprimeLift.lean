import DiameterSLn.Paper.Jordan
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Representations of `p'`-groups lift to characteristic zero

* `Cited.exists_lift_padicInt`: a representation of a finite `p'`-group over `F_p` lifts to `ℤ_p`.
  The lifts to `ℤ/p^k` are built one step at a time by the Schur–Zassenhaus theorem.
* `Cited.exists_normal_abelian_of_coprime`: Jordan's theorem for finite `p'`-subgroups of
  `GL_N(F_p)`, with the constant `J(N)` of characteristic zero.
-/

open Matrix

namespace Cited

/-- If the kernel of `f : G → H` is finite of order prime to `|K|`, then a homomorphism `K → H` with
values in the image of `f` lifts to `G`. This is Schur–Zassenhaus for the fibre product. -/
theorem exists_lift_of_coprime {G H K : Type} [Group G] [Group H] [Group K] [Finite G] [Finite K]
    (f : G →* H) (ρ : K →* H) (hρ : ∀ k, ∃ g, f g = ρ k)
    (hc : (Nat.card f.ker).Coprime (Nat.card K)) : ∃ ρ' : K →* G, f.comp ρ' = ρ := by
  let E : Subgroup (G × K) :=
    (f.comp (MonoidHom.fst G K)).eqLocus (ρ.comp (MonoidHom.snd G K))
  have hE (x : E) : f x.1.1 = ρ x.1.2 := x.2
  let π : E →* K := (MonoidHom.snd G K).comp E.subtype
  have hπ : Function.Surjective π := fun k => by
    obtain ⟨g, hg⟩ := hρ k
    exact ⟨⟨(g, k), hg⟩, rfl⟩
  have hker : Nat.card π.ker ∣ Nat.card f.ker := by
    let j : π.ker →* f.ker :=
      ((MonoidHom.fst G K).comp (E.subtype.comp π.ker.subtype)).codRestrict f.ker fun x => by
        have h1 := hE x.1
        have h2 : x.1.1.2 = 1 := x.2
        rw [h2, map_one] at h1
        exact h1
    refine Subgroup.card_dvd_of_injective j fun x y hxy => ?_
    have h1 : x.1.1.1 = y.1.1.1 := congrArg Subtype.val hxy
    have h2 : x.1.1.2 = 1 := x.2
    have h3 : y.1.1.2 = 1 := y.2
    exact Subtype.ext (Subtype.ext (Prod.ext h1 (h2.trans h3.symm)))
  have hidx : π.ker.index = Nat.card K := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 hπ, Subgroup.card_top]
  obtain ⟨C, hC⟩ := Subgroup.exists_right_complement'_of_coprime (N := π.ker)
    (hidx ▸ hc.coprime_dvd_left hker)
  have hbij : Function.Bijective (π.comp C.subtype) := by
    constructor
    · rw [injective_iff_map_eq_one]
      intro x hx
      have : (x : E) ∈ π.ker ⊓ C := ⟨hx, x.2⟩
      rw [hC.disjoint.eq_bot] at this
      exact Subtype.ext this
    · intro k
      obtain ⟨e, rfl⟩ := hπ k
      obtain ⟨⟨a, c⟩, h, -⟩ := hC.existsUnique e
      refine ⟨c, ?_⟩
      have h : (a : E) * c = e := h
      have ha : π a = 1 := a.2
      rw [← h, map_mul, ha, one_mul]
      rfl
  let e := MulEquiv.ofBijective _ hbij
  refine ⟨((MonoidHom.fst G K).comp (E.subtype.comp C.subtype)).comp e.symm.toMonoidHom, ?_⟩
  ext1 k
  have h1 := hE (e.symm k : C).1
  have h2 : (e.symm k : C).1.1.2 = k := e.apply_symm_apply k
  rw [h2] at h1
  exact h1

section Tower

variable {n : Type} [Fintype n] [DecidableEq n] {p : ℕ} [Fact p.Prime]

/-- Reduction `ℤ/p^(k+1) → ℤ/p^k`. -/
abbrev redPow (p k : ℕ) : ZMod (p ^ (k + 1)) →+* ZMod (p ^ k) :=
  ZMod.castHom (pow_dvd_pow p k.le_succ) _

theorem exists_eq_mul_of_red {k : ℕ} {x : ZMod (p ^ (k + 1))} (hx : redPow p k x = 0) :
    ∃ y, x = (p : ZMod (p ^ (k + 1))) ^ k * y := by
  obtain ⟨m, rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at hx
  obtain ⟨c, rfl⟩ := hx
  exact ⟨c, by push_cast; rfl⟩

theorem natCast_pow_self_eq_zero (p k : ℕ) : (p : ZMod (p ^ k)) ^ k = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

/-- Reduction `GL_n(ℤ/p^(k+1)) → GL_n(ℤ/p^k)` is surjective for `k ≥ 1`. -/
theorem map_red_surjective {k : ℕ} (hk : k ≠ 0) :
    Function.Surjective (GeneralLinearGroup.map (n := n) (redPow p k)) := by
  intro g
  have hs : Function.Surjective (redPow p k) := ZMod.ringHom_surjective _
  choose s hs using hs
  let A : Matrix n n (ZMod (p ^ (k + 1))) := g.val.map s
  have hA : (redPow p k).mapMatrix A = g.val := by
    ext i j
    exact hs _
  have hdet : redPow p k A.det = g.val.det := by rw [RingHom.map_det, hA]
  have hu : IsUnit A.det := by
    have h1 : IsUnit (redPow p k A.det) := hdet ▸ (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit
    obtain ⟨m, hm⟩ := ZMod.natCast_zmod_surjective A.det
    rw [← hm] at h1 ⊢
    rw [map_natCast, ZMod.isUnit_iff_coprime] at h1
    rw [ZMod.isUnit_iff_coprime]
    exact ((Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero hk) _ _).1 h1).pow_right _
  exact ⟨Matrix.nonsingInvUnit A hu, Units.ext hA⟩

theorem one_add_pow_of_mul_self_eq_zero {R : Type*} [Ring R] {a : R} (ha : a * a = 0) (m : ℕ) :
    (1 + a) ^ m = 1 + m • a := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : m • a * (1 + a) = m • a := by rw [smul_mul_assoc, mul_add, ha, mul_one, add_zero]
    rw [pow_succ, ih, add_mul, one_mul, h, succ_nsmul', add_assoc]

/-- The kernel of `GL_n(ℤ/p^(k+1)) → GL_n(ℤ/p^k)` has exponent `p` for `k ≥ 1`. -/
theorem pow_eq_one_of_map_red {k : ℕ} (hk : k ≠ 0) {g : GL n (ZMod (p ^ (k + 1)))}
    (hg : GeneralLinearGroup.map (redPow p k) g = 1) : g ^ p = 1 := by
  have h0 (i j : n) : ∃ y, (g.val - 1) i j = (p : ZMod (p ^ (k + 1))) ^ k * y := by
    apply exists_eq_mul_of_red
    have h1 := congrArg (fun x : GL n (ZMod (p ^ k)) => x.val i j) hg
    have h1 : redPow p k (g.val i j) = (1 : Matrix n n _) i j := h1
    rw [Matrix.sub_apply, map_sub, h1]
    by_cases hij : i = j
    · rw [hij, Matrix.one_apply_eq, Matrix.one_apply_eq, map_one, sub_self]
    · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij, map_zero, sub_self]
  choose B hB using h0
  have hg1 : g.val = 1 + (p : ZMod (p ^ (k + 1))) ^ k • Matrix.of B := by
    rw [← sub_eq_iff_eq_add']
    ext i j
    simpa using hB i j
  set A := (p : ZMod (p ^ (k + 1))) ^ k • Matrix.of B with hAdef
  have hA2 : A * A = 0 := by
    have : (p : ZMod (p ^ (k + 1))) ^ (k + k) = 0 :=
      pow_eq_zero_of_le (by omega) (natCast_pow_self_eq_zero p (k + 1))
    rw [hAdef, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add, this, zero_smul]
  have hpA : p • A = 0 := by
    rw [hAdef, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (k + 1))), smul_smul, ← pow_succ',
      natCast_pow_self_eq_zero, zero_smul]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, hg1, one_add_pow_of_mul_self_eq_zero hA2, hpA, add_zero,
    Units.val_one]

theorem coprime_card_ker_red {k : ℕ} (hk : k ≠ 0) {K : Type} [Group K] [Finite K]
    (hK : ¬ p ∣ Nat.card K) :
    (Nat.card (GeneralLinearGroup.map (n := n) (redPow p k)).ker).Coprime (Nat.card K) := by
  have : IsPGroup p (GeneralLinearGroup.map (n := n) (redPow p k)).ker := fun x =>
    ⟨1, Subtype.ext (by simpa using pow_eq_one_of_map_red hk x.2)⟩
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.1 this
  rw [hm]
  exact ((Fact.out : p.Prime).coprime_iff_not_dvd.2 hK).pow_left m

/-- A compatible tower of lifts to `ℤ/p^(k+1)`, `k ≥ 0`. -/
theorem exists_tower {K : Type} [Group K] [Finite K] (hK : ¬ p ∣ Nat.card K)
    (ρ : K →* GL n (ZMod (p ^ (0 + 1)))) :
    ∃ σ : ∀ k, K →* GL n (ZMod (p ^ (k + 1))), σ 0 = ρ ∧
      ∀ k, (GeneralLinearGroup.map (redPow p (k + 1))).comp (σ (k + 1)) = σ k := by
  have step (k : ℕ) (τ : K →* GL n (ZMod (p ^ (k + 1)))) :
      ∃ τ', (GeneralLinearGroup.map (redPow p (k + 1))).comp τ' = τ :=
    exists_lift_of_coprime _ τ (fun x => map_red_surjective k.succ_ne_zero _)
      (coprime_card_ker_red k.succ_ne_zero hK)
  choose next hnext using step
  exact ⟨fun k => Nat.rec ρ next k, rfl, fun k => hnext k _⟩

/-- Compatible sequences of residues come from a `p`-adic integer. -/
theorem exists_padicInt_of_compatible (a : ∀ k, ZMod (p ^ (k + 1)))
    (ha : ∀ k, redPow p (k + 1) (a (k + 1)) = a k) :
    ∃ z : ℤ_[p], ∀ k, PadicInt.toZModPow (k + 1) z = a k := by
  let f : ℕ → ℤ := fun k => ((redPow p k (a k)).val : ℤ)
  have hf (k : ℕ) : ((f k : ℤ) : ZMod (p ^ k)) = redPow p k (a k) := by simp [f]
  have hdvd (k : ℕ) : (p : ℤ) ^ k ∣ f (k + 1) - f k := by
    have h : ((f (k + 1) - f k : ℤ) : ZMod (p ^ k)) = 0 := by
      have h1 := congrArg (redPow p k) (hf (k + 1))
      rw [map_intCast, ha] at h1
      rw [Int.cast_sub, h1, hf, sub_self]
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h
  refine ⟨PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub f p hdvd), fun k => ?_⟩
  rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub f p hdvd, hf, ha]

theorem padicInt_ext_of_toZModPow {x y : ℤ_[p]}
    (h : ∀ k, PadicInt.toZModPow (k + 1) x = PadicInt.toZModPow (k + 1) y) : x = y := by
  refine PadicInt.ext_of_toZModPow.1 fun k => ?_
  rw [← PadicInt.zmod_cast_comp_toZModPow k (k + 1) k.le_succ, RingHom.comp_apply, h k]
  rfl

/-- A compatible tower of representations has a limit over `ℤ_p`. -/
theorem exists_limit {K : Type} [Group K] (σ : ∀ k, K →* GL n (ZMod (p ^ (k + 1))))
    (hσ : ∀ k, (GeneralLinearGroup.map (redPow p (k + 1))).comp (σ (k + 1)) = σ k) :
    ∃ ρ' : K →* GL n ℤ_[p],
      ∀ k, (GeneralLinearGroup.map (PadicInt.toZModPow (k + 1))).comp ρ' = σ k := by
  have h (x : K) (i j : n) : ∃ z : ℤ_[p], ∀ k, PadicInt.toZModPow (k + 1) z = (σ k x).val i j :=
    exists_padicInt_of_compatible (fun k => (σ k x).val i j) fun k =>
      congrArg (fun τ : K →* GL n (ZMod (p ^ (k + 1))) => (τ x).val i j) (hσ k)
  choose M hM using h
  have hM' (x : K) (k : ℕ) :
      (PadicInt.toZModPow (k + 1)).mapMatrix (Matrix.of (M x)) = (σ k x).val := by
    ext i j
    exact hM x i j k
  have hext {A B : Matrix n n ℤ_[p]} (h : ∀ k, (PadicInt.toZModPow (k + 1)).mapMatrix A =
      (PadicInt.toZModPow (k + 1)).mapMatrix B) : A = B := by
    ext1 i j
    exact padicInt_ext_of_toZModPow fun k => congrFun (congrFun (h k) i) j
  let μ : K →* Matrix n n ℤ_[p] :=
    { toFun := fun x => Matrix.of (M x)
      map_one' := hext fun k => by rw [hM', map_one, map_one, Units.val_one]
      map_mul' := fun x y => hext fun k => by
        rw [map_mul, hM', hM', hM', map_mul, Units.val_mul] }
  refine ⟨μ.toHomUnits, fun k => ?_⟩
  ext x i j
  exact hM x i j k

end Tower

/-- A representation of a finite group of order prime to `p` over `F_p` lifts to `ℤ_p`. -/
theorem exists_lift_padicInt {n : Type} [Fintype n] [DecidableEq n] {p : ℕ} [Fact p.Prime]
    {K : Type} [Group K] [Finite K] (hK : ¬ p ∣ Nat.card K) (ρ : K →* GL n (ZMod p)) :
    ∃ ρ' : K →* GL n ℤ_[p], (GeneralLinearGroup.map PadicInt.toZMod).comp ρ' = ρ := by
  let e : ZMod p ≃+* ZMod (p ^ (0 + 1)) := ZMod.ringEquivCongr (by simp)
  obtain ⟨σ, h0, hσ⟩ := exists_tower hK ((GeneralLinearGroup.map e.toRingHom).comp ρ)
  obtain ⟨ρ', h⟩ := exists_limit σ hσ
  have he : e.symm.toRingHom.comp (PadicInt.toZModPow (0 + 1)) = PadicInt.toZMod (p := p) := by
    apply ZMod.ringHom_eq_of_ker_eq
    have h1 : RingHom.ker (PadicInt.toZModPow (p := p) (0 + 1)) = Ideal.span {(p : ℤ_[p])} := by
      simpa only [zero_add, pow_one] using PadicInt.ker_toZModPow (p := p) (0 + 1)
    rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod] at h1
    rw [← h1]
    ext z
    exact map_eq_zero_iff _ e.symm.injective
  refine ⟨ρ', ?_⟩
  ext x i j
  have h1 := congrArg (fun τ : K →* GL n (ZMod (p ^ (0 + 1))) => (τ x).val i j) ((h 0).trans h0)
  have h1 : PadicInt.toZModPow (0 + 1) ((ρ' x).val i j) = e ((ρ x).val i j) := h1
  change PadicInt.toZMod ((ρ' x).val i j) = (ρ x).val i j
  rw [← he, RingHom.comp_apply, h1]
  exact e.symm_apply_apply _

open Cardinal in
/-- `ℤ_p` embeds into `ℂ`. -/
theorem exists_padicInt_embedding (p : ℕ) [Fact p.Prime] :
    ∃ f : ℤ_[p] →+* ℂ, Function.Injective f := by
  have hZ : #ℤ_[p] ≤ 𝔠 := by
    have hinj : Function.Injective (PadicInt.appr (p := p)) := fun x y hxy =>
      PadicInt.ext_of_toZModPow.1 fun k => congrArg (Nat.cast : ℕ → ZMod (p ^ k)) (congrFun hxy k)
    simpa using mk_le_of_injective hinj
  have hQ : #ℚ_[p] ≤ 𝔠 := (IsLocalization.cardinalMk_le (nonZeroDivisors ℤ_[p])).trans hZ
  have hQ' : 𝔠 ≤ #ℚ_[p] := by
    simpa using continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]
  have hC : #(AlgebraicClosure ℚ_[p]) = 𝔠 := by
    apply le_antisymm
    · exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans
        (max_le hQ aleph0_le_continuum)
    · exact hQ'.trans (mk_le_of_injective (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).injective)
  have : CharZero (AlgebraicClosure ℚ_[p]) :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).injective
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := AlgebraicClosure ℚ_[p]) (L := ℂ)
    (hC ▸ aleph0_lt_continuum) (Cardinal.eq.1 (hC.trans mk_complex.symm))
  exact ⟨e.toRingHom.comp ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp
    (algebraMap ℤ_[p] ℚ_[p])), e.injective.comp ((algebraMap ℚ_[p] _).injective.comp
      (IsFractionRing.injective ℤ_[p] ℚ_[p]))⟩

theorem glMap_injective {n : Type} [Fintype n] [DecidableEq n] {R S : Type*} [CommRing R]
    [CommRing S] {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (GeneralLinearGroup.map (n := n) f) := fun x y h => by
  ext i j
  exact hf (congrArg (fun g : GL n S => g.val i j) h)

/-- Jordan's theorem, transferred along an embedding into `GL_N(ℂ)`. -/
theorem exists_normal_abelian_of_embedding {K : Type} [Group K] [Finite K] {N : ℕ}
    (φ : K →* GL (Fin N) ℂ) (hφ : Function.Injective φ) :
    ∃ Λ : Subgroup K, Λ.Normal ∧ (∀ x ∈ Λ, ∀ y ∈ Λ, x * y = y * x) ∧ Λ.index ≤ jordanConst N := by
  obtain ⟨Λ, hn, hc, hi⟩ := isJordanBound_jordanConst N φ.range (Set.finite_range φ)
  refine ⟨Λ.comap φ.rangeRestrict, hn.comap _, fun x hx y hy => hφ ?_, ?_⟩
  · simpa using congrArg Subtype.val (hc _ hx _ hy)
  · rwa [Subgroup.index_comap_of_surjective _ φ.rangeRestrict_surjective]

/-- A subgroup of `GL_N(F_p)` of order prime to `p` has an abelian normal subgroup of index at
most `J(N)`. -/
theorem exists_normal_abelian_of_coprime {n : Type} [Fintype n] [DecidableEq n] {p : ℕ}
    [Fact p.Prime] (K : Subgroup (GL n (ZMod p))) (hK : ¬ p ∣ Nat.card K) :
    ∃ Λ : Subgroup K, Λ.Normal ∧ (∀ x ∈ Λ, ∀ y ∈ Λ, x * y = y * x) ∧
      Λ.index ≤ jordanConst (Fintype.card n) := by
  obtain ⟨ρ, hρ⟩ := exists_lift_padicInt hK K.subtype
  obtain ⟨f, hf⟩ := exists_padicInt_embedding p
  have hinj : Function.Injective ρ := by
    refine Function.Injective.of_comp (f := GeneralLinearGroup.map PadicInt.toZMod) ?_
    rw [← MonoidHom.coe_comp, hρ]
    exact K.subtype_injective
  let e : GL n ℂ ≃* GL (Fin (Fintype.card n)) ℂ :=
    Units.mapEquiv (Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin n)).toMulEquiv
  exact exists_normal_abelian_of_embedding
    ((e.toMonoidHom.comp (GeneralLinearGroup.map f)).comp ρ)
    ((e.injective.comp (glMap_injective hf)).comp hinj)

end Cited
