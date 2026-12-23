import DiameterSLn.Paper.Adjoint
import DiameterSLn.External.Statements.Nori
import DiameterSLn.Paper.Classical
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Group
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Identification of the block group over prime fields (§5.2)

## Main results

* `card_le_of_forall_orderOf_ne`: Lemma 5.2 (`lem:noorderp`).
* `eq_top_of_exists_orderOf_eq`: Lemma 5.4 (`lem:orderp`).
-/

open Matrix Module Matrix.SpecialLinearGroup

section NoOrderP

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

/-- If `Ad(H)` is irreducible, then an abelian subgroup normalized by `H` consists of scalars. -/
theorem Matrix.AdIrreducible.exists_eq_smul_one {H Λ : Subgroup (SpecialLinearGroup n F)}
    (hH : AdIrreducible H) (hn : (Fintype.card n : F) ≠ 0)
    (hcomm : ∀ x ∈ Λ, ∀ y ∈ Λ, x * y = y * x) (hnorm : ∀ g ∈ H, ∀ b ∈ Λ, g * b * g⁻¹ ∈ Λ) :
    ∀ b ∈ Λ, ∃ c : F, b.val = c • (1 : Matrix n n F) := by
  let t : SpecialLinearGroup n F → Matrix n n F := fun b =>
    b.val - (b.val.trace / (Fintype.card n : F)) • (1 : Matrix n n F)
  let L : Submodule F (Matrix n n F) := Submodule.span F (t '' Λ)
  have htr : ∀ Z ∈ L, Z.trace = 0 := by
    intro Z hZ
    induction hZ using Submodule.span_induction with
    | mem Z hZ =>
      obtain ⟨b, -, rfl⟩ := hZ
      simp [t, Matrix.trace_sub, Matrix.trace_smul, div_mul_cancel₀ _ hn]
    | zero => simp
    | add X Y _ _ hX hY => rw [Matrix.trace_add, hX, hY, add_zero]
    | smul c X _ hX => rw [Matrix.trace_smul, hX, smul_zero]
  have hinv : ∀ g ∈ H, ∀ Z ∈ L, g.val * Z * (g⁻¹).val ∈ L := by
    intro g hg Z hZ
    have hgg : g.val * (g⁻¹).val = 1 := by
      rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one]
    have hgg' : (g⁻¹).val * g.val = 1 := by
      rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one]
    induction hZ using Submodule.span_induction with
    | mem Z hZ =>
      obtain ⟨b, hb, rfl⟩ := hZ
      refine Submodule.subset_span ⟨g * b * g⁻¹, hnorm g hg b hb, ?_⟩
      have htr' : (g.val * b.val * (g⁻¹).val).trace = b.val.trace := by
        rw [Matrix.trace_mul_comm, ← mul_assoc, hgg', one_mul]
      simp only [t, SpecialLinearGroup.coe_mul]
      rw [htr', mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hgg]
    | zero => simp
    | add X Y _ _ hX hY => rw [mul_add, add_mul]; exact L.add_mem hX hY
    | smul c X _ hX => rw [mul_smul_comm, smul_mul_assoc]; exact L.smul_mem c hX
  have hLcomm : ∀ X ∈ L, ∀ Y ∈ L, X * Y = Y * X := by
    intro X hX
    induction hX using Submodule.span_induction with
    | mem X hX =>
      obtain ⟨a, ha, rfl⟩ := hX
      intro Y hY
      induction hY using Submodule.span_induction with
      | mem Y hY =>
        obtain ⟨b, hb, rfl⟩ := hY
        have hab : a.val * b.val = b.val * a.val := congrArg Subtype.val (hcomm a ha b hb)
        simp only [t, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hab]
        module
      | zero => simp
      | add Y Y' _ _ hY hY' => rw [mul_add, add_mul, hY, hY']
      | smul c Y _ hY => rw [mul_smul_comm, smul_mul_assoc, hY]
    | zero => intro Y _; simp
    | add X X' _ _ hX hX' => intro Y hY; rw [mul_add, add_mul, hX Y hY, hX' Y hY]
    | smul c X _ hX => intro Y hY; rw [mul_smul_comm, smul_mul_assoc, hX Y hY]
  have := hH.nontrivial
  rcases hH.eq_bot_or_le L htr hinv with h | h
  · intro b hb
    have : t b ∈ L := Submodule.subset_span ⟨b, hb, rfl⟩
    rw [h, Submodule.mem_bot] at this
    exact ⟨_, sub_eq_zero.1 this⟩
  · obtain ⟨i, j, hij⟩ := exists_pair_ne n
    have h1 := hLcomm _ (h (Matrix.single i j 1) (Matrix.trace_single_eq_of_ne i j _ hij)) _
      (h (Matrix.single j i 1) (Matrix.trace_single_eq_of_ne j i _ hij.symm))
    rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same] at h1
    have h2 := congrFun (congrFun h1 i) i
    simp [hij.symm] at h2

/-- A group of scalar matrices in `SL_n` has order at most `n`. -/
theorem Matrix.SpecialLinearGroup.card_le_of_forall_eq_smul_one [Nonempty n]
    (Λ : Subgroup (SpecialLinearGroup n F))
    (hΛ : ∀ b ∈ Λ, ∃ c : F, b.val = c • (1 : Matrix n n F)) :
    Nat.card Λ ≤ Fintype.card n := by
  classical
  choose! c hc using hΛ
  set R := (Polynomial.nthRoots (Fintype.card n) (1 : F)).toFinset
  have hroot : ∀ b : Λ, c b ∈ R := fun b => by
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots Fintype.card_pos]
    have h1 : b.1.val.det = 1 := b.1.2
    rwa [hc b b.2, det_smul, det_one, mul_one] at h1
  have hinj : Function.Injective fun b : Λ => (⟨c b, hroot b⟩ : R) := by
    intro a b h
    have h' : c a = c b := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext (by rw [hc a a.2, hc b b.2, h']))
  calc Nat.card Λ ≤ Nat.card R := Nat.card_le_card_of_injective _ hinj
    _ = R.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ _ := (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

theorem Matrix.SpecialLinearGroup.orderOf_toGL (g : SpecialLinearGroup n F) :
    orderOf (toGL g) = orderOf g :=
  orderOf_injective _ toGL_injective g

/-- **Lemma 5.2** (`lem:noorderp`), assuming Nori's theorem: let `p > N` and let `H ≤ SL_N(F_p)` be
such that `Ad(H)` is irreducible. If `H` has no element of order `p`, then `|H| ≤ N J(N)`. -/
theorem card_le_of_forall_orderOf_ne (hNori : NoriThmC) {n : Type} [Fintype n]
    [DecidableEq n] {p : ℕ} [Fact p.Prime] (hp : Fintype.card n < p)
    {H : Subgroup (SpecialLinearGroup n (ZMod p))} (hH : AdIrreducible H)
    (hord : ∀ h ∈ H, orderOf h ≠ p) :
    Nat.card H ≤ Fintype.card n * jordanConst (Fintype.card n) := by
  have hnt := hH.nontrivial
  have hNF : (Fintype.card n : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (Nat.le_of_dvd Fintype.card_pos h) (by omega)
  obtain ⟨Λ', hΛ', hcomm, hnormal, hindex⟩ := hNori n p hp (H.map toGL)
  have hplus : (H.map toGL).plus p = ⊥ := by
    rw [Subgroup.plus, Subgroup.closure_eq_bot_iff]
    rintro _ ⟨⟨g, hg, rfl⟩, h2⟩
    exact absurd ((orderOf_toGL g).symm.trans h2) (hord g hg)
  rw [hplus, sup_bot_eq] at hnormal hindex
  set Λ := Λ'.comap toGL with hΛdef
  have hmap : Λ.map toGL = Λ' := by
    refine Subgroup.map_comap_eq_self (hΛ'.trans ?_)
    rintro _ ⟨g, -, rfl⟩
    exact ⟨g, rfl⟩
  have hΛH : Λ ≤ H := by
    intro b hb
    obtain ⟨g, hg, h⟩ := hΛ' hb
    rwa [← toGL_injective h]
  have hscalar := hH.exists_eq_smul_one (Λ := Λ) hNF
    (fun x hx y hy => toGL_injective (by
      rw [map_mul, map_mul]
      exact hcomm _ hx _ hy))
    (fun g hg b hb => by
      have := hnormal.conj_mem ⟨toGL b, hΛ' hb⟩ hb ⟨toGL g, ⟨g, hg, rfl⟩⟩
      change toGL (g * b * g⁻¹) ∈ Λ'
      rw [map_mul, map_mul, map_inv]
      exact this)
  have hcard := card_le_of_forall_eq_smul_one Λ hscalar
  rw [← hmap, Subgroup.relIndex_map_map_of_injective _ _ toGL_injective] at hindex
  rw [← Subgroup.card_mul_index (Λ.subgroupOf H),
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hΛH).toEquiv]
  exact Nat.mul_le_mul hcard hindex

end NoOrderP

section OrderP

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

/-- If `Ad(H)` is irreducible, then `H ≤ SL_N(F_p)` normalizes no nontrivial `p`-subgroup. -/
theorem Matrix.AdIrreducible.eq_bot_of_isPGroup {p : ℕ} [Fact p.Prime]
    {H Q : Subgroup (SpecialLinearGroup n (ZMod p))} (hH : AdIrreducible H)
    (hQ : IsPGroup p Q) (hnorm : ∀ g ∈ H, ∀ b ∈ Q, g * b * g⁻¹ ∈ Q) : Q = ⊥ := by
  by_contra hne
  have hnt := hH.nontrivial
  -- the fixed space of `Q`
  let W : Submodule (ZMod p) (n → ZMod p) :=
    { carrier := {w | ∀ b ∈ Q, b.val *ᵥ w = w}
      add_mem' := fun {x y} hx hy b hb => by rw [Matrix.mulVec_add, hx b hb, hy b hb]
      zero_mem' := fun b _ => Matrix.mulVec_zero _
      smul_mem' := fun c x hx b hb => by rw [Matrix.mulVec_smul, hx b hb] }
  have hWdef : ∀ w, w ∈ W ↔ ∀ b ∈ Q, b.val *ᵥ w = w := fun w => Iff.rfl
  obtain ⟨w, hw, hw0⟩ : ∃ w ∈ W, w ≠ 0 := by
    have hdvd : p ∣ Nat.card (n → ZMod p) := by
      rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card]
      exact dvd_pow_self p Fintype.card_ne_zero
    obtain ⟨w, hw, hw0⟩ := hQ.exists_fixed_point_of_prime_dvd_card_of_fixed_point
      (n → ZMod p) hdvd (a := 0) (fun b => smul_zero b)
    exact ⟨w, fun b hb => hw ⟨b, hb⟩, hw0.symm⟩
  have hWtop : W < ⊤ := by
    refine lt_top_iff_ne_top.2 fun h => hne ((Subgroup.eq_bot_iff_forall _).2 fun b hb => ?_)
    refine Subtype.ext (Matrix.toLin'.injective (LinearMap.ext fun v => ?_))
    have : v ∈ W := h ▸ Submodule.mem_top
    simpa using this b hb
  have hinvW : ∀ g ∈ H, ∀ v ∈ W, g.val *ᵥ v ∈ W := by
    intro g hg v hv b hb
    have h1 := hnorm g⁻¹ (H.inv_mem hg) b hb
    rw [inv_inv] at h1
    have h2 := hv _ h1
    calc b.val *ᵥ (g.val *ᵥ v) = g.val *ᵥ ((g⁻¹ * b * g).val *ᵥ v) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← SpecialLinearGroup.coe_mul,
            ← SpecialLinearGroup.coe_mul, show g * (g⁻¹ * b * g) = b * g by group]
      _ = g.val *ᵥ v := by rw [h2]
  -- the maps into `W` which vanish on `W`
  let L : Submodule (ZMod p) (Matrix n n (ZMod p)) :=
    { carrier := {Z | Z.trace = 0 ∧ (∀ v, Z *ᵥ v ∈ W) ∧ ∀ v ∈ W, Z *ᵥ v = 0}
      add_mem' := fun {X Y} hX hY => ⟨by rw [Matrix.trace_add, hX.1, hY.1, add_zero],
        fun v => by rw [Matrix.add_mulVec]; exact W.add_mem (hX.2.1 v) (hY.2.1 v),
        fun v hv => by rw [Matrix.add_mulVec, hX.2.2 v hv, hY.2.2 v hv, add_zero]⟩
      zero_mem' := ⟨Matrix.trace_zero _ _, fun v => by rw [Matrix.zero_mulVec]; exact W.zero_mem,
        fun v _ => Matrix.zero_mulVec v⟩
      smul_mem' := fun c X hX => ⟨by rw [Matrix.trace_smul, hX.1, smul_zero],
        fun v => by rw [Matrix.smul_mulVec]; exact W.smul_mem c (hX.2.1 v),
        fun v hv => by rw [Matrix.smul_mulVec, hX.2.2 v hv, smul_zero]⟩ }
  have hLinv : ∀ g ∈ H, ∀ Z ∈ L, g.val * Z * (g⁻¹).val ∈ L := by
    intro g hg Z hZ
    have hgg' : (g⁻¹).val * g.val = 1 := by
      rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one]
    refine ⟨by rw [Matrix.trace_mul_comm, ← mul_assoc, hgg', one_mul, hZ.1], fun v => ?_,
      fun v hv => ?_⟩
    · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact hinvW g hg _ (hZ.2.1 _)
    · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hZ.2.2 _ (hinvW _ (H.inv_mem hg) v hv), Matrix.mulVec_zero]
  rcases hH.eq_bot_or_le L (fun Z hZ => hZ.1) hLinv with h | h
  · -- `L` contains a map of rank one
    obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top W hWtop
    have hmem : LinearMap.toMatrix' (φ.smulRight w) ∈ L := by
      refine ⟨?_, fun v => ?_, fun v hv => ?_⟩
      · have h1 : φ w = 0 := hφ hw
        rw [LinearMap.pi_apply_eq_sum_univ φ w] at h1
        rw [Matrix.trace, ← h1]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.diag_apply, LinearMap.toMatrix'_apply]
        simp only [LinearMap.smulRight_apply, Pi.smul_apply, smul_eq_mul]
        rw [mul_comm]
        congr 2
        ext j
        simp [Pi.single_apply, eq_comm]
      · rw [LinearMap.toMatrix'_mulVec]
        exact W.smul_mem _ hw
      · rw [LinearMap.toMatrix'_mulVec, LinearMap.smulRight_apply, show φ v = 0 from hφ hv,
          zero_smul]
    rw [h, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at hmem
    refine hφ0 (LinearMap.ext fun v => ?_)
    have := LinearMap.congr_fun hmem v
    exact (smul_eq_zero.1 this).resolve_right hw0
  · -- but not every trace-zero matrix
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hw0
    obtain ⟨j, hj⟩ := exists_ne i
    have h1 := (h (Matrix.single j i 1) (Matrix.trace_single_eq_of_ne j i _ hj)).2.2 w hw
    have h2 := congrFun h1 j
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i (fun k _ hk => by
      simp [hk.symm]) (by simp)] at h2
    exact hi (by simpa using h2)

theorem Matrix.SpecialLinearGroup.transvection_pow {i j : n} (hij : i ≠ j) (c : F) (k : ℕ) :
    transvection hij c ^ k = transvection hij (k * c) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← transvection_add]; push_cast; ring_nf

theorem Matrix.SpecialLinearGroup.orderOf_transvection {p : ℕ} [Fact p.Prime] [CharP F p] {i j : n}
    (hij : i ≠ j) {c : F} (hc : c ≠ 0) : orderOf (transvection hij c) = p := by
  refine orderOf_eq_prime ?_ fun h => ?_
  · rw [transvection_pow, CharP.cast_eq_zero, zero_mul, transvection_coeff_zero]
  · have := isTransvection_transvection hij hc
    rw [h] at this
    exact absurd ((Matrix.supp_eq_zero (M := (1 : Matrix n n F))).2 rfl) (by
      rw [show (1 : Matrix n n F).supp = 1 from this]; norm_num)

/-! ### Logarithm and exponential -/

theorem Matrix.isNilpotent_sub_one_of_orderOf {p : ℕ} [Fact p.Prime] [CharP F p] [Nonempty n]
    {u : GL n F} (hu : orderOf u = p) : IsNilpotent (u.val - 1) := by
  refine ⟨p, ?_⟩
  rw [sub_pow_char_of_commute p (Commute.one_right _), one_pow, ← Units.val_pow_eq_pow_val, ← hu,
    pow_orderOf_eq_one, Units.val_one, sub_self]

theorem Matrix.truncLog_eq_mul (u : Matrix n n F) :
    truncLog u = (u - 1) * ∑ i ∈ Finset.Ico 1 (Fintype.card n),
      ((-1 : F) ^ (i - 1) / i) • (u - 1) ^ (i - 1) := by
  rw [truncLog, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mul_smul_comm, ← pow_succ', Nat.sub_add_cancel (Finset.mem_Ico.1 hi).1]

theorem Matrix.commute_sub_one_sum (u : Matrix n n F) (s : Finset ℕ) (c : ℕ → F) (f : ℕ → ℕ) :
    Commute (u - 1) (∑ i ∈ s, c i • (u - 1) ^ f i) :=
  Commute.sum_right _ _ _ fun _ _ => ((Commute.refl _).pow_right _).smul_right _

theorem Matrix.isNilpotent_truncLog {u : Matrix n n F} (hu : IsNilpotent (u - 1)) :
    IsNilpotent (truncLog u) := by
  rw [truncLog_eq_mul]
  exact (commute_sub_one_sum u _ _ _).isNilpotent_mul_right hu

theorem Matrix.truncLog_ne_zero [Nontrivial n] {u : Matrix n n F} (hu : IsNilpotent (u - 1))
    (hu1 : u ≠ 1) : truncLog u ≠ 0 := by
  intro h
  rw [truncLog_eq_mul, Finset.sum_eq_sum_Ico_succ_bot Fintype.one_lt_card] at h
  have h2 : ∑ i ∈ Finset.Ico (1 + 1) (Fintype.card n),
      ((-1 : F) ^ (i - 1) / i) • (u - 1) ^ (i - 1) = (u - 1) *
      ∑ i ∈ Finset.Ico (1 + 1) (Fintype.card n), ((-1 : F) ^ (i - 1) / i) • (u - 1) ^ (i - 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := (Finset.mem_Ico.1 hi).1
    rw [mul_smul_comm, ← pow_succ', show i - 2 + 1 = i - 1 by omega]
  rw [h2] at h
  have h3 : IsUnit (1 + (u - 1) * ∑ i ∈ Finset.Ico (1 + 1) (Fintype.card n),
      ((-1 : F) ^ (i - 1) / i) • (u - 1) ^ (i - 2)) :=
    ((commute_sub_one_sum u _ _ _).isNilpotent_mul_right hu).isUnit_one_add
  simp only [Nat.sub_self, pow_zero, Nat.cast_one, div_one, one_smul] at h
  exact hu1 (sub_eq_zero.1 (h3.mul_left_eq_zero.1 h))

theorem Matrix.truncLog_conj (g u : GL n F) :
    truncLog (g * u * g⁻¹ : GL n F).val = g.val * truncLog u.val * (g⁻¹ : GL n F).val := by
  have h1 : (g * u * g⁻¹ : GL n F).val - 1 = g.val * (u.val - 1) * (g⁻¹ : GL n F).val := by
    rw [mul_sub, sub_mul, mul_one, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one]
  rw [truncLog, truncLog, Finset.mul_sum, Finset.sum_mul, h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Units.conj_pow, mul_smul_comm, smul_mul_assoc]

theorem Matrix.det_one_add_of_isNilpotent {X : Matrix n n F} (hX : IsNilpotent X) :
    (1 + X).det = 1 := by
  have h1 := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hX.neg).eq_zero
  have h2 := Matrix.eval_charpoly (-X) 1
  rw [sub_eq_zero.1 h1] at h2
  simpa using h2.symm

theorem Matrix.det_truncExp [Nonempty n] {X : Matrix n n F} (hX : IsNilpotent X) :
    (truncExp X).det = 1 := by
  have h1 : truncExp X = 1 + X * ∑ i ∈ Finset.Ico 1 (Fintype.card n),
      ((i.factorial : F)⁻¹) • X ^ (i - 1) := by
    rw [truncExp, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot Fintype.card_pos,
      Finset.mul_sum]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [mul_smul_comm, ← pow_succ', Nat.sub_add_cancel (Finset.mem_Ico.1 hi).1]
  rw [h1]
  refine det_one_add_of_isNilpotent (Commute.isNilpotent_mul_right ?_ hX)
  exact Commute.sum_right _ _ _ fun _ _ => ((Commute.refl _).pow_right _).smul_right _

theorem Matrix.truncExp_zero [Nonempty n] : truncExp (0 : Matrix n n F) = 1 := by
  rw [truncExp, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    simp [hi]
  · intro h
    exact absurd (Finset.mem_range.2 Fintype.card_pos) h

/-! ### One-parameter subgroups and connectedness -/

/-- If an algebraic subgroup contains `g₀ exp (t X)` for infinitely many `t`, then for all `t`. -/
theorem Matrix.IsAlgebraicSubgroup.mul_mem_of_infinite {K : Subgroup (GL n F)}
    (hK : IsAlgebraicSubgroup K) {X : Matrix n n F} {e : F → GL n F}
    (he : ∀ t, (e t).val = truncExp (t • X)) (g₀ : GL n F)
    (hinf : {t | g₀ * e t ∈ K}.Infinite) (t : F) : g₀ * e t ∈ K := by
  obtain ⟨P, hP⟩ := hK
  rw [hP]
  intro f hf
  let c : n × n → Polynomial F := fun p => ∑ k, Polynomial.C (g₀.val p.1 k) *
    ∑ i ∈ Finset.range (Fintype.card n),
      Polynomial.C ((i.factorial : F)⁻¹ * (X ^ i) k p.2) * Polynomial.X ^ i
  have hcoord : ∀ t p, (c p).eval t = (g₀ * e t).val p.1 p.2 := by
    intro t p
    simp only [c]
    rw [Units.val_mul, he, Matrix.mul_apply, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum, truncExp,
      Matrix.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      smul_pow, Matrix.smul_apply, smul_eq_mul]
    ring
  have hgen : ∀ (f : MvPolynomial (n × n) F) (t : F), (MvPolynomial.aeval c f).eval t =
      MvPolynomial.eval (fun p => (g₀ * e t).val p.1 p.2) f := by
    intro f t
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => rw [map_add, Polynomial.eval_add, ha, hb, map_add]
    | mul_X a p ha => rw [map_mul, Polynomial.eval_mul, ha, MvPolynomial.aeval_X, hcoord, map_mul,
        MvPolynomial.eval_X]
  let q : Polynomial F := MvPolynomial.aeval c f
  have hq : ∀ t, q.eval t = MvPolynomial.eval (fun p => (g₀ * e t).val p.1 p.2) f := hgen f
  have hq0 : q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot q (hinf.mono fun t ht => ?_)
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hq]
    exact (hP _).1 ht f hf
  rw [← hq, hq0, Polynomial.eval_zero]

/-- An algebraic subgroup of finite index in `M` contains the one-parameter subgroups of `M`. -/
theorem Matrix.IsAlgebraicSubgroup.mem_of_relIndex_ne_zero [Infinite F] [Nonempty n]
    {K M : Subgroup (GL n F)} (hK : IsAlgebraicSubgroup K) (hKM : K.relIndex M ≠ 0)
    {X : Matrix n n F} {e : F → GL n F} (he : ∀ t, (e t).val = truncExp (t • X))
    (heM : ∀ t, e t ∈ M) (t : F) : e t ∈ K := by
  have : (K.subgroupOf M).FiniteIndex := ⟨hKM⟩
  have hfin : Finite (M ⧸ K.subgroupOf M) := inferInstance
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber
    fun t => (QuotientGroup.mk ⟨e t, heM t⟩ : M ⧸ K.subgroupOf M)
  obtain ⟨t₀, ht₀⟩ := (Set.infinite_coe_iff.1 hy).nonempty
  have hall := hK.mul_mem_of_infinite he (e t₀)⁻¹ ((Set.infinite_coe_iff.1 hy).mono fun t ht => by
    have h1 : (QuotientGroup.mk ⟨e t₀, heM t₀⟩ : M ⧸ K.subgroupOf M) =
        QuotientGroup.mk ⟨e t, heM t⟩ := Eq.trans ht₀ (Eq.symm ht)
    exact Subgroup.mem_subgroupOf.1 (QuotientGroup.eq (s := K.subgroupOf M)
      (a := ⟨e t₀, heM t₀⟩) (b := ⟨e t, heM t⟩) |>.1 h1))
  have he0 : e 0 = 1 := Units.ext (by rw [he, zero_smul, truncExp_zero, Units.val_one])
  have h0 := hall 0
  rw [he0, mul_one] at h0
  have := K.mul_mem (K.inv_mem h0) (hall t)
  rwa [inv_inv, mul_inv_cancel_left] at this

/-- **Lemma 5.4** (`lem:orderp`), assuming the theorem of Nori and Guralnick and `thm:lie-dim`: let
`p ≥ N + 3` (excluding `p = 11`, `N = 7, 8` and `p = 7`, `N = 4`, which do not occur for the `N = 3 s` of the paper),
and let `H ≤ SL_N(F_p)` be such that `Ad(H)` is irreducible. If `H` has an element of order `p`,
then `H = SL_N(F_p)`. -/
theorem eq_top_of_exists_orderOf_eq (hGur : GuralnickThm) (hLie : LieDimThm) {n : Type}
    [Fintype n] [DecidableEq n] {p : ℕ} [Fact p.Prime] (hp : Fintype.card n + 3 ≤ p)
    (hexc : ¬(p = 11 ∧ (Fintype.card n = 7 ∨ Fintype.card n = 8)))
    (hexc7 : ¬(p = 7 ∧ Fintype.card n = 4))
    {H : Subgroup (SpecialLinearGroup n (ZMod p))} (hH : AdIrreducible H)
    (hord : ∃ h ∈ H, orderOf h = p) : H = ⊤ := by
  have hnt := hH.nontrivial
  have hne : Nonempty n := inferInstance
  set Fb := AlgebraicClosure (ZMod p)
  set α : ZMod p →+* Fb := algebraMap (ZMod p) Fb with hα
  set H' := H.map toGL with hH'
  -- no normal `p`-subgroups
  have hP : ∀ P : Subgroup H', P.Normal → IsPGroup p P → P = ⊥ := by
    intro P hPn hPp
    have hQ := hH.eq_bot_of_isPGroup (Q := (P.map H'.subtype).comap toGL)
      ((hPp.map _).comap_of_injective _ toGL_injective) (by
        rintro g hg b ⟨b', hb', hb⟩
        refine ⟨⟨toGL g, ⟨g, hg, rfl⟩⟩ * b' * ⟨toGL g, ⟨g, hg, rfl⟩⟩⁻¹,
          hPn.conj_mem b' hb' _, ?_⟩
        rw [map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, hb]
        rfl)
    refine (Subgroup.eq_bot_iff_forall _).2 fun x hx => ?_
    obtain ⟨g, hg, hgx⟩ := x.2
    have hg1 : g ∈ (P.map H'.subtype).comap toGL := ⟨x, hx, hgx.symm⟩
    rw [hQ, Subgroup.mem_bot] at hg1
    refine Subtype.ext ?_
    rw [← hgx, hg1, map_one]
    rfl
  have hplus := hGur n p hp hexc hexc7 H' hP
  set M := noriGroup p H' with hM
  -- the span of the logarithms
  let l : Submodule (ZMod p) (Matrix n n (ZMod p)) :=
    Submodule.span (ZMod p) {X | ∃ u ∈ H', orderOf u = p ∧ X = truncLog u.val}
  have hnil : ∀ u : GL n (ZMod p), orderOf u = p → IsNilpotent (truncLog u.val) :=
    fun u hu => isNilpotent_truncLog (isNilpotent_sub_one_of_orderOf hu)
  have hl : ∀ Z : Matrix n n (ZMod p), Z.trace = 0 → Z ∈ l := by
    refine (hH.eq_bot_or_le l (fun Z hZ => ?_) (fun g hg Z hZ => ?_)).resolve_left fun h0 => ?_
    · induction hZ using Submodule.span_induction with
      | mem Z hZ =>
        obtain ⟨u, -, hu, rfl⟩ := hZ
        exact (Matrix.isNilpotent_trace_of_isNilpotent (hnil u hu)).eq_zero
      | zero => exact Matrix.trace_zero _ _
      | add X Y _ _ hX hY => rw [Matrix.trace_add, hX, hY, add_zero]
      | smul c X _ hX => rw [Matrix.trace_smul, hX, smul_zero]
    · induction hZ using Submodule.span_induction with
      | mem Z hZ =>
        obtain ⟨u, hu, hup, rfl⟩ := hZ
        have hg' : toGL g ∈ H' := ⟨g, hg, rfl⟩
        refine Submodule.subset_span ⟨toGL g * u * (toGL g)⁻¹,
          H'.mul_mem (H'.mul_mem hg' hu) (H'.inv_mem hg'), ?_, ?_⟩
        · refine Eq.trans ?_ hup
          exact orderOf_injective (MulAut.conj (toGL g)).toMonoidHom
            (MulAut.conj (toGL g)).injective u
        · rw [truncLog_conj, ← map_inv]
          rfl
      | zero => simp
      | add X Y _ _ hX hY => rw [mul_add, add_mul]; exact l.add_mem hX hY
      | smul c X _ hX => rw [mul_smul_comm, smul_mul_assoc]; exact l.smul_mem c hX
    · obtain ⟨h, hh, hhp⟩ := hord
      have h1 : truncLog h.val ∈ l :=
        Submodule.subset_span ⟨toGL h, ⟨h, hh, rfl⟩, (orderOf_toGL h).trans hhp, rfl⟩
      rw [h0, Submodule.mem_bot] at h1
      refine truncLog_ne_zero
        (isNilpotent_sub_one_of_orderOf (u := toGL h) ((orderOf_toGL h).trans hhp)) ?_ h1
      intro h2
      obtain rfl : h = 1 := Subtype.ext h2
      rw [orderOf_one] at hhp
      exact (Fact.out : p.Prime).one_lt.ne hhp
  -- the one-parameter subgroups
  have hnilb : ∀ (X : Matrix n n (ZMod p)), IsNilpotent X → ∀ t : Fb,
      IsNilpotent (t • X.map α) := fun X hX t => by
    obtain ⟨k, hk⟩ := hX
    refine ⟨k, ?_⟩
    have : (X.map α) ^ k = (X ^ k).map α := (map_pow (RingHom.mapMatrix α) X k).symm
    rw [smul_pow, this, hk, Matrix.map_zero _ (map_zero α), smul_zero]
  let e : ∀ X : Matrix n n (ZMod p), IsNilpotent X → Fb →
      SpecialLinearGroup n Fb := fun X hX t =>
    ⟨truncExp (t • X.map α), det_truncExp (hnilb X hX t)⟩
  have heM : ∀ (u : GL n (ZMod p)) (hu : u ∈ H') (hup : orderOf u = p) (t : Fb),
      toGL (e _ (hnil u hup) t) ∈ M := fun u hu hup t =>
    subset_algebraicClosure _ ⟨u, hu, hup, t, rfl⟩
  have hMtop : M.comap toGL = ⊤ := by
    have hmapcomap : (M.comap toGL).map toGL = M ⊓ (toGL : _ →* GL n Fb).range := by
      rw [Subgroup.map_comap_eq, inf_comm]
    have hdetpoly : ∀ g : GL n Fb, g ∈ (toGL : _ →* GL n Fb).range ↔
        MvPolynomial.eval (fun p => g.val p.1 p.2)
          ((Matrix.of fun i j => (MvPolynomial.X (i, j) :
            MvPolynomial (n × n) Fb)).det - 1) = 0 := by
      intro g
      have h1 : MvPolynomial.eval (fun p => g.val p.1 p.2) (Matrix.of fun i j =>
          (MvPolynomial.X (i, j) : MvPolynomial (n × n) Fb)).det = g.val.det := by
        rw [RingHom.map_det]
        congr 1
        ext i j
        simp
      rw [map_sub, map_one, h1, sub_eq_zero]
      exact ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun h => ⟨⟨g.val, h⟩, Units.ext rfl⟩⟩
    refine hLie n p (by omega) _ ?_ ?_ ?_
    · obtain ⟨P, hP'⟩ := isAlgebraicSubgroup_algebraicClosure
        {g : GL n Fb | ∃ u ∈ H', orderOf u = p ∧ ∃ t : Fb,
          g.val = truncExp (t • (truncLog u.val).map α)}
      refine ⟨insert ((Matrix.of fun i j => (MvPolynomial.X (i, j) :
        MvPolynomial (n × n) Fb)).det - 1) P, fun g => ?_⟩
      rw [hmapcomap, Subgroup.mem_inf, hdetpoly g, and_comm, Set.forall_mem_insert]
      exact and_congr_right fun _ => hP' g
    · intro K hK hKalg hKind
      refine le_antisymm hK ?_
      have hMK : M ≤ K := by
        refine algebraicClosure_le hKalg ?_
        rintro g ⟨u, hu, hup, t, hg⟩
        have h1 := hKalg.mem_of_relIndex_ne_zero hKind (X := (truncLog u.val).map α)
          (e := fun t => toGL (e _ (hnil u hup) t)) (fun t => rfl)
          (fun t => ⟨_, heM u hu hup t, rfl⟩) t
        have h2 : g = toGL (e _ (hnil u hup) t) := Units.ext hg
        rwa [h2]
      rw [hmapcomap]
      exact inf_le_left.trans hMK
    · -- the tangent vectors span
      set T := Submodule.span Fb {X : Matrix n n Fb | IsNilpotent X ∧
        ∀ t : Fb, ∃ g ∈ M.comap toGL, g.val = truncExp (t • X)} with hT
      have hlT : ∀ Z ∈ l, Z.map α ∈ T := by
        intro Z hZ
        induction hZ using Submodule.span_induction with
        | mem Z hZ =>
          obtain ⟨u, hu, hup, rfl⟩ := hZ
          refine Submodule.subset_span ⟨?_, fun t => ⟨e _ (hnil u hup) t, heM u hu hup t, rfl⟩⟩
          simpa using hnilb _ (hnil u hup) 1
        | zero => rw [Matrix.map_zero _ (map_zero α)]; exact T.zero_mem
        | add X Y _ _ hX hY =>
          rw [Matrix.map_add _ (map_add α)]
          exact T.add_mem hX hY
        | smul c X _ hX =>
          have : (c • X).map α = α c • X.map α := by
            ext i j
            simp
          rw [this]
          exact T.smul_mem _ hX
      have hsingle : ∀ i j : n, (Matrix.single i j (1 : ZMod p)).map α =
          Matrix.single i j (1 : Fb) := fun i j => by
        rw [Matrix.map_single, map_one]
      intro Z hZ
      refine Matrix.mem_of_trace_eq_zero T (fun i j hij => ?_) (fun i j => ?_) hZ
      · rw [← hsingle]
        exact hlT _ (hl _ (Matrix.trace_single_eq_of_ne i j _ hij))
      · rw [← hsingle, ← hsingle, ← Matrix.map_sub _ (map_sub α)]
        exact hlT _ (hl _ (by simp))
  -- `H` contains the transvections
  rw [← top_le_iff, ← closure_transvection, Subgroup.closure_le]
  rintro _ ⟨i, j, hij, c, rfl⟩
  by_cases hc : c = 0
  · rw [hc, transvection_coeff_zero]
    exact H.one_mem
  · have h1 : toGL (transvection hij c) ∈ H'.plus p := by
      rw [hplus]
      refine Subgroup.subset_closure ⟨?_, ?_⟩
      · have h2 : SpecialLinearGroup.map α (transvection hij c) ∈ M.comap toGL :=
          hMtop ▸ Subgroup.mem_top _
        have h3 : GeneralLinearGroup.map α (toGL (transvection hij c)) =
            toGL (SpecialLinearGroup.map α (transvection hij c)) := Units.ext rfl
        exact (congrArg (· ∈ M) h3).mpr h2
      · rw [orderOf_toGL, orderOf_transvection hij hc]
    obtain ⟨g, hg, h2⟩ := Subgroup.plus_le p H' h1
    rwa [← toGL_injective h2]

end OrderP
