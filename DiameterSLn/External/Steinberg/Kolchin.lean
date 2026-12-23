import DiameterSLn.External.Steinberg.Basic
import DiameterSLn.Paper.Classical
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.LinearAlgebra.Trace

/-!
# p-subgroups of `PGL_N(F̄_p)` lie in conjugates of `U`

Over an algebraically closed field `F` of characteristic `p` which is algebraic over `F_p` (in the
application `F = F̄_p = AlgebraicClosure (ZMod p)`), every `p`-subgroup `P` of `PGL F o` (every
element of `p`-power order, `P` possibly infinite) lies in a conjugate of `U`.

## Proof

1. `Ad x` has `p`-power order iff `x = c u` with `c` scalar and `u` unipotent; `u` is unique.
2. The unipotent lifts of the elements of `P` form a subgroup of `GL_N`: two of them, `u` and `v`,
   generate a finite group `Q` (entries in a finite subfield); a Sylow `p`-subgroup of `Q` maps onto
   the `p`-group `Ad(Q)`, hence contains every unipotent element of `Q`, so `u v` is unipotent.
3. Kolchin via Burnside: on an irreducible subspace the span of a monoid of unipotents is all of
   `End`, and `tr(a (t - 1)) = 0` for all `a` forces `t = 1`; induction on the dimension gives a
   fixed vector, and quotients give a full flag, i.e. a conjugate inside `U`.

## Main results (namespace `Cited.Steinberg`)

* `IsUnip u` (`u - 1` nilpotent); `isUnip_iff_exists_pow_eq_one` (in characteristic `p`: `u` has
  `p`-power order), `IsUnip.inv`, `eq_of_scalar_mul_eq` (uniqueness of `x = c u`).
* (1) `exists_pow_toPGL_eq_one_iff`, `unip_lift_unique`, `exists_isUnip_toPGL_eq`.
* Kolchin: `exists_ne_zero_forall_apply_eq` (monoid of unipotent endomorphisms has a fixed vector),
  `exists_not_mem_forall_sub_mem`, `exists_unipotent_flag`, and for matrices
  `exists_conj_mem_unipGL` (`g⁻¹ x g ∈ U` for every `x` in a unipotent subgroup `G ≤ GL_N`).
* Local finiteness: `finite_closure` (finite subsets of `GL_N(F)` generate finite subgroups).
* (2) `isUnip_mul_of_isPGroup`, `unipLiftGroup o P hP` (the unipotent lifts of `P`),
  `mem_unipLiftGroup`, `map_unipLiftGroup` (`toPGL` maps it onto `P`).
* Main: `exists_conj_unipLiftGroup_le` (GL form) and `exists_conj_le_uPGL`:
  `P ≤ (uPGL o).map (MulAut.conj (toPGL o g)).toMonoidHom` for some `g : GL n F`, i.e. every
  `A ∈ P` is `toPGL o (g y g⁻¹)` with `y ∈ unipGL`.
-/

open Matrix Module

namespace Cited.Steinberg

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

local notation "scalar" => GeneralLinearGroup.scalar n

/-! ### Unipotent elements -/

/-- `u ∈ GL_N(F)` is unipotent: `u - 1` is nilpotent. -/
def IsUnip (u : GL n F) : Prop := IsNilpotent (u.val - 1)

theorem isUnip_one : IsUnip (1 : GL n F) := ⟨1, by simp⟩

theorem commute_scalar (c : Fˣ) (x : GL n F) : Commute (scalar c) x :=
  Units.ext (by
    rw [Units.val_mul, Units.val_mul, scalar_val, ← Matrix.smul_one_eq_diagonal, smul_mul_assoc,
      one_mul, mul_smul_comm, mul_one])

theorem scalar_mul_pow (c : Fˣ) (x : GL n F) (m : ℕ) :
    (scalar c * x) ^ m = scalar (c ^ m) * x ^ m := by
  rw [(commute_scalar c x).mul_pow, map_pow]

section CharP

variable {p : ℕ} [hp : Fact p.Prime] [CharP F p]

theorem eq_one_of_pow_char_pow_eq_one {c : F} {k : ℕ} (h : c ^ p ^ k = 1) : c = 1 := by
  have h1 : (c - 1) ^ p ^ k = 0 := by rw [sub_pow_char_pow, h, one_pow, sub_self]
  exact sub_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero _ hp.out.ne_zero) |>.1 h1)

theorem units_eq_one_of_pow_char_pow_eq_one {c : Fˣ} {k : ℕ} (h : c ^ p ^ k = 1) : c = 1 :=
  Units.ext (eq_one_of_pow_char_pow_eq_one (p := p) (k := k)
    (by rw [← Units.val_pow_eq_pow_val, h, Units.val_one]))

variable [Nonempty n]

theorem val_pow_char_pow_sub_one (u : GL n F) (k : ℕ) :
    (u ^ p ^ k : GL n F).val - 1 = (u.val - 1) ^ p ^ k := by
  rw [sub_pow_char_pow_of_commute p k (Commute.one_right _), one_pow, Units.val_pow_eq_pow_val]

variable (p) in
/-- In characteristic `p`, unipotent means of `p`-power order. -/
theorem isUnip_iff_exists_pow_eq_one {u : GL n F} : IsUnip u ↔ ∃ k : ℕ, u ^ p ^ k = 1 := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, Units.ext ?_⟩
    rw [Units.val_one, ← sub_eq_zero, val_pow_char_pow_sub_one]
    exact pow_eq_zero_of_le (Nat.lt_pow_self hp.out.one_lt).le hm
  · rintro ⟨k, hk⟩
    exact ⟨p ^ k, by rw [← val_pow_char_pow_sub_one, hk, Units.val_one, sub_self]⟩

theorem IsUnip.pow_eq_one {u : GL n F} (hu : IsUnip u) :
    ∃ k : ℕ, ∀ l, k ≤ l → u ^ p ^ l = 1 := by
  obtain ⟨k, hk⟩ := (isUnip_iff_exists_pow_eq_one p).1 hu
  refine ⟨k, fun l hl => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [pow_add, pow_mul, hk, one_pow]

variable (p) in
include hp in
theorem IsUnip.inv {u : GL n F} (hu : IsUnip u) : IsUnip u⁻¹ := by
  obtain ⟨k, hk⟩ := (isUnip_iff_exists_pow_eq_one p).1 hu
  exact (isUnip_iff_exists_pow_eq_one p).2 ⟨k, by rw [inv_pow, hk, inv_one]⟩

variable (p) in
include hp in
/-- The scalar in `c u` with `u` unipotent is determined: if `u` and `c u` are unipotent, then
`c = 1`. -/
theorem eq_one_of_isUnip_scalar_mul {u : GL n F} {c : Fˣ} (hu : IsUnip u)
    (hcu : IsUnip (scalar c * u)) : c = 1 := by
  obtain ⟨k, hk⟩ := hu.pow_eq_one (p := p)
  obtain ⟨l, hl⟩ := hcu.pow_eq_one (p := p)
  have h := hl (k + l) (by omega)
  rw [scalar_mul_pow, hk _ (by omega), mul_one, ← map_one scalar] at h
  have hinj : Function.Injective (scalar : Fˣ →* GL n F) := by
    intro a b hab
    obtain ⟨i⟩ := ‹Nonempty n›
    exact Units.ext (by simpa [scalar_val] using congrArg (fun x : GL n F => x.val i i) hab)
  exact units_eq_one_of_pow_char_pow_eq_one (p := p) (hinj h)

variable (p) in
include hp in
/-- Uniqueness of the decomposition `x = c u`, `u` unipotent. -/
theorem eq_of_scalar_mul_eq {u v : GL n F} {c d : Fˣ} (hu : IsUnip u) (hv : IsUnip v)
    (h : scalar c * u = scalar d * v) : u = v ∧ c = d := by
  have h' : scalar (c⁻¹ * d) * v = u := by
    rw [map_mul, mul_assoc, ← h, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have hc := eq_one_of_isUnip_scalar_mul p hv (h' ▸ hu)
  rw [hc, map_one, one_mul] at h'
  exact ⟨h'.symm, inv_mul_eq_one.1 hc⟩

end CharP

/-! ### Kolchin's theorem via Burnside -/

section Kolchin

variable {K : Type*} [Field K]

/-- The trace form is nondegenerate: if `tr(a f) = 0` for all `a`, then `f = 0`. -/
theorem eq_zero_of_forall_trace_mul_eq_zero {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {f : End K V}
    (h : ∀ a : End K V, LinearMap.trace K V (a * f) = 0) : f = 0 := by
  by_contra hf
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hf (LinearMap.ext hcon)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K V, φ (f v) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv ((Module.forall_dual_apply_eq_zero_iff K _).1 hcon)
  have h1 : φ.smulRight v * f = (φ ∘ₗ f).smulRight v := by
    ext w
    rfl
  have := h (φ.smulRight v)
  rw [h1, LinearMap.trace_smulRight] at this
  exact hφ this

/-- The trace of a unipotent endomorphism is the dimension. -/
theorem trace_eq_finrank_of_isNilpotent {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {s : End K V} (hs : IsNilpotent (s - 1)) :
    LinearMap.trace K V s = finrank K V := by
  have h0 : LinearMap.trace K V (s - 1) = 0 :=
    (LinearMap.isNilpotent_trace_of_isNilpotent hs).eq_zero
  rw [map_sub, LinearMap.trace_one, sub_eq_zero] at h0
  exact h0

/-- If `j ∘ r = s ∘ j` with `j` injective and `s - 1` nilpotent, then `r - 1` is nilpotent. -/
theorem isNilpotent_sub_one_of_comp_injective {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {j : W →ₗ[K] V} (hj : Function.Injective j) {r : End K W}
    {s : End K V} (hrs : s ∘ₗ j = j ∘ₗ r) (hs : IsNilpotent (s - 1)) : IsNilpotent (r - 1) := by
  obtain ⟨k, hk⟩ := hs
  refine ⟨k, LinearMap.ext fun w => hj ?_⟩
  have h1 : (s - 1) ∘ₗ j = j ∘ₗ (r - 1) := by
    rw [LinearMap.sub_comp, LinearMap.comp_sub, hrs]
    rfl
  have h2 := LinearMap.congr_fun (Module.End.commute_pow_left_of_commute h1 k) w
  rw [hk] at h2
  simpa using h2.symm

/-- If `r ∘ q = q ∘ s` with `q` surjective and `s - 1` nilpotent, then `r - 1` is nilpotent. -/
theorem isNilpotent_sub_one_of_comp_surjective {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {q : V →ₗ[K] W} (hq : Function.Surjective q) {r : End K W}
    {s : End K V} (hrs : r ∘ₗ q = q ∘ₗ s) (hs : IsNilpotent (s - 1)) : IsNilpotent (r - 1) := by
  obtain ⟨k, hk⟩ := hs
  refine ⟨k, LinearMap.ext fun w => ?_⟩
  obtain ⟨v, rfl⟩ := hq w
  have h1 : (r - 1) ∘ₗ q = q ∘ₗ (s - 1) := by
    rw [LinearMap.sub_comp, LinearMap.comp_sub, hrs]
    rfl
  have h2 := LinearMap.congr_fun (Module.End.commute_pow_left_of_commute h1 k) v
  rw [hk] at h2
  simpa using h2

variable [IsAlgClosed K]

/-- **Kolchin's theorem** (fixed vector form): a monoid of unipotent endomorphisms of a nonzero
finite-dimensional space over an algebraically closed field has a common nonzero fixed vector.
Proof via Burnside's theorem (`Subalgebra.eq_top_of_irreducible`) and the trace form. -/
theorem exists_ne_zero_forall_apply_eq (d : ℕ) :
    ∀ (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V],
      finrank K V = d → ∀ M : Submonoid (End K V), (∀ s ∈ M, IsNilpotent (s - 1)) →
      ∃ v : V, v ≠ 0 ∧ ∀ s ∈ M, s v = v := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro V _ _ _ _ hd M hM
  by_cases hirr : ∀ L : Submodule K V, (∀ s ∈ M, ∀ m ∈ L, s m ∈ L) → L = ⊥ ∨ L = ⊤
  · -- irreducible: Burnside gives `span M = End V`, then `t = 1` for all `t ∈ M`
    have hA : Algebra.adjoin K (M : Set (End K V)) = ⊤ :=
      Subalgebra.eq_top_of_irreducible _ fun L hL =>
        hirr L fun s hs m hm => hL s (Algebra.subset_adjoin hs) m hm
    have hspan : Submodule.span K (M : Set (End K V)) = ⊤ := by
      have := Algebra.adjoin_eq_span (R := K) (s := (M : Set (End K V)))
      rw [Submonoid.closure_eq, hA, Algebra.top_toSubmodule] at this
      exact this.symm
    have ht : ∀ t ∈ M, t = 1 := by
      intro t ht
      have htr : ∀ a ∈ Submodule.span K (M : Set (End K V)),
          LinearMap.trace K V (a * (t - 1)) = 0 := by
        intro a ha
        induction ha using Submodule.span_induction with
        | mem a ha =>
          rw [mul_sub, mul_one, map_sub, trace_eq_finrank_of_isNilpotent (hM _ (M.mul_mem ha ht)),
            trace_eq_finrank_of_isNilpotent (hM _ ha), sub_self]
        | zero => simp
        | add a b _ _ ha hb => rw [add_mul, map_add, ha, hb, add_zero]
        | smul c a _ ha => rw [smul_mul_assoc, map_smul, ha, smul_zero]
      exact sub_eq_zero.1 (eq_zero_of_forall_trace_mul_eq_zero fun a =>
        htr a (hspan ▸ Submodule.mem_top))
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact ⟨v, hv, fun s hs => by rw [ht s hs]; rfl⟩
  · -- reducible: pass to a proper nonzero invariant subspace
    push Not at hirr
    obtain ⟨L, hL, hL0, hLtop⟩ := hirr
    have : Nontrivial L := Submodule.nontrivial_iff_ne_bot.2 hL0
    have hlt : finrank K L < d := hd ▸ Submodule.finrank_lt hLtop
    let ML : Submonoid (End K L) := Submonoid.closure
      {r | ∃ s ∈ M, s ∘ₗ L.subtype = L.subtype ∘ₗ r}
    have hML : ∀ r ∈ ML, ∃ s ∈ M, s ∘ₗ L.subtype = L.subtype ∘ₗ r := by
      intro r hr
      induction hr using Submonoid.closure_induction with
      | mem r hr => exact hr
      | one => exact ⟨1, M.one_mem, rfl⟩
      | mul r₁ r₂ _ _ h₁ h₂ =>
        obtain ⟨s₁, hs₁, e₁⟩ := h₁
        obtain ⟨s₂, hs₂, e₂⟩ := h₂
        refine ⟨s₁ * s₂, M.mul_mem hs₁ hs₂, ?_⟩
        rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_assoc, e₂,
          ← LinearMap.comp_assoc, e₁, LinearMap.comp_assoc]
    obtain ⟨w, hw0, hw⟩ := ih _ hlt L rfl ML fun r hr => by
      obtain ⟨s, hs, e⟩ := hML r hr
      exact isNilpotent_sub_one_of_comp_injective L.injective_subtype e (hM s hs)
    refine ⟨w, fun h => hw0 (Subtype.ext h), fun s hs => ?_⟩
    have hmem : s.restrict (p := L) (q := L) (fun m hm => hL s hs m hm) ∈ ML :=
      Submonoid.subset_closure ⟨s, hs, rfl⟩
    have := congrArg Subtype.val (hw _ hmem)
    simpa using this

/-- Kolchin, one step of the flag: if `W ≠ ⊤` is invariant under a monoid `M` of unipotent
endomorphisms, there is `v ∉ W` with `s v - v ∈ W` for all `s ∈ M`. -/
theorem exists_not_mem_forall_sub_mem {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (M : Submonoid (End K V)) (hM : ∀ s ∈ M, IsNilpotent (s - 1))
    (W : Submodule K V) (hW : ∀ s ∈ M, ∀ m ∈ W, s m ∈ W) (hWtop : W ≠ ⊤) :
    ∃ v : V, v ∉ W ∧ ∀ s ∈ M, s v - v ∈ W := by
  have : Nontrivial (V ⧸ W) := Submodule.Quotient.nontrivial_iff.2 hWtop
  let MW : Submonoid (End K (V ⧸ W)) := Submonoid.closure
    {r | ∃ s ∈ M, r ∘ₗ W.mkQ = W.mkQ ∘ₗ s}
  have hMW : ∀ r ∈ MW, ∃ s ∈ M, r ∘ₗ W.mkQ = W.mkQ ∘ₗ s := by
    intro r hr
    induction hr using Submonoid.closure_induction with
    | mem r hr => exact hr
    | one => exact ⟨1, M.one_mem, rfl⟩
    | mul r₁ r₂ _ _ h₁ h₂ =>
      obtain ⟨s₁, hs₁, e₁⟩ := h₁
      obtain ⟨s₂, hs₂, e₂⟩ := h₂
      refine ⟨s₁ * s₂, M.mul_mem hs₁ hs₂, ?_⟩
      rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_assoc, e₂,
        ← LinearMap.comp_assoc, e₁, LinearMap.comp_assoc]
  obtain ⟨v', hv'0, hv'⟩ := exists_ne_zero_forall_apply_eq _ (V ⧸ W) rfl MW fun r hr => by
    obtain ⟨s, hs, e⟩ := hMW r hr
    exact isNilpotent_sub_one_of_comp_surjective W.mkQ_surjective e (hM s hs)
  obtain ⟨v, rfl⟩ := W.mkQ_surjective v'
  refine ⟨v, fun h => hv'0 ((Submodule.Quotient.mk_eq_zero W).2 h), fun s hs => ?_⟩
  have hmem : W.mapQ W s (fun m hm => hW s hs m hm) ∈ MW :=
    Submonoid.subset_closure ⟨s, hs, W.mapQ_mkQ W s⟩
  have := hv' _ hmem
  rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
  exact sub_eq_zero.2 this

/-- Kolchin, flag form: `k ≤ dim V` linearly independent vectors `c 0, …, c (k-1)` with
`s (c j) - c j ∈ span {c i | i < j}` for all `s ∈ M`. -/
theorem exists_unipotent_flag {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (M : Submonoid (End K V)) (hM : ∀ s ∈ M, IsNilpotent (s - 1)) :
    ∀ k : ℕ, k ≤ finrank K V → ∃ c : Fin k → V, LinearIndependent K c ∧
      ∀ s ∈ M, ∀ j, s (c j) - c j ∈ Submodule.span K (c '' Set.Iio j) := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨Fin.elim0, linearIndependent_empty_type, fun _ _ j => j.elim0⟩
  | succ k ih =>
    intro hk
    obtain ⟨c, hc, hcs⟩ := ih (by omega)
    set W := Submodule.span K (Set.range c)
    have hW : ∀ s ∈ M, ∀ m ∈ W, s m ∈ W := by
      intro s hs m hm
      have hle : W ≤ W.comap s := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        have h1 : s (c j) - c j ∈ W :=
          Submodule.span_mono (Set.image_subset_range _ _) (hcs s hs j)
        have h2 : c j ∈ W := Submodule.subset_span ⟨j, rfl⟩
        simpa using W.add_mem h1 h2
      exact hle hm
    have hWtop : W ≠ ⊤ := by
      intro h
      have := finrank_span_eq_card hc
      change finrank K W = _ at this
      rw [h, finrank_top, Fintype.card_fin] at this
      omega
    obtain ⟨v, hv, hvs⟩ := exists_not_mem_forall_sub_mem M hM W hW hWtop
    refine ⟨Fin.snoc c v, linearIndependent_finSnoc.2 ⟨hc, hv⟩, fun s hs j => ?_⟩
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      refine Submodule.span_mono ?_ (hvs s hs)
      rintro _ ⟨i, rfl⟩
      exact ⟨Fin.castSucc i, Fin.castSucc_lt_last i, Fin.snoc_castSucc ..⟩
    | cast j =>
      rw [Fin.snoc_castSucc]
      refine Submodule.span_mono ?_ (hcs s hs j)
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨Fin.castSucc i, Fin.castSucc_lt_castSucc_iff.2 hi, Fin.snoc_castSucc ..⟩

end Kolchin

/-! ### Kolchin for subgroups of `GL_N` -/

section MatrixKolchin

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- **Kolchin's theorem for matrices**: a subgroup of `GL_N(K)` consisting of unipotent elements
is conjugate into the upper unitriangular group `U` (for any linear order on `n`):
`g⁻¹ x g ∈ U` for all `x ∈ G`. -/
theorem exists_conj_mem_unipGL [LinearOrder n] (G : Subgroup (GL n K))
    (hG : ∀ x ∈ G, IsUnip x) : ∃ g : GL n K, ∀ x ∈ G, g⁻¹ * x * g ∈ unipGL := by
  let φ : GL n K →* End K (n → K) :=
    (Matrix.toLinAlgEquiv' (R := K) (n := n)).toMonoidHom.comp (Units.coeHom _)
  let M : Submonoid (End K (n → K)) := G.toSubmonoid.map φ
  have hM : ∀ s ∈ M, IsNilpotent (s - 1) := by
    rintro _ ⟨x, hx, rfl⟩
    have : φ x - 1 = Matrix.toLinAlgEquiv' (x.val - 1) := by
      rw [map_sub, map_one]
      rfl
    rw [this]
    exact (hG x hx).map _
  obtain ⟨c, hc, hcs⟩ := exists_unipotent_flag M hM (Fintype.card n) (by simp)
  let e : Fin (Fintype.card n) ≃o n := Fintype.orderIsoFinOfCardEq n rfl
  let b : n → n → K := fun j => c (e.symm j)
  have hb : LinearIndependent K b := hc.comp _ e.symm.injective
  have hbs : ∀ x ∈ G, ∀ j, x.val *ᵥ b j - b j ∈ Submodule.span K (b '' Set.Iio j) := by
    intro x hx j
    have := hcs (φ x) ⟨x, hx, rfl⟩ (e.symm j)
    refine Submodule.span_mono ?_ this
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨e i, ?_, by simp [b]⟩
    have := e.lt_iff_lt.2 (show i < e.symm j from hi)
    simpa using this
  let A : Matrix n n K := Matrix.of fun k i => b i k
  have hA : IsUnit A := Matrix.linearIndependent_cols_iff_isUnit.1 hb
  have hinj : Function.Injective A.mulVec := Matrix.mulVec_injective_iff_isUnit.2 hA
  have hcol : ∀ v : n → K, A *ᵥ v = ∑ i, v i • b i := by
    intro v
    ext k
    simp [A, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  refine ⟨hA.unit, fun x hx => ?_⟩
  set y := hA.unit⁻¹ * x * hA.unit with hy
  have hAy : A * y.val = x.val * A := by
    have : hA.unit * y = x * hA.unit := by simp [y, mul_assoc]
    simpa using congrArg Units.val this
  have key : ∀ j, ∃ l : n → K, (∀ i, ¬ i < j → l i = 0) ∧
      ∀ i, y.val i j = (Pi.single j (1 : K) : n → K) i + l i := by
    intro j
    obtain ⟨l, hl, hlx⟩ := (Finsupp.mem_span_image_iff_linearCombination K).1 (hbs x hx j)
    refine ⟨l, fun i hi => (Finsupp.mem_supported' K l).1 hl i hi, fun i => ?_⟩
    have hAl : A *ᵥ ⇑l = x.val *ᵥ b j - b j := by
      rw [hcol, ← hlx, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    have h1 : A *ᵥ (y.val.col j) = A *ᵥ (Pi.single j 1 + ⇑l) := by
      rw [← mulVec_single_one, mulVec_mulVec, hAy, ← mulVec_mulVec, mulVec_single_one,
        mulVec_add, mulVec_single_one, hAl]
      change x.val *ᵥ b j = b j + (x.val *ᵥ b j - b j)
      abel
    exact congrFun (hinj h1) i
  refine mem_unipGL.2 ⟨fun i j hij => ?_, fun i => ?_⟩
  · obtain ⟨l, hl0, hl⟩ := key j
    rw [hl, Pi.single_eq_of_ne hij.ne', hl0 i (not_lt.2 hij.le), add_zero]
  · obtain ⟨l, hl0, hl⟩ := key i
    rw [hl, Pi.single_eq_same, hl0 i (lt_irrefl i), add_zero]

end MatrixKolchin

/-! ### Local finiteness: finitely generated subgroups of `GL_N(F)`, `F` algebraic over `F_p` -/

section LocallyFinite

/-- If `F` is algebraic over `F_p`, a finite subset of `GL_N(F)` generates a finite subgroup (the
entries of the generators and their inverses lie in a finite subfield). -/
theorem finite_closure (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
    [Algebra.IsAlgebraic (ZMod p) F] {S : Set (GL n F)} (hS : S.Finite) :
    Finite (Subgroup.closure S) := by
  let T : Set F := ⋃ x ∈ S, (Set.range fun ij : n × n => x.val ij.1 ij.2) ∪
    Set.range fun ij : n × n => (x⁻¹).val ij.1 ij.2
  have hT : T.Finite := hS.biUnion fun x _ => (Set.finite_range _).union (Set.finite_range _)
  have : Finite T := hT.to_subtype
  let L := IntermediateField.adjoin (ZMod p) T
  have : FiniteDimensional (ZMod p) L := IntermediateField.finiteDimensional_adjoin fun x _ =>
    Algebra.IsIntegral.isIntegral x
  have : Finite L := Module.finite_of_finite (ZMod p)
  let H : Subgroup (GL n F) :=
    { carrier := {x | ∀ i j, x.val i j ∈ L ∧ (x⁻¹).val i j ∈ L}
      one_mem' := fun i j => by
        simp only [Units.val_one, inv_one, and_self]
        rw [Matrix.one_apply]
        split_ifs
        · exact L.one_mem
        · exact L.zero_mem
      mul_mem' := fun {x y} hx hy i j => ⟨by
          rw [Units.val_mul, Matrix.mul_apply]
          exact L.sum_mem fun k _ => L.mul_mem (hx i k).1 (hy k j).1, by
          rw [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_apply]
          exact L.sum_mem fun k _ => L.mul_mem (hy i k).2 (hx k j).2⟩
      inv_mem' := fun {x} hx i j => ⟨(hx i j).2, by rw [inv_inv]; exact (hx i j).1⟩ }
  have hle : Subgroup.closure S ≤ H := by
    rw [Subgroup.closure_le]
    intro x hx i j
    exact ⟨IntermediateField.subset_adjoin _ _
        (Set.mem_biUnion hx (Or.inl ⟨(i, j), rfl⟩)),
      IntermediateField.subset_adjoin _ _ (Set.mem_biUnion hx (Or.inr ⟨(i, j), rfl⟩))⟩
  have : Finite H := Finite.of_injective
    (fun x : H => fun i j => (⟨x.1.val i j, (x.2 i j).1⟩ : L)) (by
      intro x y h
      refine Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))
      exact congrArg Subtype.val (congrFun (congrFun h i) j))
  exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

end LocallyFinite

/-! ### p-subgroups of `PGL_N` -/

section PGroup

variable [IsAlgClosed F] {p : ℕ} [hp : Fact p.Prime] [CharP F p]

variable (p) in
/-- **(1)** `Ad x` has `p`-power order if and only if `x = c u` with `c` a scalar and `u`
unipotent (and then `u` is unique, `unip_lift_unique`). -/
theorem exists_pow_toPGL_eq_one_iff (o : n) {x : GL n F} :
    (∃ k : ℕ, toPGL o x ^ p ^ k = 1) ↔ ∃ (c : Fˣ) (u : GL n F), IsUnip u ∧ x = scalar c * u := by
  have : Nonempty n := ⟨o⟩
  constructor
  · rintro ⟨k, hk⟩
    rw [← map_pow, toPGL_eq_one_iff] at hk
    obtain ⟨d, hd⟩ := hk
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (d : F) (pow_pos hp.out.pos k)
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_pow (pow_ne_zero _ hp.out.ne_zero)] at hc
      exact d.ne_zero hc.symm
    set c' := Units.mk0 c hc0
    have hc' : c' ^ p ^ k = d := Units.ext (by simp [c', hc])
    refine ⟨c', scalar c'⁻¹ * x, (isUnip_iff_exists_pow_eq_one p).2 ⟨k, ?_⟩, ?_⟩
    · rw [scalar_mul_pow, hd, ← map_mul, inv_pow, hc', inv_mul_cancel, map_one]
    · rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  · rintro ⟨c, u, hu, rfl⟩
    obtain ⟨k, hk⟩ := (isUnip_iff_exists_pow_eq_one p).1 hu
    exact ⟨k, by rw [toPGL_scalar_mul, ← map_pow, hk, map_one]⟩

variable (p) in
include hp in
/-- **(1)**, uniqueness: two unipotent lifts of the same element of `PGL` are equal. -/
theorem unip_lift_unique (o : n) {u v : GL n F} (hu : IsUnip u) (hv : IsUnip v)
    (h : toPGL o u = toPGL o v) : u = v := by
  have : Nonempty n := ⟨o⟩
  obtain ⟨c, hc⟩ := (toPGL_eq_toPGL_iff o).1 h
  exact (eq_of_scalar_mul_eq p (c := 1) (d := c) hu hv (by rw [map_one, one_mul, hc])).1

variable (p) in
/-- Every element of `p`-power order of `PGL` has a (unique) unipotent lift. -/
theorem exists_isUnip_toPGL_eq (o : n) {A : PGL F o} (hA : ∃ k : ℕ, A ^ p ^ k = 1) :
    ∃ u : GL n F, IsUnip u ∧ toPGL o u = A := by
  obtain ⟨x, rfl⟩ := toPGL_surjective o A
  obtain ⟨c, u, hu, rfl⟩ := (exists_pow_toPGL_eq_one_iff p o).1 hA
  exact ⟨u, hu, (toPGL_scalar_mul o c u).symm⟩

variable [Algebra (ZMod p) F] [Algebra.IsAlgebraic (ZMod p) F]

/-- **(2)**, the key step: for a `p`-subgroup `P ≤ PGL` (possibly infinite), the product of two
unipotent lifts of elements of `P` is unipotent. The group `Q = ⟨u, v⟩` is finite
(`finite_closure`); its Sylow `p`-subgroup maps onto the `p`-group `Ad(Q)`, so it contains every
unipotent element of `Q` (uniqueness of unipotent lifts), in particular `u`, `v` and `u v`. -/
theorem isUnip_mul_of_isPGroup (o : n) {P : Subgroup (PGL F o)} (hP : IsPGroup p P)
    {u v : GL n F} (hu : IsUnip u) (hv : IsUnip v) (huP : toPGL o u ∈ P)
    (hvP : toPGL o v ∈ P) : IsUnip (u * v) := by
  have : Nonempty n := ⟨o⟩
  let Q := Subgroup.closure ({u, v} : Set (GL n F))
  have : Finite Q := finite_closure p (Set.toFinite _)
  let f : Q →* PGL F o := (toPGL o).comp Q.subtype
  have hQP : f.range ≤ P := by
    rintro _ ⟨q, rfl⟩
    have hle : Q ≤ P.comap (toPGL o) := by
      rw [Subgroup.closure_le]
      rintro w (rfl | rfl)
      · exact huP
      · exact hvP
    exact hle q.2
  have hR : IsPGroup p f.range := hP.to_le hQP
  let S : Sylow p Q := Sylow.nonempty.some
  let S' : Sylow p f.range := S.mapSurjective f.rangeRestrict_surjective
  have hS' : (S' : Subgroup f.range) = ⊤ :=
    (S'.is_maximal' (fun g => (hR g.1).imp fun k hk => Subtype.ext hk) le_top).symm
  have key : ∀ q : Q, IsUnip (q : GL n F) → q ∈ S := by
    intro q hq
    have hmem : f.rangeRestrict q ∈ (S' : Subgroup f.range) := hS' ▸ Subgroup.mem_top _
    obtain ⟨s, hs, hsq⟩ := hmem
    have hs' : IsUnip (s : GL n F) := by
      obtain ⟨k, hk⟩ := S.isPGroup' ⟨s, hs⟩
      refine (isUnip_iff_exists_pow_eq_one p).2 ⟨k, ?_⟩
      have := congrArg (fun z : S => ((z : Q) : GL n F)) hk
      simpa using this
    have hfs : toPGL o (s : GL n F) = toPGL o (q : GL n F) :=
      congrArg Subtype.val hsq
    have : s = q := Subtype.ext (unip_lift_unique p o hs' hq hfs)
    exact this ▸ hs
  have hu' := key ⟨u, Subgroup.subset_closure (by simp)⟩ hu
  have hv' := key ⟨v, Subgroup.subset_closure (by simp)⟩ hv
  obtain ⟨k, hk⟩ := S.isPGroup' ⟨_, S.mul_mem hu' hv'⟩
  refine (isUnip_iff_exists_pow_eq_one p).2 ⟨k, ?_⟩
  have := congrArg (fun z : S => ((z : Q) : GL n F)) hk
  simpa using this

/-- **(2)** The unipotent lifts of a `p`-subgroup `P ≤ PGL` form a subgroup of `GL_N`. -/
noncomputable def unipLiftGroup (o : n) (P : Subgroup (PGL F o)) (hP : IsPGroup p P) :
    Subgroup (GL n F) where
  carrier := {u | IsUnip u ∧ toPGL o u ∈ P}
  one_mem' := ⟨isUnip_one, by change toPGL o 1 ∈ P; rw [map_one]; exact P.one_mem⟩
  mul_mem' {u v} hu hv := ⟨isUnip_mul_of_isPGroup o hP hu.1 hv.1 hu.2 hv.2, by
    rw [map_mul]; exact P.mul_mem hu.2 hv.2⟩
  inv_mem' {u} hu := ⟨haveI : Nonempty n := ⟨o⟩; hu.1.inv p, by rw [map_inv]; exact P.inv_mem hu.2⟩

theorem mem_unipLiftGroup (o : n) {P : Subgroup (PGL F o)} (hP : IsPGroup p P) {u : GL n F} :
    u ∈ unipLiftGroup o P hP ↔ IsUnip u ∧ toPGL o u ∈ P := Iff.rfl

/-- The unipotent lifts of `P` map onto `P`. -/
theorem map_unipLiftGroup (o : n) {P : Subgroup (PGL F o)} (hP : IsPGroup p P) :
    (unipLiftGroup o P hP).map (toPGL o) = P := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.2 fun u hu => hu.2) fun A hA => ?_
  obtain ⟨u, hu, rfl⟩ := exists_isUnip_toPGL_eq p o
    ((hP ⟨A, hA⟩).imp fun k hk => congrArg Subtype.val hk)
  exact ⟨u, ⟨hu, hA⟩, rfl⟩

/-- **(3) + main step C1, `GL` form**: there is `g ∈ GL_N(F)` conjugating every unipotent lift of
an element of the `p`-subgroup `P` into `U`: `g⁻¹ u g ∈ U`. -/
theorem exists_conj_unipLiftGroup_le [LinearOrder n] (o : n) {P : Subgroup (PGL F o)}
    (hP : IsPGroup p P) : ∃ g : GL n F, ∀ u ∈ unipLiftGroup o P hP, g⁻¹ * u * g ∈ unipGL :=
  exists_conj_mem_unipGL _ fun _ hu => hu.1

/-- **Step C1.** Over an algebraically closed field `F` of characteristic `p`, algebraic over `F_p`
(e.g. `F = F̄_p`), every `p`-subgroup `P` of `PGL_N(F)` (every element of `p`-power order; `P` may
be infinite) lies in a conjugate of `U = uPGL o`: `P ≤ Ad(g) U Ad(g)⁻¹` for some `g ∈ GL_N(F)`. -/
theorem exists_conj_le_uPGL [LinearOrder n] (o : n) {P : Subgroup (PGL F o)}
    (hP : IsPGroup p P) :
    ∃ g : GL n F, P ≤ (uPGL o).map (MulAut.conj (toPGL o g)).toMonoidHom := by
  obtain ⟨g, hg⟩ := exists_conj_unipLiftGroup_le o hP
  refine ⟨g, fun A hA => ?_⟩
  rw [← map_unipLiftGroup o hP] at hA
  obtain ⟨u, hu, rfl⟩ := hA
  refine ⟨toPGL o (g⁻¹ * u * g), ⟨_, hg u hu, rfl⟩, ?_⟩
  change MulAut.conj (toPGL o g) (toPGL o (g⁻¹ * u * g)) = toPGL o u
  rw [← toPGL_conj]
  congr 1
  group

end PGroup

end Cited.Steinberg
