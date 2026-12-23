import DiameterSLn.External.BajpaiDona.FixedPoints
import DiameterSLn.External.BoundedRank.SU.SiegelGen
import DiameterSLn.External.BoundedRank.SU.Field

/-!
# `[Fix α, Fix α] ⊆ Ad Γ` without simplicity

**Statement** (`commutator_fixed_le`). In the form of E3/E4 (`exists_fixedPGL_eq_and_card_le`):
`M = GL_N(q)` or `GU_N(q)` (`glFixed`/`guFixed` of `Fr^e`, `q = p^e`), `g ∈ SL_N(K)`,
`G = Ad(g⁻¹ M g)` and `A ≤ G` with `|G| ≤ m |A|` and `m² < q` (R8; R8b, R8c are derived inside).
Then `⁅G, G⁆ ≤ A`. The index hypothesis is stated as `Nat.card G ≤ m * Nat.card A`, which the
assembly gets from E4 (`|Fix α| ≤ 4 q^(N²-1)`) and `|Ad Γ| ≥ q^δ / N`. `N ≥ 3` suffices.

**Reduction** (`commutator_map_le_of_det`, `commutator_map_le`). The statement is proved for any
homomorphism `f : GL_N(K) → Γ` in place of `x ↦ Ad(g⁻¹ x g)`, so no conjugation step is needed:
`[f M, f M] = f [M, M]`, and commutators have determinant `1`; it suffices that `f(x) ∈ A` for
`x ∈ M` with `det x = 1`.

**Core lemma E5.C** (`core_mem`). Stated with a map `ψ : V → Γ` which is a homomorphism modulo a
set `T ⊆ A` instead of an isomorphism `V ≅ R/T` (no quotients, no injectivity). The subfield step
is `subfield_eq_top_of_card` (`|F| = s^d`, `d ≥ 2` for a proper subfield; `le_sq_of_pow`).

**SL** (`sl_mem`, `glFixed_det_one_mem`). Root groups `1 + t E_ij`, `t ∈ F_q`
(`F_q = frobField p K e`), `P = F_q^×` through `diag(1, …, a, …, 1)` (`diagHom`), `T = 1`;
`SL_N(F_q) = ⟨transvections⟩` (`Matrix.SpecialLinearGroup.closure_transvection`).

**SU** (`siegel_skew_mem`, `siegel_mem_of_hypPair`, `guFixed_det_one_mem`). Over
`F_{q²} = hermField K p e` with `σ = hermInvolution K p e`; matrices over `F_{q²}` are carried to
`GL_N(K)` by `glF`, and land in `guFixed` when `σ(D) Dᵀ = 1` (`glF_mem_guFixed`, the bridge).
The torus element `d_μ` (`dmat`, `dHom`; `u ↦ μ u`, `v ↦ σ(μ)⁻¹ v`, identity on `⟨u,v⟩^⊥`) is
unitary of determinant `μ/σ(μ)`, so it lies in `GU_N(q)` but not in `SU_N(q)`.
* Step 1 (`T_u ⊆ A`): E5.C over `F_q = Fix σ ≤ F_{q²}` (`|F_q| = q`), `ψ(t) = s(u, 0, s₀ t)`,
  `λ(μ) = μ σ(μ)`.
* Step 2 (`Q_u ⊆ A`): E5.C over `F_{q²}` with `V = ⟨u, v⟩^⊥` (not `u^⊥/⟨u⟩`: then `d_μ` fixes `V`
  pointwise), `ψ(w) = s(u, w, c_w)`, `T = T_u`, `λ = σ`; the shift
  `s(u, w + a u, c) = s(u, w, c - a + σ a)` (`BDH.siegel_add_smul`) then gives every `s(u, y, c)`.
* `SU_N(q) = ⟨Siegel transformations⟩`: `BDH.closure_siegelSet_eq` via `unitary_eq_map`.
-/

open Matrix

namespace Cited.BajpaiDona

section Core

/-- Arithmetic of the subfield step: `s ^ d = Q`, `d ≥ 2`, `s ≥ 2`, `Q - 1 ≤ m (s - 1)` force
`Q ≤ m²`. -/
theorem le_sq_of_pow {s d m : ℕ} (hs : 2 ≤ s) (hd : 2 ≤ d) (h : s ^ d - 1 ≤ m * (s - 1)) :
    s ^ d ≤ m ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have h1 : s ^ (k + 1) * (s - 1) ≤ m * (s - 1) := by
    have : s ^ (k + 1) * (s - 1) = s ^ (k + 2) - s ^ (k + 1) := by
      rw [Nat.mul_sub, mul_one, ← pow_succ]
    have h2 : 1 ≤ s ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    omega
  have h3 : s ^ (k + 1) ≤ m := Nat.le_of_mul_le_mul_right h1 (by omega)
  calc s ^ (k + 2) ≤ s ^ (k + 1) * s ^ (k + 1) := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ m * m := Nat.mul_le_mul h3 h3
    _ = m ^ 2 := (sq m).symm

/-- **E5.C, step 2.** A subfield `S` of a finite field `F` containing a subgroup `E ≤ F^×` with
`|F| - 1 ≤ m |E|` is all of `F` once `m² < |F|` (a proper subfield has `s` elements with
`|F| = s^d`, `d ≥ 2`). -/
theorem subfield_eq_top_of_card {F : Type*} [Field F] [Finite F] {m : ℕ}
    (hF : m ^ 2 < Nat.card F) (S : Subfield F) (E : Subgroup Fˣ) (hES : ∀ x ∈ E, (x : F) ∈ S)
    (hE : Nat.card F - 1 ≤ m * Nat.card E) : S = ⊤ := by
  by_contra hS
  have hcardS : Nat.card E + 1 ≤ Nat.card S := by
    have hinj : Function.Injective (fun x : Option E => match x with
        | none => (0 : S)
        | some x => (⟨(x : Fˣ), hES _ x.2⟩ : S)) := by
      rintro (_ | ⟨x, hx⟩) (_ | ⟨y, hy⟩) h
      · rfl
      · exact absurd (congrArg Subtype.val h).symm (Units.ne_zero y)
      · exact absurd (congrArg Subtype.val h) (Units.ne_zero x)
      · have : (x : F) = y := congrArg Subtype.val h
        rw [Option.some_inj, Subtype.mk_eq_mk]
        exact Units.ext this
    have := Nat.card_le_card_of_injective _ hinj
    rwa [Finite.card_option] at this
  have hpow := Module.natCard_eq_pow_finrank (K := S) (V := F)
  set s := Nat.card S
  set d := Module.finrank S F
  have hs : 2 ≤ s := by
    have : Nontrivial S := inferInstance
    exact Finite.one_lt_card
  have hd : 2 ≤ d := by
    rcases Nat.lt_or_ge d 2 with h | h
    · interval_cases d
      · have : 1 < Nat.card F := Finite.one_lt_card
        rw [hpow, pow_zero] at this
        omega
      · exfalso; apply hS
        rw [pow_one] at hpow
        have h1 : (S : Set F).ncard = (Set.univ : Set F).ncard := by
          rw [Set.ncard_univ, hpow, ← Nat.card_coe_set_eq]; rfl
        have := Set.eq_of_subset_of_ncard_le (Set.subset_univ _) h1.ge
        exact SetLike.coe_injective (this.trans Subfield.coe_top.symm)
    · exact h
  have h1 : s ^ d - 1 ≤ m * (s - 1) := by
    rw [← hpow]
    calc Nat.card F - 1 ≤ m * Nat.card E := hE
      _ ≤ m * (s - 1) := Nat.mul_le_mul_left _ (by omega)
  have := le_sq_of_pow hs hd h1
  rw [← hpow] at this
  omega

/-- **Lemma E5.C (core lemma).** Let `A ≤ G` be subgroups of a group `Γ`, `G` finite with
`|G| ≤ m |A|`, and `F` a finite field with `m² < |F|`. Let `V` be an `F`-vector space and
`ψ : V → G` a homomorphism modulo a set `T ⊆ A` (`ψ v ψ w ∈ ψ (v + w) T`). Let `P` be a group with
homomorphisms `ι : P → G` and `λ : P → F^×`, `λ` onto, with
`ι(x) ψ(v) ι(x)⁻¹ ∈ ψ(λ(x) v) T`. Then `ψ(V) ⊆ A`.

This is E5.C with `R/T ≅ V` replaced by the map `ψ` (no injectivity, no
quotient): `V_A = ψ⁻¹(A)` is an additive subgroup, stable under `E = λ(ι⁻¹ A)`, hence under the
subfield generated by `E`, which is `F` (`subfield_eq_top_of_card`); a vector `v ∉ V_A` would give
`|F|` distinct cosets `ψ(a v) A`. -/
theorem core_mem {Γ : Type*} [Group Γ] {G A : Subgroup Γ} [Finite G] (hAG : A ≤ G) {m : ℕ}
    (hcard : Nat.card G ≤ m * Nat.card A)
    {F : Type*} [Field F] [Finite F] (hF : m ^ 2 < Nat.card F)
    {V : Type*} [AddCommGroup V] [Module F V]
    (ψ : V → Γ) (hψG : ∀ v, ψ v ∈ G) (T : Set Γ) (hT : T ⊆ A)
    (hadd : ∀ v w, ∃ t ∈ T, ψ v * ψ w = ψ (v + w) * t)
    {P : Type*} [Group P] (ι : P →* Γ) (hιG : ∀ x, ι x ∈ G) (lam : P →* Fˣ)
    (hlam : Function.Surjective lam)
    (hconj : ∀ x v, ∃ t ∈ T, ι x * ψ v * (ι x)⁻¹ = ψ ((lam x : F) • v) * t) (v : V) :
    ψ v ∈ A := by
  -- `V_A = ψ⁻¹(A)` is an additive subgroup
  have hA0 : ψ 0 ∈ A := by
    obtain ⟨t, ht, h⟩ := hadd 0 0
    rw [add_zero] at h
    rw [mul_left_cancel h]
    exact hT ht
  have hsub : ∀ v w, (ψ v)⁻¹ * ψ w ∈ A → ψ (w - v) ∈ A := fun v w h => by
    obtain ⟨t, ht, h'⟩ := hadd v (w - v)
    rw [add_sub_cancel] at h'
    have : ψ (w - v) = (ψ v)⁻¹ * ψ w * t := by
      rw [mul_assoc, ← h', inv_mul_cancel_left]
    rw [this]
    exact mul_mem h (hT ht)
  have hplus : ∀ v w, ψ v ∈ A → ψ w ∈ A → ψ (v + w) ∈ A := fun v w hv hw => by
    obtain ⟨t, ht, h⟩ := hadd v w
    have : ψ (v + w) = ψ v * ψ w * t⁻¹ := by rw [h, mul_inv_cancel_right]
    rw [this]
    exact mul_mem (mul_mem hv hw) (inv_mem (hT ht))
  have hneg : ∀ v, ψ v ∈ A → ψ (-v) ∈ A := fun v hv => by
    have := hsub v 0 (mul_mem (inv_mem hv) hA0)
    rwa [zero_sub] at this
  -- the scalars preserving `V_A` form a subfield
  let R : Subring F :=
    { carrier := {a | ∀ v, ψ v ∈ A → ψ (a • v) ∈ A}
      zero_mem' := fun v _ => by rw [zero_smul]; exact hA0
      one_mem' := fun v hv => by rw [one_smul]; exact hv
      add_mem' := fun ha hb v hv => by rw [add_smul]; exact hplus _ _ (ha v hv) (hb v hv)
      mul_mem' := fun ha hb v hv => by rw [mul_smul]; exact ha _ (hb v hv)
      neg_mem' := fun ha v hv => by rw [neg_smul]; exact hneg _ (ha v hv) }
  let S : Subfield F :=
    { R with
      inv_mem' := fun a ha => by
        have := Fintype.ofFinite F
        by_cases h0 : a = 0
        · rw [h0, _root_.inv_zero]; exact R.zero_mem
        have h1 : a⁻¹ = a ^ (Fintype.card F - 2) := by
          have h2 := FiniteField.pow_card_sub_one_eq_one a h0
          have h3 : 2 ≤ Fintype.card F := by
            have := Fintype.one_lt_card (α := F); omega
          rw [show Fintype.card F - 1 = (Fintype.card F - 2) + 1 by omega, pow_succ] at h2
          exact (eq_inv_of_mul_eq_one_left h2).symm
        rw [h1]
        exact R.pow_mem ha _ }
  -- `E = λ(ι⁻¹ A)` lies in `S` and has index `≤ m`
  set E : Subgroup Fˣ := (A.comap ι).map lam
  have hES : ∀ x ∈ E, (x : F) ∈ S := by
    rintro _ ⟨y, hy, rfl⟩ w hw
    obtain ⟨t, ht, h⟩ := hconj y w
    have : ψ ((lam y : F) • w) = ι y * ψ w * (ι y)⁻¹ * t⁻¹ := by rw [h, mul_inv_cancel_right]
    rw [this]
    exact mul_mem (mul_mem (mul_mem hy hw) (inv_mem hy)) (inv_mem (hT ht))
  have hAfin : Finite A := Finite.of_injective _ (Subgroup.inclusion_injective hAG)
  have hApos : 0 < Nat.card A := Nat.card_pos
  have hrel : A.relIndex G * Nat.card A = Nat.card G := by
    have := (A.subgroupOf G).index_mul_card
    rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAG).toEquiv] at this
  have hrelm : A.relIndex G ≤ m := by
    have : A.relIndex G * Nat.card A ≤ m * Nat.card A := hrel ▸ hcard
    exact Nat.le_of_mul_le_mul_right this hApos
  have hrel0 : A.relIndex G ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hrel
    exact Nat.card_pos.ne' hrel.symm
  have hrange : ι.range ≤ G := by rintro _ ⟨x, rfl⟩; exact hιG x
  have hcomap : (A.comap ι).index ≤ m := by
    rw [Subgroup.index_comap]
    exact (Subgroup.relIndex_le_of_le_right hrange hrel0).trans hrelm
  have hcomap0 : (A.comap ι).index ≠ 0 := by
    rw [Subgroup.index_comap]
    exact fun h => hrel0 (Subgroup.relIndex_eq_zero_of_le_right hrange h)
  have hEm : E.index ≤ m :=
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hcomap0) (Subgroup.index_map_dvd _ hlam)).trans hcomap
  have hE : Nat.card F - 1 ≤ m * Nat.card E := by
    rw [← Nat.card_units, ← E.card_mul_index, mul_comm m]
    exact Nat.mul_le_mul_left _ hEm
  have hStop := subfield_eq_top_of_card hF S E hES hE
  have hall : ∀ a : F, ∀ w, ψ w ∈ A → ψ (a • w) ∈ A := fun a => by
    have : a ∈ S := hStop ▸ Subfield.mem_top a
    exact this
  -- a vector outside `V_A` gives `|F|` distinct cosets of `A` in `G`
  by_contra hv
  have hinj : Function.Injective (fun x : F × A => (⟨ψ (x.1 • v) * x.2, mul_mem (hψG _)
      (hAG x.2.2)⟩ : G)) := by
    rintro ⟨a, h⟩ ⟨b, h'⟩ hab
    have hab' : ψ (a • v) * h = ψ (b • v) * h' := congrArg Subtype.val hab
    have h1 : (ψ (b • v))⁻¹ * ψ (a • v) ∈ A := by
      have : (ψ (b • v))⁻¹ * ψ (a • v) = h' * (h : Γ)⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hab', mul_inv_cancel_right]
      rw [this]
      exact mul_mem h'.2 (inv_mem h.2)
    have h2 := hsub _ _ h1
    rw [← sub_smul] at h2
    have hab0 : a = b := by
      by_contra hne
      have h3 := hall (a - b)⁻¹ _ h2
      rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul] at h3
      exact hv h3
    subst hab0
    have : (h : Γ) = h' := mul_left_cancel hab'
    rw [Subtype.ext this]
  have h1 := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod] at h1
  have h2 : Nat.card F ≤ m := Nat.le_of_mul_le_mul_right (h1.trans hcard) hApos
  have : m ^ 2 < m := lt_of_lt_of_le hF h2
  nlinarith

end Core

section Reduction

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]

/-- **E5, reduction.** If `f(x) ∈ A` for every `x ∈ M` of determinant `1`, then
`[f(M), f(M)] = f([M, M]) ≤ A` (commutators have determinant `1`). -/
theorem commutator_map_le_of_det {Γ : Type*} [Group Γ] (f : GL n K →* Γ) (M : Subgroup (GL n K))
    (A : Subgroup Γ) (h : ∀ x ∈ M, GeneralLinearGroup.det x = 1 → f x ∈ A) :
    ⁅M.map f, M.map f⁆ ≤ A := by
  rw [← Subgroup.map_commutator, Subgroup.map_le_iff_le_comap, Subgroup.commutator_le]
  intro x hx y hy
  refine h _ (Subgroup.commutator_mem_commutator hx hy |> fun h' =>
    Subgroup.commutator_le_self (H := M) h') ?_
  rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
  exact Commute.all _ _

end Reduction

section SL

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K] [CharP K p]
  {n : Type*} [Fintype n] [DecidableEq n]

/-- The inclusion `GL_N(F_q) → GL_N(K)`, `F_q = frobField p K e`. -/
noncomputable abbrev glFq (e : ℕ) : GL n (Cited.Steinberg.frobField p K e) →* GL n K :=
  GeneralLinearGroup.map (algebraMap (Cited.Steinberg.frobField p K e) K)

theorem glFq_mem_glFixed (e : ℕ) (y : GL n (Cited.Steinberg.frobField p K e)) :
    glFq e y ∈ glFixed (iterateFrobenius K p e) := by
  rw [mem_glFixed]
  ext i j
  rw [Matrix.map_apply, iterateFrobenius_def]
  change ((y i j : Cited.Steinberg.frobField p K e) : K) ^ p ^ e = (y i j : K)
  exact Cited.Steinberg.mem_frobField.1 (y i j).2

/-- `a ↦ diag(1, …, a, …, 1)` (`a` in position `i`), as a homomorphism `F^× → GL_N(F)`. -/
noncomputable def diagHom {F : Type*} [Field F] (i : n) : Fˣ →* GL n F :=
  (Units.map (diagonalRingHom n F).toMonoidHom).comp
    (MulEquiv.piUnits.symm.toMonoidHom.comp (MonoidHom.mulSingle (fun _ : n => Fˣ) i))

theorem coe_diagHom {F : Type*} [Field F] (i : n) (a : Fˣ) :
    (diagHom i a : Matrix n n F) = diagonal (fun k => ((Pi.mulSingle i a : n → Fˣ) k : F)) := by
  simp [diagHom, MulEquiv.piUnits]

/-- `diag(1, …, a, …, 1) (1 + c E_ij) diag(1, …, a, …, 1)⁻¹ = 1 + a c E_ij` (`a` in position
`i`). -/
theorem diagHom_conj_transvection {F : Type*} [Field F] {i j : n} (hij : i ≠ j) (a : Fˣ) (c : F) :
    diagHom i a * SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij c) *
        (diagHom i a)⁻¹ =
      SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij ((a : F) * c)) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext k l
  simp only [Units.val_mul, coe_diagHom, SpecialLinearGroup.coe_GL_coe_matrix,
    SpecialLinearGroup.transvection_coe, Matrix.add_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.single_apply, Matrix.one_apply, Pi.mulSingle_apply]
  by_cases hk : k = i <;> by_cases hl : l = j <;> by_cases hli : l = i <;> by_cases hkl : k = l <;>
    simp_all [mul_comm] <;> split_ifs <;> simp_all

variable [IsAlgClosed K]

/-- **E5, case `M = GL_N(q)`.** Every element of `SL_N(q)` maps into `A`: `E5.C` for the root
groups `{1 + t E_ij}` with `P = F_q^×` acting through `diag(1, …, a, …, 1)`, and
`SL_N(q) = ⟨1 + t E_ij⟩` (`closure_transvection`). -/
theorem sl_mem {Γ : Type*} [Group Γ] (f : GL n K →* Γ) {e m : ℕ} [NeZero e] {A : Subgroup Γ}
    (hAG : A ≤ (glFixed (iterateFrobenius K p e)).map f)
    (hcard : Nat.card ((glFixed (iterateFrobenius K p e)).map f) ≤ m * Nat.card A)
    (hq : m ^ 2 < p ^ e) (y : SpecialLinearGroup n (Cited.Steinberg.frobField p K e)) :
    f (glFq e (SpecialLinearGroup.toGL y)) ∈ A := by
  set Fq := Cited.Steinberg.frobField p K e
  set F'' := f.comp (glFq (n := n) e)
  have : Finite ((glFixed (iterateFrobenius K p e)).map f) :=
    Finite.of_surjective (fun x : glFixed (n := n) (iterateFrobenius K p e) =>
      (⟨f x, x, x.2, rfl⟩ : (glFixed (iterateFrobenius K p e)).map f))
      (by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)
  have hFq : m ^ 2 < Nat.card Fq := by
    rw [Cited.Steinberg.natCard_frobField (NeZero.ne e)]; exact hq
  have key : ∀ (i j : n) (hij : i ≠ j) (c : Fq),
      F'' (SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij c)) ∈ A := by
    intro i j hij c
    refine core_mem hAG hcard hFq (V := Fq)
      (fun c => F'' (SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij c)))
      (fun c => ⟨_, glFq_mem_glFixed _ _, rfl⟩) {1} (by simp)
      (fun v w => ⟨1, rfl, by simp [SpecialLinearGroup.transvection_add]⟩)
      (F''.comp (diagHom i))
      (fun x => ⟨_, glFq_mem_glFixed _ _, rfl⟩) (MonoidHom.id _) Function.surjective_id
      (fun x v => ⟨1, rfl, ?_⟩) c
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, smul_eq_mul, mul_one]
    rw [← map_inv, ← map_mul, ← map_mul, diagHom_conj_transvection]
  have hcl : (⊤ : Subgroup (SpecialLinearGroup n Fq)) ≤
      A.comap (F''.comp SpecialLinearGroup.toGL) := by
    rw [← SpecialLinearGroup.closure_transvection, Subgroup.closure_le]
    rintro _ ⟨i, j, hij, c, rfl⟩
    exact key i j hij c
  exact hcl (Subgroup.mem_top y)

/-- **E5, case `M = GL_N(q)`**: every `x ∈ GL_N(q)` of determinant `1` maps into `A`. -/
theorem glFixed_det_one_mem {Γ : Type*} [Group Γ] (f : GL n K →* Γ) {e m : ℕ} [NeZero e]
    {A : Subgroup Γ} (hAG : A ≤ (glFixed (iterateFrobenius K p e)).map f)
    (hcard : Nat.card ((glFixed (iterateFrobenius K p e)).map f) ≤ m * Nat.card A)
    (hq : m ^ 2 < p ^ e) {x : GL n K} (hx : x ∈ glFixed (iterateFrobenius K p e))
    (hdet : GeneralLinearGroup.det x = 1) : f x ∈ A := by
  set Fq := Cited.Steinberg.frobField p K e
  let Y : Matrix n n Fq := Matrix.of fun i j => ⟨x.val i j, mem_frobField_of_mem_glFixed hx i j⟩
  have hY : Y.map (algebraMap Fq K) = x.val := rfl
  have hYdet : Y.det = 1 := (algebraMap Fq K).injective (by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hY, map_one]
    exact congrArg Units.val hdet)
  have h := sl_mem f hAG hcard hq ⟨Y, hYdet⟩
  have hx' : glFq e (SpecialLinearGroup.toGL (⟨Y, hYdet⟩ : SpecialLinearGroup n Fq)) = x :=
    Units.ext hY
  rwa [hx'] at h

end SL

section SiegelCalc

set_option linter.unusedFintypeInType false

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Field k] {σ : k →+* k}

/-- An invertible matrix as a unit (`1` if it is not invertible). -/
noncomputable def unitOf (M : Matrix n n k) : GL n k := by
  classical exact if h : IsUnit M then h.unit else 1

theorem coe_unitOf {M : Matrix n n k} (h : IsUnit M) : (unitOf M : Matrix n n k) = M := by
  simp [unitOf, h]

theorem unitOf_mul {M M' : Matrix n n k} (h : IsUnit M) (h' : IsUnit M') :
    unitOf (M * M') = unitOf M * unitOf M' :=
  Units.ext (by rw [Units.val_mul, coe_unitOf h, coe_unitOf h', coe_unitOf (h.mul h')])

theorem siegel_zero_left (y : n → k) (c : k) : siegel σ 0 y c = 1 :=
  ext_mulVec fun x => by
    rw [siegel_mulVec, Matrix.one_mulVec]
    herm_simp
    simp

theorem det_siegel (hσ : ∀ a, σ (σ a) = a) {u y : n → k} {c : k} (hu : herm σ u u = 0)
    (hy : herm σ y u = 0) (hc : c + σ c = herm σ y y) : (siegel σ u y c).det = 1 := by
  obtain ⟨g, -, hg⟩ := exists_unitary_siegel hσ hu hy hc
  rw [← hg]
  exact g.2

theorem isUnit_siegel (hσ : ∀ a, σ (σ a) = a) {u y : n → k} {c : k} (hu : herm σ u u = 0)
    (hy : herm σ y u = 0) (hc : c + σ c = herm σ y y) : IsUnit (siegel σ u y c) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_siegel hσ hu hy hc]
  exact isUnit_one

theorem siegel_map_mul_transpose (hσ : ∀ a, σ (σ a) = a) {u y : n → k} {c : k}
    (hu : herm σ u u = 0) (hy : herm σ y u = 0) (hc : c + σ c = herm σ y y) :
    (siegel σ u y c).map σ * (siegel σ u y c)ᵀ = 1 := by
  obtain ⟨g, hg, hgS⟩ := exists_unitary_siegel hσ hu hy hc
  rw [← hgS]
  exact SpecialLinearGroup.mem_unitary.1 hg

/-- A matrix preserving the form satisfies `σ(D) Dᵀ = 1`. -/
theorem map_mul_transpose_eq_one {D : Matrix n n k}
    (h : ∀ x y, herm σ (D *ᵥ x) (D *ᵥ y) = herm σ x y) : D.map σ * Dᵀ = 1 := by
  have hcol : ∀ i j, herm σ (D *ᵥ Pi.single i 1) (D *ᵥ Pi.single j 1) =
      (Dᵀ * D.map σ) i j := fun i j => by
    simp [herm, Matrix.mul_apply]
  rw [mul_eq_one_comm]
  ext i j
  rw [← hcol, h, herm_single_right, Pi.single_apply, Matrix.one_apply]
  exact if_congr eq_comm rfl rfl

/-- Conjugation: `D s(u, y, c) = s(Du, Dy, c) D` for `D` preserving the form. -/
theorem mul_siegel {D : Matrix n n k} (h : ∀ x y, herm σ (D *ᵥ x) (D *ᵥ y) = herm σ x y)
    (u y : n → k) (c : k) : D * siegel σ u y c = siegel σ (D *ᵥ u) (D *ᵥ y) c * D :=
  ext_mulVec fun x => by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, siegel_mulVec, siegel_mulVec, h, h,
      Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_sub, Matrix.mulVec_smul]

/-- Two Siegel transformations with the same `u`, `y` differ by an element `s(u, 0, c - c')`. -/
theorem siegel_eq_mul (hσ : ∀ a, σ (σ a) = a) {u y : n → k} (hu : herm σ u u = 0)
    (hy : herm σ y u = 0) (c c' : k) :
    siegel σ u y c = siegel σ u y c' * siegel σ u 0 (c - c') := by
  have hy' : herm σ u y = 0 := by rw [← map_herm hσ, hy, map_zero]
  rw [siegel_mul hu (herm_zero_left u) hy', add_zero, herm_zero_left, add_zero,
    add_sub_cancel]

/-- The torus element `d_μ`: `u ↦ μ u`, `v ↦ σ(μ)⁻¹ v`, the identity on `⟨u, v⟩^⊥`. -/
def dmat (σ : k →+* k) (u v : n → k) (μ : k) : Matrix n n k :=
  rankTwo ((μ - 1) • u) (fun i => σ (v i)) (((σ μ)⁻¹ - 1) • v) (fun i => σ (u i))

theorem dmat_mulVec (u v : n → k) (μ : k) (x : n → k) :
    dmat σ u v μ *ᵥ x = x + herm σ x v • ((μ - 1) • u) + herm σ x u • (((σ μ)⁻¹ - 1) • v) := by
  rw [dmat, rankTwo_mulVec, comp_dotProduct, comp_dotProduct]

variable {u v : n → k}

theorem dmat_mul (h : IsHypPair σ Finset.univ u v) (μ ν : k) :
    dmat σ u v μ * dmat σ u v ν = dmat σ u v (μ * ν) :=
  ext_mulVec fun x => by
    rw [← Matrix.mulVec_mulVec, dmat_mulVec, dmat_mulVec, dmat_mulVec]
    herm_simp
    rw [h.left, h.right, h.pair, h.pair', map_mul, mul_inv]
    module

theorem dmat_one : dmat σ u v 1 = 1 :=
  ext_mulVec fun x => by simp [dmat_mulVec]

theorem dmat_herm (hσ : ∀ a, σ (σ a) = a) (h : IsHypPair σ Finset.univ u v) {μ : k} (hμ : μ ≠ 0)
    (x y : n → k) : herm σ (dmat σ u v μ *ᵥ x) (dmat σ u v μ *ᵥ y) = herm σ x y := by
  rw [dmat_mulVec, dmat_mulVec]
  herm_simp
  rw [h.left, h.right, h.pair, h.pair', ← map_herm hσ y u, ← map_herm hσ y v]
  simp only [map_sub, map_inv₀, map_one, hσ]
  have hσμ : σ μ ≠ 0 := (map_ne_zero σ).2 hμ
  field_simp
  ring

theorem dmat_mulVec_left (h : IsHypPair σ Finset.univ u v) (μ : k) :
    dmat σ u v μ *ᵥ u = μ • u := by
  rw [dmat_mulVec, h.pair, h.left, one_smul, zero_smul, add_zero]
  module

theorem dmat_mulVec_of_perp {w : n → k} (hwu : herm σ w u = 0) (hwv : herm σ w v = 0) (μ : k) :
    dmat σ u v μ *ᵥ w = w := by
  rw [dmat_mulVec, hwu, hwv, zero_smul, zero_smul, add_zero, add_zero]

/-- `μ ↦ d_μ`, a homomorphism `k^× → GL_N(k)`. -/
noncomputable def dHom (h : IsHypPair σ Finset.univ u v) : kˣ →* GL n k where
  toFun μ := ⟨dmat σ u v μ, dmat σ u v (μ⁻¹ : kˣ), by rw [dmat_mul h, Units.mul_inv, dmat_one],
    by rw [dmat_mul h, Units.inv_mul, dmat_one]⟩
  map_one' := Units.ext (by simp [dmat_one])
  map_mul' μ ν := Units.ext (by simp [dmat_mul h])

theorem coe_dHom (h : IsHypPair σ Finset.univ u v) (μ : kˣ) :
    (dHom h μ : Matrix n n k) = dmat σ u v μ := rfl

end SiegelCalc

section SU

open Matrix.SpecialLinearGroup

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K] [CharP K p]
  [IsAlgClosed K] {n : Type} [Fintype n] [DecidableEq n] {e : ℕ}

local notation "𝔽" => hermField K p e
local notation "σ" => hermInvolution K p e

variable (e) in
/-- The inclusion `GL_N(F_{q²}) → GL_N(K)`, `F_{q²} = hermField K p e`. -/
noncomputable abbrev glF : GL n (hermField K p e) →* GL n K :=
  GeneralLinearGroup.map (hermField K p e).subtype

omit [Algebra (ZMod p) K] [IsAlgClosed K] in
/-- A matrix over `F_{q²}` with `σ(D) Dᵀ = 1` lies in `GU_N(q) = guFixed Fr^e`. -/
theorem glF_mem_guFixed (D : GL n (hermField K p e))
    (h : D.val.map (hermInvolution K p e) * D.valᵀ = 1) :
    glF e D ∈ guFixed (iterateFrobenius K p e) := by
  rw [mem_guFixed]
  have : (glF e D).val.map (iterateFrobenius K p e) * (glF e D).valᵀ =
      (D.val.map (hermInvolution K p e) * D.valᵀ).map (hermField K p e).subtype := by
    rw [Matrix.map_mul]
    rfl
  rw [this, h, Matrix.map_one _ (map_zero _) (map_one _)]

theorem finite_map_guFixed {Γ : Type*} [Group Γ] (f : GL n K →* Γ) [NeZero e] :
    Finite ((guFixed (iterateFrobenius K p e)).map f) :=
  Finite.of_surjective (fun x : guFixed (n := n) (iterateFrobenius K p e) =>
    (⟨f x, x, x.2, rfl⟩ : (guFixed (iterateFrobenius K p e)).map f))
    (by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)

variable {Γ : Type*} [Group Γ] (f : GL n K →* Γ) {m : ℕ} {A : Subgroup Γ}
  (he : 1 ≤ e) (hAG : A ≤ (guFixed (iterateFrobenius K p e)).map f)
  (hcard : Nat.card ((guFixed (iterateFrobenius K p e)).map f) ≤ m * Nat.card A)
  (hq : m ^ 2 < p ^ e)
include he hAG hcard hq

omit [Algebra (ZMod p) K] [IsAlgClosed K] he hAG hcard hq in
/-- Siegel transformations over `F_{q²}` map into `f(GU_N(q))`. -/
theorem siegel_mem_map (hσ : ∀ a, hermInvolution K p e (hermInvolution K p e a) = a)
    {u y : n → hermField K p e} {c : hermField K p e}
    (hu : herm (hermInvolution K p e) u u = 0) (hy : herm (hermInvolution K p e) y u = 0)
    (hc : c + hermInvolution K p e c = herm (hermInvolution K p e) y y) :
    f (glF e (unitOf (siegel (hermInvolution K p e) u y c))) ∈
      (guFixed (iterateFrobenius K p e)).map f := by
  refine ⟨_, glF_mem_guFixed _ ?_, rfl⟩
  rw [coe_unitOf (isUnit_siegel hσ hu hy hc)]
  exact siegel_map_mul_transpose hσ hu hy hc

omit [Algebra (ZMod p) K] hAG hcard hq in
theorem dHom_mem_map {u v : n → hermField K p e}
    (h : IsHypPair (hermInvolution K p e) Finset.univ u v) (μ : (hermField K p e)ˣ) :
    f (glF e (dHom h μ)) ∈ (guFixed (iterateFrobenius K p e)).map f := by
  refine ⟨_, glF_mem_guFixed _ ?_, rfl⟩
  rw [coe_dHom]
  exact map_mul_transpose_eq_one
    (dmat_herm (isHermitianField_hermInvolution he).involutive h μ.ne_zero)

/-- **E5, SU step 1: `T_u ⊆ A`.** E5.C over `F_q` (the fixed field of `σ` in `F_{q²}`) with
`ψ(t) = s(u, 0, s₀ t)`, `P = F_{q²}^×` acting through `d_μ`, `λ(μ) = μ σ(μ)`. -/
theorem siegel_skew_mem {u v : n → hermField K p e}
    (h : IsHypPair (hermInvolution K p e) Finset.univ u v) {c : hermField K p e}
    (hc : c + hermInvolution K p e c = 0) :
    f (glF e (unitOf (siegel (hermInvolution K p e) u 0 c))) ∈ A := by
  have H := isHermitianField_hermInvolution (K := K) (p := p) he
  have hσ := H.involutive
  have : NeZero e := ⟨by omega⟩
  have := finite_map_guFixed (n := n) f (e := e)
  have hFrob := BDH.isFrobInvolution_hermInvolution (K := K) (p := p) he
  have : Finite 𝔽 := BDH.finite_hermField he
  set Fq := RingHom.eqLocusField σ (RingHom.id 𝔽)
  have hFq : m ^ 2 < Nat.card Fq := by rw [hFrob.card_eqLocusField]; exact hq
  obtain ⟨s₀, hs₀, hσs₀⟩ := H.exists_skew
  set F'' := f.comp (glF (n := n) e)
  have hskew : ∀ t : Fq, s₀ * t + σ (s₀ * t) = herm σ (0 : n → 𝔽) 0 := fun t => by
    have ht : σ t = t := t.2
    rw [herm_zero_left, map_mul, hσs₀, ht]
    ring
  have hu0 : herm σ (0 : n → 𝔽) u = 0 := herm_zero_left u
  have hunit : ∀ t : Fq, IsUnit (siegel σ u 0 (s₀ * t)) := fun t =>
    isUnit_siegel hσ h.left hu0 (hskew t)
  -- the norm `F_{q²}^× → F_q^×`
  let nm : 𝔽 →* Fq :=
    { toFun := fun x => ⟨x * σ x, by
        change σ (x * σ x) = x * σ x
        rw [map_mul, hσ, mul_comm]⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by
        change x * y * σ (x * y) = x * σ x * (y * σ y)
        rw [map_mul]; ring) }
  have hnm : Function.Surjective (Units.map nm) := by
    intro a
    obtain ⟨x, hx⟩ := H.exists_norm (a : Fq) (a : Fq).2
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hx
      exact a.ne_zero (Subtype.ext hx.symm)
    exact ⟨Units.mk0 x hx0, Units.ext (Subtype.ext hx)⟩
  have key := core_mem hAG hcard hFq (V := Fq)
    (fun t => F'' (unitOf (siegel σ u 0 (s₀ * t))))
    (fun t => siegel_mem_map f hσ h.left hu0 (hskew t)) {1} (by simp)
    (fun t t' => ⟨1, rfl, by
      rw [mul_one, ← map_mul, ← unitOf_mul (hunit t) (hunit t'),
        siegel_mul h.left hu0 (herm_zero_right u), add_zero, herm_zero_left, add_zero]
      congr 3
      push_cast
      ring⟩)
    (F''.comp (dHom h)) (fun μ => dHom_mem_map f he h μ) (Units.map nm) hnm
    (fun μ t => ⟨1, rfl, by
      rw [mul_one]
      simp only [MonoidHom.comp_apply]
      rw [← map_inv, ← map_mul, ← map_mul]
      congr 1
      rw [mul_inv_eq_iff_eq_mul]
      refine Units.ext ?_
      rw [Units.val_mul, Units.val_mul, coe_unitOf (hunit _), coe_unitOf (hunit _), coe_dHom,
        mul_siegel (dmat_herm hσ h μ.ne_zero), dmat_mulVec_left h, Matrix.mulVec_zero,
        BDH.siegel_smul_left hσ, smul_zero]
      congr 2
      change (μ : 𝔽) * σ μ * (s₀ * t) = s₀ * ((μ : 𝔽) * σ μ * t)
      ring⟩)
  have ht : σ (c / s₀) = c / s₀ := by
    rw [map_div₀, hσs₀, show σ c = -c by linear_combination hc, neg_div_neg_eq]
  have := key ⟨c / s₀, ht⟩
  change F'' (unitOf (siegel σ u 0 (s₀ * (c / s₀)))) ∈ A at this
  rwa [mul_div_cancel₀ c hs₀] at this

/-- **E5, SU step 2: `Q_u ⊆ A`.** E5.C over `F_{q²}` with `V = ⟨u, v⟩^⊥`,
`ψ(w) = s(u, w, c_w)`, `T = T_u` (step 1), `P = F_{q²}^×` acting through `d_μ`, `λ = σ`; then the
shift `s(u, w + a u, c) = s(u, w, c - a + σ(a))` reaches every `y ∈ u^⊥`. -/
theorem siegel_mem_of_hypPair {u v : n → hermField K p e}
    (h : IsHypPair (hermInvolution K p e) Finset.univ u v) {y : n → hermField K p e}
    {c : hermField K p e} (hy : herm (hermInvolution K p e) y u = 0)
    (hc : c + hermInvolution K p e c = herm (hermInvolution K p e) y y) :
    f (glF e (unitOf (siegel (hermInvolution K p e) u y c))) ∈ A := by
  have H := isHermitianField_hermInvolution (K := K) (p := p) he
  have hσ := H.involutive
  have : NeZero e := ⟨by omega⟩
  have := finite_map_guFixed (n := n) f (e := e)
  have hFrob := BDH.isFrobInvolution_hermInvolution (K := K) (p := p) he
  have : Finite 𝔽 := BDH.finite_hermField he
  have hF : m ^ 2 < Nat.card 𝔽 := by
    rw [hFrob.card_eq]
    have : p ^ e ≤ (p ^ e) ^ 2 := Nat.le_self_pow two_ne_zero _
    omega
  set F'' := f.comp (glF (n := n) e)
  have hT : ∀ c : 𝔽, c + σ c = 0 → F'' (unitOf (siegel σ u 0 c)) ∈ A := fun c hc =>
    siegel_skew_mem f he hAG hcard hq h hc
  have hperp : ∀ {w : n → 𝔽}, herm σ w u = 0 → herm σ u w = 0 := fun hw => by
    rw [← map_herm hσ, hw, map_zero]
  -- `V = ⟨u, v⟩^⊥`
  let W : Submodule 𝔽 (n → 𝔽) :=
    { carrier := {w | herm σ w u = 0 ∧ herm σ w v = 0}
      add_mem' := fun ha hb => by
        simp only [Set.mem_ofPred_eq, herm_add_left] at *
        rw [ha.1, hb.1, ha.2, hb.2]; simp
      zero_mem' := by simp [herm_zero_left]
      smul_mem' := fun a w hw => by
        simp only [Set.mem_ofPred_eq, herm_smul_left] at *
        rw [hw.1, hw.2]; simp }
  have cw_spec : ∀ w : n → 𝔽, ∃ c : 𝔽, c + σ c = herm σ w w := fun w =>
    H.exists_trace_eq (map_herm hσ w w)
  let cw : (n → 𝔽) → 𝔽 := fun w => (cw_spec w).choose
  have hcw : ∀ w, cw w + σ (cw w) = herm σ w w := fun w => (cw_spec w).choose_spec
  have hunit : ∀ {y : n → 𝔽} {c : 𝔽}, herm σ y u = 0 → c + σ c = herm σ y y →
      IsUnit (siegel σ u y c) := fun hy hc => isUnit_siegel hσ h.left hy hc
  have hu0 : herm σ (0 : n → 𝔽) u = 0 := herm_zero_left u
  have h00 : herm σ (0 : n → 𝔽) 0 = 0 := herm_zero_left _
  -- `ψ w s(u, 0, c₀) = s(u, w, c)` for `c₀ = c - c_w`, which is skew
  have hsplit : ∀ {y : n → 𝔽} {c : 𝔽}, herm σ y u = 0 → c + σ c = herm σ y y →
      F'' (unitOf (siegel σ u y c)) =
        F'' (unitOf (siegel σ u y (cw y))) * F'' (unitOf (siegel σ u 0 (c - cw y))) ∧
        (c - cw y) + σ (c - cw y) = 0 := fun {y c} hy hc => by
    have hc0 : (c - cw y) + σ (c - cw y) = herm σ (0 : n → 𝔽) 0 := by
      rw [map_sub, h00]; linear_combination hc - hcw y
    refine ⟨?_, hc0.trans h00⟩
    rw [← map_mul, ← unitOf_mul (hunit hy (hcw y)) (hunit hu0 hc0),
      ← siegel_eq_mul hσ h.left hy]
  have key := core_mem hAG hcard hF (V := W)
    (fun w => F'' (unitOf (siegel σ u w (cw w))))
    (fun w => siegel_mem_map f hσ h.left w.2.1 (hcw w))
    {g | ∃ c : 𝔽, c + σ c = 0 ∧ g = F'' (unitOf (siegel σ u 0 c))}
    (by rintro _ ⟨c, hc, rfl⟩; exact hT c hc)
    (fun w w' => by
      have hww : herm σ ((w + w' : W) : n → 𝔽) u = 0 := (w + w').2.1
      have hc' : cw w + cw w' + herm σ (w' : n → 𝔽) w +
          σ (cw w + cw w' + herm σ (w' : n → 𝔽) w) =
            herm σ ((w + w' : W) : n → 𝔽) (w + w' : W) := by
        rw [map_add, map_add, map_herm hσ, Submodule.coe_add]
        herm_simp
        linear_combination hcw w + hcw w'
      obtain ⟨hs, hskew⟩ := hsplit hww hc'
      refine ⟨_, ⟨_, hskew, rfl⟩, ?_⟩
      rw [← hs, ← map_mul, ← unitOf_mul (hunit w.2.1 (hcw w)) (hunit w'.2.1 (hcw w')),
        siegel_mul h.left w'.2.1 (hperp w.2.1), Submodule.coe_add])
    (F''.comp (dHom h)) (fun μ => dHom_mem_map f he h μ) (Units.map (RingHom.toMonoidHom σ))
    (fun a => ⟨Units.map (RingHom.toMonoidHom σ) a, Units.ext (by simp [hσ])⟩)
    (fun μ w => by
      have hwu : herm σ ((σ μ : 𝔽) • (w : n → 𝔽)) u = 0 := by
        rw [herm_smul_left, w.2.1, mul_zero]
      have hc' : (μ : 𝔽) * σ μ * cw w + σ ((μ : 𝔽) * σ μ * cw w) =
          herm σ ((σ μ : 𝔽) • (w : n → 𝔽)) ((σ μ : 𝔽) • (w : n → 𝔽)) := by
        rw [herm_smul_left, herm_smul_right, map_mul, map_mul, hσ]
        linear_combination ((μ : 𝔽) * σ μ) * hcw w
      obtain ⟨hs, hskew⟩ := hsplit hwu hc'
      refine ⟨_, ⟨_, hskew, rfl⟩, ?_⟩
      simp only [MonoidHom.comp_apply]
      change _ = F'' (unitOf (siegel σ u ((σ μ : 𝔽) • (w : n → 𝔽))
        (cw ((σ μ : 𝔽) • (w : n → 𝔽))))) * _
      rw [← hs, ← map_inv, ← map_mul, ← map_mul]
      congr 1
      rw [mul_inv_eq_iff_eq_mul]
      refine Units.ext ?_
      rw [Units.val_mul, Units.val_mul, coe_unitOf (hunit w.2.1 (hcw w)),
        coe_unitOf (hunit hwu hc'), coe_dHom, mul_siegel (dmat_herm hσ h μ.ne_zero),
        dmat_mulVec_left h, dmat_mulVec_of_perp w.2.1 w.2.2, BDH.siegel_smul_left hσ])
  -- an arbitrary `y ∈ u^⊥`: `y = w + a u` with `w ∈ V`, `a = (y, v)`
  set a := herm σ y v
  have hw : y - a • u ∈ W := by
    refine ⟨?_, ?_⟩
    · rw [herm_sub_left, herm_smul_left, hy, h.left]; ring
    · rw [herm_sub_left, herm_smul_left, h.pair]; ring
  have hwu : herm σ (y - a • u) u = 0 := hw.1
  have hc' : c - a + σ a + σ (c - a + σ a) = herm σ (y - a • u) (y - a • u) := by
    have hyy : herm σ y y = herm σ (y - a • u) (y - a • u) := by
      herm_simp
      rw [h.left, hy, hperp hy]; ring
    rw [map_add, map_sub, hσ, ← hyy]
    linear_combination hc
  have hy' : y = (y - a • u) + a • u := by abel
  obtain ⟨hs, hskew⟩ := hsplit hwu hc'
  have e1 : siegel σ u y c = siegel σ u (y - a • u) (c - a + σ a) := by
    conv_lhs => rw [hy']
    exact BDH.siegel_add_smul _ _ _ _
  change F'' (unitOf (siegel σ u y c)) ∈ A
  rw [e1, hs]
  exact mul_mem (key ⟨_, hw⟩) (hT _ hskew)

/-- **E5, case `M = GU_N(q)`**: every `x ∈ GU_N(q)` of determinant `1` maps into `A`.
`SU_N(q) = ⟨Siegel transformations⟩` (`BDH.closure_siegelSet_eq`, through `unitary_eq_map`),
and each Siegel transformation `s(u, y, c)`, `u ≠ 0`, lies in `Q_u ⊆ A`. -/
theorem guFixed_det_one_mem (hn : 3 ≤ Fintype.card n) {x : GL n K}
    (hx : x ∈ guFixed (iterateFrobenius K p e)) (hdet : GeneralLinearGroup.det x = 1) :
    f x ∈ A := by
  have H := isHermitianField_hermInvolution (K := K) (p := p) he
  set F'' := f.comp (glF (n := n) e)
  let x' : SpecialLinearGroup n K := ⟨x.val, congrArg Units.val hdet⟩
  have hx' : x' ∈ SpecialLinearGroup.unitary (iterateFrobenius K p e) := hx
  rw [unitary_eq_map] at hx'
  obtain ⟨y, hy, hyx⟩ := hx'
  rw [← BDH.closure_siegelSet_eq H hn] at hy
  have hcl : Subgroup.closure (BDH.siegelSet σ) ≤ A.comap (F''.comp SpecialLinearGroup.toGL) := by
    rw [Subgroup.closure_le]
    rintro g ⟨u, z, c, hu, hzu, hc, hg⟩
    have hgu : SpecialLinearGroup.toGL g = unitOf (siegel σ u z c) := Units.ext (by
      rw [coe_unitOf (isUnit_siegel H.involutive hu hzu hc), ← hg]; rfl)
    change F'' (SpecialLinearGroup.toGL g) ∈ A
    rw [hgu]
    by_cases hu0 : u = 0
    · subst hu0
      rw [siegel_zero_left]
      have : unitOf (1 : Matrix n n 𝔽) = 1 := Units.ext (coe_unitOf isUnit_one)
      rw [this, map_one]
      exact one_mem A
    · obtain ⟨v, hv⟩ := BDH.exists_isHypPair_of_isotropic H hu hu0
      exact siegel_mem_of_hypPair f he hAG hcard hq hv hzu hc
  have h := hcl hy
  have hxy : glF e (SpecialLinearGroup.toGL y) = x := Units.ext (by
    have := congrArg Subtype.val hyx
    exact this)
  change F'' (SpecialLinearGroup.toGL y) ∈ A at h
  rwa [show F'' (SpecialLinearGroup.toGL y) = f x by rw [← hxy]; rfl] at h

end SU

section Main

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K] [CharP K p]
  [IsAlgClosed K] {n : Type} [Fintype n] [DecidableEq n]

/-- **E5 for an arbitrary homomorphism.** Let `M = GL_N(q)` or `GU_N(q)` (`q = p^e`) inside
`GL_N(K)`, `f : GL_N(K) → Γ` a homomorphism, and `A ≤ f(M)` with `|f(M)| ≤ m |A|` and
`m² < q`, `N ≥ 3`. Then `[f(M), f(M)] ≤ A`. -/
theorem commutator_map_le {Γ : Type*} [Group Γ] (f : GL n K →* Γ) (hn : 3 ≤ Fintype.card n)
    {e m : ℕ} (he : 1 ≤ e) (hq : m ^ 2 < p ^ e) {M : Subgroup (GL n K)}
    (hM : M = glFixed (iterateFrobenius K p e) ∨ M = guFixed (iterateFrobenius K p e))
    {A : Subgroup Γ} (hAG : A ≤ M.map f) (hcard : Nat.card (M.map f) ≤ m * Nat.card A) :
    ⁅M.map f, M.map f⁆ ≤ A := by
  have : NeZero e := ⟨by omega⟩
  refine commutator_map_le_of_det f M A fun x hx hdet => ?_
  rcases hM with rfl | rfl
  · exact glFixed_det_one_mem f hAG hcard hq hx hdet
  · exact guFixed_det_one_mem f he hAG hcard hq hn hx hdet

/-- **E5 (`[Fix α, Fix α] ⊆ Ad Γ`)** In the form of E3/E4
(`exists_fixedPGL_eq_and_card_le`): for `M = GL_N(q)` or `GU_N(q)`, `q = p^e`, `g ∈ SL_N(K)`, and
`A ≤ Ad(g⁻¹ M g)` with `|Ad(g⁻¹ M g)| ≤ m |A|` and `m² < q` (R8), the commutator subgroup of
`Ad(g⁻¹ M g)` lies in `A`. No simplicity is used. -/
theorem commutator_fixed_le (o : n) (hn : 3 ≤ Fintype.card n) {e m : ℕ} (he : 1 ≤ e)
    (hq : m ^ 2 < p ^ e) (g : SpecialLinearGroup n K) {M : Subgroup (GL n K)}
    (hM : M = glFixed (iterateFrobenius K p e) ∨ M = guFixed (iterateFrobenius K p e))
    {A : Subgroup (GL (SlIndex o) K)}
    (hAG : A ≤ (M.map (MulAut.conj (SpecialLinearGroup.toGL g)⁻¹).toMonoidHom).map (adGL o))
    (hcard : Nat.card ((M.map (MulAut.conj (SpecialLinearGroup.toGL g)⁻¹).toMonoidHom).map
      (adGL o)) ≤ m * Nat.card A) :
    ⁅(M.map (MulAut.conj (SpecialLinearGroup.toGL g)⁻¹).toMonoidHom).map (adGL o),
      (M.map (MulAut.conj (SpecialLinearGroup.toGL g)⁻¹).toMonoidHom).map (adGL o)⁆ ≤ A := by
  rw [Subgroup.map_map] at hAG hcard ⊢
  exact commutator_map_le _ hn he hq hM hAG hcard

end Main

end Cited.BajpaiDona
