import DiameterSLn.External.Steinberg.Basic

/-!
# Root groups and the Dynkin automorphism (steps C4 and C5)

Let `σ` be an automorphism of `PGL_N(F)` (`F` algebraically closed) with `σ U = U`, `σ U⁻ = U⁻`
and `σ T = T`. This file shows that `σ` permutes the root groups `X_ij`, that it permutes the
simple ones by a path automorphism of `A_{N-1}`, and that after composing with
`γ' = Int(w₀) ∘ γ` (if needed) it fixes every simple root group `X_{i,i+1}` and every negative
simple root group `X_{i+1,i}` (setwise). This is Steinberg, *Lectures on Chevalley groups*,
Thm 30, steps (1)–(3), in type `A`.

## Main results (namespace `Cited.Steinberg`)

* C4. `centU o t = C_U(t)`; `toPGL_mem_centU_iff` (for `t = diag(d)`, `C_U(t)` is the pattern group
  on the pairs `k, l` with `d_k = d_l`); `IsRootCent` (the minimal nontrivial members of
  `{C_U(t) : t ∈ T}`), `isRootCent_iff` (these are exactly the `X_ij`, `i < j`);
  `exists_map_rootPGL_of_lt`, `exists_map_rootPGL_of_gt` (σ permutes the positive and the
  negative root groups); `rootPGL_le_commutator` and `not_rootPGL_le_commutator` (simple roots are
  those not in `[U, U]`); `exists_map_rootPGL_of_covBy` (σ maps simple root groups to simple
  root groups); `commutes_rootPGL`, `not_commutes_rootPGL` (root groups `X_ij`, `X_kl` commute
  iff `j ≠ k` and `l ≠ i`).
* C5. `path_aut` (an injective adjacency preserving self-map of `{0, …, m-1}` is the identity or
  the reversal); `gammaPrime o = γ' = Int(w₀) ∘ γ` with `gammaPrime_xPGL`
  (`γ' x_ij(t) = x_{w₀ j, w₀ i}(-t)`), `map_gammaPrime_uPGL`, `map_gammaPrime_uMinusPGL`,
  `map_gammaPrime_tPGL`, `map_gammaPrime_rootPGL`; `map_rootPGL_swap_of_fix` (if σ fixes the
  positive simple root groups, it fixes the negative simple ones);
  **`exists_normalize_roots`** (the interface for S4).

## Formulation of the interface

`exists_normalize_roots`: for `σ : PGL F o ≃* PGL F o` with `σ U = U`, `σ U⁻ = U⁻`, `σ T = T`
(stated as `Subgroup.map σ.toMonoidHom _ = _`), there is `τ ∈ {id, γ'}` such that `σ' = τ.trans σ`
(that is, `σ' A = σ (τ A)`) again preserves `U`, `U⁻`, `T`, and satisfies
`(rootPGL o i j).map σ' = rootPGL o i j` and `(rootPGL o j i).map σ' = rootPGL o j i` for all
`i ⋖ j` (`CovBy` in the linear order of `n`, i.e. `j` is the successor of `i`).

No hypothesis `3 ≤ card n` is needed.
-/

open Matrix
open scoped commutatorElement

namespace Cited.Steinberg

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

local notation "scalar" => GeneralLinearGroup.scalar n

/-! ### Elementwise commuting subgroups -/

section Commutes

variable {G : Type*} [Group G]

/-- Two subgroups commute elementwise. -/
def Commutes (H K : Subgroup G) : Prop := ∀ A ∈ H, ∀ B ∈ K, Commute A B

theorem commutes_map_iff (σ : G ≃* G) {H K : Subgroup G} :
    Commutes (H.map σ.toMonoidHom) (K.map σ.toMonoidHom) ↔ Commutes H K := by
  constructor
  · intro h A hA B hB
    have := (h (σ A) ⟨A, hA, rfl⟩ (σ B) ⟨B, hB, rfl⟩).eq
    exact σ.injective (by rw [map_mul, map_mul]; exact this)
  · rintro h _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact (h A hA B hB).map σ.toMonoidHom

theorem map_trans (σ τ : G ≃* G) (H : Subgroup G) :
    H.map (σ.trans τ).toMonoidHom = (H.map σ.toMonoidHom).map τ.toMonoidHom := by
  rw [Subgroup.map_map]
  rfl

theorem map_refl (H : Subgroup G) : H.map (MulEquiv.refl G).toMonoidHom = H :=
  Subgroup.map_id H

end Commutes

/-! ### Entries of root elements and of unitriangular matrices -/

section Entries

variable {i j k l : n}

theorem rootElt_apply (h : i ≠ j) (t : F) (a b : n) :
    (rootElt i j t).val a b = (if a = b then 1 else 0) + (if i = a ∧ j = b then t else 0) := by
  rw [rootElt_val h, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]

theorem rootElt_apply_diag (i j : n) (t : F) (a : n) : (rootElt i j t).val a a = 1 := by
  by_cases h : i = j
  · subst h; simp
  · rw [rootElt_apply h]
    have : ¬ (i = a ∧ j = a) := fun h' => h (h'.1.trans h'.2.symm)
    simp [this]

variable [LinearOrder n]

/-- The superdiagonal entry `(i, j)`, `i ⋖ j`, is additive on `U`. -/
theorem unipGL_mul_apply_of_covBy {u v : GL n F} (hu : u ∈ unipGL) (hv : v ∈ unipGL)
    (h : i ⋖ j) : (u * v).val i j = u.val i j + v.val i j := by
  rw [Units.val_mul, Matrix.mul_apply, Fintype.sum_eq_add i j h.1.ne]
  · rw [(mem_unipGL.1 hu).2 i, (mem_unipGL.1 hv).2 j, one_mul, mul_one, add_comm]
  · rintro x ⟨hxi, hxj⟩
    rcases lt_or_gt_of_ne hxi with hx | hx
    · rw [(mem_unipGL.1 hu).1 i x hx, zero_mul]
    · have hjx : j < x := lt_of_le_of_ne (not_lt.1 (h.2 hx)) (Ne.symm hxj)
      rw [(mem_unipGL.1 hv).1 x j hjx, mul_zero]

theorem unipGL_inv_apply_of_covBy {u : GL n F} (hu : u ∈ unipGL) (h : i ⋖ j) :
    (u⁻¹).val i j = - u.val i j := by
  have h1 := unipGL_mul_apply_of_covBy hu (inv_mem hu) h
  rw [mul_inv_cancel, Units.val_one, Matrix.one_apply_ne h.1.ne] at h1
  linear_combination -h1

end Entries

/-! ### Root groups in `PGL`: equality, commuting, and `[U, U]` -/

section AlgClosed

variable [IsAlgClosed F] (o : n) {i j k l : n}

/-- `X_kl ≤ X_ij` forces `(k, l) = (i, j)`. -/
theorem eq_of_rootPGL_le (hij : i ≠ j) (hkl : k ≠ l)
    (h : rootPGL (F := F) o k l ≤ rootPGL o i j) : k = i ∧ l = j := by
  obtain ⟨s, hs⟩ := (mem_rootPGL o).1 (h (xPGL_mem_rootPGL o k l 1))
  have he := eq_of_toPGL_eq_of_diag o hs o (rootElt_apply_diag _ _ _ _)
    (rootElt_apply_diag _ _ _ _)
  have := congrArg (fun x : GL n F => x.val k l) he
  simp only [rootElt_apply hij, rootElt_apply hkl, hkl, ite_false, zero_add, and_self,
    ite_true] at this
  by_contra hne
  rw [ite_eq_right (fun h' => hne ⟨h'.1.symm, h'.2.symm⟩)] at this
  exact zero_ne_one this

theorem rootPGL_injective (hij : i ≠ j) (hkl : k ≠ l)
    (h : rootPGL (F := F) o k l = rootPGL o i j) : k = i ∧ l = j :=
  eq_of_rootPGL_le o hij hkl h.le

theorem rootPGL_ne_bot (hij : i ≠ j) : rootPGL (F := F) o i j ≠ ⊥ := by
  intro h
  have := (Subgroup.eq_bot_iff_forall _).1 h _ (xPGL_mem_rootPGL o i j 1)
  rw [← xPGL_zero o i j] at this
  exact one_ne_zero (xPGL_injective o hij this)

theorem commutes_rootPGL (hjk : j ≠ k) (hli : l ≠ i) :
    Commutes (rootPGL (F := F) o i j) (rootPGL o k l) := by
  intro A hA B hB
  obtain ⟨s, rfl⟩ := (mem_rootPGL o).1 hA
  obtain ⟨t, rfl⟩ := (mem_rootPGL o).1 hB
  exact commute_xPGL o hjk hli s t

/-- `x_ij(1)` and `x_jk(1)` do not commute (also for `k = i`). -/
theorem not_commute_xPGL (hij : i ≠ j) (hjk : j ≠ k) :
    ¬ Commute (xPGL o i j (1 : F)) (xPGL o j k 1) := by
  intro hc
  by_cases hik : i = k
  · subst hik
    have h := hc.eq
    rw [xPGL, xPGL, ← map_mul, ← map_mul, toPGL_eq_toPGL_iff] at h
    obtain ⟨c, hc⟩ := h
    have hv := congrArg Units.val hc
    rw [scalar_mul_val, Units.val_mul, Units.val_mul, rootElt_val hij, rootElt_val hjk] at hv
    have e1 := congrFun (congrFun hv i) j
    have e2 := congrFun (congrFun hv i) i
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
      single_mul_single_same, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.single_apply, hij, hjk, smul_eq_mul, true_and, and_true, and_self,
      ite_true, ite_false] at e1 e2
    norm_num at e1 e2
    rw [← e1] at e2
    have : (1 : F) = 0 := by linear_combination e2
    exact one_ne_zero this
  · have := commutatorElement_eq_one_iff_commute.2 hc
    rw [commutatorElement_xPGL o hij hjk hik, mul_one, ← xPGL_zero o i k] at this
    exact one_ne_zero (xPGL_injective o hik this)

theorem not_commutes_rootPGL (hij : i ≠ j) (hjk : j ≠ k) :
    ¬ Commutes (rootPGL (F := F) o i j) (rootPGL o j k) := fun h =>
  not_commute_xPGL o hij hjk (h _ (xPGL_mem_rootPGL o i j 1) _ (xPGL_mem_rootPGL o j k 1))

end AlgClosed

/-! ### Simple roots: `X_ij ≤ [U, U]` iff `i ⋖ j` fails -/

section Commutator

variable [IsAlgClosed F] [LinearOrder n] (o : n) {i j k l : n}

/-- A non-simple positive root group lies in `[U, U]`. -/
theorem rootPGL_le_commutator (hkl : k < l) (hnot : ¬ k ⋖ l) :
    rootPGL (F := F) o k l ≤ ⁅uPGL (F := F) o, uPGL o⁆ := by
  obtain ⟨m, hkm, hml⟩ := (not_covBy_iff hkl).1 hnot
  intro A hA
  obtain ⟨t, rfl⟩ := (mem_rootPGL o).1 hA
  rw [show xPGL o k l t = ⁅xPGL o k m t, xPGL o m l 1⁆ by
    rw [commutatorElement_xPGL o hkm.ne hml.ne hkl.ne, mul_one]]
  exact Subgroup.commutator_mem_commutator (xPGL_mem_uPGL o hkm t) (xPGL_mem_uPGL o hml 1)

/-- A simple root group is not contained in `[U, U]`. -/
theorem not_rootPGL_le_commutator (h : i ⋖ j) :
    ¬ rootPGL (F := F) o i j ≤ ⁅uPGL (F := F) o, uPGL o⁆ := by
  let K : Subgroup (GL n F) :=
    { carrier := {x | x ∈ unipGL ∧ x.val i j = 0}
      one_mem' := ⟨one_mem _, by simp [Matrix.one_apply_ne h.1.ne]⟩
      mul_mem' := fun hx hy => ⟨mul_mem hx.1 hy.1, by
        rw [unipGL_mul_apply_of_covBy hx.1 hy.1 h, hx.2, hy.2, add_zero]⟩
      inv_mem' := fun hx => ⟨inv_mem hx.1, by
        rw [unipGL_inv_apply_of_covBy hx.1 h, hx.2, neg_zero]⟩ }
  have hle : ⁅uPGL (F := F) o, uPGL o⁆ ≤ K.map (toPGL o) := by
    rw [Subgroup.commutator_le]
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    refine ⟨⁅u, v⁆, ⟨Subgroup.commutator_mem_commutator hu hv |> fun _ => ?_, ?_⟩,
      (map_commutatorElement _ _ _)⟩
    · rw [commutatorElement_def]
      exact mul_mem (mul_mem (mul_mem hu hv) (inv_mem hu)) (inv_mem hv)
    · have huv := mul_mem hu hv
      have huvu := mul_mem huv (inv_mem hu)
      rw [commutatorElement_def, unipGL_mul_apply_of_covBy huvu (inv_mem hv) h,
        unipGL_mul_apply_of_covBy huv (inv_mem hu) h, unipGL_mul_apply_of_covBy hu hv h,
        unipGL_inv_apply_of_covBy hu h, unipGL_inv_apply_of_covBy hv h]
      ring
  intro hX
  obtain ⟨x, hx, hxe⟩ := hle (hX (xPGL_mem_rootPGL o i j 1))
  have := toPGL_injOn_unipGL o hx.1 (rootElt_mem_unipGL h.1 (1 : F)) hxe
  have h2 := hx.2
  rw [this, rootElt_apply h.1.ne] at h2
  simp [h.1.ne] at h2

end Commutator

/-! ### C4: centralisers of torus elements in `U`, and the root groups -/

section Centralizer

variable [IsAlgClosed F] [LinearOrder n] (o : n) {i j k l : n}

/-- `C_U(t)`. -/
noncomputable def centU (t : PGL F o) : Subgroup (PGL F o) :=
  Subgroup.centralizer {t} ⊓ uPGL o

/-- An automorphism preserving `U` maps `C_U(t)` onto `C_U(σ t)`. -/
theorem map_centU (σ : PGL F o ≃* PGL F o) (hU : (uPGL o).map σ.toMonoidHom = uPGL o)
    (t : PGL F o) : (centU o t).map σ.toMonoidHom = centU o (σ t) := by
  ext A
  constructor
  · rintro ⟨B, ⟨hB1, hB2⟩, rfl⟩
    refine ⟨Subgroup.mem_centralizer_singleton_iff.2 ?_, hU ▸ ⟨B, hB2, rfl⟩⟩
    change σ B * σ t = σ t * σ B
    rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_singleton_iff.1 hB1]
  · rintro ⟨hA1, hA2⟩
    rw [← hU] at hA2
    obtain ⟨B, hB, rfl⟩ := hA2
    refine ⟨B, ⟨Subgroup.mem_centralizer_singleton_iff.2 ?_, hB⟩, rfl⟩
    have := Subgroup.mem_centralizer_singleton_iff.1 hA1
    apply σ.injective
    rw [map_mul, map_mul]
    exact this

/-- For `t = diag(d)`, `C_U(t)` is the pattern group on the pairs `k, l` with `d_k = d_l`. -/
theorem toPGL_mem_centU_iff {u : GL n F} (hu : u ∈ unipGL) (d : n → Fˣ) :
    toPGL o u ∈ centU o (toPGL o (diagHom d)) ↔ ∀ k l, d k ≠ d l → u.val k l = 0 := by
  have hU : toPGL o u ∈ uPGL o := ⟨u, hu, rfl⟩
  simp only [centU, Subgroup.mem_inf, hU, and_true, Subgroup.mem_centralizer_singleton_iff]
  rw [← map_mul, ← map_mul, toPGL_eq_toPGL_iff]
  have key : ∀ c : Fˣ, u * diagHom d = scalar c * (diagHom d * u) ↔
      ∀ k l, u.val k l * d l = c * (d k * u.val k l) := by
    intro c
    rw [Units.ext_iff, scalar_mul_val, Units.val_mul, Units.val_mul, diagHom_val,
      ← Matrix.ext_iff]
    simp only [Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]
  simp only [key]
  constructor
  · rintro ⟨c, hc⟩ k l hkl
    have hc1 : (c : F) = 1 := by
      have := hc o o
      rw [(mem_unipGL.1 hu).2 o, one_mul, mul_one] at this
      have h0 : (d o : F) ≠ 0 := (d o).ne_zero
      field_simp at this
      exact this.symm
    have := hc k l
    rw [hc1, one_mul] at this
    have h' : ((d l : F) - d k) * u.val k l = 0 := by linear_combination this
    rcases mul_eq_zero.1 h' with h0 | h0
    · exact absurd (Units.ext (sub_eq_zero.1 h0).symm) hkl
    · exact h0
  · intro h
    refine ⟨1, fun k l => ?_⟩
    by_cases hkl : d k = d l
    · rw [hkl, Units.val_one, one_mul, mul_comm]
    · rw [h k l hkl, zero_mul, mul_zero, mul_zero]

theorem rootPGL_le_centU_iff (hij : i < j) (d : n → Fˣ) :
    rootPGL o i j ≤ centU o (toPGL o (diagHom d)) ↔ d i = d j := by
  constructor
  · intro h
    by_contra hd
    have := (toPGL_mem_centU_iff o (rootElt_mem_unipGL hij (1 : F)) d).1
      (h (xPGL_mem_rootPGL o i j 1)) i j hd
    rw [rootElt_apply hij.ne] at this
    simp [hij.ne] at this
  · intro hd A hA
    obtain ⟨t, rfl⟩ := (mem_rootPGL o).1 hA
    refine (toPGL_mem_centU_iff o (rootElt_mem_unipGL hij t) d).2 fun k l hkl => ?_
    have hkl' : k ≠ l := fun h => hkl (h ▸ rfl)
    rw [rootElt_apply hij.ne, ite_eq_right hkl', zero_add, ite_eq_right]
    rintro ⟨rfl, rfl⟩
    exact hkl hd

/-- Each `X_ij`, `i < j`, is `C_U(t)` for some `t ∈ T`. -/
theorem exists_centU_eq_rootPGL (hij : i < j) :
    ∃ t ∈ tPGL (F := F) o, centU o t = rootPGL o i j := by
  -- an injective map `g : Option n → F`
  let g : Option n → F := fun x => Infinite.natEmbedding F (Fintype.equivFin (Option n) x)
  have hg : Function.Injective g := fun x y h =>
    (Fintype.equivFin _).injective (Fin.ext ((Infinite.natEmbedding F).injective h))
  let φ : n → n := fun k => if k = j then i else k
  have hφ0 : ∀ k, g (some (φ k)) - g none ≠ 0 := fun k h =>
    Option.some_ne_none _ (hg (sub_eq_zero.1 h))
  let d : n → Fˣ := fun k => Units.mk0 _ (hφ0 k)
  have hd : ∀ k l, d k = d l ↔ φ k = φ l := by
    intro k l
    constructor
    · intro h
      have := congrArg Units.val h
      simp only [d, Units.val_mk0, sub_left_inj] at this
      exact Option.some_injective _ (hg this)
    · intro h
      simp only [d, h]
  have hφ : ∀ k l, k ≠ l → φ k = φ l → (k = i ∧ l = j) ∨ (k = j ∧ l = i) := by
    intro k l hkl h
    simp only [φ] at h
    split_ifs at h with h1 h2 h2 <;> (subst_vars; tauto)
  refine ⟨toPGL o (diagHom d), ⟨_, diagHom_mem_diagGL d, rfl⟩, le_antisymm ?_
    ((rootPGL_le_centU_iff o hij d).2 ((hd i j).2 (by simp [φ])))⟩
  intro A hA
  obtain ⟨u, hu, rfl⟩ := hA.2
  have hpat := (toPGL_mem_centU_iff o hu d).1 hA
  have : u = rootElt i j (u.val i j) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      rw [(mem_unipGL.1 hu).2 a, rootElt_apply_diag]
    · rw [rootElt_apply hij.ne, ite_eq_right hab, zero_add]
      split_ifs with h'
      · obtain ⟨rfl, rfl⟩ := h'; rfl
      · rcases lt_or_gt_of_ne hab with hlt | hlt
        · refine hpat a b fun h => ?_
          rcases hφ a b hab ((hd a b).1 h) with h1 | h1
          · exact h' ⟨h1.1.symm, h1.2.symm⟩
          · exact absurd (h1.1 ▸ h1.2 ▸ hlt) (not_lt.2 hij.le)
        · exact (mem_unipGL.1 hu).1 a b hlt
  rw [this]
  exact xPGL_mem_rootPGL o i j _

/-- A nontrivial `C_U(t)`, `t ∈ T`, contains a root group. -/
theorem exists_rootPGL_le_centU {t : PGL F o} (ht : t ∈ tPGL o) (hne : centU o t ≠ ⊥) :
    ∃ k l, k < l ∧ rootPGL o k l ≤ centU o t := by
  rw [tPGL_eq_map_diagHom] at ht
  obtain ⟨_, ⟨d, rfl⟩, rfl⟩ := ht
  obtain ⟨A, hA, hA1⟩ : ∃ A ∈ centU o (toPGL o (diagHom d)), A ≠ 1 := by
    by_contra hcon
    push Not at hcon
    exact hne ((Subgroup.eq_bot_iff_forall _).2 hcon)
  obtain ⟨u, hu, rfl⟩ := hA.2
  have hpat := (toPGL_mem_centU_iff o hu d).1 hA
  obtain ⟨k, l, hkl, hukl⟩ : ∃ k l, k ≠ l ∧ u.val k l ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hA1
    have : u = 1 := by
      ext a b
      by_cases hab : a = b
      · subst hab; rw [(mem_unipGL.1 hu).2 a]; simp
      · rw [hcon a b hab]; simp [Matrix.one_apply_ne hab]
    rw [this, map_one]
  have hlt : k < l := by
    rcases lt_or_gt_of_ne hkl with h | h
    · exact h
    · exact absurd ((mem_unipGL.1 hu).1 k l h) hukl
  refine ⟨k, l, hlt, (rootPGL_le_centU_iff o hlt d).2 ?_⟩
  by_contra hd
  exact hukl (hpat k l hd)

/-- The minimal nontrivial members of `{C_U(t) : t ∈ T}`. -/
def IsRootCent (H : Subgroup (PGL F o)) : Prop :=
  (∃ t ∈ tPGL o, centU o t = H) ∧ H ≠ ⊥ ∧
    ∀ t ∈ tPGL o, centU o t ≠ ⊥ → centU o t ≤ H → centU o t = H

/-- C4: the minimal nontrivial `C_U(t)` are exactly the positive root groups. -/
theorem isRootCent_iff {H : Subgroup (PGL F o)} :
    IsRootCent o H ↔ ∃ i j, i < j ∧ rootPGL o i j = H := by
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hne, hmin⟩
    obtain ⟨k, l, hkl, hle⟩ := exists_rootPGL_le_centU o ht hne
    obtain ⟨t', ht', he⟩ := exists_centU_eq_rootPGL (F := F) o hkl
    refine ⟨k, l, hkl, ?_⟩
    rw [← he]
    exact hmin t' ht' (he ▸ rootPGL_ne_bot o hkl.ne) (he ▸ hle)
  · rintro ⟨i, j, hij, rfl⟩
    refine ⟨exists_centU_eq_rootPGL o hij, rootPGL_ne_bot o hij.ne, fun t ht hne hle => ?_⟩
    obtain ⟨k, l, hkl, hle'⟩ := exists_rootPGL_le_centU o ht hne
    obtain ⟨rfl, rfl⟩ := eq_of_rootPGL_le o hij.ne hkl.ne (hle'.trans hle)
    exact le_antisymm hle hle'

theorem IsRootCent.map {σ : PGL F o ≃* PGL F o} (hU : (uPGL o).map σ.toMonoidHom = uPGL o)
    (hT : (tPGL o).map σ.toMonoidHom = tPGL o) {H : Subgroup (PGL F o)} (hH : IsRootCent o H) :
    IsRootCent o (H.map σ.toMonoidHom) := by
  obtain ⟨⟨t, ht, rfl⟩, hne, hmin⟩ := hH
  refine ⟨⟨σ t, hT ▸ ⟨t, ht, rfl⟩, (map_centU o σ hU t).symm⟩,
    fun h => hne ((Subgroup.map_eq_bot_iff_of_injective _ σ.injective).1 h), ?_⟩
  intro s hs hne' hle
  rw [← hT] at hs
  obtain ⟨s', hs', rfl⟩ := hs
  change centU o (σ s') ≠ ⊥ at hne'
  change centU o (σ s') ≤ _ at hle
  change centU o (σ s') = _
  rw [← map_centU o σ hU] at hne' hle ⊢
  rw [Subgroup.map_le_map_iff_of_injective σ.injective] at hle
  rw [hmin s' hs' (fun h => hne' (by rw [h, Subgroup.map_bot])) hle]

/-- σ permutes the positive root groups. -/
theorem exists_map_rootPGL_of_lt (σ : PGL F o ≃* PGL F o)
    (hU : (uPGL o).map σ.toMonoidHom = uPGL o) (hT : (tPGL o).map σ.toMonoidHom = tPGL o)
    (hij : i < j) : ∃ k l, k < l ∧ (rootPGL o i j).map σ.toMonoidHom = rootPGL o k l := by
  obtain ⟨k, l, hkl, he⟩ :=
    (isRootCent_iff o).1 (((isRootCent_iff o).2 ⟨i, j, hij, rfl⟩).map o hU hT)
  exact ⟨k, l, hkl, he.symm⟩

/-- σ maps simple root groups to simple root groups. -/
theorem exists_map_rootPGL_of_covBy (σ : PGL F o ≃* PGL F o)
    (hU : (uPGL o).map σ.toMonoidHom = uPGL o) (hT : (tPGL o).map σ.toMonoidHom = tPGL o)
    (hij : i ⋖ j) : ∃ k l, k ⋖ l ∧ (rootPGL o i j).map σ.toMonoidHom = rootPGL o k l := by
  obtain ⟨k, l, hkl, he⟩ := exists_map_rootPGL_of_lt o σ hU hT hij.1
  refine ⟨k, l, ?_, he⟩
  by_contra hnot
  apply not_rootPGL_le_commutator (F := F) o hij
  have := rootPGL_le_commutator (F := F) o hkl hnot
  rw [← he, ← hU, ← Subgroup.map_commutator,
    Subgroup.map_le_map_iff_of_injective σ.injective] at this
  exact this

end Centralizer

/-! ### `γ`, `Int(w₀)` and `γ' = Int(w₀) ∘ γ` on the subgroups -/

section Gamma

variable [IsAlgClosed F] (o : n)

theorem map_gammaPGL_map_toPGL {H K : Subgroup (GL n F)}
    (hHK : ∀ x, invTranspose x ∈ K ↔ x ∈ H) :
    (H.map (toPGL o)).map (gammaPGL o).toMonoidHom = K.map (toPGL o) := by
  rw [Subgroup.map_map]
  ext A
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, (hHK x).2 hx, (gammaPGL_toPGL o x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨invTranspose x, (hHK _).1 (by rwa [invTranspose_invTranspose]), ?_⟩
    change gammaPGL o (toPGL o (invTranspose x)) = _
    rw [gammaPGL_toPGL, invTranspose_invTranspose]

theorem map_gammaPGL_gammaPGL (H : Subgroup (PGL F o)) :
    (H.map (gammaPGL o).toMonoidHom).map (gammaPGL o).toMonoidHom = H := by
  have h : (gammaPGL o).toMonoidHom.comp (gammaPGL (F := F) o).toMonoidHom = MonoidHom.id _ :=
    MonoidHom.ext fun A => gammaPGL_gammaPGL o A
  rw [Subgroup.map_map, h, Subgroup.map_id]

/-- `γ X_ij = X_ji`. -/
theorem map_gammaPGL_rootPGL (i j : n) :
    (rootPGL (F := F) o i j).map (gammaPGL o).toMonoidHom = rootPGL o j i := by
  ext A
  constructor
  · rintro ⟨B, hB, rfl⟩
    obtain ⟨t, rfl⟩ := (mem_rootPGL o).1 hB
    exact (mem_rootPGL o).2 ⟨-t, (gammaPGL_xPGL o i j t).symm⟩
  · intro hA
    obtain ⟨t, rfl⟩ := (mem_rootPGL o).1 hA
    refine ⟨xPGL o i j (-t), xPGL_mem_rootPGL o i j _, ?_⟩
    change gammaPGL o _ = _
    rw [gammaPGL_xPGL, neg_neg]

variable [LinearOrder n]

/-- `γ U⁻ = U`. -/
theorem map_gammaPGL_uMinusPGL :
    (uMinusPGL (F := F) o).map (gammaPGL o).toMonoidHom = uPGL o :=
  map_gammaPGL_map_toPGL o fun _ => invTranspose_mem_unipGL_iff

theorem map_conj_w0_map_toPGL {H K : Subgroup (GL n F)}
    (hHK : ∀ x, w0 * x * w0⁻¹ ∈ K ↔ x ∈ H) :
    (H.map (toPGL o)).map (MulAut.conj (toPGL o (w0 : GL n F))).toMonoidHom =
      K.map (toPGL o) := by
  rw [Subgroup.map_map]
  ext A
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, (hHK x).2 hx, toPGL_conj o w0 x⟩
  · rintro ⟨y, hy, rfl⟩
    have hw : w0 * (w0 * y * w0⁻¹) * w0⁻¹ = (y : GL n F) := by
      rw [w0_inv, ← mul_assoc, ← mul_assoc, w0_mul_w0, one_mul, mul_assoc, w0_mul_w0, mul_one]
    refine ⟨w0 * y * w0⁻¹, (hHK _).1 (by rwa [hw]), ?_⟩
    change MulAut.conj (toPGL o w0) (toPGL o (w0 * y * w0⁻¹)) = _
    rw [← toPGL_conj, hw]

/-- `γ' = Int(w₀) ∘ γ`, the graph automorphism normalising `U`, `U⁻` and `T`. -/
noncomputable def gammaPrime : PGL F o ≃* PGL F o :=
  (gammaPGL o).trans (MulAut.conj (toPGL o (w0 : GL n F)))

theorem gammaPrime_apply (A : PGL F o) :
    gammaPrime o A = toPGL o (w0 : GL n F) * gammaPGL o A * (toPGL o (w0 : GL n F))⁻¹ := rfl

theorem gammaPrime_toPGL (x : GL n F) :
    gammaPrime o (toPGL o x) = toPGL o (w0 * invTranspose x * w0⁻¹) := by
  rw [gammaPrime_apply, gammaPGL_toPGL, toPGL_conj, MulAut.conj_apply]

/-- `γ' x_ij(t) = x_{w₀ j, w₀ i}(-t)`. -/
theorem gammaPrime_xPGL (i j : n) (t : F) :
    gammaPrime o (xPGL o i j t) = xPGL o (revPerm j) (revPerm i) (-t) := by
  change MulAut.conj (toPGL o (permGL revPerm)) (gammaPGL o (xPGL o i j t)) = _
  rw [gammaPGL_xPGL, permGL_conj_xPGL]

theorem map_gammaPrime_rootPGL (i j : n) :
    (rootPGL (F := F) o i j).map (gammaPrime o).toMonoidHom =
      rootPGL o (revPerm j) (revPerm i) := by
  ext A
  constructor
  · rintro ⟨B, hB, rfl⟩
    obtain ⟨t, rfl⟩ := (mem_rootPGL o).1 hB
    exact (mem_rootPGL o).2 ⟨-t, (gammaPrime_xPGL o i j t).symm⟩
  · intro hA
    obtain ⟨t, rfl⟩ := (mem_rootPGL o).1 hA
    refine ⟨xPGL o i j (-t), xPGL_mem_rootPGL o i j _, ?_⟩
    change gammaPrime o _ = _
    rw [gammaPrime_xPGL, neg_neg]

theorem map_gammaPrime_uPGL : (uPGL (F := F) o).map (gammaPrime o).toMonoidHom = uPGL o := by
  rw [gammaPrime, map_trans, map_gammaPGL_uPGL]
  exact map_conj_w0_map_toPGL o fun _ => w0_conj_mem_unipGL_iff

theorem map_gammaPrime_uMinusPGL :
    (uMinusPGL (F := F) o).map (gammaPrime o).toMonoidHom = uMinusPGL o := by
  rw [gammaPrime, map_trans, map_gammaPGL_uMinusPGL]
  exact map_conj_w0_uPGL o

theorem map_gammaPrime_tPGL : (tPGL (F := F) o).map (gammaPrime o).toMonoidHom = tPGL o := by
  rw [gammaPrime, map_trans, map_gammaPGL_tPGL]
  exact map_conj_w0_map_toPGL o fun _ => w0_conj_mem_diagGL_iff

/-- σ permutes the negative root groups (via `γ σ γ`, which preserves `U` and `T`). -/
theorem exists_map_rootPGL_of_gt (σ : PGL F o ≃* PGL F o)
    (hU' : (uMinusPGL o).map σ.toMonoidHom = uMinusPGL o)
    (hT : (tPGL o).map σ.toMonoidHom = tPGL o) {i j : n} (hij : j < i) :
    ∃ k l, l < k ∧ (rootPGL o i j).map σ.toMonoidHom = rootPGL o k l := by
  let τ := (gammaPGL o).trans (σ.trans (gammaPGL o))
  have hτU : (uPGL o).map τ.toMonoidHom = uPGL o := by
    rw [map_trans, map_trans, map_gammaPGL_uPGL, hU', map_gammaPGL_uMinusPGL]
  have hτT : (tPGL o).map τ.toMonoidHom = tPGL o := by
    rw [map_trans, map_trans, map_gammaPGL_tPGL, hT, map_gammaPGL_tPGL]
  obtain ⟨k, l, hkl, he⟩ := exists_map_rootPGL_of_lt o τ hτU hτT hij
  refine ⟨l, k, hkl, ?_⟩
  rw [map_trans, map_trans, map_gammaPGL_rootPGL] at he
  rw [← map_gammaPGL_rootPGL o k l, ← he, map_gammaPGL_gammaPGL]

end Gamma

/-! ### C5: positions, path automorphisms, and the normalisation -/

section Path

/-- An injective self-map of `{0, …, m-1}` sending neighbours to neighbours is the identity or
the reversal. -/
theorem path_aut (m : ℕ) (f : ℕ → ℕ) (hf : ∀ a < m, f a < m)
    (hinj : ∀ a < m, ∀ b < m, f a = f b → a = b)
    (hadj : ∀ a, a + 1 < m → f (a + 1) = f a + 1 ∨ f a = f (a + 1) + 1) :
    (∀ a < m, f a = a) ∨ (∀ a < m, f a + a + 1 = m) := by
  rcases Nat.lt_or_ge m 2 with hm | hm
  · left
    intro a ha
    have := hf a ha
    omega
  rcases hadj 0 (by omega) with h0 | h0
  · have step : ∀ a, a + 1 < m → f (a + 1) = f a + 1 := by
      intro a
      induction a with
      | zero => intro _; simpa using h0
      | succ a ih =>
        intro ha
        have ih' := ih (by omega)
        rcases hadj (a + 1) ha with h | h
        · exact h
        · exact absurd (hinj (a + 1 + 1) ha a (by omega) (by omega)) (by omega)
    have lin : ∀ a < m, f a = f 0 + a := by
      intro a
      induction a with
      | zero => intro _; rfl
      | succ a ih => intro ha; rw [step a ha, ih (by omega)]; ring
    have h1 := lin (m - 1) (by omega)
    have h2 := hf (m - 1) (by omega)
    left
    intro a ha
    rw [lin a ha]
    omega
  · have step : ∀ a, a + 1 < m → f a = f (a + 1) + 1 := by
      intro a
      induction a with
      | zero => intro _; simpa using h0
      | succ a ih =>
        intro ha
        have ih' := ih (by omega)
        rcases hadj (a + 1) ha with h | h
        · exact absurd (hinj (a + 1 + 1) ha a (by omega) (by omega)) (by omega)
        · exact h
    have lin : ∀ a < m, f a + a = f 0 := by
      intro a
      induction a with
      | zero => intro _; rfl
      | succ a ih => intro ha; have := step a ha; have := ih (by omega); omega
    have h1 := lin (m - 1) (by omega)
    have h2 := hf 0 (by omega)
    right
    intro a ha
    have := lin a ha
    omega

variable [LinearOrder n]

variable (n) in
/-- The order isomorphism `Fin N ≃o n` used to define `revPerm`. -/
noncomputable abbrev posIso : Fin (Fintype.card n) ≃o n := Fintype.orderIsoFinOfCardEq n rfl

/-- The position of `i` in the linear order of `n` (`0, …, N-1`). -/
noncomputable def rootPos (i : n) : ℕ := ((posIso n).symm i : ℕ)

omit [DecidableEq n] in
theorem rootPos_lt (i : n) : rootPos i < Fintype.card n := Fin.is_lt _

omit [DecidableEq n] in
theorem rootPos_injective : Function.Injective (rootPos (n := n)) := fun _ _ h =>
  (posIso n).symm.injective (Fin.ext h)

omit [DecidableEq n] in
theorem covBy_iff_rootPos {i j : n} : i ⋖ j ↔ rootPos i + 1 = rootPos j := by
  rw [← apply_covBy_apply_iff (posIso n).symm, Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
  rfl

omit [DecidableEq n] in
theorem lt_iff_rootPos {i j : n} : i < j ↔ rootPos i < rootPos j := by
  rw [← (posIso n).symm.lt_iff_lt, Fin.lt_def]
  rfl

omit [DecidableEq n] in
theorem rootPos_posIso {a : ℕ} (ha : a < Fintype.card n) : rootPos (posIso n ⟨a, ha⟩) = a := by
  simp [rootPos]

omit [DecidableEq n] in
theorem rootPos_revPerm (i : n) : rootPos (revPerm i) + rootPos i + 1 = Fintype.card n := by
  have := rootPos_lt i
  simp only [rootPos, posIso, revPerm_apply, OrderIso.symm_apply_apply, Fin.val_rev] at this ⊢
  omega

end Path

section Normalize

variable [IsAlgClosed F] [LinearOrder n] (o : n)

/-- C5, negative roots: if σ preserves `U⁻` and `T` and fixes every positive simple root group,
then it fixes every negative simple root group (since `X_α` and `X_{-β}` commute iff
`α ≠ β`). -/
theorem map_rootPGL_swap_of_fix (σ : PGL F o ≃* PGL F o)
    (hU' : (uMinusPGL o).map σ.toMonoidHom = uMinusPGL o)
    (hT : (tPGL o).map σ.toMonoidHom = tPGL o)
    (hfix : ∀ a b : n, a ⋖ b → (rootPGL o a b).map σ.toMonoidHom = rootPGL o a b)
    {i j : n} (hij : i ⋖ j) : (rootPGL o j i).map σ.toMonoidHom = rootPGL o j i := by
  obtain ⟨l, k, hkl, he⟩ := exists_map_rootPGL_of_gt o σ hU' hT hij.1
  have hpij := covBy_iff_rootPos.1 hij
  have hcomm : ∀ a b, a ⋖ b → a ≠ i → Commutes (rootPGL (F := F) o a b) (rootPGL o l k) := by
    intro a b hab hai
    have hpab := covBy_iff_rootPos.1 hab
    have hbj : b ≠ j := by
      rintro rfl
      exact hai (rootPos_injective (by omega))
    have := (commutes_map_iff σ).2 (commutes_rootPGL (F := F) o hbj (Ne.symm hai))
    rwa [hfix a b hab, he] at this
  have hk := lt_iff_rootPos.1 hkl
  have hlj : l = j := by
    by_contra hlj
    have hl := rootPos_lt l
    obtain ⟨a, hpa⟩ : ∃ a, rootPos a = rootPos l - 1 :=
      ⟨_, rootPos_posIso (n := n) (a := rootPos l - 1) (by omega)⟩
    have hal : a ⋖ l := covBy_iff_rootPos.2 (by omega)
    have hai : a ≠ i := by
      rintro rfl
      exact hlj (rootPos_injective (by omega))
    exact not_commutes_rootPGL o hal.1.ne hkl.ne' (hcomm a l hal hai)
  rw [hlj] at he hkl hcomm hk
  have hki : k = i := by
    by_contra hki
    have hl := rootPos_lt j
    obtain ⟨b, hpb⟩ : ∃ b, rootPos b = rootPos k + 1 :=
      ⟨_, rootPos_posIso (n := n) (a := rootPos k + 1) (by omega)⟩
    have hkb : k ⋖ b := covBy_iff_rootPos.2 hpb.symm
    have h := hcomm k b hkb hki
    exact not_commutes_rootPGL o hkl.ne' hkb.1.ne (fun A hA B hB => (h B hB A hA).symm)
  rw [hki] at he
  exact he

/-- **C4 + C5, the interface for S4.** Let `σ` be an automorphism of `PGL_N(F)` with `σ U = U`,
`σ U⁻ = U⁻` and `σ T = T`. Then there is `τ ∈ {id, γ'}` (`γ' = Int(w₀) ∘ γ`) such that
`σ' = τ.trans σ` (`σ' A = σ (τ A)`) preserves `U`, `U⁻`, `T` and maps every simple root group
`X_ij` (`i ⋖ j`) and every negative simple root group `X_ji` onto itself. -/
theorem exists_normalize_roots (σ : PGL F o ≃* PGL F o)
    (hU : (uPGL o).map σ.toMonoidHom = uPGL o)
    (hU' : (uMinusPGL o).map σ.toMonoidHom = uMinusPGL o)
    (hT : (tPGL o).map σ.toMonoidHom = tPGL o) :
    ∃ τ : PGL F o ≃* PGL F o, (τ = MulEquiv.refl _ ∨ τ = gammaPrime o) ∧
      (uPGL o).map (τ.trans σ).toMonoidHom = uPGL o ∧
      (uMinusPGL o).map (τ.trans σ).toMonoidHom = uMinusPGL o ∧
      (tPGL o).map (τ.trans σ).toMonoidHom = tPGL o ∧
      ∀ i j : n, i ⋖ j → (rootPGL o i j).map (τ.trans σ).toMonoidHom = rootPGL o i j ∧
        (rootPGL o j i).map (τ.trans σ).toMonoidHom = rootPGL o j i := by
  suffices h : ∃ τ : PGL F o ≃* PGL F o, (τ = MulEquiv.refl _ ∨ τ = gammaPrime o) ∧
      ∀ i j : n, i ⋖ j → (rootPGL o i j).map (τ.trans σ).toMonoidHom = rootPGL o i j by
    obtain ⟨τ, hτ, hfix⟩ := h
    have hτU : (uPGL o).map τ.toMonoidHom = uPGL o ∧
        (uMinusPGL o).map τ.toMonoidHom = uMinusPGL o ∧
        (tPGL o).map τ.toMonoidHom = tPGL o := by
      rcases hτ with rfl | rfl
      · exact ⟨map_refl _, map_refl _, map_refl _⟩
      · exact ⟨map_gammaPrime_uPGL o, map_gammaPrime_uMinusPGL o, map_gammaPrime_tPGL o⟩
    have h1 : (uPGL o).map (τ.trans σ).toMonoidHom = uPGL o := by rw [map_trans, hτU.1, hU]
    have h2 : (uMinusPGL o).map (τ.trans σ).toMonoidHom = uMinusPGL o := by
      rw [map_trans, hτU.2.1, hU']
    have h3 : (tPGL o).map (τ.trans σ).toMonoidHom = tPGL o := by rw [map_trans, hτU.2.2, hT]
    exact ⟨τ, hτ, h1, h2, h3, fun i j hij =>
      ⟨hfix i j hij, map_rootPGL_swap_of_fix o _ h2 h3 hfix hij⟩⟩
  classical
  have hS := fun (i j : n) (h : i ⋖ j) => exists_map_rootPGL_of_covBy o σ hU hT h
  choose! K L hKL using hS
  set N := Fintype.card n with hN
  let at' : ℕ → n := fun a => if h : a < N then posIso n ⟨a, h⟩ else o
  have hat : ∀ a < N, rootPos (at' a) = a := fun a ha => by
    simp only [at', dite_eq_left ha]
    exact rootPos_posIso ha
  have hat' : ∀ i, at' (rootPos i) = i := fun i =>
    rootPos_injective (hat _ (rootPos_lt i))
  let f : ℕ → ℕ := fun a => rootPos (K (at' a) (at' (a + 1)))
  have hcov : ∀ a, a + 1 < N → at' a ⋖ at' (a + 1) := fun a ha =>
    covBy_iff_rootPos.2 (by rw [hat a (by omega), hat (a + 1) ha])
  have hL : ∀ a, a + 1 < N → rootPos (L (at' a) (at' (a + 1))) = f a + 1 := fun a ha =>
    (covBy_iff_rootPos.1 (hKL _ _ (hcov a ha)).1).symm
  have hKL' : ∀ i j, i ⋖ j → rootPos (K i j) = rootPos (at' (rootPos i)) →
      K i j = i ∧ L i j = j := by
    intro i j hij h
    rw [hat'] at h
    have hk := rootPos_injective h
    refine ⟨hk, rootPos_injective ?_⟩
    rw [← (covBy_iff_rootPos.1 (hKL i j hij).1), ← covBy_iff_rootPos.1 hij, hk]
  -- `f` maps `{0, …, N-2}` to itself
  have hf : ∀ a < N - 1, f a < N - 1 := by
    intro a ha
    have := hL a (by omega)
    have := rootPos_lt (L (at' a) (at' (a + 1)))
    omega
  -- `f` is injective
  have hinj : ∀ a < N - 1, ∀ b < N - 1, f a = f b → a = b := by
    intro a ha b hb hab
    have hK : K (at' a) (at' (a + 1)) = K (at' b) (at' (b + 1)) := rootPos_injective hab
    have hL' : L (at' a) (at' (a + 1)) = L (at' b) (at' (b + 1)) := by
      apply rootPos_injective
      rw [hL a (by omega), hL b (by omega)]
      exact congrArg (· + 1) hab
    have hmap : (rootPGL o (at' a) (at' (a + 1))).map σ.toMonoidHom =
        (rootPGL o (at' b) (at' (b + 1))).map σ.toMonoidHom := by
      rw [(hKL _ _ (hcov a (by omega))).2, (hKL _ _ (hcov b (by omega))).2, hK, hL']
    have := rootPGL_injective o (hcov b (by omega)).1.ne (hcov a (by omega)).1.ne
      (Subgroup.map_injective σ.injective hmap)
    rw [← hat a (by omega), ← hat b (by omega), this.1]
  -- `f` maps neighbours to neighbours
  have hadj : ∀ a, a + 1 < N - 1 → f (a + 1) = f a + 1 ∨ f a = f (a + 1) + 1 := by
    intro a ha
    by_contra hne
    push Not at hne
    have h1 := hKL _ _ (hcov a (by omega))
    have h2 := hKL _ _ (hcov (a + 1) (by omega))
    have hLa := hL a (by omega)
    have hLb := hL (a + 1) (by omega)
    have hc := commutes_rootPGL (F := F) o
      (i := K (at' a) (at' (a + 1))) (j := L (at' a) (at' (a + 1)))
      (k := K (at' (a + 1)) (at' (a + 1 + 1))) (l := L (at' (a + 1)) (at' (a + 1 + 1)))
      (fun h => hne.1 (by rw [← hLa, h]))
      (fun h => hne.2 (by
        have := congrArg rootPos h
        simp only [f] at hLb ⊢
        omega))
    rw [← h1.2, ← h2.2, commutes_map_iff] at hc
    exact not_commutes_rootPGL o (hcov a (by omega)).1.ne (hcov (a + 1) (by omega)).1.ne hc
  obtain hid | hrev := path_aut (N - 1) f hf hinj hadj
  · -- the identity
    refine ⟨MulEquiv.refl _, Or.inl rfl, fun i j hij => ?_⟩
    have hpij := covBy_iff_rootPos.1 hij
    have hjN := rootPos_lt j
    have hfa := hid (rootPos i) (by omega)
    have hj : at' (rootPos i + 1) = j := by rw [hpij, hat']
    simp only [f, hj, hat'] at hfa
    obtain ⟨hk, hl⟩ := hKL' i j hij (by rw [hfa, hat'])
    rw [map_trans, map_refl, (hKL i j hij).2, hk, hl]
  · -- the reversal
    refine ⟨gammaPrime o, Or.inr rfl, fun i j hij => ?_⟩
    have hpij := covBy_iff_rootPos.1 hij
    have hjN := rootPos_lt j
    have hri := rootPos_revPerm i
    have hrj := rootPos_revPerm j
    have hrev' : revPerm j ⋖ revPerm i := covBy_iff_rootPos.2 (by omega)
    have hfa := hrev (rootPos (revPerm j)) (by omega)
    have hj : at' (rootPos (revPerm j) + 1) = revPerm i := by
      rw [show rootPos (revPerm j) + 1 = rootPos (revPerm i) by omega, hat']
    simp only [f, hj, hat'] at hfa
    have hk : K (revPerm j) (revPerm i) = i :=
      rootPos_injective (by omega)
    have hl : L (revPerm j) (revPerm i) = j := by
      apply rootPos_injective
      rw [← covBy_iff_rootPos.1 (hKL _ _ hrev').1, hk, hpij]
    rw [map_trans, map_gammaPrime_rootPGL, (hKL _ _ hrev').2, hk, hl]

end Normalize

end Cited.Steinberg
