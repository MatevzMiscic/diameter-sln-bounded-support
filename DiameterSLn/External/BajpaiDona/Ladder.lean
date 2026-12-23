import DiameterSLn.External.BajpaiDona.Borel
import DiameterSLn.External.BajpaiDona.Varieties

/-!
# Bajpai–Dona, type A: a large torus part and `Γ ∩ V ≠ 1`

`k` is algebraically closed, `n` a finite linear order with `N = |n| ≥ 2`, `Γ ≤ SL_N(k)` finite
with `AdIrred Γ`, `q = qOf n Γ = |Γ|^(1/δ)`.

## SL versus GL (the bridge)

`Borel.lean` works in `GL n F`. Here `Γ` lives in `SL n k`, as D1 (`ncard_ptsIn_le_Cstar`)
requires. The bridge is `Matrix.SpecialLinearGroup.toGL`: `(toGL g).val = (g : Matrix)` holds by
`rfl`, so membership conditions on entries transfer verbatim; `B, U, T` of `SL_N` are
`upperSL = upperGL.comap toGL`, `unipSL`, `torusSL` (`mem_upperSL` etc. are `Iff.rfl`);
`card_inf_comap_toGL : |Γ ∩ X.comap toGL| = |Γ.map toGL ⊓ X|` (`toGL` injective). The hypotheses
coming from L7.6 and L8.2 are stated in `Borel.lean`'s GL form, for `Γ.map toGL`:
* `hu : ∃ u ∈ Γ, toGL u ∈ unipGL ∧ IsRegUnip (toGL u)`;
* `hsemi : ∀ b ∈ Γ.map toGL ⊓ upperGL, ∃ x ∈ Γ.map toGL ⊓ unipGL, ∃ t ∈ Γ.map toGL ⊓ diagGL,
  b = x * t` (the first conjunct of `exists_mem_unipGL_semidirect`, with `Γ.map toGL` in place
  of the conjugate there).

## Contents

* LP 8.5: `card_le_two_pow_coverExp_mul` (`ε_r = 2^(-coverExp r)`, `coverExp 0 = 0`,
  `coverExp (r+1) = (r+1)(coverExp r + 1)`, `coverExp_le : coverExp r ≤ 3 r!`).
* LP 8.6: `card_le_two_pow_mul_ncard_reg`: `|P| ≤ 2^(coverExp (N-1)) |P^reg|` for `P ≤ U`.
* L8.3: `qOf_pow_le_card_inf_torusSL`: `q^(N-1) ≤ C_* 2^(coverExp (N-1)) |Γ ∩ T|`, and
  `qOf_pow_le_cT_mul_card_inf_torusSL` with `cT N = C_*³ 2^(3 (N-1)!)` (§2.2).
* L8.4: `exists_mem_ne_one_eq_one_add_single`: under R4 (`c_T C_* < q`), some `v ∈ Γ`, `v ≠ 1`,
  is `1 + c E_(i₀ i₁)`, `c ≠ 0`, `i₀`/`i₁` the least/greatest index. Pieces: the commutator
  calculus `SupLev` (`SupLev.commutator`), the escape `exists_mem_inf_torusSL_quad_ne` (D1 on
  the quadric `ladderQuadVar`, `dim ≤ N - 2`, `deg ≤ 2N ≤ D_*`), the ladder `exists_ladder`.
-/

open Matrix BDH Cited.Steinberg MvPolynomial BDH.StarAux

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace Cited.BajpaiDona

/-! ### LP 8.5: the covering lemma with explicit `ε_r = 2^(-coverExp r)` -/

/-- `a_r = log₂ (1/ε_r)` of LP 8.5: `a_0 = 0`, `a_(r+1) = (r+1)(a_r + 1)`, i.e. `ε_1 = 1/2`,
`ε_(r+1) = (ε_r/2)^(r+1)`. -/
def coverExp : ℕ → ℕ
  | 0 => 0
  | r + 1 => (r + 1) * (coverExp r + 1)

theorem coverExp_succ (r : ℕ) : coverExp (r + 1) = (r + 1) * (coverExp r + 1) := rfl

theorem coverExp_add_one_le (r : ℕ) : coverExp r + 1 ≤ coverExp (r + 1) := by
  rw [coverExp_succ]; nlinarith

theorem coverExp_mono {r s : ℕ} (h : r ≤ s) : coverExp r ≤ coverExp s := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans ((Nat.le_succ _).trans (coverExp_add_one_le _))

/-- `a_r ≤ 3 r!` (`a_r / r! = Σ_(j<r) 1/j! < e`). -/
theorem coverExp_le (r : ℕ) : coverExp r ≤ 3 * r.factorial := by
  have key : ∀ m, coverExp (m + 2) + 2 ≤ 3 * (m + 2).factorial := by
    intro m
    induction m with
    | zero => simp [coverExp, Nat.factorial]
    | succ m ih =>
      rw [coverExp_succ, Nat.factorial_succ (m + 2)]
      nlinarith
  rcases r with _ | _ | r
  · simp [coverExp]
  · simp [coverExp]
  · exact (Nat.le_add_right _ 2).trans (key r)

/-- **LP 8.5**. If at most `r` subgroups of a finite group `A` do not cover `A`, the uncovered
part has at least `ε_r |A|` elements, `ε_r = 2^(-coverExp r)`. -/
theorem card_le_two_pow_coverExp_mul {A : Type*} [Group A] [Finite A] :
    ∀ (r : ℕ) (s : Finset (Subgroup A)), s.card ≤ r → (∃ x : A, ∀ H ∈ s, x ∉ H) →
      Nat.card A ≤ 2 ^ coverExp r * {x : A | ∀ H ∈ s, x ∉ H}.ncard := by
  classical
  intro r
  induction r with
  | zero =>
    intro s hs _
    rw [Nat.le_zero, Finset.card_eq_zero] at hs
    subst hs
    simp [coverExp, Set.ncard_univ]
  | succ r ih =>
    intro s hs hx
    set S : Set A := {x : A | ∀ H ∈ s, x ∉ H}
    set a := coverExp r
    have hfin : ∀ T : Set A, T.Finite := fun T => Set.toFinite T
    by_cases hsmall : ∃ H ∈ s, 2 ^ (a + 1) * Nat.card H ≤ Nat.card A
    · obtain ⟨H, hHs, hH⟩ := hsmall
      have hcard : (s.erase H).card ≤ r := by
        rw [Finset.card_erase_of_mem hHs]; omega
      obtain ⟨x, hx⟩ := hx
      have h1 := ih (s.erase H) hcard ⟨x, fun K hK => hx K (Finset.mem_of_mem_erase hK)⟩
      have hsub : {x : A | ∀ K ∈ s.erase H, x ∉ K} ⊆ S ∪ (H : Set A) := by
        intro y hy
        by_cases hyH : y ∈ H
        · exact Or.inr hyH
        · refine Or.inl fun K hK hyK => ?_
          by_cases hKH : K = H
          · exact hyH (hKH ▸ hyK)
          · exact hy K (Finset.mem_erase.2 ⟨hKH, hK⟩) hyK
      have h2 : {x : A | ∀ K ∈ s.erase H, x ∉ K}.ncard ≤ S.ncard + Nat.card H := by
        refine (Set.ncard_le_ncard hsub (hfin _)).trans ((Set.ncard_union_le _ _).trans ?_)
        exact le_of_eq (congrArg _ (Nat.card_coe_set_eq (H : Set A)).symm)
      have h3 : 2 ^ (a + 1) ≤ 2 ^ coverExp (r + 1) :=
        Nat.pow_le_pow_right (by norm_num) (coverExp_add_one_le r)
      have h4 : Nat.card A ≤ 2 ^ (a + 1) * S.ncard := by
        have : 2 * Nat.card A ≤ 2 ^ (a + 1) * S.ncard + Nat.card A := by
          calc 2 * Nat.card A ≤ 2 * (2 ^ a * {x : A | ∀ K ∈ s.erase H, x ∉ K}.ncard) := by
                gcongr
            _ ≤ 2 * (2 ^ a * (S.ncard + Nat.card H)) := by gcongr
            _ = 2 ^ (a + 1) * S.ncard + 2 ^ (a + 1) * Nat.card H := by ring
            _ ≤ _ := by gcongr
        omega
      exact h4.trans (Nat.mul_le_mul_right _ h3)
    · push Not at hsmall
      obtain ⟨x₀, hx₀⟩ := hx
      have hind : ∀ H ∈ s, H.index ≤ 2 ^ (a + 1) := by
        intro H hH
        have h1 := hsmall H hH
        have h2 := H.card_mul_index
        have hpos : 0 < Nat.card H := Nat.card_pos
        have : Nat.card H * H.index < Nat.card H * 2 ^ (a + 1) := by
          rw [h2, mul_comm]; exact h1
        exact (Nat.lt_of_mul_lt_mul_left this).le
      set K : Subgroup A := ⨅ H : s, (H : Subgroup A)
      have hKind : K.index ≤ 2 ^ coverExp (r + 1) := by
        refine (Subgroup.index_iInf_le _).trans ?_
        calc ∏ H : s, (H : Subgroup A).index ≤ ∏ _H : s, 2 ^ (a + 1) :=
              Finset.prod_le_prod fun H _ => hind H H.2
          _ = (2 ^ (a + 1)) ^ s.card := by rw [Finset.prod_const, Finset.card_univ,
                Fintype.card_coe]
          _ ≤ (2 ^ (a + 1)) ^ (r + 1) := Nat.pow_le_pow_right (by positivity) hs
          _ = 2 ^ coverExp (r + 1) := by rw [← pow_mul, coverExp_succ, mul_comm]
      have hKS : (fun y => x₀ * y) '' (K : Set A) ⊆ S := by
        rintro _ ⟨y, hy, rfl⟩ H hH hxy
        have hyH : y ∈ H := (Subgroup.mem_iInf.1 hy) ⟨H, hH⟩
        exact hx₀ H hH (by simpa using H.mul_mem hxy (H.inv_mem hyH))
      have hK : Nat.card K ≤ S.ncard := by
        have h := Set.ncard_le_ncard hKS (hfin _)
        rw [Set.ncard_image_of_injective _ (mul_right_injective x₀)] at h
        exact (Nat.card_coe_set_eq (K : Set A)).trans_le h
      calc Nat.card A = Nat.card K * K.index := K.card_mul_index.symm
        _ ≤ S.ncard * 2 ^ coverExp (r + 1) := Nat.mul_le_mul hK hKind
        _ = _ := mul_comm _ _

/-! ### `B`, `U`, `T` in `SL_N(k)` and the superdiagonal -/

section SLSub

variable {n : Type} [Fintype n] [DecidableEq n] [LinearOrder n] {k : Type} [Field k]

/-- `B ∩ SL_N`: the preimage of `upperGL` under `SpecialLinearGroup.toGL`. -/
def upperSL : Subgroup (SpecialLinearGroup n k) := upperGL.comap SpecialLinearGroup.toGL

/-- `U ∩ SL_N = U`. -/
def unipSL : Subgroup (SpecialLinearGroup n k) := unipGL.comap SpecialLinearGroup.toGL

/-- `T`: the diagonal matrices of determinant `1`. -/
def torusSL : Subgroup (SpecialLinearGroup n k) := diagGL.comap SpecialLinearGroup.toGL

theorem mem_upperSL {g : SpecialLinearGroup n k} :
    g ∈ upperSL ↔ SpecialLinearGroup.toGL g ∈ upperGL := Iff.rfl

theorem mem_unipSL {g : SpecialLinearGroup n k} :
    g ∈ unipSL ↔ SpecialLinearGroup.toGL g ∈ unipGL := Iff.rfl

theorem mem_torusSL {g : SpecialLinearGroup n k} :
    g ∈ torusSL ↔ SpecialLinearGroup.toGL g ∈ diagGL := Iff.rfl

/-- The bridge `SL → GL`: `(Γ ⊓ X.comap toGL).map toGL = Γ.map toGL ⊓ X`. -/
theorem map_inf_comap_toGL (Γ : Subgroup (SpecialLinearGroup n k)) (X : Subgroup (GL n k)) :
    (Γ ⊓ X.comap SpecialLinearGroup.toGL).map SpecialLinearGroup.toGL =
      Γ.map SpecialLinearGroup.toGL ⊓ X := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_inf, Subgroup.mem_comap]
  constructor
  · rintro ⟨g, ⟨hg, hgX⟩, rfl⟩
    exact ⟨⟨g, hg, rfl⟩, hgX⟩
  · rintro ⟨⟨g, hg, rfl⟩, hgX⟩
    exact ⟨g, ⟨hg, hgX⟩, rfl⟩

theorem card_inf_comap_toGL (Γ : Subgroup (SpecialLinearGroup n k)) (X : Subgroup (GL n k)) :
    Nat.card ↥(Γ ⊓ X.comap SpecialLinearGroup.toGL) =
      Nat.card ↥(Γ.map SpecialLinearGroup.toGL ⊓ X) := by
  rw [← map_inf_comap_toGL, Subgroup.card_map_of_injective SpecialLinearGroup.toGL_injective]

/-- For unitriangular `M`, `M'` and `a ⋖ b`: `(M M')_ab = M_ab + M'_ab`. -/
theorem superdiag_mul {M M' : Matrix n n k} (hM : ∀ i j, j < i → M i j = 0)
    (hM' : ∀ i j, j < i → M' i j = 0) (hMd : ∀ i, M i i = 1) (hMd' : ∀ i, M' i i = 1)
    {a b : n} (hab : a ⋖ b) : (M * M') a b = M a b + M' a b := by
  rw [mul_apply, Finset.sum_eq_add a b hab.lt.ne (fun c _ hc => ?_) (by simp) (by simp),
    hMd, hMd', one_mul, mul_one, add_comm]
  rcases lt_or_gt_of_ne hc.1 with h | h
  · rw [hM a c h, zero_mul]
  · have : b < c := lt_of_le_of_ne (not_lt.1 (hab.2 h)) (Ne.symm hc.2)
    rw [hM' c b this, mul_zero]

/-- The superdiagonal coordinate `x ↦ x_ab` (`a ⋖ b`) is a homomorphism on a subgroup of `U`. -/
def superdiagHom (P : Subgroup (SpecialLinearGroup n k)) (hP : P ≤ unipSL) {a b : n}
    (hab : a ⋖ b) : P →* Multiplicative k where
  toFun x := Multiplicative.ofAdd (((x : SpecialLinearGroup n k) : Matrix n n k) a b)
  map_one' := by simp [one_apply_ne hab.lt.ne]
  map_mul' x y := by
    have hx := mem_unipGL.1 (hP x.2)
    have hy := mem_unipGL.1 (hP y.2)
    rw [← ofAdd_add]
    congr 1
    exact superdiag_mul hx.1 hy.1 hx.2 hy.2 hab

theorem mem_ker_superdiagHom {P : Subgroup (SpecialLinearGroup n k)} (hP : P ≤ unipSL) {a b : n}
    (hab : a ⋖ b) (x : P) :
    x ∈ (superdiagHom P hP hab).ker ↔ ((x : SpecialLinearGroup n k) : Matrix n n k) a b = 0 := by
  rw [MonoidHom.mem_ker]
  exact ofAdd_eq_one

/-- There are at most `N - 1` superdiagonal positions. -/
theorem card_covBy_le :
    Nat.card {p : n × n // p.1 ⋖ p.2} ≤ Fintype.card n - 1 := by
  classical
  have hinj : Function.Injective
      (fun p : {p : n × n // p.1 ⋖ p.2} => (⟨flagIdx p.1.1, by
        have h1 := covBy_iff_flagIdx.1 p.2
        have h2 := flagIdx_lt_card p.1.2
        omega⟩ : Fin (Fintype.card n - 1))) := by
    rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨a', b'⟩, hab'⟩ h
    have ha : a = a' := flagIdx_injective (Fin.mk.inj_iff.1 h)
    subst ha
    have hb := (covBy_iff_flagIdx.1 hab).trans (covBy_iff_flagIdx.1 hab').symm
    have hb' : b = b' := flagIdx_injective hb
    subst hb'
    rfl
  simpa using Nat.card_le_card_of_injective _ hinj

/-- **LP 8.6**. Let `P ≤ U` be finite and contain an element with all superdiagonal entries nonzero.
Then the elements of `P` with all superdiagonal entries nonzero (the regular ones,
`isRegUnip_iff_of_mem_unipGL`) are at least `ε_(N-1) |P|`. -/
theorem card_le_two_pow_mul_ncard_reg (P : Subgroup (SpecialLinearGroup n k)) [Finite P]
    (hP : P ≤ unipSL) (hreg : ∃ x ∈ P, ∀ a b : n, a ⋖ b → (x : Matrix n n k) a b ≠ 0) :
    Nat.card P ≤ 2 ^ coverExp (Fintype.card n - 1) *
      {x : SpecialLinearGroup n k |
        x ∈ P ∧ ∀ a b : n, a ⋖ b → (x : Matrix n n k) a b ≠ 0}.ncard := by
  classical
  let f : {p : n × n // p.1 ⋖ p.2} → Subgroup P := fun p => (superdiagHom P hP p.2).ker
  let s : Finset (Subgroup P) := Finset.univ.image f
  have hs : s.card ≤ Fintype.card n - 1 :=
    Finset.card_image_le.trans ((Finset.card_univ).trans_le
      ((Fintype.card_eq_nat_card).trans_le card_covBy_le))
  have hmem : ∀ x : P, (∀ H ∈ s, x ∉ H) ↔
      ∀ a b : n, a ⋖ b → ((x : SpecialLinearGroup n k) : Matrix n n k) a b ≠ 0 := by
    intro x
    simp only [s, Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, f, mem_ker_superdiagHom]
    exact ⟨fun h a b hab => h ⟨(a, b), hab⟩, fun h p => h p.1.1 p.1.2 p.2⟩
  obtain ⟨x, hxP, hx⟩ := hreg
  have key := card_le_two_pow_coverExp_mul _ s hs ⟨⟨x, hxP⟩, (hmem _).2 hx⟩
  refine key.trans (Nat.mul_le_mul_left _ (le_of_eq ?_))
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, hmem]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨hy, hy'⟩
    exact ⟨⟨y, hy⟩, hy', rfl⟩

end SLSub

/-! ### L8.3: `|Γ ∩ T| ≥ q^(N-1) / c_T` -/

/-- Double counting: if `f` maps the finite set `S` into the finite set `Y` with fibres of size
`≤ m`, then `|S| ≤ m |Y|`. -/
theorem ncard_le_mul_ncard_of_fibre {α β : Type*} {f : α → β} {S : Set α} (hS : S.Finite)
    {Y : Set β} (hY : Y.Finite) (hfY : ∀ x ∈ S, f x ∈ Y) {m : ℕ}
    (hm : ∀ y ∈ Y, {x | x ∈ S ∧ f x = y}.ncard ≤ m) : S.ncard ≤ m * Y.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card S hS, Set.ncard_eq_toFinset_card Y hY]
  refine Finset.card_le_mul_card_image_of_maps_to (f := f) (fun x hx => ?_) m (fun y hy => ?_)
  · rw [Set.Finite.mem_toFinset] at hx ⊢; exact hfY x hx
  · rw [Set.Finite.mem_toFinset] at hy
    refine le_trans (le_of_eq ?_) (hm y hy)
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp

/-! The rest of the file works in `SL_N(k)`, `k` algebraically closed. `Borel.lean` works in
`GL n F`; the bridge is `SpecialLinearGroup.toGL`, with `(toGL g).val = g` by definition
(`Matrix.SpecialLinearGroup.coe_GL_coe_matrix`), `toGL` injective, and
`upperSL`, `unipSL`, `torusSL` the preimages of `upperGL`, `unipGL`, `diagGL`
(`card_inf_comap_toGL` transports the cardinalities). -/

section L83

variable {n : Type} [Fintype n] [DecidableEq n] [LinearOrder n] {k : Type} [Field k]

theorem toGL_conj (g u : SpecialLinearGroup n k) :
    SpecialLinearGroup.toGL (g * u * g⁻¹) =
      SpecialLinearGroup.toGL g * SpecialLinearGroup.toGL u * (SpecialLinearGroup.toGL g)⁻¹ := by
  rw [map_mul, map_mul, map_inv]

theorem sub_one_pow_card_eq_zero_of_mem_unipGL {u : GL n k} (hu : u ∈ unipGL) :
    (u.val - 1) ^ Fintype.card n = 0 := by
  ext i j
  rw [Matrix.zero_apply]
  exact (strictUpper_of_mem_unipGL hu).pow_apply_eq_zero _ i j
    (by have := flagIdx_lt_card j; omega)

/-- Conjugates of elements of `U` lie in the unipotent variety `𝒰 = {(g - 1)^N = 0}`. -/
theorem matPt_conj_mem_unipVar {u : SpecialLinearGroup n k} (hu : u ∈ unipSL)
    (g : SpecialLinearGroup n k) :
    matPt ((g * u * g⁻¹ : SpecialLinearGroup n k) : Matrix n n k) ∈
      unipVar n k (Fintype.card n) := by
  refine ⟨(g * u * g⁻¹).2, ?_⟩
  rw [toMat_matPt]
  have e : ((g * u * g⁻¹ : SpecialLinearGroup n k) : Matrix n n k) =
      (SpecialLinearGroup.toGL g * SpecialLinearGroup.toGL u *
        (SpecialLinearGroup.toGL g)⁻¹).val := by
    rw [← toGL_conj]; rfl
  rw [e, pow_conj_sub_one, sub_one_pow_card_eq_zero_of_mem_unipGL hu, mul_zero, zero_mul]

/-- The `Γ`-conjugates of a regular `u₀ ∈ Γ ∩ U` that lie in `U` are its `Γ ∩ B`-conjugates
(L8.1, unique flag): if `g u' g⁻¹ = g₀ u₀ g₀⁻¹` with `u₀, u' ∈ U`, `u₀` regular, then
`g₀⁻¹ g ∈ B`. -/
theorem toGL_inv_mul_mem_upperGL [Nonempty n] {g g₀ u u₀ : SpecialLinearGroup n k}
    (hu : u ∈ unipSL) (hu₀ : u₀ ∈ unipSL) (hreg : IsRegUnip (SpecialLinearGroup.toGL u₀))
    (e : g * u * g⁻¹ = g₀ * u₀ * g₀⁻¹) :
    SpecialLinearGroup.toGL (g₀⁻¹ * g) ∈ upperGL := by
  set h := g₀⁻¹ * g
  have hu' : u = g⁻¹ * (g₀ * u₀ * g₀⁻¹) * g := by rw [← e]; group
  have hconj : h⁻¹ * u₀ * h⁻¹⁻¹ = u := by rw [hu']; simp only [h]; group
  have := mem_upperGL_of_conj_eq hu₀ hreg hu (by rw [← toGL_conj, hconj])
  have := upperGL.inv_mem this
  rwa [← map_inv, inv_inv] at this

variable [IsAlgClosed k]

/-- **L8.3**, sharp form. Let `Γ ≤ SL_N(k)` be finite with `AdIrred Γ`, containing a regular
unipotent `u ∈ U`, and with `Γ ∩ B = (Γ ∩ U)(Γ ∩ T)` (in the form of
`exists_mem_unipGL_semidirect`, for `Γ.map toGL ≤ GL_N(k)`). Then `q^(N-1) ≤ C_* 2^(a_(N-1))
|Γ ∩ T|`.

*Proof* (double counting; replaces the class count and D3). Let `R` be the
regular elements of `P = Γ ∩ U`. The map `Γ × R → Γ ∩ 𝒰`, `(g, u') ↦ g u' g⁻¹` has fibres of
size `≤ |Γ ∩ B|` (`toGL_inv_mul_mem_upperGL`), so `|Γ| |R| ≤ |Γ ∩ B| |Γ ∩ 𝒰|`. Now
`|R| ≥ ε |P|` (LP 8.6), `|Γ ∩ B| = |P| |Γ ∩ T|`, `|Γ ∩ 𝒰| ≤ C_* q^(δ+1-N)` (D1) and
`|Γ| = q^δ`. -/
theorem qOf_pow_le_card_inf_torusSL (hn : 2 ≤ Fintype.card n)
    (Γ : Subgroup (SpecialLinearGroup n k)) [Finite Γ]
    (hΓ : AdIrred (Γ : Set (SpecialLinearGroup n k)))
    (hu : ∃ u ∈ Γ, SpecialLinearGroup.toGL u ∈ unipGL ∧
      IsRegUnip (SpecialLinearGroup.toGL u))
    (hsemi : ∀ b ∈ Γ.map SpecialLinearGroup.toGL ⊓ upperGL,
      ∃ x ∈ Γ.map SpecialLinearGroup.toGL ⊓ unipGL,
      ∃ t ∈ Γ.map SpecialLinearGroup.toGL ⊓ diagGL, b = x * t) :
    qOf n Γ ^ (Fintype.card n - 1) ≤
      ((Cstar (Fintype.card n) * 2 ^ coverExp (Fintype.card n - 1) : ℕ) : ℝ) *
        Nat.card ↥(Γ ⊓ torusSL) := by
  classical
  set N := Fintype.card n with hNdef
  have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨u, huΓ, huU, hureg⟩ := hu
  have hfinΓ : (Γ : Set (SpecialLinearGroup n k)).Finite := Set.toFinite _
  set R : Set (SpecialLinearGroup n k) :=
    {x | x ∈ Γ ⊓ unipSL ∧ ∀ a b : n, a ⋖ b → (x : Matrix n n k) a b ≠ 0} with hR
  -- LP 8.6
  have : Finite ↥(Γ ⊓ unipSL) :=
    Finite.of_injective _ (Subgroup.inclusion_injective (inf_le_left : Γ ⊓ unipSL ≤ Γ))
  have h1 : Nat.card ↥(Γ ⊓ unipSL) ≤ 2 ^ coverExp (N - 1) * R.ncard :=
    card_le_two_pow_mul_ncard_reg (Γ ⊓ unipSL) inf_le_right
      ⟨u, ⟨huΓ, huU⟩, (isRegUnip_iff_of_mem_unipGL huU).1 hureg⟩
  -- `|Γ ∩ B| = |Γ ∩ U| |Γ ∩ T|`
  have h2 : Nat.card ↥(Γ ⊓ upperSL) =
      Nat.card ↥(Γ ⊓ unipSL) * Nat.card ↥(Γ ⊓ torusSL) := by
    simp only [upperSL, unipSL, torusSL, card_inf_comap_toGL]
    exact card_inf_upperGL_eq _ hsemi
  -- double counting
  set Y := ptsIn k (Γ : Set (SpecialLinearGroup n k)) (unipVar n k N) with hY
  have hRΓ : R ⊆ Γ := fun x hx => hx.1.1
  have h3 : ((Γ : Set (SpecialLinearGroup n k)) ×ˢ R).ncard ≤
      Nat.card ↥(Γ ⊓ upperSL) * Y.ncard := by
    have hSfin : ((Γ : Set (SpecialLinearGroup n k)) ×ˢ R).Finite :=
      hfinΓ.prod (hfinΓ.subset hRΓ)
    have hYfin : Y.Finite := hfinΓ.subset fun g hg => (mem_ptsIn_self.1 hg).1
    have hmaps : ∀ p ∈ (Γ : Set (SpecialLinearGroup n k)) ×ˢ R, p.1 * p.2 * p.1⁻¹ ∈ Y := by
      rintro ⟨g, u'⟩ ⟨hg, hu'⟩
      have hg' : g ∈ Γ := hg
      have hu'' : u' ∈ R := hu'
      exact mem_ptsIn_self.2 ⟨Γ.mul_mem (Γ.mul_mem hg' hu''.1.1) (Γ.inv_mem hg'),
        matPt_conj_mem_unipVar hu''.1.2 _⟩
    refine ncard_le_mul_ncard_of_fibre (f := fun p => p.1 * p.2 * p.1⁻¹) hSfin hYfin hmaps
      (fun y _ => ?_)
    rcases Set.eq_empty_or_nonempty {p | p ∈ (Γ : Set (SpecialLinearGroup n k)) ×ˢ R ∧
        p.1 * p.2 * p.1⁻¹ = y} with h | ⟨⟨g₀, u₀⟩, ⟨hg₀, hu₀⟩, hf₀⟩
    · rw [h, Set.ncard_empty]; exact Nat.zero_le _
    have hreg₀ : IsRegUnip (SpecialLinearGroup.toGL u₀) :=
      (isRegUnip_iff_of_mem_unipGL hu₀.1.2).2 hu₀.2
    refine le_trans (Set.ncard_le_ncard_of_injOn (t := ((Γ ⊓ upperSL :
      Subgroup (SpecialLinearGroup n k)) : Set (SpecialLinearGroup n k)))
      (fun p => g₀⁻¹ * p.1) ?_ ?_ (hfinΓ.subset fun x hx => hx.1)) (Nat.card_coe_set_eq _).symm.le
    · rintro ⟨g, u'⟩ ⟨⟨hg, hu'⟩, hf⟩
      refine ⟨Γ.mul_mem (Γ.inv_mem hg₀) hg, ?_⟩
      exact toGL_inv_mul_mem_upperGL hu'.1.2 hu₀.1.2 hreg₀ (hf.trans hf₀.symm)
    · rintro ⟨g, u'⟩ ⟨_, hf⟩ ⟨g', u''⟩ ⟨_, hf'⟩ he
      simp only at he hf hf'
      have hg : g = g' := mul_left_cancel he
      subst hg
      have : u' = u'' := mul_left_cancel (mul_right_cancel (hf.trans hf'.symm))
      rw [this]
  rw [Set.ncard_prod] at h3
  -- D1 for `𝒰`
  have hN2 : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
  have hδ : slDim n = N ^ 2 - 1 := rfl
  have h4 := ncard_ptsIn_le_Cstar hn Γ hΓ (isZariskiClosed_unipVar N)
    (unipVar_subset_SLvar n k N) (d := slDim n + 1 - N) vdim_unipVar_le (by omega)
    (varietyDegree_unipVar_le_Dstar (by omega) le_rfl)
  rw [← hY] at h4
  -- combine
  set q := qOf n Γ
  have hq0 : 0 < q := by
    simp only [q, qOf]
    exact Real.rpow_pos_of_pos (by exact_mod_cast Nat.card_pos) _
  have hΓq : (Nat.card Γ : ℝ) = q ^ (N - 1) * q ^ (slDim n + 1 - N) := by
    rw [← pow_add, ← qOf_pow_slDim hn]
    congr 1
    omega
  have hΓR : (Γ : Set (SpecialLinearGroup n k)).ncard = Nat.card Γ := (Nat.card_coe_set_eq _).symm
  rw [hΓR] at h3
  set P := Nat.card ↥(Γ ⊓ unipSL)
  set T := Nat.card ↥(Γ ⊓ torusSL)
  have hP : (0 : ℝ) < P := by exact_mod_cast Nat.card_pos
  have hqd : 0 < q ^ (slDim n + 1 - N) := pow_pos hq0 _
  have h1' : (P : ℝ) ≤ 2 ^ coverExp (N - 1) * R.ncard := by exact_mod_cast h1
  have h3' : (Nat.card Γ : ℝ) * R.ncard ≤ (P * T : ℕ) * Y.ncard := by
    rw [← h2]; exact_mod_cast h3
  push_cast at h3' ⊢
  have key : (P : ℝ) * q ^ (slDim n + 1 - N) * q ^ (N - 1) ≤
      (P : ℝ) * q ^ (slDim n + 1 - N) * (Cstar N * 2 ^ coverExp (N - 1) * T) := by
    calc (P : ℝ) * q ^ (slDim n + 1 - N) * q ^ (N - 1) = P * Nat.card Γ := by
          rw [hΓq]; ring
      _ ≤ 2 ^ coverExp (N - 1) * R.ncard * Nat.card Γ := by gcongr
      _ = 2 ^ coverExp (N - 1) * (Nat.card Γ * R.ncard) := by ring
      _ ≤ 2 ^ coverExp (N - 1) * (P * T * Y.ncard) := by gcongr
      _ ≤ 2 ^ coverExp (N - 1) * (P * T * (Cstar N * q ^ (slDim n + 1 - N))) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left key (mul_pos hP hqd)

/-- `c_T = C_*³ 2^(3 (N-1)!)`. -/
def cT (N : ℕ) : ℕ := Cstar N ^ 3 * 2 ^ (3 * (N - 1).factorial)

theorem Cstar_mul_two_pow_le_cT {N : ℕ} (hN : 2 ≤ N) :
    Cstar N * 2 ^ coverExp (N - 1) ≤ cT N := by
  have h1 := one_le_Cstar hN
  have h3 : Cstar N ≤ Cstar N ^ 3 :=
    calc Cstar N = Cstar N * 1 * 1 := by ring
      _ ≤ Cstar N * Cstar N * Cstar N := by gcongr
      _ = _ := by ring
  exact Nat.mul_le_mul h3 (Nat.pow_le_pow_right (by norm_num) (coverExp_le _))

/-- **L8.3**, with the constant `c_T` of §2.2: `|Γ ∩ T| ≥ q^(N-1) / c_T`. -/
theorem qOf_pow_le_cT_mul_card_inf_torusSL (hn : 2 ≤ Fintype.card n)
    (Γ : Subgroup (SpecialLinearGroup n k)) [Finite Γ]
    (hΓ : AdIrred (Γ : Set (SpecialLinearGroup n k)))
    (hu : ∃ u ∈ Γ, SpecialLinearGroup.toGL u ∈ unipGL ∧
      IsRegUnip (SpecialLinearGroup.toGL u))
    (hsemi : ∀ b ∈ Γ.map SpecialLinearGroup.toGL ⊓ upperGL,
      ∃ x ∈ Γ.map SpecialLinearGroup.toGL ⊓ unipGL,
      ∃ t ∈ Γ.map SpecialLinearGroup.toGL ⊓ diagGL, b = x * t) :
    qOf n Γ ^ (Fintype.card n - 1) ≤ (cT (Fintype.card n) : ℝ) * Nat.card ↥(Γ ⊓ torusSL) :=
  (qOf_pow_le_card_inf_torusSL hn Γ hΓ hu hsemi).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Cstar_mul_two_pow_le_cT hn)
      (Nat.cast_nonneg _))

end L83

/-! ### L8.4: the commutator ladder, `Γ ∩ V ≠ 1` -/

section Lev

variable {n : Type} [Fintype n] [DecidableEq n] [LinearOrder n] {k : Type} [Field k]

/-- `M` vanishes below its `j`-th superdiagonal: `M_ab = 0` unless `pos b ≥ pos a + j`
(`pos = flagIdx`). For `M = v - 1`, `j ≥ 1`, this is `v ∈ U_j`. -/
def SupLev (j : ℕ) (M : Matrix n n k) : Prop := ∀ a b, flagIdx b < flagIdx a + j → M a b = 0

theorem SupLev.mono {j l : ℕ} {M : Matrix n n k} (h : SupLev j M) (hl : l ≤ j) : SupLev l M :=
  fun a b hab => h a b (by omega)

theorem SupLev.add {j : ℕ} {M M' : Matrix n n k} (h : SupLev j M) (h' : SupLev j M') :
    SupLev j (M + M') := fun a b hab => by rw [Matrix.add_apply, h a b hab, h' a b hab, add_zero]

theorem SupLev.sub {j : ℕ} {M M' : Matrix n n k} (h : SupLev j M) (h' : SupLev j M') :
    SupLev j (M - M') := fun a b hab => by rw [Matrix.sub_apply, h a b hab, h' a b hab, sub_zero]

theorem SupLev.mul {j l : ℕ} {M M' : Matrix n n k} (h : SupLev j M) (h' : SupLev l M') :
    SupLev (j + l) (M * M') := fun a b hab => by
  rw [mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : flagIdx c < flagIdx a + j
  · rw [h a c hc, zero_mul]
  · rw [h' c b (by omega), mul_zero]

/-- At distance exactly `j + l`, `(M M')_ab = M_ac M'_cb` with `pos c = pos a + j`. -/
theorem SupLev.mul_apply_eq {j l : ℕ} {M M' : Matrix n n k} (h : SupLev j M)
    (h' : SupLev l M') {a b c : n} (hb : flagIdx b = flagIdx a + j + l)
    (hc : flagIdx c = flagIdx a + j) : (M * M') a b = M a c * M' c b := by
  rw [mul_apply]
  refine Finset.sum_eq_single c (fun d _ hdc => ?_) (by simp)
  have : flagIdx d ≠ flagIdx c := fun e => hdc (flagIdx_injective e)
  by_cases hd : flagIdx d < flagIdx a + j
  · rw [h a d hd, zero_mul]
  · rw [h' d b (by omega), mul_zero]

theorem supLev_one_of_mem_unipGL {x : GL n k} (hx : x ∈ unipGL) : SupLev 1 (x.val - 1) :=
  fun a b hab => strictUpper_of_mem_unipGL hx a b (flagIdx_le_flagIdx_iff.1 (by omega))

/-- **The commutator step** (setup). If `x - 1 ∈ 𝔫_1`, `y - 1 ∈ 𝔫_j`, `x xi = 1`, `y yi = 1` and
`xi yi
- 1 ∈ 𝔫_1`, then `x y xi yi - 1 ∈ 𝔫_(j+1)`, and on the `(j+1)`-th superdiagonal it agrees with `XY -
YX` (`X = x - 1`, `Y = y - 1`). -/
theorem SupLev.commutator {j : ℕ} {x y xi yi : Matrix n n k} (hX : SupLev 1 (x - 1))
    (hY : SupLev j (y - 1)) (hxi : x * xi = 1) (hyi : y * yi = 1)
    (hW : SupLev 1 (xi * yi - 1)) :
    SupLev (j + 1) (x * y * xi * yi - 1) ∧ ∀ a b : n, flagIdx b = flagIdx a + j + 1 →
      (x * y * xi * yi - 1) a b = ((x - 1) * (y - 1) - (y - 1) * (x - 1)) a b := by
  set C := (x - 1) * (y - 1) - (y - 1) * (x - 1) with hCdef
  have hC : C = x * y - y * x := by rw [hCdef]; noncomm_ring
  have he : x * y * xi * yi - 1 = C + C * (xi * yi - 1) := by
    have : C * (xi * yi) = x * y * xi * yi - y * (x * xi) * yi := by
      rw [hC]; noncomm_ring
    rw [hxi, Matrix.mul_one, hyi] at this
    rw [mul_sub, Matrix.mul_one, ← this]; abel
  have hClev : SupLev (j + 1) C := by
    rw [hCdef]
    refine SupLev.sub ?_ ?_
    · have := hX.mul hY; rwa [add_comm] at this
    · exact hY.mul hX
  have hC2 : SupLev (j + 1 + 1) (C * (xi * yi - 1)) := hClev.mul hW
  rw [he]
  refine ⟨hClev.add (hC2.mono (by omega)), fun a b hab => ?_⟩
  rw [Matrix.add_apply, hC2 a b (by omega), add_zero]

end Lev

section L84

variable {n : Type} [Fintype n] [DecidableEq n] [LinearOrder n] {k : Type} [Field k]

theorem polyCX_sub_C_ne_zero {A B : k} (hAB : A ≠ 0 ∨ B ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    Polynomial.C A * Polynomial.X ^ m - Polynomial.C B ≠ 0 := by
  intro h
  have hm0 : m ≠ 0 := by omega
  have h0 : B = 0 := by
    simpa [Polynomial.coeff_C, hm0.symm] using congrArg (fun P => Polynomial.coeff P 0) h
  have hm' : A = 0 := by
    simpa [Polynomial.coeff_C, hm0] using congrArg (fun P => Polynomial.coeff P m) h
  rcases hAB with h | h
  · exact h hm'
  · exact h h0

variable [IsAlgClosed k]

/-- The quadric `{t ∈ T : A t_(p₀p₀) t_(p₃p₃) = B t_(p₁p₁) t_(p₂p₂)}` (the condition `c_i(t) = 0`,
L8.4 step 2, multiplied by `t_(p₁p₁) t_(p₃p₃)`). -/
def ladderQuadVar (A B : k) (p₀ p₁ p₂ p₃ : n) : Set (n × n → k) :=
  {x | x ∈ diagTorus n k ∧ A * x (p₀, p₀) * x (p₃, p₃) = B * x (p₁, p₁) * x (p₂, p₂)}

/-- The polynomial of the quadric. -/
noncomputable def ladderQuadPoly (A B : k) (p₀ p₁ p₂ p₃ : n) : MvPolynomial (n × n) k :=
  MvPolynomial.C A * MvPolynomial.X (p₀, p₀) * MvPolynomial.X (p₃, p₃) -
    MvPolynomial.C B * MvPolynomial.X (p₁, p₁) * MvPolynomial.X (p₂, p₂)

theorem ladderQuadVar_eq (A B : k) (p₀ p₁ p₂ p₃ : n) :
    ladderQuadVar A B p₀ p₁ p₂ p₃ = diagTorus n k ∩ zeroSet (ladderQuadPoly A B p₀ p₁ p₂ p₃) := by
  ext x
  simp only [ladderQuadVar, ladderQuadPoly, zeroSet, Set.mem_inter_iff, Set.mem_ofPred_eq,
    map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, sub_eq_zero]

theorem totalDegree_ladderQuadPoly_le (A B : k) (p₀ p₁ p₂ p₃ : n) :
    (ladderQuadPoly A B p₀ p₁ p₂ p₃).totalDegree ≤ 2 := by
  have hm : ∀ (c : k) (i j : n × n),
      (MvPolynomial.C c * MvPolynomial.X i * MvPolynomial.X j :
        MvPolynomial (n × n) k).totalDegree ≤ 2 := by
    intro c i j
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 := (MvPolynomial.totalDegree_mul (MvPolynomial.C c) (MvPolynomial.X i :
      MvPolynomial (n × n) k))
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X] at h1
    rw [MvPolynomial.totalDegree_X]
    omega
  exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (hm _ _ _) (hm _ _ _))

theorem isZariskiClosed_ladderQuadVar (A B : k) (p₀ p₁ p₂ p₃ : n) :
    IsZariskiClosed (ladderQuadVar A B p₀ p₁ p₂ p₃) := by
  rw [ladderQuadVar_eq]
  exact isZariskiClosed_inter (isZariskiClosed_blockGroup _ _) (isZariskiClosed_zeroSet _)

theorem varietyDegree_ladderQuadVar_le (hn : 2 ≤ Fintype.card n) (A B : k) (p₀ p₁ p₂ p₃ : n) :
    varietyDegree (ladderQuadVar A B p₀ p₁ p₂ p₃) ≤ Dstar (Fintype.card n) := by
  rw [ladderQuadVar_eq]
  refine (G2Aux.hypThm k (n × n) _ _ (isZariskiClosed_blockGroup _ _)).trans ?_
  have h1 := varietyDegree_torusVar_le (K := k) (n := n) (by omega) 1
  have h2 : (max 1 (ladderQuadPoly A B p₀ p₁ p₂ p₃).totalDegree : ℕ) ≤ 2 :=
    max_le (by norm_num) (totalDegree_ladderQuadPoly_le A B p₀ p₁ p₂ p₃)
  have h3 : Fintype.card n * 2 ≤ Dstar (Fintype.card n) := by
    refine le_trans ?_ (le_Dstar_of_le (m := 2) (by omega) hn)
    rw [max_eq_right (by norm_num)]
    gcongr
    exact Nat.le_self_pow (by positivity) 2
  calc varietyDegree (diagTorus n k) *
        ((max 1 (ladderQuadPoly A B p₀ p₁ p₂ p₃).totalDegree : ℕ) : ℕ∞)
      ≤ (Fintype.card n : ℕ∞) * (2 : ℕ) := by gcongr
    _ ≤ _ := by exact_mod_cast h3

/-- For `p₀ < p₁ ≤ p₂ < p₃` and `(A, B) ≠ (0, 0)` the quadric is a proper subset of `T`, so
`dim ≤ N - 2`. Witness: `t = diag(s, s⁻¹, 1, …)` at `p₀, p₁`, with `A s² ≠ B ≠ A s³`. -/
theorem vdim_ladderQuadVar_le {A B : k} (hAB : A ≠ 0 ∨ B ≠ 0) {p₀ p₁ p₂ p₃ : n}
    (h01 : p₀ < p₁) (h12 : p₁ ≤ p₂) (h23 : p₂ < p₃) :
    vdim (ladderQuadVar A B p₀ p₁ p₂ p₃) ≤
      ((Fintype.card n - 1 - 1 : ℕ) : WithBot ℕ∞) := by
  classical
  have : Nonempty n := ⟨p₀⟩
  set f2 := Polynomial.C A * Polynomial.X ^ 2 - Polynomial.C B
  set f3 := Polynomial.C A * Polynomial.X ^ 3 - Polynomial.C B
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset
    (insert (0 : k) (f2.roots.toFinset ∪ f3.roots.toFinset))
  simp only [Finset.mem_insert, Finset.mem_union, Multiset.mem_toFinset, not_or] at hs
  obtain ⟨hs0, hs2, hs3⟩ := hs
  have hf2 : A * s ^ 2 - B ≠ 0 := by
    intro h
    exact hs2 ((Polynomial.mem_roots (polyCX_sub_C_ne_zero hAB (by norm_num))).2
      (by simp [h]))
  have hf3 : A * s ^ 3 - B ≠ 0 := by
    intro h
    exact hs3 ((Polynomial.mem_roots (polyCX_sub_C_ne_zero hAB (by norm_num))).2
      (by simp [h]))
  let d : Matrix n n k :=
    diagonal fun i => (if i = p₀ then s else 1) * (if i = p₁ then s⁻¹ else 1)
  have hd : matPt d ∈ diagTorus n k := by
    refine ⟨?_, fun i j hij => ?_⟩
    · rw [mem_SLvar_iff, toMat_matPt, det_diagonal, Finset.prod_mul_distrib,
        Finset.prod_ite_eq', Finset.prod_ite_eq']
      simp [hs0]
    · rw [inv_one, Matrix.one_mul, Matrix.mul_one, toMat_matPt]
      exact diagonal_apply_ne _ hij
  have hne : ladderQuadVar A B p₀ p₁ p₂ p₃ ≠ diagTorus n k := by
    intro h
    rw [← h] at hd
    have h2 := hd.2
    have h10 : p₁ ≠ p₀ := h01.ne'
    have h30 : p₃ ≠ p₀ := (h01.trans_le h12 |>.trans h23).ne'
    have h31 : p₃ ≠ p₁ := (h12.trans_lt h23).ne'
    have h20 : p₂ ≠ p₀ := (h01.trans_le h12).ne'
    have h01' : p₀ ≠ p₁ := h01.ne
    simp only [matPt, d, diagonal_apply_eq, h10, h30, h31, h20, h01', ite_true, ite_false,
      mul_one, one_mul] at h2
    by_cases h21 : p₂ = p₁
    · simp only [h21, ite_true] at h2
      apply hf3
      field_simp at h2
      linear_combination h2
    · simp only [h21, ite_false, mul_one] at h2
      apply hf2
      field_simp at h2
      linear_combination h2
  have h1 : IsUnit (det (1 : Matrix n n k)) := by rw [det_one]; exact isUnit_one
  have hlt := vdim_lt_of_ssubset (isIrreducibleVariety_torusVar (K := k) (n := n) h1)
    (isZariskiClosed_ladderQuadVar A B p₀ p₁ p₂ p₃) (fun _ hx => hx.1) hne
  exact vdim_le_pred_of_lt hlt (vdim_torusVar (K := k) (n := n) h1).le

theorem matPt_mem_diagTorus {t : SpecialLinearGroup n k} (ht : t ∈ torusSL) :
    matPt (t : Matrix n n k) ∈ diagTorus n k := by
  refine ⟨t.2, fun i j hij => ?_⟩
  rw [inv_one, Matrix.one_mul, Matrix.mul_one, toMat_matPt]
  exact mem_diagGL.1 ht i j hij

/-- **Escape in `Γ ∩ T`**. If `q^(N-1) ≤ c |Γ ∩ T|` and `c C_* < q` (R4 for `c = c_T`), then for
`p₀ < p₁ ≤ p₂ < p₃` and `(A, B) ≠ (0, 0)` some `t ∈ Γ ∩ T` has `A t₀ t₃ ≠ B t₁ t₂`. -/
theorem exists_mem_inf_torusSL_quad_ne (hn : 2 ≤ Fintype.card n)
    (Γ : Subgroup (SpecialLinearGroup n k)) [Finite Γ]
    (hΓ : AdIrred (Γ : Set (SpecialLinearGroup n k))) {c : ℝ}
    (hT : qOf n Γ ^ (Fintype.card n - 1) ≤ c * Nat.card ↥(Γ ⊓ torusSL))
    (hq : c * Cstar (Fintype.card n) < qOf n Γ) {A B : k} (hAB : A ≠ 0 ∨ B ≠ 0)
    {p₀ p₁ p₂ p₃ : n} (h01 : p₀ < p₁) (h12 : p₁ ≤ p₂) (h23 : p₂ < p₃) :
    ∃ t ∈ Γ ⊓ torusSL, A * (t : Matrix n n k) p₀ p₀ * (t : Matrix n n k) p₃ p₃ ≠
      B * (t : Matrix n n k) p₁ p₁ * (t : Matrix n n k) p₂ p₂ := by
  by_contra hall
  push Not at hall
  set N := Fintype.card n
  set Z := ladderQuadVar A B p₀ p₁ p₂ p₃
  have hδ : N - 1 - 1 ≤ slDim n := by
    have : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
    have h' : slDim n = N ^ 2 - 1 := rfl
    omega
  have hD1 := ncard_ptsIn_le_Cstar hn Γ hΓ (isZariskiClosed_ladderQuadVar A B p₀ p₁ p₂ p₃)
    (fun _ hx => hx.1.1) (vdim_ladderQuadVar_le hAB h01 h12 h23) hδ
    (varietyDegree_ladderQuadVar_le hn A B p₀ p₁ p₂ p₃)
  have hsub : ((Γ ⊓ torusSL : Subgroup (SpecialLinearGroup n k)) : Set _) ⊆
      ptsIn k (Γ : Set (SpecialLinearGroup n k)) Z :=
    fun t ht => mem_ptsIn_self.2 ⟨ht.1, matPt_mem_diagTorus ht.2, hall t ht⟩
  have hfin : (ptsIn k (Γ : Set (SpecialLinearGroup n k)) Z).Finite :=
    (Set.toFinite (Γ : Set (SpecialLinearGroup n k))).subset fun g hg => (mem_ptsIn_self.1 hg).1
  have hcard : (Nat.card ↥(Γ ⊓ torusSL) : ℝ) ≤
      (ptsIn k (Γ : Set (SpecialLinearGroup n k)) Z).ncard := by
    have h := (Nat.card_coe_set_eq ((Γ ⊓ torusSL : Subgroup (SpecialLinearGroup n k)) :
      Set (SpecialLinearGroup n k))).trans_le (Set.ncard_le_ncard hsub hfin)
    exact_mod_cast h
  set q := qOf n Γ
  have hq0 : 0 < q := by
    simp only [q, qOf]
    exact Real.rpow_pos_of_pos (by exact_mod_cast Nat.card_pos) _
  have hc0 : 0 ≤ c := by
    by_contra h
    push Not at h
    have h0 : (0 : ℝ) ≤ Nat.card ↥(Γ ⊓ torusSL) := Nat.cast_nonneg _
    nlinarith [pow_pos hq0 (N - 1)]
  have hqN : q ^ (N - 1) = q * q ^ (N - 1 - 1) := by
    rw [← pow_succ']; congr 1; omega
  have : q * q ^ (N - 1 - 1) ≤ c * Cstar N * q ^ (N - 1 - 1) := by
    calc q * q ^ (N - 1 - 1) = q ^ (N - 1) := hqN.symm
      _ ≤ c * Nat.card ↥(Γ ⊓ torusSL) := hT
      _ ≤ c * (Cstar N * q ^ (N - 1 - 1)) := by gcongr; exact hcard.trans hD1
      _ = _ := by ring
  have := le_of_mul_le_mul_right this (pow_pos hq0 _)
  linarith

end L84

section Ladder

variable {n : Type} [Fintype n] [DecidableEq n] [LinearOrder n] {k : Type} [Field k]

theorem eq_diagonal_of_mem_torusSL {t : SpecialLinearGroup n k} (ht : t ∈ torusSL) :
    (t : Matrix n n k) = diagonal fun i => (t : Matrix n n k) i i := by
  ext i j
  by_cases h : i = j
  · subst h; rw [diagonal_apply_eq]
  · rw [diagonal_apply_ne _ h]; exact mem_diagGL.1 ht i j h

theorem diag_ne_zero_of_mem_torusSL {t : SpecialLinearGroup n k} (ht : t ∈ torusSL) (i : n) :
    (t : Matrix n n k) i i ≠ 0 :=
  diag_ne_zero_of_mem_upperGL (diagGL_le_upperGL ht) i

theorem inv_apply_diag_of_mem_torusSL {t : SpecialLinearGroup n k} (ht : t ∈ torusSL) (q : n) :
    ((t⁻¹ : SpecialLinearGroup n k) : Matrix n n k) q q = ((t : Matrix n n k) q q)⁻¹ := by
  have := congrFun (congrFun (mul_inv_coe t) q) q
  rw [eq_diagonal_of_mem_torusSL ht, diagonal_mul, one_apply_eq] at this
  exact eq_inv_of_mul_eq_one_right this

/-- `(t u t⁻¹)_pq = t_p u_pq t_q⁻¹` for diagonal `t`. -/
theorem diag_conj_apply {t : SpecialLinearGroup n k} (ht : t ∈ torusSL)
    (u : SpecialLinearGroup n k) (p q : n) :
    ((t * u * t⁻¹ : SpecialLinearGroup n k) : Matrix n n k) p q =
      (t : Matrix n n k) p p * (u : Matrix n n k) p q * ((t : Matrix n n k) q q)⁻¹ := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    eq_diagonal_of_mem_torusSL (torusSL.inv_mem ht), mul_diagonal,
    inv_apply_diag_of_mem_torusSL ht]
  conv_lhs => rw [eq_diagonal_of_mem_torusSL ht]
  rw [diagonal_mul, diagonal_apply_eq]

/-- **The ladder**. Let `u ∈ Γ ∩ U` have all superdiagonal entries nonzero, and suppose `Γ ∩ T`
escapes every quadric `A t₀ t₃ = B t₁ t₂` (`p₀ < p₁ ≤ p₂ < p₃`, `(A, B) ≠ 0`). Then for `1 ≤ j
≤ N - 1` there is `v ∈ Γ ∩ U_j` (`v - 1` vanishes below the `j`-th superdiagonal) with a
nonzero entry on the `j`-th superdiagonal. Step: `v_(j+1) = [t u t⁻¹, v_j]`. -/
theorem exists_ladder (hn : 2 ≤ Fintype.card n) (Γ : Subgroup (SpecialLinearGroup n k))
    {u : SpecialLinearGroup n k} (huΓ : u ∈ Γ) (huU : u ∈ unipSL)
    (hureg : ∀ a b : n, a ⋖ b → (u : Matrix n n k) a b ≠ 0)
    (hesc : ∀ {A B : k}, A ≠ 0 ∨ B ≠ 0 → ∀ {p₀ p₁ p₂ p₃ : n}, p₀ < p₁ → p₁ ≤ p₂ → p₂ < p₃ →
      ∃ t ∈ Γ ⊓ torusSL, A * (t : Matrix n n k) p₀ p₀ * (t : Matrix n n k) p₃ p₃ ≠
        B * (t : Matrix n n k) p₁ p₁ * (t : Matrix n n k) p₂ p₂) :
    ∀ j, 1 ≤ j → j ≤ Fintype.card n - 1 → ∃ v ∈ Γ ⊓ unipSL,
      SupLev j ((v : Matrix n n k) - 1) ∧
        ∃ a b : n, flagIdx b = flagIdx a + j ∧ ((v : Matrix n n k) - 1) a b ≠ 0 := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro _
    refine ⟨u, ⟨huΓ, huU⟩, supLev_one_of_mem_unipGL huU, ?_⟩
    obtain ⟨a, ha⟩ := exists_flagIdx_eq (n := n) (m := 0) (by omega)
    obtain ⟨b, hb⟩ := exists_flagIdx_eq (n := n) (m := 1) (by omega)
    have hab : a ⋖ b := covBy_iff_flagIdx.2 (by omega)
    refine ⟨a, b, by omega, ?_⟩
    rw [Matrix.sub_apply, one_apply_ne hab.lt.ne, sub_zero]
    exact hureg a b hab
  | succ j hj ih =>
    intro hjN
    obtain ⟨v, hv, hlev, a₀, b₀, hab₀, hne⟩ := ih (by omega)
    have hb₀ := flagIdx_lt_card b₀
    obtain ⟨m, hmN, hm⟩ : ∃ m, m + j + 1 < Fintype.card n ∧
        (m = flagIdx a₀ ∨ m + 1 = flagIdx a₀) := by
      by_cases h : flagIdx a₀ + j + 1 < Fintype.card n
      · exact ⟨_, h, Or.inl rfl⟩
      · exact ⟨flagIdx a₀ - 1, by omega, Or.inr (by omega)⟩
    obtain ⟨p₀, hp₀⟩ := exists_flagIdx_eq (n := n) (m := m) (by omega)
    obtain ⟨p₁, hp₁⟩ := exists_flagIdx_eq (n := n) (m := m + 1) (by omega)
    obtain ⟨p₂, hp₂⟩ := exists_flagIdx_eq (n := n) (m := m + j) (by omega)
    obtain ⟨p₃, hp₃⟩ := exists_flagIdx_eq (n := n) (m := m + j + 1) (by omega)
    have h01 : p₀ ⋖ p₁ := covBy_iff_flagIdx.2 (by omega)
    have h23 : p₂ ⋖ p₃ := covBy_iff_flagIdx.2 (by omega)
    have h12 : p₁ ≤ p₂ := flagIdx_le_flagIdx_iff.1 (by omega)
    have hY : ((v : Matrix n n k) - 1) p₀ p₂ ≠ 0 ∨ ((v : Matrix n n k) - 1) p₁ p₃ ≠ 0 := by
      rcases hm with h | h
      · left
        rw [flagIdx_injective (show flagIdx p₀ = flagIdx a₀ by omega),
          flagIdx_injective (show flagIdx p₂ = flagIdx b₀ by omega)]
        exact hne
      · right
        rw [flagIdx_injective (show flagIdx p₁ = flagIdx a₀ by omega),
          flagIdx_injective (show flagIdx p₃ = flagIdx b₀ by omega)]
        exact hne
    have hAB : (u : Matrix n n k) p₀ p₁ * ((v : Matrix n n k) - 1) p₁ p₃ ≠ 0 ∨
        ((v : Matrix n n k) - 1) p₀ p₂ * (u : Matrix n n k) p₂ p₃ ≠ 0 := by
      rcases hY with h | h
      · exact Or.inr (mul_ne_zero h (hureg _ _ h23))
      · exact Or.inl (mul_ne_zero (hureg _ _ h01) h)
    obtain ⟨t, ⟨htΓ, htT⟩, ht⟩ := hesc hAB h01.lt h12 h23.lt
    have hxΓ : t * u * t⁻¹ ∈ Γ := Γ.mul_mem (Γ.mul_mem htΓ huΓ) (Γ.inv_mem htΓ)
    have hxU : t * u * t⁻¹ ∈ unipSL := by
      rw [mem_unipSL, toGL_conj]
      exact conj_mem_unipGL (diagGL_le_upperGL htT) huU
    have hcoe : ((t * u * t⁻¹ * v * (t * u * t⁻¹)⁻¹ * v⁻¹ : SpecialLinearGroup n k) :
        Matrix n n k) = ((t * u * t⁻¹ : SpecialLinearGroup n k) : Matrix n n k) *
          (v : Matrix n n k) * (((t * u * t⁻¹)⁻¹ : SpecialLinearGroup n k) : Matrix n n k) *
          ((v⁻¹ : SpecialLinearGroup n k) : Matrix n n k) := by
      simp only [Matrix.SpecialLinearGroup.coe_mul]
    have hW : SupLev 1 ((((t * u * t⁻¹)⁻¹ : SpecialLinearGroup n k) : Matrix n n k) *
        ((v⁻¹ : SpecialLinearGroup n k) : Matrix n n k) - 1) := by
      rw [← Matrix.SpecialLinearGroup.coe_mul]
      exact supLev_one_of_mem_unipGL (unipSL.mul_mem (unipSL.inv_mem hxU) (unipSL.inv_mem hv.2))
    have hXlev : SupLev 1 (((t * u * t⁻¹ : SpecialLinearGroup n k) : Matrix n n k) - 1) :=
      supLev_one_of_mem_unipGL hxU
    obtain ⟨hlev', hentry⟩ := SupLev.commutator hXlev hlev (mul_inv_coe _)
      (mul_inv_coe _) hW
    refine ⟨t * u * t⁻¹ * v * (t * u * t⁻¹)⁻¹ * v⁻¹,
      ⟨Γ.mul_mem (Γ.mul_mem (Γ.mul_mem hxΓ hv.1) (Γ.inv_mem hxΓ)) (Γ.inv_mem hv.1),
        unipSL.mul_mem (unipSL.mul_mem (unipSL.mul_mem hxU hv.2) (unipSL.inv_mem hxU))
          (unipSL.inv_mem hv.2)⟩, by rw [hcoe]; exact hlev', p₀, p₃, by omega, ?_⟩
    have hX01 : (((t * u * t⁻¹ : SpecialLinearGroup n k) : Matrix n n k) - 1) p₀ p₁ =
        (t : Matrix n n k) p₀ p₀ * (u : Matrix n n k) p₀ p₁ * ((t : Matrix n n k) p₁ p₁)⁻¹ := by
      rw [Matrix.sub_apply, one_apply_ne h01.lt.ne, sub_zero, diag_conj_apply htT]
    have hX23 : (((t * u * t⁻¹ : SpecialLinearGroup n k) : Matrix n n k) - 1) p₂ p₃ =
        (t : Matrix n n k) p₂ p₂ * (u : Matrix n n k) p₂ p₃ * ((t : Matrix n n k) p₃ p₃)⁻¹ := by
      rw [Matrix.sub_apply, one_apply_ne h23.lt.ne, sub_zero, diag_conj_apply htT]
    rw [hcoe, hentry p₀ p₃ (by omega), Matrix.sub_apply,
      SupLev.mul_apply_eq hXlev hlev (c := p₁) (by omega) (by omega),
      SupLev.mul_apply_eq hlev hXlev (c := p₂) (by omega) (by omega), hX01, hX23]
    have ht1 := diag_ne_zero_of_mem_torusSL htT p₁
    have ht3 := diag_ne_zero_of_mem_torusSL htT p₃
    intro hc
    apply ht
    field_simp at hc
    linear_combination hc

/-- Positions `0` and `N - 1` are the least and the greatest index. -/
theorem eq_of_isBot_of_flagIdx_eq_zero {i₀ a : n} (hi₀ : IsBot i₀) (ha : flagIdx a = 0) :
    a = i₀ := by
  by_contra h
  have := flagIdx_lt_flagIdx (lt_of_le_of_ne (hi₀ a) (Ne.symm h))
  omega

theorem eq_of_isTop_of_flagIdx_eq {i₁ b : n} (hi₁ : IsTop i₁)
    (hb : flagIdx b = Fintype.card n - 1) : b = i₁ := by
  by_contra h
  have := flagIdx_lt_flagIdx (lt_of_le_of_ne (hi₁ b) h)
  have := flagIdx_lt_card i₁
  omega

variable [IsAlgClosed k]

/-- **L8.4** (commutator ladder). Under the hypotheses of L8.3 and R4 (`c_T C_* < q`), `Γ ∩ V ≠ 1`,
where `V = {1 + c E_(i₀ i₁)}` with `i₀` the least and `i₁` the greatest index. -/
theorem exists_mem_ne_one_eq_one_add_single (hn : 2 ≤ Fintype.card n)
    (Γ : Subgroup (SpecialLinearGroup n k)) [Finite Γ]
    (hΓ : AdIrred (Γ : Set (SpecialLinearGroup n k)))
    (hu : ∃ u ∈ Γ, SpecialLinearGroup.toGL u ∈ unipGL ∧
      IsRegUnip (SpecialLinearGroup.toGL u))
    (hsemi : ∀ b ∈ Γ.map SpecialLinearGroup.toGL ⊓ upperGL,
      ∃ x ∈ Γ.map SpecialLinearGroup.toGL ⊓ unipGL,
      ∃ t ∈ Γ.map SpecialLinearGroup.toGL ⊓ diagGL, b = x * t)
    (hq : (cT (Fintype.card n) : ℝ) * Cstar (Fintype.card n) < qOf n Γ)
    {i₀ i₁ : n} (hi₀ : IsBot i₀) (hi₁ : IsTop i₁) :
    ∃ v ∈ Γ, v ≠ 1 ∧ ∃ c : k, c ≠ 0 ∧ (v : Matrix n n k) = 1 + single i₀ i₁ c := by
  have : Nonempty n := ⟨i₀⟩
  have hT := qOf_pow_le_cT_mul_card_inf_torusSL hn Γ hΓ hu hsemi
  obtain ⟨u, huΓ, huU, hureg⟩ := hu
  obtain ⟨v, ⟨hvΓ, -⟩, hlev, a, b, hab, hne⟩ := exists_ladder hn Γ huΓ huU
    ((isRegUnip_iff_of_mem_unipGL huU).1 hureg)
    (fun {_ _} hAB {_ _ _ _} h01 h12 h23 =>
      exists_mem_inf_torusSL_quad_ne hn Γ hΓ hT hq hAB h01 h12 h23)
    (Fintype.card n - 1) (by omega) le_rfl
  have hb := flagIdx_lt_card b
  have ha : a = i₀ := eq_of_isBot_of_flagIdx_eq_zero hi₀ (by omega)
  have hb' : b = i₁ := eq_of_isTop_of_flagIdx_eq hi₁ (by omega)
  subst ha hb'
  refine ⟨v, hvΓ, fun h => hne (by simp [h]), _, hne, ?_⟩
  ext p r
  rw [Matrix.add_apply, single_apply]
  split_ifs with hpr
  · obtain ⟨rfl, rfl⟩ := hpr
    rw [Matrix.sub_apply]; ring
  · rw [add_zero, ← sub_eq_zero, ← Matrix.sub_apply]
    refine hlev p r ?_
    by_contra hge
    have hr := flagIdx_lt_card r
    exact hpr ⟨(eq_of_isBot_of_flagIdx_eq_zero hi₀ (by omega)).symm,
      (eq_of_isTop_of_flagIdx_eq hi₁ (by omega)).symm⟩

end Ladder

end Cited.BajpaiDona
