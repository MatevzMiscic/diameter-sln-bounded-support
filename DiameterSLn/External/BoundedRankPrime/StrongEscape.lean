import DiameterSLn.External.BoundedRankPrime.EscInters
import DiameterSLn.External.BoundedRankPrime.LinearSlices

/-!
# [BDH21] Proposition 3.2: escape via `G`-invariance

BDH.

## Proof

BDH's argument, organised around the core `C = ⋂_{g ∈ G} g · V` (the largest `G`-invariant subset
of `V`). For a list `l` write `X(l) = ⋂_{g ∈ 1 :: l} g · V`; then `C ⊆ X(l) ⊆ V`, and `X(l)` is
`G`-invariant iff `X(l) = C`. A component of `X(l)` is *bad* if it is not contained in `C`
(BDH's `X₁`; the good components make up BDH's `G`-invariant `X₂`).

* (`step`) Let all bad components of `X = X(l)` have dimension `≤ e`, and let some have dimension
  `e`. Then there are `a ∈ A`, `g ∈ 1 :: l` and a bad `e`-dimensional component `W` of `X` with
  `W ⊄ ag · V`. Otherwise `a⁻¹ ·` maps the finite set `B` of bad `e`-dimensional components of `X`
  injectively into itself for all `a ∈ A`, hence onto `B`; so `⋃ B` is `⟨A⟩ = G`-invariant and
  contained in `V`, hence in `C`, a contradiction. Adding `ag ∈ A^{k+1}` to `l` removes `W` and
  creates no new bad components of dimension `≥ e`.
* Iterating, the bad components of dimension `e` disappear after at most `|B| ≤ D^{d-e+1}` steps
  (Lemma 3.1, `sum_components_le`).
* (`outer`) Phases `e = d, d - 1, …, 0` use `∑_e D^{d-e+1} = escM d D` steps in all; at the end
  there are no bad components, so `X(l) = C`.

This is the proof of BDH with one simplification: BDH's sets `S` and `X̃` (the maximal
`G`-invariant union of top-dimensional components) are replaced by the fixed core `C`, which is
the same for all intersections `X(l)`. The bound is BDH's, and `V` proper is not needed.
-/

open scoped Pointwise

namespace BDH21

open BDH MvPolynomial

variable {L : Type} [Field L]

namespace StrongEscapeAux

variable {ι : Type}

/-! ### Linear maps as polynomial maps; translates -/

/-- A linear map of `𝔸^ι` as a polynomial map. -/
noncomputable def linPM [Fintype ι] [DecidableEq ι] (f : (ι → L) →ₗ[L] (ι → L)) :
    PolyMap L ι ι :=
  fun j => ∑ i, MvPolynomial.C (f (fun k => if i = k then 1 else 0) j) * X i

theorem linPM_eval [Fintype ι] [DecidableEq ι] (f : (ι → L) →ₗ[L] (ι → L)) (x : ι → L) :
    (linPM f).eval x = f x := by
  ext j
  conv_rhs => rw [LinearMap.pi_apply_eq_sum_univ f x]
  simp [PolyMap.eval, linPM, mul_comm]

theorem linPM_mdeg_le [Fintype ι] [DecidableEq ι] (f : (ι → L) →ₗ[L] (ι → L)) :
    (linPM f).mdeg ≤ 1 := by
  refine Finset.sup_le fun j _ => ?_
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  simp [totalDegree_C, totalDegree_X]

variable {G : Type} [Group G]

theorem rho_inv_apply (ρ : LinAct G ι L) (g : G) (x : ι → L) : ρ g⁻¹ (ρ g x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem rho_apply_inv (ρ : LinAct G ι L) (g : G) (x : ι → L) : ρ g (ρ g⁻¹ x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

theorem rho_bijective (ρ : LinAct G ι L) (g : G) : Function.Bijective (ρ g) :=
  ⟨fun x y h => by simpa [rho_inv_apply] using congrArg (ρ g⁻¹) h,
    fun y => ⟨ρ g⁻¹ y, rho_apply_inv ρ g y⟩⟩

theorem translate_mul (ρ : LinAct G ι L) (a b : G) (S : Set (ι → L)) :
    translate ρ (a * b) S = translate ρ a (translate ρ b S) := by
  simp only [translate, Set.image_image, map_mul, Module.End.mul_apply]

theorem translate_one (ρ : LinAct G ι L) (S : Set (ι → L)) : translate ρ 1 S = S := by
  simp [translate]

theorem translate_inv_translate (ρ : LinAct G ι L) (a : G) (S : Set (ι → L)) :
    translate ρ a⁻¹ (translate ρ a S) = S := by
  rw [← translate_mul, inv_mul_cancel, translate_one]

theorem translate_translate_inv (ρ : LinAct G ι L) (a : G) (S : Set (ι → L)) :
    translate ρ a (translate ρ a⁻¹ S) = S := by
  rw [← translate_mul, mul_inv_cancel, translate_one]

theorem translate_mono (ρ : LinAct G ι L) (a : G) {S T : Set (ι → L)} (h : S ⊆ T) :
    translate ρ a S ⊆ translate ρ a T :=
  Set.image_mono h

theorem translate_iInter {α : Sort*} (ρ : LinAct G ι L) (a : G) (S : α → Set (ι → L)) :
    translate ρ a (⋂ i, S i) = ⋂ i, translate ρ a (S i) :=
  Set.image_iInter (rho_bijective ρ a) S

theorem translate_eq_preimage [Fintype ι] [DecidableEq ι] (ρ : LinAct G ι L) (a : G)
    (S : Set (ι → L)) :
    translate ρ a S = {x | (linPM (ρ a⁻¹)).eval x ∈ S} := by
  ext x
  simp only [translate, Set.mem_image, Set.mem_ofPred_eq, linPM_eval]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [rho_inv_apply]
  · intro h
    exact ⟨_, h, rho_apply_inv ρ a x⟩

theorem isZariskiClosed_translate [Fintype ι] (ρ : LinAct G ι L) (a : G)
    {S : Set (ι → L)} (hS : IsZariskiClosed S) : IsZariskiClosed (translate ρ a S) := by
  classical
  rw [translate_eq_preimage]
  exact StarAux.isZariskiClosed_preimage _ hS

theorem image_linPM [Fintype ι] [DecidableEq ι] (ρ : LinAct G ι L) (a : G) (S : Set (ι → L)) :
    (linPM (ρ a)).eval '' S = translate ρ a S := by
  have : (linPM (ρ a)).eval = ρ a := funext (linPM_eval (ρ a))
  rw [this]
  rfl

theorem isIrreducibleVariety_translate [Fintype ι] (ρ : LinAct G ι L) (a : G) {W : Set (ι → L)}
    (hW : IsIrreducibleVariety W) : IsIrreducibleVariety (translate ρ a W) := by
  classical
  have h := isIrreducibleVariety_zcl_image hW (linPM (ρ a))
  rwa [image_linPM, StarAux.zcl_eq_of_closed (isZariskiClosed_translate ρ a hW.1)] at h

variable [IsAlgClosed L] [Fintype ι]

theorem vdim_translate_le (ρ : LinAct G ι L) (a : G) {S : Set (ι → L)}
    (hS : IsZariskiClosed S) : vdim (translate ρ a S) ≤ vdim S := by
  classical
  have h := vdim_zcl_image_le' hS (linPM (ρ a))
  rwa [image_linPM, StarAux.zcl_eq_of_closed (isZariskiClosed_translate ρ a hS)] at h

theorem vdim_translate (ρ : LinAct G ι L) (a : G) {S : Set (ι → L)}
    (hS : IsZariskiClosed S) : vdim (translate ρ a S) = vdim S := by
  refine le_antisymm (vdim_translate_le ρ a hS) ?_
  have h := vdim_translate_le ρ a⁻¹ (isZariskiClosed_translate ρ a hS)
  rwa [translate_inv_translate] at h

theorem varietyDegree_translate_le (hT : TextbookFacts) (ρ : LinAct G ι L) (a : G)
    {S : Set (ι → L)} (hS : IsZariskiClosed S) {d : ℕ} (hd : vdim S ≤ d) :
    varietyDegree (translate ρ a S) ≤ varietyDegree S := by
  classical
  have hcl := isZariskiClosed_translate ρ a hS
  have h := hT.2.2.2.2.1 L ι ι S (linPM (ρ a)) hS d
    (by rw [image_linPM, StarAux.zcl_eq_of_closed hcl]; exact (vdim_translate_le ρ a hS).trans hd)
  rw [image_linPM, StarAux.zcl_eq_of_closed hcl] at h
  have hm : max 1 (linPM (ρ a)).mdeg = 1 := max_eq_left (linPM_mdeg_le _)
  simpa [hm] using h

/-- A nonempty closed set has degree `≥ 1` (from `DegreeImageThm` for a constant map). -/
theorem one_le_varietyDegree (hT : TextbookFacts) {S : Set (ι → L)} (hS : IsZariskiClosed S)
    (hne : S.Nonempty) : 1 ≤ varietyDegree S := by
  have hImg : DegreeImageThm := hT.2.2.2.2.1
  let f : PolyMap L ι Empty := fun e => e.elim
  have himg : zcl (f.eval '' S) = Set.univ := by
    have : f.eval '' S = Set.univ := by
      obtain ⟨v, hv⟩ := hne
      exact Set.eq_univ_of_forall fun y => ⟨v, hv, Subsingleton.elim _ _⟩
    rw [this]
    exact StarAux.zcl_eq_of_closed isZariskiClosed_univ
  have hdim : vdim (Set.univ : Set (Empty → L)) ≤ (0 : ℕ) := by
    obtain ⟨m, hm, hm'⟩ :=
      exists_vdim_eq_nat (Set.univ_nonempty : (Set.univ : Set (Empty → L)).Nonempty)
    rw [hm']
    simp only [Fintype.card_eq_zero, nonpos_iff_eq_zero] at hm
    rw [hm]
  have h := hImg L ι Empty S f hS 0 (by rw [himg]; exact hdim)
  rw [himg, varietyDegree_univ, pow_zero, mul_one] at h
  exact h

/-! ### Intersections of translates, the core and bad components -/

variable (ρ : LinAct G ι L) (V : Set (ι → L))

/-- `X(l) = ⋂_{g ∈ 1 :: l} g · V`. -/
def Xl (l : List G) : Set (ι → L) := ⋂ g : {g : G // g ∈ (1 : G) :: l}, translate ρ g.1 V

/-- The core `⋂_{g ∈ G} g · V`, the largest `G`-invariant subset of `V`. -/
def core : Set (ι → L) := ⋂ g : G, translate ρ g V

/-- All bad components of `X` (those not contained in the core) have dimension `< j`. -/
def BadLt (X : Set (ι → L)) (j : ℕ) : Prop :=
  ∀ W, IsIrredComponent W X → ¬ W ⊆ core ρ V → vdim W < (j : WithBot ℕ∞)

/-- The bad components of `X` of dimension `e`. -/
def bad (X : Set (ι → L)) (e : ℕ) : Set (Set (ι → L)) :=
  {W | IsIrredComponent W X ∧ ¬ W ⊆ core ρ V ∧ vdim W = (e : WithBot ℕ∞)}

omit [Fintype ι] [IsAlgClosed L] in
theorem mem_Xl {l : List G} {x : ι → L} :
    x ∈ Xl ρ V l ↔ ∀ g ∈ (1 : G) :: l, x ∈ translate ρ g V := by
  simp only [Xl, Set.mem_iInter, Subtype.forall]

omit [Fintype ι] [IsAlgClosed L] in
theorem Xl_cons (b : G) (l : List G) :
    Xl ρ V (b :: l) = translate ρ b V ∩ Xl ρ V l := by
  ext x
  simp only [mem_Xl, Set.mem_inter_iff, List.mem_cons, forall_eq_or_imp]
  tauto

omit [Fintype ι] [IsAlgClosed L] in
theorem Xl_subset (l : List G) : Xl ρ V l ⊆ V := fun x hx => by
  have := (mem_Xl ρ V).1 hx 1 List.mem_cons_self
  rwa [translate_one] at this

omit [Fintype ι] [IsAlgClosed L] in
theorem core_subset_Xl (l : List G) : core ρ V ⊆ Xl ρ V l := fun _ hx =>
  (mem_Xl ρ V).2 fun g _ => Set.mem_iInter.1 hx g

omit [IsAlgClosed L] in
theorem isZariskiClosed_Xl {V : Set (ι → L)} (hV : IsZariskiClosed V) (l : List G) :
    IsZariskiClosed (Xl ρ V l) :=
  StarAux.isZariskiClosed_iInter' _ fun g => isZariskiClosed_translate ρ g.1 hV

omit [Fintype ι] [IsAlgClosed L] in
theorem translate_core (a : G) : translate ρ a (core ρ V) = core ρ V := by
  rw [core, translate_iInter]
  simp_rw [← translate_mul]
  exact (mul_left_surjective a).iInter_comp (fun h => translate ρ h V)

omit [Fintype ι] [IsAlgClosed L] in
theorem translate_Xl (a : G) (l : List G) :
    translate ρ a (Xl ρ V l) = ⋂ g : {g : G // g ∈ (1 : G) :: l}, translate ρ (a * g.1) V := by
  rw [Xl, translate_iInter]
  simp_rw [translate_mul]

theorem bad_finite {X : Set (ι → L)} (hX : IsZariskiClosed X) (e : ℕ) : (bad ρ V X e).Finite :=
  (finite_setOf_isIrredComponent hX).subset fun _ hW => hW.1

omit [IsAlgClosed L] in
/-- A bad component `W'` of `X` with all bad components of dimension `≤ e` contains no irreducible
`Z ⊊ W'` of dimension `≥ e`. -/
theorem eq_of_badLt {X : Set (ι → L)} {e : ℕ} (hInv : BadLt ρ V X (e + 1)) {W' Z : Set (ι → L)}
    (hW' : IsIrredComponent W' X) (hbad : ¬ W' ⊆ core ρ V) (hZ : IsIrreducibleVariety Z)
    (hZW : Z ⊆ W') (he : (e : WithBot ℕ∞) ≤ vdim Z) : Z = W' := by
  by_contra hne
  have hlt := vdim_lt_of_ssubset hW'.1 hZ.1 hZW hne
  have hlt2 := hInv W' hW' hbad
  obtain ⟨m, -, hm⟩ := exists_vdim_eq_nat (IsIrreducibleVariety.nonempty hW'.1)
  obtain ⟨m', -, hm'⟩ := exists_vdim_eq_nat (IsIrreducibleVariety.nonempty hZ)
  rw [hm, hm'] at hlt
  rw [hm] at hlt2
  rw [hm'] at he
  have h1 : e ≤ m' := by exact_mod_cast he
  have h2 : m' < m := by exact_mod_cast hlt
  have h3 : m < e + 1 := by exact_mod_cast hlt2
  omega

omit [IsAlgClosed L] in
/-- If no bad component has dimension `e`, then `BadLt (e + 1)` improves to `BadLt e`. -/
theorem badLt_of_not_nonempty {X : Set (ι → L)} {e : ℕ} (hInv : BadLt ρ V X (e + 1))
    (hne : ¬ (bad ρ V X e).Nonempty) : BadLt ρ V X e := by
  intro W hW hbad
  have h := hInv W hW hbad
  obtain ⟨m, -, hm⟩ := exists_vdim_eq_nat (IsIrreducibleVariety.nonempty hW.1)
  have hme : m ≠ e := fun h' => hne ⟨W, hW, hbad, by rw [hm, h']⟩
  rw [hm] at h ⊢
  have : m < e + 1 := by exact_mod_cast h
  exact_mod_cast (show m < e by omega)

/-- **Lemma 3.1 applied to `X(l)`.** At most `D^{d-e+1}` components of `X(l)` have dimension `e`
(in particular at most that many bad ones). -/
theorem ncard_bad_le (hT : TextbookFacts) {V : Set (ι → L)} (hV : IsZariskiClosed V) {d D : ℕ}
    (hD : 1 ≤ D) (hd : vdim V ≤ d) (hdeg : varietyDegree V ≤ D) (l : List G) {e : ℕ}
    (he : e ≤ d) : (bad ρ V (Xl ρ V l) e).ncard ≤ D ^ (d - e + 1) := by
  have hcl := isZariskiClosed_Xl ρ hV l
  set B := bad ρ V (Xl ρ V l) e with hBdef
  have hB := bad_finite ρ V hcl e
  have hZ : ∀ g : {g : G // g ∈ (1 : G) :: l}, IsZariskiClosed (translate ρ g.1 V) :=
    fun g => isZariskiClosed_translate ρ g.1 hV
  have hdZ : ∀ g : {g : G // g ∈ (1 : G) :: l}, vdim (translate ρ g.1 V) ≤ d :=
    fun g => (vdim_translate ρ g.1 hV).le.trans hd
  have hdegZ : ∀ g : {g : G // g ∈ (1 : G) :: l}, varietyDegree (translate ρ g.1 V) ≤ D :=
    fun g => (varietyDegree_translate_le hT ρ g.1 hV hd).trans hdeg
  have : Nonempty {g : G // g ∈ (1 : G) :: l} := ⟨⟨1, List.mem_cons_self⟩⟩
  have hsum := sum_components_le hT (fun g : {g : G // g ∈ (1 : G) :: l} => translate ρ g.1 V)
    hZ hD hdZ hdegZ
  change ∑ᶠ W ∈ {W | IsIrredComponent W (Xl ρ V l)}, _ ≤ _ at hsum
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_setOf_isIrredComponent hcl)] at hsum
  have hsub : hB.toFinset ⊆ (finite_setOf_isIrredComponent hcl).toFinset := by
    intro W hW
    simp only [Set.Finite.mem_toFinset] at hW ⊢
    exact hW.1
  have key : ((B.ncard * D ^ e : ℕ) : ℕ∞) ≤ ((D ^ (d + 1) : ℕ) : ℕ∞) := by
    calc ((B.ncard * D ^ e : ℕ) : ℕ∞) = ∑ _W ∈ hB.toFinset, (1 : ℕ∞) * (D : ℕ∞) ^ e := by
          rw [Finset.sum_const, Set.ncard_eq_toFinset_card B hB, nsmul_eq_mul, one_mul]
          push_cast
          rfl
      _ ≤ ∑ W ∈ hB.toFinset,
            varietyDegree W * (D : ℕ∞) ^ ((WithBot.unbotD 0 (vdim W)).toNat) := by
          refine Finset.sum_le_sum fun W hW => ?_
          rw [Set.Finite.mem_toFinset] at hW
          have h1 := one_le_varietyDegree hT hW.1.1.1 (IsIrreducibleVariety.nonempty hW.1.1)
          rw [hW.2.2]
          have : (WithBot.unbotD 0 ((e : ℕ) : WithBot ℕ∞)).toNat = e := rfl
          rw [this]
          gcongr
      _ ≤ ∑ W ∈ (finite_setOf_isIrredComponent hcl).toFinset,
            varietyDegree W * (D : ℕ∞) ^ ((WithBot.unbotD 0 (vdim W)).toNat) :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ _ := by
          refine hsum.trans ?_
          push_cast
          rfl
  have key' : B.ncard * D ^ e ≤ D ^ (d - e + 1) * D ^ e := by
    rw [← pow_add, show d - e + 1 + e = d + 1 by omega]
    exact_mod_cast key
  exact Nat.le_of_mul_le_mul_right key' (pow_pos (by omega) e)

/-- **One step** (BDH's choice of `a a_i`): a new translate `b · V`, `b ∈ A^{k+1}`, removes a bad
component of top dimension `e` and creates no bad component of dimension `≥ e`. -/
theorem step {V : Set (ι → L)} (hV : IsZariskiClosed V) {A : Set G} (hA1 : 1 ∈ A)
    (hgen : Subgroup.closure A = ⊤) {k e : ℕ} {l : List G} (hl : ∀ g ∈ l, g ∈ A ^ k)
    (hInv : BadLt ρ V (Xl ρ V l) (e + 1)) (hne : (bad ρ V (Xl ρ V l) e).Nonempty) :
    ∃ b ∈ A ^ (k + 1), BadLt ρ V (Xl ρ V (b :: l)) (e + 1) ∧
      bad ρ V (Xl ρ V (b :: l)) e ⊂ bad ρ V (Xl ρ V l) e := by
  set X := Xl ρ V l with hXdef
  have hX : IsZariskiClosed X := isZariskiClosed_Xl ρ hV l
  set B := bad ρ V X e with hBdef
  have hBfin := bad_finite ρ V hX e
  obtain ⟨a, ha, g, hg, W, hW, hWY⟩ :
      ∃ a ∈ A, ∃ g ∈ (1 : G) :: l, ∃ W ∈ B, ¬ W ⊆ translate ρ (a * g) V := by
    by_contra hcon
    push Not at hcon
    obtain ⟨W₀, hW₀⟩ := hne
    -- `a⁻¹ ·` maps `B` into `B` for `a ∈ A`
    have hmaps : ∀ a ∈ A, Set.MapsTo (translate ρ a⁻¹) B B := by
      intro a ha W hW
      have hsub : W ⊆ translate ρ a X := by
        rw [hXdef, translate_Xl]
        exact Set.subset_iInter fun g => hcon a ha g.1 g.2 W hW
      have hsub' : translate ρ a⁻¹ W ⊆ X := by
        have := translate_mono ρ a⁻¹ hsub
        rwa [translate_inv_translate] at this
      have hirr := isIrreducibleVariety_translate ρ a⁻¹ hW.1.1
      obtain ⟨W', hW', hsW'⟩ := exists_isIrredComponent_superset hirr hsub'
      have hvd : vdim (translate ρ a⁻¹ W) = e := (vdim_translate ρ a⁻¹ hW.1.1.1).trans hW.2.2
      have hbad' : ¬ W' ⊆ core ρ V := by
        intro hc
        apply hW.2.1
        have := translate_mono ρ a (hsW'.trans hc)
        rwa [translate_translate_inv, translate_core] at this
      have heq := eq_of_badLt ρ V hInv hW' hbad' hirr hsW' hvd.ge
      rw [heq] at hvd ⊢
      exact ⟨hW', hbad', hvd⟩
    have hbij : ∀ a ∈ A, Set.BijOn (translate ρ a⁻¹) B B := fun a ha =>
      (hBfin.injOn_iff_bijOn_of_mapsTo (hmaps a ha)).1
        (Set.image_injective.2 (rho_bijective ρ a⁻¹).1).injOn
    set U := ⋃₀ B with hUdef
    have hU : ∀ a ∈ A, translate ρ a⁻¹ U = U := by
      intro a ha
      rw [translate, Set.image_sUnion]
      conv_rhs => rw [hUdef, ← (hbij a ha).image_eq]
      rfl
    let H : Subgroup G :=
      { carrier := {g | translate ρ g U = U}
        one_mem' := translate_one ρ U
        mul_mem' := fun {x y} hx hy => by
          simp only [Set.mem_ofPred_eq] at hx hy ⊢
          rw [translate_mul, hy, hx]
        inv_mem' := fun {x} hx => by
          simp only [Set.mem_ofPred_eq] at hx ⊢
          conv_lhs => rw [← hx]
          exact translate_inv_translate ρ x U }
    have hAH : A ⊆ H := fun a ha => by
      have h := H.inv_mem (show a⁻¹ ∈ H from hU a ha)
      rwa [inv_inv] at h
    have hHtop : H = ⊤ := top_le_iff.1 (hgen ▸ (Subgroup.closure_le H).2 hAH)
    have hUV : U ⊆ V :=
      Set.sUnion_subset fun W hW => hW.1.2.1.trans (Xl_subset ρ V l)
    have hUcore : U ⊆ core ρ V := by
      intro x hx
      refine Set.mem_iInter.2 fun g => ?_
      have hg : translate ρ g U = U := (hHtop ▸ Subgroup.mem_top g : g ∈ H)
      rw [← hg] at hx
      exact translate_mono ρ g hUV hx
    exact hW₀.2.1 ((Set.subset_sUnion_of_mem hW₀).trans hUcore)
  have hg' : g ∈ A ^ k := by
    rcases List.mem_cons.1 hg with rfl | hg
    · exact Set.one_mem_pow hA1
    · exact hl g hg
  refine ⟨a * g, ?_, ?_⟩
  · rw [pow_succ']
    exact Set.mul_mem_mul ha hg'
  rw [Xl_cons, ← hXdef]
  set Y := translate ρ (a * g) V
  have hcomp : ∀ C', IsIrredComponent C' (Y ∩ X) → ¬ C' ⊆ core ρ V →
      ∃ W', IsIrredComponent W' X ∧ ¬ W' ⊆ core ρ V ∧ C' ⊆ W' := by
    intro C' hC' hbad
    obtain ⟨W', hW', hsub⟩ :=
      exists_isIrredComponent_superset hC'.1 (hC'.2.1.trans Set.inter_subset_right)
    exact ⟨W', hW', fun h => hbad (hsub.trans h), hsub⟩
  refine ⟨fun C' hC' hbad => ?_, ?_, fun hsup => ?_⟩
  · obtain ⟨W', hW', hbW', hsub⟩ := hcomp C' hC' hbad
    exact (vdim_mono hsub).trans_lt (hInv W' hW' hbW')
  · intro C' hC'
    obtain ⟨W', hW', hbW', hsub⟩ := hcomp C' hC'.1 hC'.2.1
    have := eq_of_badLt ρ V hInv hW' hbW' hC'.1.1 hsub hC'.2.2.ge
    subst this
    exact ⟨hW', hbW', hC'.2.2⟩
  · exact hWY ((hsup hW).1.2.1.trans Set.inter_subset_left)

/-- **One step**: the bad components of dimension `e` are removed with at most `c` new
translates if there are at most `c` of them. -/
theorem phase {V : Set (ι → L)} (hV : IsZariskiClosed V) {A : Set G} (hA1 : 1 ∈ A)
    (hgen : Subgroup.closure A = ⊤) (e c : ℕ) :
    ∀ (k : ℕ) (l : List G), (∀ g ∈ l, g ∈ A ^ k) → BadLt ρ V (Xl ρ V l) (e + 1) →
      (bad ρ V (Xl ρ V l) e).ncard ≤ c →
      ∃ l' : List G, (∀ g ∈ l', g ∈ A ^ (k + c)) ∧ l'.length ≤ l.length + c ∧
        BadLt ρ V (Xl ρ V l') e := by
  induction c with
  | zero =>
    intro k l hl hInv hc
    have hfin := bad_finite ρ V (isZariskiClosed_Xl ρ hV l) e
    have hemp : bad ρ V (Xl ρ V l) e = ∅ := (Set.ncard_eq_zero hfin).1 (Nat.le_zero.1 hc)
    refine ⟨l, by simpa using hl, by simp, badLt_of_not_nonempty ρ V hInv ?_⟩
    rw [hemp]
    exact Set.not_nonempty_empty
  | succ c ih =>
    intro k l hl hInv hc
    by_cases hne : (bad ρ V (Xl ρ V l) e).Nonempty
    · obtain ⟨b, hb, hInv', hss⟩ := step ρ hV hA1 hgen hl hInv hne
      have hfin := bad_finite ρ V (isZariskiClosed_Xl ρ hV l) e
      have hlt := Set.ncard_lt_ncard hss hfin
      have hl' : ∀ g ∈ b :: l, g ∈ A ^ (k + 1) := by
        intro g hg
        rcases List.mem_cons.1 hg with rfl | hg
        · exact hb
        · exact Set.pow_subset_pow_right hA1 (Nat.le_succ k) (hl g hg)
      obtain ⟨l', hl'A, hlen, hInv''⟩ := ih (k + 1) (b :: l) hl' hInv' (by omega)
      refine ⟨l', ?_, ?_, hInv''⟩
      · rw [show k + (c + 1) = k + 1 + c by omega]
        exact hl'A
      · simp only [List.length_cons] at hlen
        omega
    · exact ⟨l, fun g hg => Set.pow_subset_pow_right hA1 (by omega) (hl g hg), by omega,
        badLt_of_not_nonempty ρ V hInv hne⟩

/-- **All phases**: from `BadLt j` to `BadLt 0` with `∑_{e < j} D^{d-e+1}` new translates. -/
theorem outer (hT : TextbookFacts) {V : Set (ι → L)} (hV : IsZariskiClosed V) {A : Set G}
    (hA1 : 1 ∈ A) (hgen : Subgroup.closure A = ⊤) {d D : ℕ} (hD : 1 ≤ D) (hd : vdim V ≤ d)
    (hdeg : varietyDegree V ≤ D) (j : ℕ) :
    j ≤ d + 1 → ∀ (k : ℕ) (l : List G), (∀ g ∈ l, g ∈ A ^ k) → BadLt ρ V (Xl ρ V l) j →
      ∃ l' : List G, (∀ g ∈ l', g ∈ A ^ (k + ∑ e ∈ Finset.range j, D ^ (d - e + 1))) ∧
        l'.length ≤ l.length + ∑ e ∈ Finset.range j, D ^ (d - e + 1) ∧
        BadLt ρ V (Xl ρ V l') 0 := by
  induction j with
  | zero =>
    intro _ k l hl hInv
    exact ⟨l, by simpa using hl, by simp, hInv⟩
  | succ j ih =>
    intro hj k l hl hInv
    obtain ⟨l1, hl1A, hlen1, hInv1⟩ := phase ρ hV hA1 hgen j (D ^ (d - j + 1)) k l hl hInv
      (ncard_bad_le ρ hT hV hD hd hdeg l (by omega))
    obtain ⟨l', hl'A, hlen', hInv'⟩ := ih (by omega) (k + D ^ (d - j + 1)) l1 hl1A hInv1
    refine ⟨l', ?_, ?_, hInv'⟩
    · rw [Finset.sum_range_succ, show k + (∑ e ∈ Finset.range j, D ^ (d - e + 1) +
          D ^ (d - j + 1)) = k + D ^ (d - j + 1) + ∑ e ∈ Finset.range j, D ^ (d - e + 1) by
          omega]
      exact hl'A
    · rw [Finset.sum_range_succ]
      omega

end StrongEscapeAux

open StrongEscapeAux in
/-- **Proposition 3.2** (BDH). Let `G` act linearly on `𝔸^ι`, `1 ∈ A`, `⟨A⟩ = G`, and `V` closed of
dimension `≤ d` and degree `≤ D`. There are `a₀ = 1, a₁, …, a_m ∈ A^k`, `m = k = escM d D` (BDH
(3.2)), such that `⋂ aᵢ · V` is `G`-invariant. (Fewer translates are padded with `1`; `V` proper is
not needed.) -/
theorem exists_invariant_inter (hT : TextbookFacts) [IsAlgClosed L] {ι G : Type} [Fintype ι]
    [Group G] (ρ : LinAct G ι L) {A : Set G} (hA1 : 1 ∈ A) (hgen : Subgroup.closure A = ⊤)
    {V : Set (ι → L)} (hV : IsZariskiClosed V) {d D : ℕ} (hD : 1 ≤ D)
    (hd : vdim V ≤ d) (hdeg : varietyDegree V ≤ D) :
    ∃ a : Fin (escM d D + 1) → G, a 0 = 1 ∧ (∀ i, a i ∈ A ^ escM d D) ∧
      ∀ g : G, translate ρ g (⋂ i, translate ρ (a i) V) = ⋂ i, translate ρ (a i) V := by
  classical
  have hinit : BadLt ρ V (Xl ρ V []) (d + 1) := fun W hW _ =>
    ((vdim_mono (hW.2.1.trans (Xl_subset ρ V []))).trans hd).trans_lt
      (by exact_mod_cast Nat.lt_succ_self d)
  obtain ⟨l, hlA, hlen, hInv⟩ :=
    outer ρ hT hV hA1 hgen hD hd hdeg (d + 1) le_rfl 0 [] (by simp) hinit
  have hS : ∑ e ∈ Finset.range (d + 1), D ^ (d - e + 1) = escM d D := rfl
  rw [hS, zero_add] at hlA
  rw [hS] at hlen
  simp only [List.length_nil, zero_add] at hlen
  -- `X(l)` is the core
  have hcl := isZariskiClosed_Xl ρ hV l
  have hXc : Xl ρ V l = core ρ V := by
    refine Set.Subset.antisymm ?_ (core_subset_Xl ρ V l)
    rw [eq_sUnion_isIrredComponent hcl]
    refine Set.sUnion_subset fun W hW => ?_
    by_contra hb
    have h := hInv W hW hb
    obtain ⟨m, -, hm⟩ := exists_vdim_eq_nat (IsIrreducibleVariety.nonempty hW.1)
    rw [hm] at h
    have : m < 0 := by exact_mod_cast h
    omega
  have hmem : ∀ i : ℕ, ((1 : G) :: l).getD i 1 ∈ (1 : G) :: l := by
    intro i
    by_cases hi : i < ((1 : G) :: l).length
    · rw [List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem hi
    · rw [List.getD_eq_default _ _ (not_lt.1 hi)]
      exact List.mem_cons_self
  refine ⟨fun i => ((1 : G) :: l).getD i 1, by simp, fun i => ?_, fun g => ?_⟩
  · rcases List.mem_cons.1 (hmem i) with h | h
    · show ((1 : G) :: l).getD i 1 ∈ A ^ escM d D
      rw [h]
      exact Set.one_mem_pow hA1
    · exact hlA _ h
  · have hI : (⋂ i : Fin (escM d D + 1), translate ρ (((1 : G) :: l).getD i 1) V) =
        Xl ρ V l := by
      ext x
      simp only [Set.mem_iInter, mem_Xl]
      constructor
      · intro h g hg
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
        have hj' : j < escM d D + 1 := by
          simp only [List.length_cons] at hj
          omega
        have := h ⟨j, hj'⟩
        rwa [List.getD_eq_getElem _ _ hj] at this
      · intro h i
        exact h _ (hmem i)
    rw [hI, hXc, translate_core]

end BDH21
