import DiameterSLn.External.Halasi.Dickson

/-!
# Dickson's lemma for `SL_2(q)`, `q` even

> `F` finite of characteristic `2`, `T ⊆ F` with `1 ∈ T` and some `a ∈ T` with `a ∉ {0, 1}`
> (e.g. `T = A` an additive subgroup with `1 ∈ A`, `|A| ≥ 4`), `β ≠ 0`. Then
> `⟨E_12(t) (t ∈ T), E_21(β)⟩ = SL_2(F_2(T, β))`, the standard copy.

The hypothesis on `T` is sharp: for `T ⊆ {0, 1}` the group is dihedral. (Checked by computer for
`q = 8, 16, 32`, every additive `A ∋ 1`, every `β ≠ 0`: the group has order `|SL_2(F_2(A, β))|`
exactly when `|A| ≥ 4`.)

**Proof (elementary, no subgroup classification).** `G` is the group, `U = {c : E_12(c) ∈ G}`.

1. *Weyl elements* (`weyl`). If `E_12(u), E_21(l) ∈ H` (`H` any subgroup of `GL_2(F)`), `ul ≠ 0`,
   then `H` contains `w = !![0, bu; bl, bul]` with `b²ul = 1`. Indeed `g = E_21(l)E_12(u)` satisfies
   `g² = ul·g + 1`, so `⟨g⟩` consists of matrices `a + bg`; in characteristic `2` the only such
   matrix squaring to `1` is `1`, so squaring is injective, hence bijective, on the finite group
   `⟨g⟩`; the square root of `g` in `⟨g⟩` is `w`.
2. *Torus elements* (`diag_mem`). Two Weyl elements for `(u, l)` and `(u', l)` give
   `w'⁻¹ w = diag(μ, μ⁻¹) ∈ H` with `μ²u = u'`.
3. With `u = 1`, `l = β`: `U` is closed under multiplication (conjugate by `diag(μ, μ⁻¹)`), hence a
   subfield `K` (finite).
4. In the frame moved by `E_12(β⁻¹)` the group contains `E_12(1)`, `E_12(a)` and
   `E_21(β²) = E_12(β⁻¹)⁻¹ (E_21(β)E_12(1)E_21(β)) E_12(β⁻¹)`; step 2 there and in `G` gives
   the same `μ` (square roots are unique in characteristic `2`), and comparing yields
   `E_12(β⁻¹(1 - a⁻¹)) ∈ G`. As `a ∈ K ∖ {0, 1}`, `β ∈ K`. This is the only place where `a` is used.
5. `E_21(1) = w E_12(β⁻¹) w⁻¹` for the Weyl element of `(1, β)`; then `SL2Over_le` (Bruhat).
-/

open Matrix

namespace Cited.Halasi

namespace DicksonEven

open Dickson

variable {F : Type*} [Field F]

/-- The matrix `a + b·g` for `g = E_21(l) E_12(u) = !![1, u; l, 1 + ul]` (characteristic `2`). -/
def pf (u l a b : F) : Matrix (Fin 2) (Fin 2) F := !![a + b, b * u; b * l, a + b + b * u * l]

lemma E21_E12_val (u l : F) : (E21 l * E12 u).val = pf u l 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pf, E21, E12, mul_apply2]
  ring

lemma pf_mul_g (h2 : (2 : F) = 0) (u l a b : F) :
    pf u l a b * pf u l 0 1 = pf u l b (a + b * u * l) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pf, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first
    | ring1
    | linear_combination (b * u) * h2
    | linear_combination (b * l) * h2
    | linear_combination (b * u * l) * h2

lemma pf_sq_00 (u l a b : F) :
    (pf u l a b * pf u l a b) 0 0 = (a + b) ^ 2 + b ^ 2 * u * l := by
  simp [pf, Matrix.mul_apply, Fin.sum_univ_two]; ring

lemma pf_sq_01 (h2 : (2 : F) = 0) (u l a b : F) :
    (pf u l a b * pf u l a b) 0 1 = b ^ 2 * u ^ 2 * l := by
  simp [pf, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (b * u * (a + b)) * h2

/-- In characteristic `2`, `x² = y²` forces `x = y`. -/
lemma sq_inj (h2 : (2 : F) = 0) {x y : F} (h : x ^ 2 = y ^ 2) : x = y := by
  have : (x - y) ^ 2 = 0 := by linear_combination h + (y ^ 2 - x * y) * h2
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

variable [Finite F]

instance : Finite (GL2 F) := Finite.of_injective _ Units.val_injective

/-- **Weyl elements.** If `E_12(u), E_21(l) ∈ H` with `u, l ≠ 0`, then `H` contains
`!![0, bu; bl, bul]` for some `b` with `b²ul = 1`. -/
lemma weyl (h2 : (2 : F) = 0) (H : Subgroup (GL2 F)) {u l : F} (hu : u ≠ 0) (hl : l ≠ 0)
    (hxu : E12 u ∈ H) (hyl : E21 l ∈ H) :
    ∃ b : F, b ^ 2 * u * l = 1 ∧ ∃ w ∈ H, w.val = !![0, b * u; b * l, b * u * l] := by
  classical
  set g := E21 l * E12 u with hg
  have hgH : g ∈ H := H.mul_mem hyl hxu
  have hpow : ∀ n : ℕ, ∃ a b, (g ^ n).val = pf u l a b := by
    intro n
    induction n with
    | zero => exact ⟨1, 0, by ext i j; fin_cases i <;> fin_cases j <;> simp [pf]⟩
    | succ n ih =>
      obtain ⟨a, b, hab⟩ := ih
      refine ⟨b, a + b * u * l, ?_⟩
      rw [pow_succ, Units.val_mul, hab, hg, E21_E12_val, pf_mul_g h2]
  have hZ : ∀ h ∈ Subgroup.zpowers g, ∃ n : ℕ, g ^ n = h := by
    intro h hh
    exact (mem_powers_iff_mem_zpowers.2 hh)
  have hone : ∀ h ∈ Subgroup.zpowers g, h * h = 1 → h = 1 := by
    intro h hh hsq
    obtain ⟨n, rfl⟩ := hZ h hh
    obtain ⟨a, b, hab⟩ := hpow n
    have e01 := congrArg (fun m : GL2 F => m.val 0 1) hsq
    have e00 := congrArg (fun m : GL2 F => m.val 0 0) hsq
    simp only [Units.val_mul, hab, pf_sq_01 h2, pf_sq_00, Units.val_one] at e01 e00
    simp at e01 e00
    have hb : b = 0 := by
      rcases e01 with (h | h) | h
      · exact h
      · exact absurd h hu
      · exact absurd h hl
    subst hb
    have ha : a = 1 := sq_inj h2 (by simpa using e00)
    subst ha
    apply Units.ext
    rw [hab]; ext i j; fin_cases i <;> fin_cases j <;> simp [pf]
  set Z := Subgroup.zpowers g
  let f : Z → Z := fun h => h * h
  have hinj : Function.Injective f := by
    rintro ⟨h1, hh1⟩ ⟨h2', hh2⟩ he
    have he' : h1 * h1 = h2' * h2' := congrArg Subtype.val he
    obtain ⟨n1, rfl⟩ := hZ h1 hh1
    obtain ⟨n2, rfl⟩ := hZ h2' hh2
    have hc : Commute (g ^ n1) (g ^ n2) := Commute.pow_pow_self g n1 n2
    have hk : g ^ n1 * (g ^ n2)⁻¹ ∈ Z := Z.mul_mem hh1 (Z.inv_mem hh2)
    have := hone _ hk (by
      calc g ^ n1 * (g ^ n2)⁻¹ * (g ^ n1 * (g ^ n2)⁻¹)
          = (g ^ n1 * g ^ n1) * ((g ^ n2)⁻¹ * (g ^ n2)⁻¹) := by
            rw [mul_assoc, ← mul_assoc (g ^ n2)⁻¹, ← (hc.inv_right).eq]; group
        _ = 1 := by rw [he']; group)
    exact Subtype.ext (mul_inv_eq_one.1 this)
  obtain ⟨⟨h, hhZ⟩, hh⟩ := (Finite.injective_iff_surjective.1 hinj) ⟨g, Subgroup.mem_zpowers g⟩
  have hh' : h * h = g := congrArg Subtype.val hh
  obtain ⟨n, rfl⟩ := hZ h hhZ
  obtain ⟨a, b, hab⟩ := hpow n
  have e01 := congrArg (fun m : GL2 F => m.val 0 1) hh'
  have e00 := congrArg (fun m : GL2 F => m.val 0 0) hh'
  simp only [Units.val_mul, hab, pf_sq_01 h2, pf_sq_00] at e01 e00
  rw [hg, E21_E12_val] at e01 e00
  simp [pf] at e01 e00
  have hb : b ^ 2 * u * l = 1 := by
    have : u * (b ^ 2 * u * l - 1) = 0 := by linear_combination e01
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hu)
  have hab0 : a + b = 0 := by
    have : (a + b) ^ 2 = 0 := by linear_combination e00 - hb
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  refine ⟨b, hb, g ^ n, H.pow_mem hgH n, ?_⟩
  rw [hab]; ext i j; fin_cases i <;> fin_cases j <;> simp [pf, hab0]

omit [Finite F] in
lemma dg_E12 (μ : F) (hμ : μ ≠ 0) (c : F) : dg μ hμ * E12 c = E12 (μ ^ 2 * c) * dg μ hμ := by
  apply ext2 <;> simp [dg, E12, mul_apply2]
  field_simp

/-- **Torus elements.** From `E_12(u), E_12(u'), E_21(l) ∈ H` (all non-zero), `H` contains
`diag(μ, μ⁻¹)` with `μ² u = u'`. -/
lemma diag_mem (h2 : (2 : F) = 0) (H : Subgroup (GL2 F)) {u u' l : F} (hu : u ≠ 0)
    (hu' : u' ≠ 0) (hl : l ≠ 0) (hxu : E12 u ∈ H) (hxu' : E12 u' ∈ H) (hyl : E21 l ∈ H) :
    ∃ μ : F, ∃ hμ : μ ≠ 0, μ ^ 2 * u = u' ∧ dg μ hμ ∈ H := by
  obtain ⟨b, hb, w, hwH, hw⟩ := weyl h2 H hu hl hxu hyl
  obtain ⟨b', hb', w', hw'H, hw'⟩ := weyl h2 H hu' hl hxu' hyl
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  have hb'0 : b' ≠ 0 := by rintro rfl; simp at hb'
  have hμ : b * b' * u' * l ≠ 0 := by simp [hb0, hb'0, hu', hl]
  refine ⟨b * b' * u' * l, hμ,
    by linear_combination (u' * (b' ^ 2 * u' * l)) * hb + u' * hb', ?_⟩
  have hww : w = w' * dg _ hμ := by
    apply ext2 <;> simp [mul_apply2, hw, hw', dg] <;> field_simp
    · linear_combination hb
    · linear_combination (-1 : F) * hb'
    · linear_combination hb
  have : dg _ hμ = w'⁻¹ * w := by rw [hww, inv_mul_cancel_left]
  rw [this]; exact H.mul_mem (H.inv_mem hw'H) hwH

omit [Finite F] in
lemma SL2Over_mono {K K' : Subfield F} (h : K ≤ K') : SL2Over K ≤ SL2Over K' :=
  fun _ hg => ⟨hg.1, fun i j => h (hg.2 i j)⟩

end DicksonEven

open Dickson DicksonEven

variable {F : Type*} [Field F] [Finite F]

/-- **Dickson's lemma, characteristic `2`, in the form consumed by Lemma 10.3(even) and
Prop 10.5.** Let `F` be a finite field of characteristic `2`, `T ⊆ F` with `1 ∈ T` and some
`a ∈ T ∖ {0, 1}`, and `β ≠ 0`. Then `⟨E_12(t) (t ∈ T), E_21(β)⟩` is the standard copy of
`SL_2(F_2(T, β))` in `GL_2(F)`. -/
theorem dicksonEven_rootPair (h2 : (2 : F) = 0) (T : Set F) (h1T : (1 : F) ∈ T)
    (hT : ∃ a ∈ T, a ≠ 0 ∧ a ≠ 1) (β : F) (hβ : β ≠ 0) :
    Subgroup.closure (insert (E21 β) (E12 '' T)) = SL2Over (Subfield.closure (insert β T)) := by
  classical
  let _ := Fintype.ofFinite F
  set G := Subgroup.closure (insert (E21 β) (E12 '' T)) with hGdef
  have hyβ : E21 β ∈ G := Subgroup.subset_closure (Set.mem_insert _ _)
  have hTG : ∀ t ∈ T, E12 t ∈ G :=
    fun t ht => Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨t, ht, rfl⟩)
  have h1G : E12 1 ∈ G := hTG 1 h1T
  have hadd : ∀ u v, E12 u ∈ G → E12 v ∈ G → E12 (u + v) ∈ G :=
    fun u v hu hv => by rw [E12_add]; exact G.mul_mem hu hv
  have hneg : ∀ u, E12 u ∈ G → E12 (-u) ∈ G :=
    fun u hu => by rw [E12_neg]; exact G.inv_mem hu
  have hzero : E12 (0 : F) ∈ G := by rw [E12_zero]; exact G.one_mem
  -- Step 3: the root set is closed under multiplication.
  have hmul : ∀ c d, E12 c ∈ G → E12 d ∈ G → E12 (c * d) ∈ G := by
    intro c d hc hd
    by_cases hd0 : d = 0
    · rw [hd0, mul_zero]; exact hzero
    obtain ⟨μ, hμ, hμd, hmem⟩ := diag_mem h2 G one_ne_zero hd0 hβ h1G hd hyβ
    have : E12 (c * d) = dg μ hμ * E12 c * (dg μ hμ)⁻¹ := by
      rw [dg_E12, mul_inv_cancel_right, ← hμd]; ring_nf
    rw [this]; exact G.mul_mem (G.mul_mem hmem hc) (G.inv_mem hmem)
  have hpow : ∀ f, E12 f ∈ G → ∀ k : ℕ, E12 (f ^ (k + 1)) ∈ G := by
    intro f hf k
    induction k with
    | zero => simpa using hf
    | succ k ih => rw [pow_succ]; exact hmul _ _ ih hf
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq3 : 3 ≤ Fintype.card F := by
    obtain ⟨a, -, ha0, ha1⟩ := hT
    by_contra hlt
    have hc2 : Fintype.card F = 2 := by omega
    have : (Finset.univ : Finset F) = {0, 1} :=
      (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_univ, hc2, Finset.card_pair zero_ne_one])).symm
    have hmem := Finset.mem_univ a
    rw [this] at hmem
    simp [ha0, ha1] at hmem
  let K : Subfield F :=
    { carrier := {c | E12 c ∈ G}
      mul_mem' := fun {a b} ha hb => hmul a b ha hb
      one_mem' := h1G
      add_mem' := fun {a b} ha hb => hadd a b ha hb
      zero_mem' := hzero
      neg_mem' := fun {a} ha => hneg a ha
      inv_mem' := fun a ha => by
        by_cases h0 : a = 0
        · simp only [Set.mem_ofPred_eq, h0, _root_.inv_zero]; exact hzero
        · have := hpow a ha (Fintype.card F - 3)
          have hinv : a ^ (Fintype.card F - 2) = a⁻¹ := by
            refine eq_inv_of_mul_eq_one_left ?_
            rw [← pow_succ, show Fintype.card F - 2 + 1 = Fintype.card F - 1 by omega]
            exact FiniteField.pow_card_sub_one_eq_one a h0
          rwa [show Fintype.card F - 3 + 1 = Fintype.card F - 2 by omega, hinv] at this }
  have hmemK : ∀ c, c ∈ K ↔ E12 c ∈ G := fun c => Iff.rfl
  -- Step 4: `β ∈ K`.
  obtain ⟨a, haT, ha0, ha1⟩ := hT
  set p := β⁻¹ with hp
  let H' := G.comap (MulAut.conj (E12 p)⁻¹).toMonoidHom
  have hH' : ∀ x, x ∈ H' ↔ (E12 p)⁻¹ * x * E12 p ∈ G := by
    intro x; simp [H']
  have hxH' : ∀ c, E12 c ∈ G → E12 c ∈ H' := by
    intro c hc
    rw [hH', ← E12_neg, ← E12_add, ← E12_add, show -p + c + p = c by ring]; exact hc
  have hyH' : E21 (β ^ 2) ∈ H' := by
    rw [hH']
    have : (E12 p)⁻¹ * E21 (β ^ 2) * E12 p = E21 β * E12 1 * E21 β := by
      rw [← E12_neg]
      apply ext2 <;> simp [E12, E21, mul_apply2, hp] <;> (try field_simp) <;>
        first
        | ring1
        | linear_combination h2
        | linear_combination -h2
        | linear_combination β * h2
        | linear_combination β ^ 2 * h2
        | linear_combination β ^ 3 * h2
        | linear_combination (-β ^ 2) * h2
        | linear_combination (-β) * h2
    rw [this]; exact G.mul_mem (G.mul_mem hyβ h1G) hyβ
  obtain ⟨μ, hμ, hμa, hmemH'⟩ :=
    diag_mem h2 H' one_ne_zero ha0 (pow_ne_zero 2 hβ) (hxH' 1 h1G) (hxH' a (hTG a haT)) hyH'
  obtain ⟨μ', hμ', hμ'a, hmemG⟩ := diag_mem h2 G one_ne_zero ha0 hβ h1G (hTG a haT) hyβ
  have hμμ : μ = μ' := sq_inj h2 (by rw [← mul_one (μ ^ 2), hμa, ← hμ'a, mul_one])
  subst hμμ
  have hcomb : E12 (p - p / μ ^ 2) = (dg μ hμ)⁻¹ * ((E12 p)⁻¹ * dg μ hμ * E12 p) := by
    refine eq_inv_mul_of_mul_eq ?_
    rw [← E12_neg]
    apply ext2 <;> simp [E12, dg, mul_apply2]
    field_simp
    ring
  have hpK : p - p / μ ^ 2 ∈ K := by
    rw [hmemK, hcomb]; exact G.mul_mem (G.inv_mem hmemG) ((hH' _).1 hmemH')
  have haK : a ∈ K := hTG a haT
  have hμ2 : μ ^ 2 = a := by simpa using hμa
  have h1a : 1 - a⁻¹ ≠ 0 := by
    intro h; apply ha1; exact inv_eq_one.1 (by linear_combination -h)
  have hpK' : p ∈ K := by
    have : p = (p - p / μ ^ 2) / (1 - a⁻¹) := by rw [hμ2]; field_simp
    rw [this]; exact K.div_mem hpK (K.sub_mem K.one_mem (K.inv_mem haK))
  have hβK : β ∈ K := by
    have := K.inv_mem hpK'; rwa [hp, inv_inv] at this
  -- Step 5: `E_21(1) ∈ G`, then Bruhat.
  obtain ⟨b, hb, w, hwG, hw⟩ := weyl h2 G one_ne_zero hβ h1G hyβ
  have h21 : E21 1 ∈ G := by
    have : w * E12 p = E21 (β * p) * w := by
      apply ext2 <;> simp [E12, E21, mul_apply2, hw]
      ring
    rw [show β * p = 1 by rw [hp, mul_inv_cancel₀ hβ]] at this
    rw [eq_mul_inv_of_mul_eq this.symm]
    exact G.mul_mem (G.mul_mem hwG hpK') (G.inv_mem hwG)
  have hcl : Subfield.closure (insert β T) ≤ K := by
    rw [Subfield.closure_le]
    rintro x (rfl | hx)
    · exact hβK
    · exact hTG x hx
  have hup : G ≤ SL2Over (Subfield.closure (insert β T)) := by
    rw [hGdef, Subgroup.closure_le]
    rintro x (rfl | ⟨t, ht, rfl⟩)
    · exact E21_mem_SL2Over (Subfield.subset_closure (Set.mem_insert _ _))
    · exact E12_mem_SL2Over.2 (Subfield.subset_closure (Set.mem_insert_of_mem _ ht))
  exact le_antisymm hup ((SL2Over_mono hcl).trans (SL2Over_le G K h21 (fun c hc => hc)))

/-- The form with an additive seed: `A` an additive subgroup with `1 ∈ A` and `|A| ≥ 4`. -/
theorem dicksonEven_addSubgroup (h2 : (2 : F) = 0) (A : AddSubgroup F) (h1A : (1 : F) ∈ A)
    (hA : 4 ≤ Nat.card A) (β : F) (hβ : β ≠ 0) :
    Subgroup.closure (insert (E21 β) (E12 '' (A : Set F))) =
      SL2Over (Subfield.closure (insert β (A : Set F))) := by
  refine dicksonEven_rootPair h2 _ h1A ?_ β hβ
  by_contra hcon
  push Not at hcon
  have hsub : (A : Set F) ⊆ {0, 1} := by
    intro x hx
    by_cases h0 : x = 0
    · exact Or.inl h0
    · exact Or.inr (hcon x hx h0)
  have : Nat.card A ≤ 2 := by
    rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq]
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
    exact (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
  omega

/-- The root set: `E_12(c) ∈ ⟨E_12(T), E_21(β)⟩` iff `c ∈ F_2(T, β)`. -/
theorem dicksonEven_rootSet (h2 : (2 : F) = 0) (T : Set F) (h1T : (1 : F) ∈ T)
    (hT : ∃ a ∈ T, a ≠ 0 ∧ a ≠ 1) (β : F) (hβ : β ≠ 0) (c : F) :
    E12 c ∈ Subgroup.closure (insert (E21 β) (E12 '' T)) ↔
      c ∈ Subfield.closure (insert β T) := by
  rw [dicksonEven_rootPair h2 T h1T hT β hβ]; exact E12_mem_SL2Over

end Cited.Halasi
