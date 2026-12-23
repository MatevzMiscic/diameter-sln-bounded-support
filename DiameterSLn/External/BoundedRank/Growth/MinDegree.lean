import DiameterSLn.External.BoundedRank.Growth.Mixing
import DiameterSLn.Paper.Classical
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# An elementary lower bound for the minimal degree of `SL_n(F_q)`

Every nonzero space of complex functions on `SL_n(F_q)` that is invariant under right translations
and consists of functions with sum zero has dimension at least `(q - 1) / 2`
(`minDegreeGe_specialLinearGroup`). This replaces the bound of Landazuri–Seitz / Tiep–Zalesskii
cited by BDH; it is weaker, but enough for the growth theorem.

Proof. Fix `i ≠ j` and the root subgroup `u(b) = 1 + b E_ij ≅ (F_q, +)`. For a nontrivial additive
character `ψ` of `F_q` and `c ∈ F_q`, the operator `P_c = ∑_b ψ(-c b) ρ(u(b))` maps every function
to an eigenvector of the root subgroup with character `b ↦ ψ(c b)`, and `∑_c P_c = q`.
If some `f ∈ V` is not fixed by the root subgroup, then some `P_c f` with `c ≠ 0` is nonzero.
Conjugating by `diag(t⁻¹, t)` (in positions `i, j`) moves the character `c` to `c t²`, and
eigenvectors for distinct characters are linearly independent; so `dim V ≥ #{c t² : t ≠ 0}
≥ (q - 1) / 2` (`card_sub_one_le_two_mul_finrank`). Otherwise every root subgroup fixes `V`
pointwise, hence so does the group they generate, which is `SL_n(F_q)`; then the functions in `V`
are constant, hence zero.
-/

open Matrix

namespace BDH

section RootSubgroup

variable {G : Type*} [Group G] {F : Type*} [Field F] [Fintype F]

/-- Right translation `f ↦ (x ↦ f (x k))` on complex functions on `G`. -/
def rt (k : G) : (G → ℂ) →ₗ[ℂ] (G → ℂ) := LinearMap.funLeft ℂ ℂ (· * k)

lemma rt_eq (k : G) (f : G → ℂ) : rt k f = fun x => f (x * k) := rfl

@[simp] lemma rt_apply (k : G) (f : G → ℂ) (x : G) : rt k f x = f (x * k) := rfl

lemma rt_rt (k l : G) (f : G → ℂ) : rt k (rt l f) = rt (k * l) f := by
  funext x
  simp [mul_assoc]

lemma rt_one (f : G → ℂ) : rt (1 : G) f = f := by
  funext x
  simp

omit [Fintype F] in
lemma eq_one_of_add {u : F → G} (hu : ∀ a b, u (a + b) = u a * u b) : u 0 = 1 := by
  have h := hu 0 0
  rw [add_zero] at h
  exact mul_left_cancel (a := u 0) (by rw [mul_one]; exact h.symm)

/-- The operator `P_c = ∑_b ψ(-c b) ρ(u(b))`; up to the factor `q`, the projection onto the
`ψ(c ·)`-isotypic part for the action of `u`. -/
noncomputable def proj (ψ : AddChar F ℂ) (u : F → G) (c : F) : (G → ℂ) →ₗ[ℂ] (G → ℂ) :=
  ∑ b, ψ (-(c * b)) • rt (u b)

lemma proj_apply (ψ : AddChar F ℂ) (u : F → G) (c : F) (f : G → ℂ) :
    proj ψ u c f = ∑ b, ψ (-(c * b)) • rt (u b) f := by
  simp [proj, LinearMap.sum_apply]

/-- `P_c f` is an eigenvector of `u` with character `b ↦ ψ(c b)`. -/
lemma rt_proj (ψ : AddChar F ℂ) {u : F → G} (hu : ∀ a b, u (a + b) = u a * u b) (c b' : F)
    (f : G → ℂ) : rt (u b') (proj ψ u c f) = ψ (c * b') • proj ψ u c f := by
  rw [proj_apply, map_sum, Finset.smul_sum]
  simp_rw [map_smul, rt_rt, ← hu, smul_smul]
  refine Fintype.sum_equiv (Equiv.addLeft b') _ _ fun b => ?_
  simp only [Equiv.coe_addLeft]
  congr 1
  rw [← AddChar.map_add_eq_mul]
  congr 1
  ring

/-- `∑_c P_c = q`. -/
lemma sum_proj {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {u : F → G} (hu0 : u 0 = 1)
    (f : G → ℂ) : ∑ c, proj ψ u c f = (Fintype.card F : ℂ) • f := by
  classical
  simp_rw [proj_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have h : ∀ b : F, ∑ c : F, ψ (-(c * b)) = if b = 0 then (Fintype.card F : ℂ) else 0 := by
    intro b
    have := AddChar.sum_mulShift (-b) hψ
    simpa [mul_neg, neg_eq_zero] using this
  simp_rw [h, ite_smul, zero_smul]
  rw [Finset.sum_ite_eq' Finset.univ (0 : F)]
  simp [hu0, rt_one]

/-- `P_c` acts on an eigenvector with character `ψ(c' ·)` by `q [c = c']`. -/
lemma proj_of_eig [DecidableEq F] {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {u : F → G} {c' : F} {v : G → ℂ}
    (hv : ∀ b, rt (u b) v = ψ (c' * b) • v) (c : F) :
    proj ψ u c v = (if c' = c then (Fintype.card F : ℂ) else 0) • v := by
  classical
  rw [proj_apply]
  simp_rw [hv, smul_smul, ← Finset.sum_smul]
  have : ∑ b : F, ψ (-(c * b)) * ψ (c' * b) = ∑ x : F, ψ (x * (c' - c)) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [this, AddChar.sum_mulShift _ hψ]
  by_cases h : c' = c <;> simp [h, sub_eq_zero]

omit [Fintype F] in
/-- Eigenvectors of `u` with distinct characters are linearly independent. -/
lemma linearIndependent_of_eig [Finite F] {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {u : F → G}
    {ι : Type*} (w : ι → G → ℂ) (χ : ι → F) (hχ : Function.Injective χ) (hw : ∀ i, w i ≠ 0)
    (heig : ∀ i b, rt (u b) (w i) = ψ (χ i * b) • w i) : LinearIndependent ℂ w := by
  classical
  have := Fintype.ofFinite F
  rw [linearIndependent_iff']
  intro s g hsum i hi
  have h := congrArg (proj ψ u (χ i)) hsum
  rw [map_sum, map_zero] at h
  simp_rw [map_smul, proj_of_eig hψ (heig _), smul_smul] at h
  rw [Finset.sum_eq_single i (fun j _ hji => by simp [hχ.ne hji]) (fun h' => absurd hi h')] at h
  simp only [ite_true] at h
  rcases smul_eq_zero.1 h with h | h
  · exact (mul_eq_zero.1 h).resolve_right (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  · exact absurd h (hw i)

/-- **Root subgroup bound.** Let `u : (F, +) → G` be a homomorphism and `d : Fˣ → G` with
`u(b) d(t) = d(t) u(t² b)`. If a space `V` of functions on `G`, invariant under right translations,
contains a function that is not fixed by some `u(b₀)`, then `q - 1 ≤ 2 dim V`. -/
theorem card_sub_one_le_two_mul_finrank [Finite G] {u : F → G}
    (hu : ∀ a b, u (a + b) = u a * u b)
    (d : Fˣ → G) (hd : ∀ (t : Fˣ) (b : F), u b * d t = d t * u ((t : F) ^ 2 * b))
    (V : Submodule ℂ (G → ℂ)) (hV : ∀ k, ∀ f ∈ V, rt k f ∈ V) {f : G → ℂ} (hf : f ∈ V)
    {b₀ : F} (hb₀ : rt (u b₀) f ≠ f) :
    (Fintype.card F : ℝ) - 1 ≤ 2 * Module.finrank ℂ V := by
  classical
  obtain ⟨ψ, hψ1⟩ := (AddChar.exists_apply_ne_zero (a := (1 : F))).2 one_ne_zero
  have hψ : ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one fun h => hψ1 (by rw [h]; rfl)
  have hu0 : u 0 = 1 := eq_one_of_add hu
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hprojV : ∀ c, ∀ g ∈ V, proj ψ u c g ∈ V := fun c g hg => by
    rw [proj_apply]
    exact Submodule.sum_mem _ fun b _ => V.smul_mem _ (hV _ _ hg)
  -- some `P_c f` with `c ≠ 0` is nonzero
  obtain ⟨c, hc0, hcf⟩ : ∃ c ≠ 0, proj ψ u c f ≠ 0 := by
    by_contra! h
    have hsum := sum_proj hψ hu0 f
    rw [Finset.sum_eq_single 0 (fun c _ hc => h c hc) (by simp)] at hsum
    apply hb₀
    have := rt_proj ψ hu 0 b₀ f
    rw [zero_mul, AddChar.map_zero_eq_one, one_smul, hsum, map_smul] at this
    exact smul_right_injective _ hq this
  set v := proj ψ u c f with hvdef
  have hvV : v ∈ V := hprojV c f hf
  have hveig : ∀ b, rt (u b) v = ψ (c * b) • v := fun b => rt_proj ψ hu c b f
  -- its translates by `d t` are eigenvectors with characters `c t²`
  have hweig : ∀ (t : Fˣ) b, rt (u b) (rt (d t) v) = ψ (c * (t : F) ^ 2 * b) • rt (d t) v := by
    intro t b
    rw [rt_rt, hd, ← rt_rt, hveig, map_smul, mul_assoc]
  have hwne : ∀ t : Fˣ, rt (d t) v ≠ 0 := by
    intro t h
    apply hcf
    have := congrArg (rt (d t)⁻¹) h
    rwa [rt_rt, inv_mul_cancel, rt_one, map_zero] at this
  set S : Finset F := Finset.univ.image fun t : Fˣ => c * (t : F) ^ 2 with hSdef
  have hS : ∀ s : S, ∃ t : Fˣ, c * (t : F) ^ 2 = s := fun s => by
    have hs : (s : F) ∈ Finset.univ.image fun t : Fˣ => c * (t : F) ^ 2 := s.2
    obtain ⟨t, _, ht⟩ := Finset.mem_image.1 hs
    exact ⟨t, ht⟩
  choose τ hτ using hS
  let W : S → V := fun s => ⟨rt (d (τ s)) v, hV _ _ hvV⟩
  have hW : LinearIndependent ℂ (V.subtype ∘ W) := by
    refine linearIndependent_of_eig hψ (u := u) _ (fun s => (s : F)) Subtype.val_injective
      (fun s => hwne _) (fun s b => ?_)
    simp only [Function.comp_apply, Submodule.subtype_apply, W]
    rw [hweig, hτ]
  have hcard := hW.of_comp.fintype_card_le_finrank
  rw [Fintype.card_coe] at hcard
  -- `#{c t²} ≥ (q - 1) / 2`, since `t ↦ t²` is at most two-to-one
  have hfib : (Finset.univ : Finset Fˣ).card ≤ 2 * S.card := by
    apply Finset.card_le_mul_card_image
    intro s hs
    obtain ⟨t₀, _, rfl⟩ := Finset.mem_image.1 hs
    calc (Finset.univ.filter fun t : Fˣ => c * (t : F) ^ 2 = c * (t₀ : F) ^ 2).card
        ≤ ({t₀, -t₀} : Finset Fˣ).card := by
          apply Finset.card_le_card
          intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          have h2 : (t : F) ^ 2 = (t₀ : F) ^ 2 := mul_left_cancel₀ hc0 ht
          rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
          · simp [Units.ext h]
          · have : t = -t₀ := Units.ext (by simpa using h)
            simp [this]
      _ ≤ 2 := Finset.card_le_two
  rw [Finset.card_univ, Fintype.card_units] at hfib
  have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hcast : ((Fintype.card F - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) - 1 := by
    rw [Nat.cast_sub h1, Nat.cast_one]
  rw [← hcast]
  exact_mod_cast hfib.trans (Nat.mul_le_mul_left 2 hcard)

end RootSubgroup

section SL

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F] [Fintype F]
  [DecidableEq F]

omit [Fintype F] [DecidableEq F] in
/-- `u(b) h_t = h_t u(t² b)` for `h_t = diag(t⁻¹, t)` in positions `i, j`. -/
lemma transvection_mul_diag2n {i j : n} (hij : i ≠ j) (t : Fˣ) (b : F) :
    SpecialLinearGroup.transvection hij b *
        SpecialLinearGroup.diag2n hij ((t : F)⁻¹) (inv_ne_zero t.ne_zero) =
      SpecialLinearGroup.diag2n hij ((t : F)⁻¹) (inv_ne_zero t.ne_zero) *
        SpecialLinearGroup.transvection hij ((t : F) ^ 2 * b) := by
  ext a k
  simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.transvection_coe,
    SpecialLinearGroup.diag2n_coe, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.add_apply,
    Matrix.one_apply, Matrix.single_apply]
  have ht : (t : F) ≠ 0 := t.ne_zero
  rcases eq_or_ne a k with rfl | hak
  · have : ¬(i = a ∧ j = a) := fun h => hij (h.1.trans h.2.symm)
    simp [this, mul_comm]
  · by_cases h : i = a ∧ j = k
    · obtain ⟨rfl, rfl⟩ := h
      simp [hij, Ne.symm hij]
      field_simp
    · simp [h, hak]

/-- **Minimal degree of `SL_n(F_q)`.** Every nonzero space of complex functions on `SL_n(F_q)`
that is invariant under right translations and consists of functions with sum zero has dimension
at least `(q - 1) / 2`. -/
theorem minDegreeGe_specialLinearGroup :
    MinDegreeGe (SpecialLinearGroup n F) (((Fintype.card F : ℝ) - 1) / 2) := by
  intro V hinv hmean hne
  by_contra hlt
  push Not at hlt
  have hV : ∀ k, ∀ f ∈ V, rt k f ∈ V := fun k f hf => by
    rw [rt_eq]
    exact hinv k f hf
  -- every root subgroup fixes `V` pointwise
  have hfix : ∀ (i j : n) (hij : i ≠ j) (b : F), ∀ f ∈ V,
      rt (SpecialLinearGroup.transvection hij b) f = f := by
    intro i j hij b f hf
    by_contra hb
    have hu : ∀ a b : F, SpecialLinearGroup.transvection hij (a + b) =
        SpecialLinearGroup.transvection hij a * SpecialLinearGroup.transvection hij b :=
      fun a b => SpecialLinearGroup.transvection_add hij a b
    have := card_sub_one_le_two_mul_finrank hu
      (fun t => SpecialLinearGroup.diag2n hij ((t : F)⁻¹) (inv_ne_zero t.ne_zero))
      (transvection_mul_diag2n hij) V hV hf hb
    linarith
  -- hence so does the whole group
  let S : Subgroup (SpecialLinearGroup n F) :=
    { carrier := {k | ∀ f ∈ V, rt k f = f}
      mul_mem' := fun {k l} hk hl f hf => by
        rw [← rt_rt, hl f hf, hk f hf]
      one_mem' := fun f _ => rt_one f
      inv_mem' := fun {k} hk f hf => by
        conv_lhs => rw [← hk f hf]
        rw [rt_rt, inv_mul_cancel, rt_one] }
  have hS : S = ⊤ := by
    rw [eq_top_iff, ← Matrix.SpecialLinearGroup.closure_transvection, Subgroup.closure_le]
    rintro _ ⟨i, j, hij, b, rfl⟩
    exact fun f hf => hfix i j hij b f hf
  apply hne
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hconst : ∀ x, f x = f 1 := fun x => by
    have hx : x ∈ S := by
      rw [hS]
      exact Subgroup.mem_top x
    have := congrFun (hx f hf) 1
    simpa using this
  have hsum := hmean f hf
  rw [Finset.sum_congr rfl fun x _ => hconst x, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum
  have h1 : f 1 = 0 :=
    (mul_eq_zero.1 hsum).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  funext x
  rw [hconst x, h1]
  rfl

end SL

end BDH
