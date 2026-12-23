import DiameterSLn.External.Halasi.RootGroup
import DiameterSLn.External.Halasi.Gauss

/-!
# Halasi seed: choosing the partners `r` and `a` by the span lemma

Characteristic 2, `q ≥ 8`: the span lemma (`Block.lean`, `RootGroup.lean`) picks a short partner `r`
of `s = 1 + u φᵀ ∈ A` whose weight `x = tr(N_r N_s)` lies outside `F_2` and `F_{√q}`, and then a
short third transvection `a` such that `(s, r, a)` is good (§14.2).

## Statements

* `VeroneseRep d Φ`: `Φ (N)` is a linear functional of the Veronese coordinates `veronese d N`.
  Closure: `const` (every degree), `linForm`, `trace_mul` (degree 1), `add`, `smul`, `mul`
  (degrees add), `mono`, `add_le`, `mul_le`, `pow`.
* `exists_conjSet_veroneseRep_ne_zero` (instance (V) for conjugates of `s`): if `VeroneseRep d Φ`,
  `Φ 0 = 0` and `Φ (N_{g s g⁻¹}) ≠ 0` for some `g`, then some transvection `c ∈ C_D`,
  `D = (n² + 1) ^ d`, has `Φ (N_c) ≠ 0`.
* `exists_vec_invariants` (§10.1 realisability): for `n ≥ 3` and transvection data
  `(u_s, φ_s)`, `(u_r, φ_r)` with `φ_r(u_s), φ_s(u_r) ≠ 0`, there are `v, χ` with `χ(v) = 0` and
  prescribed `φ_s(v), φ_r(v), χ(u_s), χ(u_r)`.
* `exists_partner_unbad` (step (1)): a transvection `r ∈ C_D`, `D = n² log₂ q`, with
  `x² ≠ x` and `x ^ k ≠ x` whenever `k² = q`.
* `exists_good_third` (step (2)): for a transvection `r` with `x ∉ {0, 1}`, a transvection `a ∈
  C_D`, `D = (n² + 1) ^ 13`, with `(x, y, z, d)` good (the five fields of `Good` of
  `External/Halasi/Seed/Gauge.lean`, written out, so that this file does not depend on it).
-/

open Matrix Matrix.SpecialLinearGroup Module
open scoped Pointwise

-- `[Fintype n]`, `[DecidableEq n]` are needed in the proofs of the `VeroneseRep` closure lemmas
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace Cited.Halasi

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

/-! ### Functions of `N` that are linear in the Veronese coordinates -/

section VeroneseRep

/-- A function of `N` is a linear functional of `veronese d N`. -/
def VeroneseRep (d : ℕ) (Φ : Matrix n n F → F) : Prop :=
  ∃ lam : ((Fin d → Option (n × n)) → F) →ₗ[F] F, ∀ N, Φ N = lam (veronese d N)

namespace VeroneseRep

omit [DecidableEq n] in
/-- Constants have every degree. -/
theorem const (d : ℕ) (c : F) : VeroneseRep d (fun _ : Matrix n n F => c) := by
  refine ⟨c • prodFunctional (fun _ : Fin d => fun o : Option (n × n) => Option.elim o 1
    fun _ => 0), fun N => ?_⟩
  rw [LinearMap.smul_apply, prodFunctional_veronese, smul_eq_mul]
  have : ∀ i : Fin d, affForm (fun o : Option (n × n) => Option.elim o 1 fun _ => (0 : F)) N
      = 1 := fun i => by simp [affForm, Fintype.sum_option, ext1]
  rw [Finset.prod_congr rfl fun i _ => this i]
  simp

omit [DecidableEq n] in
theorem linForm (w : Matrix n n F) : VeroneseRep 1 (linForm w) := by
  refine ⟨prodFunctional (fun _ : Fin 1 => fun o : Option (n × n) => Option.elim o 0
    fun p => w p.1 p.2), fun N => ?_⟩
  rw [prodFunctional_veronese]
  simp [affForm, Fintype.sum_option, Fintype.sum_prod_type, ext1, Cited.Halasi.linForm]

omit [DecidableEq n] in
theorem trace_mul (M : Matrix n n F) : VeroneseRep 1 (fun N : Matrix n n F => trace (N * M)) := by
  obtain ⟨lam, h⟩ := linForm (n := n) Mᵀ
  exact ⟨lam, fun N => by simp only; rw [trace_mul_eq_linForm, h]⟩

omit [Fintype n] [DecidableEq n] in
theorem add {d : ℕ} {Φ Ψ : Matrix n n F → F} (hΦ : VeroneseRep d Φ) (hΨ : VeroneseRep d Ψ) :
    VeroneseRep d (Φ + Ψ) := by
  obtain ⟨l, hl⟩ := hΦ
  obtain ⟨l', hl'⟩ := hΨ
  exact ⟨l + l', fun N => by simp [hl, hl']⟩

omit [Fintype n] [DecidableEq n] in
theorem smul {d : ℕ} {Φ : Matrix n n F → F} (hΦ : VeroneseRep d Φ) (c : F) :
    VeroneseRep d (c • Φ) := by
  obtain ⟨l, hl⟩ := hΦ
  exact ⟨c • l, fun N => by simp [hl]⟩

omit [Fintype n] [DecidableEq n] in
theorem veronese_append {d e : ℕ} (N : Matrix n n F) (β : Fin d → Option (n × n))
    (γ : Fin e → Option (n × n)) :
    veronese (d + e) N (Fin.append β γ) = veronese d N β * veronese e N γ := by
  simp [veronese, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

theorem mul {d e : ℕ} {Φ Ψ : Matrix n n F → F} (hΦ : VeroneseRep d Φ) (hΨ : VeroneseRep e Ψ) :
    VeroneseRep (d + e) (Φ * Ψ) := by
  classical
  obtain ⟨l, hl⟩ := hΦ
  obtain ⟨l', hl'⟩ := hΨ
  let a : (Fin d → Option (n × n)) → F := fun β => l fun β' => if β = β' then 1 else 0
  let b : (Fin e → Option (n × n)) → F := fun γ => l' fun γ' => if γ = γ' then 1 else 0
  let lam : ((Fin (d + e) → Option (n × n)) → F) →ₗ[F] F :=
    { toFun := fun v => ∑ β, ∑ γ, a β * b γ * v (Fin.append β γ)
      map_add' := fun v w => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        ring }
  refine ⟨lam, fun N => ?_⟩
  simp only [Pi.mul_apply, hl, hl', lam, LinearMap.coe_mk, AddHom.coe_mk, veronese_append]
  rw [LinearMap.pi_apply_eq_sum_univ l, LinearMap.pi_apply_eq_sum_univ l', Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => ?_
  simp only [smul_eq_mul, a, b]
  ring

theorem mono {d e : ℕ} {Φ : Matrix n n F → F} (hΦ : VeroneseRep d Φ) (hde : d ≤ e) :
    VeroneseRep e Φ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hde
  have := hΦ.mul (const k (1 : F))
  rwa [show (Φ * fun _ => (1 : F)) = Φ from funext fun N => mul_one _] at this

theorem add_le {d e k : ℕ} {Φ Ψ : Matrix n n F → F} (hΦ : VeroneseRep d Φ)
    (hΨ : VeroneseRep e Ψ) (hd : d ≤ k) (he : e ≤ k) : VeroneseRep k (Φ + Ψ) :=
  (hΦ.mono hd).add (hΨ.mono he)

theorem mul_le {d e k : ℕ} {Φ Ψ : Matrix n n F → F} (hΦ : VeroneseRep d Φ)
    (hΨ : VeroneseRep e Ψ) (h : d + e ≤ k) : VeroneseRep k (Φ * Ψ) :=
  (hΦ.mul hΨ).mono h

theorem pow {d : ℕ} {Φ : Matrix n n F → F} (hΦ : VeroneseRep d Φ) (k : ℕ) :
    VeroneseRep (d * k) (Φ ^ k) := by
  induction k with
  | zero => rw [pow_zero, Nat.mul_zero]; exact const 0 (1 : F)
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul_le hΦ (by rw [Nat.mul_succ])

end VeroneseRep

end VeroneseRep

/-! ### The span lemma for a Veronese-linear condition, restricted to conjugates of `s` -/

/-- **Instance (V) for conjugates of `s`.** If `Φ` is linear in the degree-`d` Veronese
coordinates, `Φ 0 = 0` and `Φ (N_{g s g⁻¹}) ≠ 0` for some `g`, then some transvection
`c ∈ C_D`, `D = (|n|² + 1) ^ d`, has `Φ (N_c) ≠ 0`. -/
theorem exists_conjSet_veroneseRep_ne_zero {X : Set (SpecialLinearGroup n F)}
    (hX : Submonoid.closure X = ⊤) {u f : n → F} (hfu : f ⬝ᵥ u = 0) (hsX : tvmSL hfu 1 ∈ X)
    {d : ℕ} {Φ : Matrix n n F → F} (hΦ : VeroneseRep d Φ) (hΦ0 : Φ 0 = 0)
    {g : SpecialLinearGroup n F} (h : Φ (Nmat (g * tvmSL hfu 1 * g⁻¹)) ≠ 0) :
    ∃ c ∈ conjSet X ((Fintype.card n * Fintype.card n + 1) ^ d),
      c.IsTransvection ∧ Φ (Nmat c) ≠ 0 := by
  obtain ⟨lam, hlam⟩ := hΦ
  set s := tvmSL hfu 1 with hs
  have hθ : ∀ g c : SpecialLinearGroup n F, veronese d (NmatConj s (g * c * g⁻¹)) =
      veroneseLin d (g : Matrix n n F) ((g⁻¹ : SpecialLinearGroup n F) : Matrix n n F)
        (veronese d (NmatConj s c)) := by
    intro g c
    rw [NmatConj_conj, ← Matrix.mul_assoc, veronese_conj]
  obtain ⟨c, hc, hne⟩ := exists_conjSet_ne_zero (k₀ := F) hX
    (fun g : SpecialLinearGroup n F => veroneseLin d (g : Matrix n n F)
      ((g⁻¹ : SpecialLinearGroup n F) : Matrix n n F))
    (fun c => veronese d (NmatConj s c)) hθ lam hsX
    (by rw [NmatConj_conj_self, ← hlam]; exact h)
  rw [finrank_veronese] at hc
  rw [← hlam] at hne
  have hN : NmatConj s c ≠ 0 := fun h0 => hne (by rw [h0, hΦ0])
  obtain ⟨⟨g', rfl⟩, hcN⟩ := NmatConj_of_ne_zero hN
  rw [hcN] at hne
  refine ⟨_, hc, ?_, hne⟩
  -- `s` is a transvection, since `N_{g' s g'⁻¹} ≠ 0`
  have hvv : vecMulVec u f ≠ 0 := by
    intro h0
    apply hN
    rw [hcN, Nmat_conj, hs, Nmat_tvmSL, h0]
    simp
  have hu : u ≠ 0 := by rintro rfl; exact hvv (by ext i j; simp [vecMulVec_apply])
  have hf : f ≠ 0 := by rintro rfl; exact hvv (by ext i j; simp [vecMulVec_apply])
  refine isTransvection_conj g' s ((isTransvection_iff s).2 ⟨u, f, hu, hf, hfu, ?_⟩)
  rw [hs, tvmSL_coe, one_smul]

/-! ### Realisability (§10.1) -/

/-- **Realisability of invariants** (§10.1). For transvection data `(u_s, φ_s)`, `(u_r, φ_r)`
with `α = φ_r(u_s) ≠ 0` and `β = φ_s(u_r) ≠ 0` and `n ≥ 3`, the values `φ_s(v)`, `φ_r(v)`,
`χ(u_s)`, `χ(u_r)` of a third pair `(v, χ)` with `χ(v) = 0` can be prescribed. -/
theorem exists_vec_invariants (hn : 3 ≤ Fintype.card n) {us fs ur fr : n → F}
    (hs : fs ⬝ᵥ us = 0) (hr : fr ⬝ᵥ ur = 0) (hα : fr ⬝ᵥ us ≠ 0) (hβ : fs ⬝ᵥ ur ≠ 0)
    (p₁ p₂ c₁ c₂ : F) :
    ∃ v χ : n → F, χ ⬝ᵥ v = 0 ∧ fs ⬝ᵥ v = p₁ ∧ fr ⬝ᵥ v = p₂ ∧ χ ⬝ᵥ us = c₁ ∧
      χ ⬝ᵥ ur = c₂ := by
  classical
  set α := fr ⬝ᵥ us
  set β := fs ⬝ᵥ ur
  -- `w₀ ∉ span {u_s, u_r}`
  have hspan : Submodule.span F ({us, ur} : Set (n → F)) ≠ ⊤ := by
    intro htop
    have h1 := finrank_span_le_card (R := F) ({us, ur} : Set (n → F))
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card] at h1
    have h2 : ({us, ur} : Set (n → F)).toFinset.card ≤ 2 := by
      rw [Set.toFinset_insert, Set.toFinset_singleton]
      exact (Finset.card_insert_le _ _).trans (by simp)
    omega
  obtain ⟨w₀, -, hw₀⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 hspan)
  have hus : us ∈ Submodule.span F ({us, ur} : Set (n → F)) := Submodule.subset_span (by simp)
  have hur : ur ∈ Submodule.span F ({us, ur} : Set (n → F)) := Submodule.subset_span (by simp)
  -- project `w₀` into `ker φ_s ∩ ker φ_r`
  set w := w₀ - ((fr ⬝ᵥ w₀) / α) • us - ((fs ⬝ᵥ w₀) / β) • ur with hw
  have hfsw : fs ⬝ᵥ w = 0 := by
    simp only [hw, dotProduct_sub, dotProduct_smul, smul_eq_mul, hs]
    field_simp; ring
  have hfrw : fr ⬝ᵥ w = 0 := by
    simp only [hw, dotProduct_sub, dotProduct_smul, smul_eq_mul, hr]
    field_simp; ring
  have hwspan : w ∉ Submodule.span F ({us, ur} : Set (n → F)) := by
    intro h
    apply hw₀
    have : w₀ = w + ((fr ⬝ᵥ w₀) / α) • us + ((fs ⬝ᵥ w₀) / β) • ur := by
      simp only [hw]; abel
    rw [this]
    exact Submodule.add_mem _ (Submodule.add_mem _ h (Submodule.smul_mem _ _ hus))
      (Submodule.smul_mem _ _ hur)
  obtain ⟨ψ0, hψ0w, hψ0p⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hwspan inferInstance
  have hψ0 : ∀ y ∈ Submodule.span F ({us, ur} : Set (n → F)), ψ0 y = 0 := by
    intro y hy
    have : ψ0 y ∈ (Submodule.span F ({us, ur} : Set (n → F))).map ψ0 := ⟨y, hy, rfl⟩
    rw [hψ0p] at this
    exact this
  have hψus : ψ0 us = 0 := hψ0 us hus
  have hψur : ψ0 ur = 0 := hψ0 ur hur
  set ψ : n → F := fun j => ψ0 (Pi.single j 1)
  have eψ : ∀ y, ψ ⬝ᵥ y = ψ0 y := fun y => (dual_eq_dotProduct ψ0 y).symm
  set e : F := -((p₂ / α) * c₁ + (p₁ / β) * c₂)
  refine ⟨(p₂ / α) • us + (p₁ / β) • ur + w,
    (c₂ / β) • fs + (c₁ / α) • fr + (e / ψ0 w) • ψ, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      eψ, hψus, hψur, hs, hr, hfsw, hfrw, dotProduct_comm fs ur,
      dotProduct_comm fr us]
    simp only [dotProduct_comm ur fs, dotProduct_comm us fr]
    simp only [e]
    field_simp
    ring
  · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hs, hfsw]
    field_simp
    ring
  · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hr, hfrw]
    field_simp
    ring
  · simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, eψ, hψus, hs]
    field_simp
    ring
  · simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, eψ, hψur, hr]
    field_simp
    ring

/-! ### Step (1): a partner `r` with an unbad weight -/

section Partner

/-- A non-zero polynomial of degree `< |F|` has a non-root. -/
theorem exists_eval_ne_zero_of_natDegree_lt_card [Finite F] {p : Polynomial F} (hp : p ≠ 0)
    (h : p.natDegree < Nat.card F) : ∃ x, p.eval x ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  have := Fintype.ofFinite F
  have hsub : (Finset.univ : Finset F) ⊆ p.roots.toFinset := fun x _ => by
    simp [Polynomial.mem_roots hp, hall x]
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h1
  have := (Multiset.toFinset_card_le p.roots).trans (Polynomial.card_roots' p)
  omega

/-- If `2 ≤ m < |F|`, some `y ∈ F` has `y ^ m ≠ y`. -/
theorem exists_pow_ne_self [Finite F] {m : ℕ} (hm : 2 ≤ m) (hmq : m < Nat.card F) :
    ∃ y : F, y ^ m ≠ y := by
  have hdeg : (Polynomial.X ^ m - Polynomial.X : Polynomial F).natDegree = m := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;>
      simp; omega
  have hp : (Polynomial.X ^ m - Polynomial.X : Polynomial F) ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  obtain ⟨y, hy⟩ := exists_eval_ne_zero_of_natDegree_lt_card hp (by rwa [hdeg])
  exact ⟨y, fun h => hy (by simp [h])⟩

/-- In characteristic 2, `|F| = 2 ^ log₂ |F|`. -/
theorem natCard_eq_two_pow_log [Finite F] (h2 : (2 : F) = 0) :
    Nat.card F = 2 ^ Nat.log 2 (Nat.card F) := by
  have : CharP F 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
  have := Fintype.ofFinite F
  obtain ⟨k, -, hk⟩ := FiniteField.card F 2
  rw [Nat.card_eq_fintype_card, hk, Nat.log_pow one_lt_two]

/-- The exponent of the bad set: `m = 2 ^ j` with `2 ≤ m < q`, equal to every `k` with
`k² = q`. (So `m = √q` if `q` is a square, `m = 2` otherwise.) -/
theorem exists_bad_exponent [Finite F] (h2 : (2 : F) = 0) (hq : 4 ≤ Nat.card F) :
    ∃ j : ℕ, 1 ≤ j ∧ 2 ^ j < Nat.card F ∧ ∀ k : ℕ, k * k = Nat.card F → k = 2 ^ j := by
  by_cases hsq : ∃ k, k * k = Nat.card F
  · obtain ⟨k, hk⟩ := hsq
    have hdvd : k ∣ 2 ^ Nat.log 2 (Nat.card F) := by
      rw [← natCard_eq_two_pow_log h2, ← hk]; exact dvd_mul_right k k
    obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
    have hk2 : 2 ≤ 2 ^ i := by
      by_contra h
      have h1 : 2 ^ i ≤ 1 := by omega
      have := Nat.mul_le_mul h1 h1
      omega
    refine ⟨i, ?_, ?_, fun k' hk' => Nat.mul_self_inj.1 (hk'.trans hk.symm)⟩
    · by_contra h
      have : i = 0 := by omega
      subst this; simp at hk2
    · rw [← hk]; nlinarith
  · push Not at hsq
    exact ⟨1, le_rfl, by simp; omega, fun k hk => absurd hk (hsq k)⟩

theorem pow_two_pow_eq_self {y : F} (hy : y ^ 2 = y) (j : ℕ) : y ^ 2 ^ j = y := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, pow_mul, ih, hy]

/-- **Step (1).** Characteristic 2, `q ≥ 4`, `n ≥ 3`, `A` a symmetric generating set of `SL_n(F)`
containing the transvection `s = 1 + u φᵀ`. Some transvection `r ∈ C_D`, `D = n² log₂ q`, has
weight `x = tr(N_r N_s)` with `x² ≠ x` and `x ^ k ≠ x` whenever `k² = q` (so `x ∉ F_2` and
`x ∉ F_{√q}`). -/
theorem exists_partner_unbad [Finite F] (h2 : (2 : F) = 0) (hq : 4 ≤ Nat.card F)
    (hn : 3 ≤ Fintype.card n) {A : Set (SpecialLinearGroup n F)} (hA : IsSymmGen A)
    {u f : n → F} (hfu : f ⬝ᵥ u = 0) (hu : u ≠ 0) (hf : f ≠ 0) (hsA : tvmSL hfu 1 ∈ A) :
    ∃ r ∈ conjSet A (Fintype.card n * Fintype.card n * Nat.log 2 (Nat.card F)),
      r.IsTransvection ∧
      (trace (Nmat r * vecMulVec u f)) ^ 2 ≠ trace (Nmat r * vecMulVec u f) ∧
      ∀ k : ℕ, k * k = Nat.card F →
        (trace (Nmat r * vecMulVec u f)) ^ k ≠ trace (Nmat r * vecMulVec u f) := by
  have : CharP F 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Algebra (ZMod 2) F := ZMod.algebra F 2
  have : FiniteDimensional (ZMod 2) F := Module.Finite.of_finite
  have hfr : finrank (ZMod 2) F = Nat.log 2 (Nat.card F) := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F)
    rw [Nat.card_zmod] at h
    rw [h, Nat.log_pow one_lt_two]
  have hX : Submonoid.closure A = ⊤ := submonoid_closure_eq_top hA.inv_eq hA.closure_eq
  obtain ⟨j, hj1, hjq, hjk⟩ := exists_bad_exponent h2 hq
  -- the bad set `{y | y ^ (2 ^ j) = y}`, an `F_2`-subspace
  let A0 : Submodule (ZMod 2) F :=
    { carrier := {y | y ^ 2 ^ j = y}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [add_pow_char_pow, ha, hb]
      zero_mem' := by simp
      smul_mem' := fun c y hy => by
        have hn : ∀ k : ℕ, (k • y) ^ 2 ^ j = k • y := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            simp only [Set.mem_ofPred_eq] at hy
            rw [succ_nsmul, add_pow_char_pow, ih, hy]
        simp only [Set.mem_ofPred_eq]
        rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
        exact hn _ }
  obtain ⟨S, hSsub, -, hSspan⟩ := exists_basis_weights_conj (ZMod 2) hn hX hfu hu hf hsA
  obtain ⟨y0, hy0⟩ := exists_pow_ne_self (F := F) (m := 2 ^ j)
    (by calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right two_pos hj1) hjq
  have hS : ∃ x ∈ S, x ^ 2 ^ j ≠ x := by
    by_contra hall
    push Not at hall
    have : Submodule.span (ZMod 2) S ≤ A0 := Submodule.span_le.2 fun x hx => hall x hx
    rw [hSspan] at this
    exact hy0 (this (Submodule.mem_top (x := y0)))
  obtain ⟨x, hxS, hx⟩ := hS
  obtain ⟨r, hr, rfl⟩ := hSsub hxS
  simp only at hx
  rw [hfr] at hr
  have hN : NmatConj (tvmSL hfu 1) r ≠ 0 := by
    intro h0
    apply hx
    rw [h0, Matrix.zero_mul, trace_zero, zero_pow (by positivity)]
  obtain ⟨⟨g, rfl⟩, hNr⟩ := NmatConj_of_ne_zero hN
  rw [hNr] at hx
  refine ⟨_, hr, isTransvection_conj g _ ((isTransvection_iff _).2
    ⟨u, f, hu, hf, hfu, by rw [tvmSL_coe, one_smul]⟩), ?_, ?_⟩
  · intro h
    exact hx (pow_two_pow_eq_self h j)
  · intro k hk h
    rw [hjk k hk] at h
    exact hx h

/-- `x² ≠ x` gives the hypotheses `x ≠ 0`, `x ≠ 1` of `exists_good_third`. -/
theorem ne_zero_ne_one_of_sq_ne_self {x : F} (h : x ^ 2 ≠ x) : x ≠ 0 ∧ x ≠ 1 :=
  ⟨by rintro rfl; simp at h, by rintro rfl; simp at h⟩

end Partner

/-! ### Step (2): a good third transvection -/

section Third

/-- The polynomial condition "good" of §14.2 (`σ₃ d E₀ E₁ E₂ ≠ 0` with `x` fixed), as a function
of `N = N_a`: `y z d E₀ E₁ E₂` with `y = tr(N N_s)`, `z = tr(N N_r)`,
`d = tr(N (N_s N_r + N_r N_s))`. -/
noncomputable def goodFun (x : F) (Ns Nr : Matrix n n F) : Matrix n n F → F :=
  let Y : Matrix n n F → F := fun N => trace (N * Ns)
  let Z : Matrix n n F → F := fun N => trace (N * Nr)
  let D : Matrix n n F → F := fun N => trace (N * (Ns * Nr + Nr * Ns))
  let C : Matrix n n F → F := fun _ => x
  Y * Z * D * (D ^ 2 + C * Y * Z) *
    ((C * Y + C * Z + Y * Z) * D ^ 2 + C * Y * Z * (C + Y + Z) ^ 2) *
    ((C * Y + C * Z + Y * Z + C * Y * Z) * D ^ 2 + C * Y * Z * ((C + Y + Z) ^ 2 + C * Y * Z))

omit [DecidableEq n] in
theorem goodFun_apply (x : F) (Ns Nr N : Matrix n n F) :
    goodFun x Ns Nr N =
      let y := trace (N * Ns)
      let z := trace (N * Nr)
      let d := trace (N * (Ns * Nr + Nr * Ns))
      y * z * d * (d ^ 2 + x * y * z) *
        ((x * y + x * z + y * z) * d ^ 2 + x * y * z * (x + y + z) ^ 2) *
        ((x * y + x * z + y * z + x * y * z) * d ^ 2 + x * y * z * ((x + y + z) ^ 2 + x * y * z)) :=
  rfl

/-- `goodFun` has degree `13 = 1 + 1 + 1 + 2 + 4 + 4`. -/
theorem veroneseRep_goodFun (x : F) (Ns Nr : Matrix n n F) :
    VeroneseRep 13 (goodFun x Ns Nr) := by
  have hY := VeroneseRep.trace_mul (n := n) Ns
  have hZ := VeroneseRep.trace_mul (n := n) Nr
  have hD := VeroneseRep.trace_mul (n := n) (Ns * Nr + Nr * Ns)
  have hC := VeroneseRep.const (n := n) 0 x
  have hD2 := hD.pow 2
  have hCYZ : VeroneseRep 2 _ := (hC.mul hY).mul_le hZ le_rfl
  have hS : VeroneseRep 1 _ := (hC.add_le hY (Nat.zero_le 1) le_rfl).add hZ
  have hE0 : VeroneseRep 2 _ := hD2.add hCYZ
  have hσ2 : VeroneseRep 2 _ :=
    ((hC.mul_le hY (by norm_num : 0 + 1 ≤ 2)).add (hC.mul_le hZ (by norm_num : 0 + 1 ≤ 2))).add
      (hY.mul hZ)
  have hE1 : VeroneseRep 4 _ := (hσ2.mul hD2).add (hCYZ.mul (hS.pow 2))
  have hE2 : VeroneseRep 4 _ :=
    ((hσ2.add hCYZ).mul hD2).add (hCYZ.mul ((hS.pow 2).add hCYZ))
  exact ((((hY.mul hZ).mul hD).mul hE0).mul hE1).mul hE2

omit [DecidableEq n] in
theorem trace_vecMulVec_mul_three (a b c d e g : n → F) :
    trace (vecMulVec a b * (vecMulVec c d * vecMulVec e g)) = (b ⬝ᵥ c) * (d ⬝ᵥ e) * (g ⬝ᵥ a) := by
  rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec,
    dotProduct_smul, smul_eq_mul, dotProduct_smul, smul_eq_mul, dotProduct_comm a g]
  ring

/-- **Step (2).** Characteristic 2, `q ≥ 8`, `n ≥ 3`, `A` a symmetric generating set of
`SL_n(F)` containing the transvection `s = 1 + u φᵀ`, and `r` a transvection with weight
`x = tr(N_r N_s) ∉ {0, 1}`. Then some transvection `a ∈ C_D`, `D = (n² + 1) ^ 13`, makes
`(x, y, z, d) = (tr(N_r N_s), tr(N_a N_s), tr(N_a N_r), tr(N_a (N_s N_r + N_r N_s)))` good:
`xyz ≠ 0`, `d ≠ 0`, `E₀ ≠ 0`, `E₁ ≠ 0`, `E₂ ≠ 0` (the fields of `Good`, written out).
Realised by the family `(x, y, x, xy)`, `y = β²/(γ(γ + β))`, of §1.1. -/
theorem exists_good_third [Finite F] (h2 : (2 : F) = 0) (hq : 8 ≤ Nat.card F)
    (hn : 3 ≤ Fintype.card n) {A : Set (SpecialLinearGroup n F)} (hA : IsSymmGen A)
    {u f : n → F} (hfu : f ⬝ᵥ u = 0) (hu : u ≠ 0) (hf : f ≠ 0) (hsA : tvmSL hfu 1 ∈ A)
    {r : SpecialLinearGroup n F} (hr : r.IsTransvection)
    (hx0 : trace (Nmat r * vecMulVec u f) ≠ 0) (hx1 : trace (Nmat r * vecMulVec u f) ≠ 1) :
    ∃ a ∈ conjSet A ((Fintype.card n * Fintype.card n + 1) ^ 13), a.IsTransvection ∧
      let x := trace (Nmat r * vecMulVec u f)
      let y := trace (Nmat a * vecMulVec u f)
      let z := trace (Nmat a * Nmat r)
      let d := trace (Nmat a * (vecMulVec u f * Nmat r + Nmat r * vecMulVec u f))
      x * y * z ≠ 0 ∧ d ≠ 0 ∧ d ^ 2 + x * y * z ≠ 0 ∧
        (x * y + x * z + y * z) * d ^ 2 + x * y * z * (x + y + z) ^ 2 ≠ 0 ∧
        (x * y + x * z + y * z + x * y * z) * d ^ 2 +
          x * y * z * ((x + y + z) ^ 2 + x * y * z) ≠ 0 := by
  have hX : Submonoid.closure A = ⊤ := submonoid_closure_eq_top hA.inv_eq hA.closure_eq
  set x := trace (Nmat r * vecMulVec u f) with hxdef
  set Φ := goodFun x (vecMulVec u f) (Nmat r) with hΦdef
  have hΦ0 : Φ 0 = 0 := by simp [hΦdef, goodFun_apply]
  -- the data of `r`
  obtain ⟨ur, fr, hur, hfr, hfrur, hr'⟩ := (isTransvection_iff r).1 hr
  have hNr : Nmat r = vecMulVec ur fr := by simp [Nmat, hr']
  set α := fr ⬝ᵥ u with hα
  set β := f ⬝ᵥ ur with hβ
  have hxαβ : x = β * α := by rw [hxdef, hNr, trace_N_mul_N]
  have hα0 : α ≠ 0 := right_ne_zero_of_mul (hxαβ ▸ hx0)
  have hβ0 : β ≠ 0 := left_ne_zero_of_mul (hxαβ ▸ hx0)
  -- choose `γ` (at most `6` bad values, `q ≥ 8`)
  set P : Polynomial F := Polynomial.X * (Polynomial.X + Polynomial.C β) *
    (Polynomial.X ^ 2 + Polynomial.C β * Polynomial.X + Polynomial.C (β ^ 2)) *
    (Polynomial.X ^ 2 + Polynomial.C β * Polynomial.X + Polynomial.C (β ^ 2 / x ^ 2)) with hP
  have hPm : P.Monic := by rw [hP]; monicity!
  have hPd : P.natDegree ≤ 6 := by rw [hP]; compute_degree!
  obtain ⟨γ, hγ⟩ := exists_eval_ne_zero_of_natDegree_lt_card hPm.ne_zero (by omega)
  simp only [hP, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_pow, ne_eq, mul_eq_zero, not_or] at hγ
  obtain ⟨⟨⟨hγ0, hγβ⟩, hq1⟩, hq2⟩ := hγ
  set y0 := β ^ 2 / (γ * (γ + β)) with hy0
  have hy00 : y0 ≠ 0 := div_ne_zero (pow_ne_zero 2 hβ0) (mul_ne_zero hγ0 hγβ)
  have hy01 : y0 + 1 ≠ 0 := by
    intro h; apply hq1
    rw [hy0] at h; field_simp at h; linear_combination h
  have hy0x : x ^ 2 + y0 ≠ 0 := by
    intro h; apply hq2
    rw [hy0] at h; field_simp at h ⊢; linear_combination h
  have hx10 : x + 1 ≠ 0 := by
    intro h; apply hx1; linear_combination h - h2
  -- the realising transvection `τ = 1 + v χᵀ`
  obtain ⟨v, χ, hχv, hfv, hfrv, hχu, hχur⟩ :=
    exists_vec_invariants hn hfu hfrur hα0 hβ0 y0 (x / γ) 1 γ
  have hv : v ≠ 0 := by rintro rfl; simp at hfv; exact hy00 hfv.symm
  have hχ : χ ≠ 0 := by rintro rfl; simp at hχu
  have hτ : (tvmSL hχv 1).IsTransvection :=
    (isTransvection_iff _).2 ⟨v, χ, hv, hχ, hχv, by rw [tvmSL_coe, one_smul]⟩
  have hs : (tvmSL hfu 1).IsTransvection :=
    (isTransvection_iff _).2 ⟨u, f, hu, hf, hfu, by rw [tvmSL_coe, one_smul]⟩
  obtain ⟨g, hg⟩ := exists_conj_of_isTransvection hn hs hτ
  have hNτ : Nmat (g * tvmSL hfu 1 * g⁻¹) = vecMulVec v χ := by rw [hg, Nmat_tvmSL]
  -- the invariants of `τ` are `(x, y0, x, x y0)`
  have hY : trace (vecMulVec v χ * vecMulVec u f) = y0 := by
    rw [trace_N_mul_N, hfv, hχu, mul_one]
  have hZ : trace (vecMulVec v χ * Nmat r) = x := by
    rw [hNr, trace_N_mul_N, hfrv, hχur]; field_simp
  have hD : trace (vecMulVec v χ * (vecMulVec u f * Nmat r + Nmat r * vecMulVec u f)) =
      x * y0 := by
    rw [hNr, Matrix.mul_add, trace_add, trace_vecMulVec_mul_three,
      trace_vecMulVec_mul_three, hχu, hfrv, hχur, hfv, ← hα, ← hβ, hxαβ, hy0]
    field_simp
    linear_combination γ * h2
  have hΦτ : Φ (Nmat (g * tvmSL hfu 1 * g⁻¹)) ≠ 0 := by
    rw [hNτ, hΦdef, goodFun_apply]
    dsimp only
    rw [hY, hZ, hD, show (x * y0) ^ 2 + x * y0 * x = x ^ 2 * y0 * (y0 + 1) by ring,
      show (x * y0 + x * x + y0 * x) * (x * y0) ^ 2 + x * y0 * x * (x + y0 + x) ^ 2 =
        x ^ 2 * y0 ^ 2 * (x ^ 2 + y0) by
          linear_combination (x ^ 3 * y0 ^ 3 + 2 * x ^ 4 * y0 + 2 * x ^ 3 * y0 ^ 2) * h2,
      show (x * y0 + x * x + y0 * x + x * y0 * x) * (x * y0) ^ 2 +
          x * y0 * x * ((x + y0 + x) ^ 2 + x * y0 * x) = x ^ 2 * y0 ^ 3 * (x + 1) ^ 2 by
          linear_combination (x ^ 4 * y0 ^ 2 + 2 * x ^ 4 * y0 + 2 * x ^ 3 * y0 ^ 2) * h2]
    have := hx0
    have := hy00
    positivity
  obtain ⟨a, ha, haT, haΦ⟩ := exists_conjSet_veroneseRep_ne_zero hX hfu hsA
    (veroneseRep_goodFun x _ _) hΦ0 hΦτ
  refine ⟨a, ha, haT, ?_⟩
  rw [goodFun_apply] at haΦ
  simp only [ne_eq, mul_eq_zero, not_or] at haΦ ⊢
  obtain ⟨⟨⟨⟨⟨hy, hz⟩, hd⟩, he0⟩, he1⟩, he2⟩ := haΦ
  exact ⟨⟨⟨hx0, hy⟩, hz⟩, hd, he0, he1, he2⟩

end Third

end Cited.Halasi
