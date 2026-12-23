import DiameterSLn.External.Steinberg.Final

/-!
# Fixed points of `α` and their number

**E2, Frobenius step** (`frobenius_twist_of_iterate`).
`Cited.Steinberg.steinberg_eq_frobenius_twist` with the hypothesis `IsSteinberg` replaced by its
iterate clause alone: if `α : PGL ≃* PGL` is
`Int(h) ∘ f̃ ∘ γ^ε` and `α^[m] = (Fr^a)~` pointwise (`m ≥ 1`, `N ≥ 3`), then `ε m` is even,
`m ∣ a` and `f = Fr^(a/m)`. Same proof (uniqueness of the decomposition plus the field part of
`FrobPower.lean`), reusing its lemmas.

**E3** (`exists_fixedPGL_eq_of_iterate`). For `α` as above on `PGL_N(F̄_p)`, `N ≥ 3`, `a ≥ 1`:
`autClassification` decomposes `α`, E2 gives `f = Fr^e` with `e m = a`, and the body of
`steinbergThm_of_classification` (Lang: `exists_sl_adGL_frob_iff`; twisted Lang:
`exists_sl_adGL_twist_iff`; `fixedPGL_eq_of_forall`) gives `Fix α = Ad(g⁻¹ M g)`,
`g ∈ SL_N(F̄_p)`, `M ∈ {glFixed Fr^e, guFixed Fr^e}`, in the form of `SteinbergThm`.

**E4.** With `q = p^e`, `N = |n|`:
* `card_glFixed_le`: `|GL_N(q)| ≤ q^(N²)` (entries in `F_q`).
* `card_guFixed_le`: `|GU_N(q)| ≤ (q + 1)^N q^(N(N-1))`. Here `guFixed Fr^e` is
  `{x | Fr^e(x) xᵀ = 1}`. Entries lie in `F_{q²}` (`Fr²(x) = x`), and the rows are orthonormal for
  `h(u, v) = Σ_k u_k^q v_k` (`hermForm`, linear in `v`). Row by row (`card_frames_le`,
  `card_fibre_le`): given orthonormal `r_1, …, r_s`, the next row lies in
  `W = ⋂_j ker h(r_j, ·)`, of dimension `≤ N - s` (`W ∩ span(r) = 0`); if some `w ∈ W` has
  `h(w, w) = 1`, pick a coordinate `k` with `w_k ≠ 0` and write `v = v' + z w` with `v'_k = 0`;
  for fixed `v'`, `h(v, v) = 1` is a monic polynomial of degree `q + 1` in `z`
  (`card_hermForm_line_le`), so there are `≤ (q + 1) q^(2(N - s - 1))` choices.
* `card_guFixed_le_two_mul`: `≤ 2 q^(N²)` for `q ≥ 2N`, from `(q + 1)^N ≤ 2 q^N`
  (`(q + 1)^k (q - k) ≤ q^(k+1)`).
* `exists_scalars_glFixed`, `exists_scalars_guFixed`: `M` contains `≥ q - 1` scalars
  (`F_q^×`, resp. `μ_{q+1}`, which has `q + 1` elements since `X^(q+1) - 1` is separable).
* `card_map_adGL_conj_le`: `|Ad(g⁻¹ M g)| ≤ 4 q^(N² - 1)` for `q ≥ 2N`
  (`|Ad H| · #scalars ≤ |H|`, `card_map_adGL_mul_le`).
* `exists_fixedPGL_eq_and_card_le`: E3 and E4 together.
-/

open Matrix

namespace Cited.BajpaiDona

open Cited.Steinberg

section E2

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F] [IsAlgClosed F] {o : n}

/-- **E2, Frobenius step.** Version of `Cited.Steinberg.steinberg_eq_frobenius_twist` with only
the iterate hypothesis: if `α = Int(h) ∘ f̃ ∘ γ^ε` and `α^[m] = (Fr^a)~` (`m ≥ 1`), `N ≥ 3`,
then `ε m` is even, `m ∣ a` and `f = Fr^(a/m)`. -/
theorem frobenius_twist_of_iterate {p : ℕ} [Fact p.Prime] [CharP F p] [Algebra (ZMod p) F]
    [Algebra.IsAlgebraic (ZMod p) F] (hn : 3 ≤ Fintype.card n) {α : PGL F o ≃* PGL F o}
    {m a : ℕ} (hm : 1 ≤ m)
    (hit : ∀ A, α^[m] A = pglMapEquiv o (iterateFrobeniusEquiv F p a) A)
    {h : GL n F} {f : F ≃+* F} {ε : ℕ}
    (hdec : ∀ A, α A =
      (MulAut.conj (toPGL o h) * pglMapEquiv o f * gammaPGL o ^ ε : MulAut (PGL F o)) A) :
    Even (ε * m) ∧ m ∣ a ∧ f = iterateFrobeniusEquiv F p (a / m) := by
  have hσX : ⇑α = ⇑(MulAut.conj (toPGL o h) * pglMapEquiv o f * gammaPGL o ^ ε :
      MulAut (PGL F o)) :=
    _root_.funext hdec
  have hXm : (MulAut.conj (toPGL o h) * pglMapEquiv o f * gammaPGL o ^ ε) ^ m =
      pglMapEquiv o (iterateFrobeniusEquiv F p a) :=
    MulEquiv.ext fun A => by rw [mulAut_pow_apply, ← hσX, hit]
  obtain ⟨h', hh'⟩ := conj_mul_pglMapEquiv_mul_gammaPGL_pow_pow (o := o) h f ε m
  have h1 : MulAut.conj (toPGL o h') * pglMapEquiv o (f ^ m * (iterateFrobeniusEquiv F p a)⁻¹) *
      gammaPGL o ^ (ε * m) = 1 := by
    rw [pglMapEquiv_mul, pglMapEquiv_inv, mul_assoc (MulAut.conj _), mul_assoc,
      ← ((commute_gammaPGL_pglMapEquiv _).pow_left (ε * m)).inv_right.eq, ← mul_assoc,
      ← mul_assoc, ← hh', hXm, mul_inv_cancel]
  obtain ⟨hev, hf, -⟩ := eq_one_of_conj_mul_pglMapEquiv_mul_gammaPGL_pow_eq_one hn h1
  have hfm : f ^ m = iterateFrobeniusEquiv F p a := mul_inv_eq_one.1 hf
  obtain ⟨hdvd, hfe⟩ := eq_iterateFrobeniusEquiv_of_pow_eq f hm hfm
  exact ⟨hev, hdvd, hfe⟩

end E2

section E3

/-- **E3.** Let `N ≥ 3` and let `α` be an automorphism of the abstract group `PGL_N(F̄_p)` with
`α^[m] = (Fr^a)~` pointwise (`m, a ≥ 1`). Then `α = Int(h) ∘ (Fr^e)~ ∘ γ^ε` with `e m = a`, and
`Fix α = Ad(g⁻¹ M g)` with `g ∈ SL_N(F̄_p)` and `M = GL_N(p^e)` (`glFixed`) or `GU_N(p^e)`
(`guFixed`), in the form of `SteinbergThm`. This is the body of
`Cited.Steinberg.steinbergThm_of_classification`, run with `autClassification` at `N ≥ 3`. -/
theorem exists_fixedPGL_eq_of_iterate (p : ℕ) [Fact p.Prime] {n : Type} [Fintype n]
    [DecidableEq n] (o : n) (hn : 3 ≤ Fintype.card n)
    (α : PGL (AlgebraicClosure (ZMod p)) o ≃* PGL (AlgebraicClosure (ZMod p)) o) {m a : ℕ}
    (hm : 1 ≤ m) (ha : 1 ≤ a)
    (hit : ∀ A, α^[m] A = pglMapEquiv o (iterateFrobeniusEquiv _ p a) A) :
    ∃ (g : SpecialLinearGroup n (AlgebraicClosure (ZMod p))) (e : ℕ)
      (M : Subgroup (GL n (AlgebraicClosure (ZMod p)))), 1 ≤ e ∧ e * m = a ∧
      (M = glFixed (iterateFrobenius _ p e) ∨ M = guFixed (iterateFrobenius _ p e)) ∧
      fixedPGL o (α : PGL (AlgebraicClosure (ZMod p)) o →* PGL (AlgebraicClosure (ZMod p)) o) =
        (M.map (MulAut.conj (SpecialLinearGroup.toGL g)⁻¹).toMonoidHom).map (adGL o) := by
  set K := AlgebraicClosure (ZMod p)
  obtain ⟨h, f, ε, hdec⟩ := autClassification p n o hn α
  obtain ⟨-, hdvd, hf⟩ := frobenius_twist_of_iterate hn hm hit hdec
  set e := a / m with he_def
  have hem : e * m = a := Nat.div_mul_cancel hdvd
  have he : 1 ≤ e := Nat.div_pos (Nat.le_of_dvd ha hdvd) hm
  have hσe : ∀ A, α A = (MulAut.conj (toPGL o h) * pglMapEquiv o (iterateFrobeniusEquiv K p e) *
      gammaPGL o ^ ε : MulAut (PGL K o)) A := fun A => by rw [hdec, hf]
  rcases Nat.even_or_odd ε with hε | hε
  · obtain ⟨g, hg⟩ := exists_sl_adGL_frob_iff (K := K) (p := p) he o h
    refine ⟨g, e, _, he, hem, Or.inl rfl, fixedPGL_eq_of_forall o _ fun x => ?_⟩
    change α _ = _ ↔ _
    rw [hσe, gammaPGL_pow_even o hε, mul_one, MulAut.mul_apply, pglMapEquiv_toPGL,
      ← toPGL_conj, toPGL_eq_toPGL_iff_adGL]
    exact hg x _ rfl
  · obtain ⟨g, hg⟩ := exists_sl_adGL_twist_iff (K := K) (p := p) he o h
    refine ⟨g, e, _, he, hem, Or.inr rfl, fixedPGL_eq_of_forall o _ fun x => ?_⟩
    change α _ = _ ↔ _
    rw [hσe, gammaPGL_pow_odd o hε, MulAut.mul_apply, MulAut.mul_apply, gammaPGL_toPGL,
      pglMapEquiv_toPGL, ← toPGL_conj, toPGL_eq_toPGL_iff_adGL]
    refine hg x _ ?_
    set φ := iterateFrobenius K p e
    have hone : (1 : Matrix n n K).map φ = 1 := Matrix.map_one _ (map_zero φ) (map_one φ)
    change ((x⁻¹).valᵀ).map φ * (x.val.map φ)ᵀ = 1
    rw [Matrix.transpose_map, ← Matrix.transpose_mul, ← Matrix.map_mul, Units.mul_inv, hone,
      Matrix.transpose_one]

end E3

section Count

open Polynomial

variable {L : Type*} [Field L] {n : Type*} [Fintype n] (φ : L →+* L)

/-- The sesquilinear form `h(u, v) = Σ_k φ(u_k) v_k`. -/
def hermForm (u v : n → L) : L := ∑ k, φ (u k) * v k

/-- `v ↦ h(u, v)` as a linear map. -/
def hermFormLin (u : n → L) : (n → L) →ₗ[L] L where
  toFun v := hermForm φ u v
  map_add' v w := by simp [hermForm, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by simp [hermForm, Finset.mul_sum, mul_left_comm]

@[simp] theorem hfLin_apply (u v : n → L) : hermFormLin φ u v = hermForm φ u v := rfl

theorem hermForm_add_left (u u' v : n → L) :
    hermForm φ (u + u') v = hermForm φ u v + hermForm φ u' v := by
  simp [hermForm, add_mul, Finset.sum_add_distrib]

theorem hermForm_smul_left (c : L) (u v : n → L) :
    hermForm φ (c • u) v = φ c * hermForm φ u v := by
  simp [hermForm, Finset.mul_sum, mul_assoc]

theorem hermForm_add_right (u v v' : n → L) :
    hermForm φ u (v + v') = hermForm φ u v + hermForm φ u v' :=
  (hermFormLin φ u).map_add v v'

theorem hermForm_smul_right (c : L) (u v : n → L) :
    hermForm φ u (c • v) = c * hermForm φ u v :=
  (hermFormLin φ u).map_smul c v

/-- At most `q + 1` solutions `z` of `h(v + z w, v + z w) = 1` when `h(w, w) = 1`. -/
theorem card_hermForm_line_le [Finite L] {q : ℕ} (hφ : ∀ z, φ z = z ^ q) (hq : 1 ≤ q)
    (v w : n → L) (hw : hermForm φ w w = 1) :
    Nat.card {z : L // hermForm φ (v + z • w) (v + z • w) = 1} ≤ q + 1 := by
  classical
  set R : L[X] := C (hermForm φ w v) * X ^ q + C (hermForm φ v w) * X + C (hermForm φ v v - 1)
  set P : L[X] := X ^ (q + 1) + R
  have hdeg : R.degree < ↑(q + 1) := by
    refine lt_of_le_of_lt (b := (q : WithBot ℕ)) ?_ (by exact_mod_cast Nat.lt_succ_self q)
    simp only [R]
    compute_degree
    exact max_le le_rfl (by exact_mod_cast hq)
  have hP : P.Monic := monic_X_pow_add hdeg
  have hPnd : P.natDegree = q + 1 := by
    rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  have hroot : ∀ z : L, hermForm φ (v + z • w) (v + z • w) = 1 → z ∈ P.roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, mem_roots hP.ne_zero, IsRoot]
    have : P.eval z = hermForm φ (v + z • w) (v + z • w) - 1 := by
      simp only [P, R, eval_add, eval_pow, eval_X, eval_mul, eval_C, hermForm_add_left,
        hermForm_add_right,
        hermForm_smul_left, hermForm_smul_right, hw, hφ]
      ring
    rw [this, hz, sub_self]
  classical
  calc Nat.card {z : L // hermForm φ (v + z • w) (v + z • w) = 1}
      ≤ Nat.card P.roots.toFinset :=
        Nat.card_le_card_of_injective (fun z => ⟨z.1, hroot z.1 z.2⟩)
          (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))
    _ = P.roots.toFinset.card := Nat.card_eq_finsetCard _
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := card_roots' P
    _ = q + 1 := hPnd

/-- **Row step of the hermitian count.** If `r_1, …, r_s` are orthonormal for `h`, the vectors `v`
with `h(r_j, v) = 0` for all `j` and `h(v, v) = 1` number at most `(q + 1) Q^(N - s - 1)`,
`Q = |L|`: they lie in the space `W = ⋂ ker h(r_j, ·)` of dimension `≤ N - s`, and on each line
`v' + L w` (`w` one such vector) the condition is a polynomial of degree `q + 1` in the
coordinate. -/
theorem card_fibre_le [Finite L] {q : ℕ} (hφ : ∀ z, φ z = z ^ q) (hq : 1 ≤ q) {s : ℕ}
    (r : Fin s → n → L) (hr : ∀ i j, hermForm φ (r i) (r j) = if i = j then 1 else 0) :
    Nat.card {v : n → L // (∀ j, hermForm φ (r j) v = 0) ∧ hermForm φ v v = 1} ≤
      (q + 1) * Nat.card L ^ (Fintype.card n - s - 1) := by
  classical
  have := Fintype.ofFinite L
  set W : Submodule L (n → L) := ⨅ j, LinearMap.ker (hermFormLin φ (r j)) with hW
  have hmemW : ∀ v, v ∈ W ↔ ∀ j, hermForm φ (r j) v = 0 := fun v => by
    simp [W, Submodule.mem_iInf]
  have hsum : ∀ (c : Fin s → L) i, hermForm φ (r i) (∑ j, c j • r j) = c i := fun c i => by
    rw [← hfLin_apply, map_sum]
    simp [hr]
  have hli : LinearIndependent L r := Fintype.linearIndependent_iff.2 fun g hg i => by
    have := hsum g i
    rwa [hg, show hermForm φ (r i) 0 = 0 by simp [hermForm], eq_comm] at this
  set S := Submodule.span L (Set.range r)
  have hS : Module.finrank L S = s := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hWS : W ⊓ S = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun L).1 hv.2
    have hc : ∀ i, c i = 0 := fun i => by rw [← hsum c i]; exact (hmemW _).1 hv.1 i
    simp [hc]
  have hdim : Module.finrank L W + s ≤ Fintype.card n := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq W S
    rw [hWS, finrank_bot, add_zero, hS] at h1
    rw [← h1, ← Module.finrank_fintype_fun_eq_card (R := L)]
    exact Submodule.finrank_le _
  rcases isEmpty_or_nonempty {v : n → L // (∀ j, hermForm φ (r j) v = 0) ∧ hermForm φ v v = 1}
    with he | hne
  · rw [Nat.card_of_isEmpty]; exact Nat.zero_le _
  obtain ⟨w, hwW, hww⟩ := hne.some
  have hwW' : w ∈ W := (hmemW w).2 hwW
  obtain ⟨k, hk⟩ : ∃ k, w k ≠ 0 := by
    by_contra! h0
    have : w = 0 := funext h0
    rw [this, show hermForm φ (0 : n → L) 0 = 0 by simp [hermForm]] at hww
    exact zero_ne_one hww
  set W' : Submodule L (n → L) := W ⊓ LinearMap.ker (LinearMap.proj k) with hW'
  have hlt : W' < W := lt_of_le_of_ne inf_le_left fun h => by
    have : w ∈ W' := h ▸ hwW'
    exact hk this.2
  have hdim' : Module.finrank L W' ≤ Fintype.card n - s - 1 := by
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  have := Fintype.ofFinite W'
  let f : {v : n → L // (∀ j, hermForm φ (r j) v = 0) ∧ hermForm φ v v = 1} →
      Σ v' : W', {z : L // hermForm φ ((v' : n → L) + z • w) ((v' : n → L) + z • w) = 1} := fun v =>
    ⟨⟨v.1 - (v.1 k / w k) • w, W.sub_mem ((hmemW _).2 v.2.1) (W.smul_mem _ hwW'), by
        simp [div_mul_cancel₀ _ hk]⟩, ⟨v.1 k / w k, by simpa using v.2.2⟩⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    have h1 : ((f a).1 : n → L) = (f b).1 := by rw [hab]
    have h2 : ((f a).2 : L) = (f b).2 := by rw [hab]
    have ha : a.1 = ((f a).1 : n → L) + ((f a).2 : L) • w := by simp [f]
    have hb : b.1 = ((f b).1 : n → L) + ((f b).2 : L) • w := by simp [f]
    exact Subtype.ext (by rw [ha, hb]; exact congrArg₂ (· + · • w) h1 h2)
  have hQ : 1 ≤ Nat.card L := Nat.card_pos
  calc Nat.card {v : n → L // (∀ j, hermForm φ (r j) v = 0) ∧ hermForm φ v v = 1}
      ≤ Nat.card (Σ v' : W',
          {z : L // hermForm φ ((v' : n → L) + z • w) ((v' : n → L) + z • w) = 1}) :=
        Nat.card_le_card_of_injective f hf_inj
    _ = ∑ v' : W',
          Nat.card {z : L // hermForm φ ((v' : n → L) + z • w) ((v' : n → L) + z • w) = 1} :=
        Nat.card_sigma
    _ ≤ ∑ _v' : W', (q + 1) :=
        Finset.sum_le_sum fun v' _ => card_hermForm_line_le φ hφ hq _ w hww
    _ = (q + 1) * Nat.card W' := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card, mul_comm]
    _ = (q + 1) * Nat.card L ^ Module.finrank L W' := by
        rw [Module.natCard_eq_pow_finrank (K := L) (V := W')]
    _ ≤ (q + 1) * Nat.card L ^ (Fintype.card n - s - 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hQ hdim')

/-- Orthonormal `s`-frames for `h`. -/
def HermFrames (s : ℕ) : Type _ :=
  {r : Fin s → n → L // ∀ i j, hermForm φ (r i) (r j) = if i = j then 1 else 0}

instance [Finite L] (s : ℕ) : Finite (HermFrames (n := n) φ s) := by
  unfold HermFrames; infer_instance

/-- **The hermitian count, row by row.** There are at most
`(q + 1)^s Q^(Σ_{b < s} (N - b - 1))` orthonormal `s`-frames. -/
theorem card_frames_le [Finite L] {q : ℕ} (hφ : ∀ z, φ z = z ^ q) (hq : 1 ≤ q) (s : ℕ) :
    Nat.card (HermFrames (n := n) φ s) ≤
      (q + 1) ^ s * Nat.card L ^ (∑ b ∈ Finset.range s, (Fintype.card n - b - 1)) := by
  induction s with
  | zero =>
    simp only [pow_zero, Finset.range_zero, Finset.sum_empty, mul_one]
    unfold HermFrames
    exact (Finite.card_subtype_le _).trans (by rw [Nat.card_unique])
  | succ s ih =>
    classical
    have := Fintype.ofFinite (HermFrames (n := n) φ s)
    let g : HermFrames (n := n) φ (s + 1) → Σ r : HermFrames (n := n) φ s,
        {v : n → L // (∀ j, hermForm φ (r.1 j) v = 0) ∧ hermForm φ v v = 1} := fun r' =>
      ⟨⟨Fin.init r'.1, fun i j => by simpa [Fin.init] using r'.2 i.castSucc j.castSucc⟩,
        ⟨r'.1 (Fin.last s), fun j => by
          simpa [Fin.init, (Fin.castSucc_lt_last j).ne] using r'.2 j.castSucc (Fin.last s),
          by simpa using r'.2 (Fin.last s) (Fin.last s)⟩⟩
    have hg : Function.Injective g := by
      intro a b hab
      have h1 : Fin.init a.1 = Fin.init b.1 := congrArg (fun x => x.1.1) hab
      have h2 : a.1 (Fin.last s) = b.1 (Fin.last s) :=
        congrArg (fun x => (x.2 : n → L)) hab
      apply Subtype.ext
      rw [← Fin.snoc_init_self a.1, ← Fin.snoc_init_self b.1, h1, h2]
    calc Nat.card (HermFrames (n := n) φ (s + 1))
        ≤ Nat.card (Σ r : HermFrames (n := n) φ s,
            {v : n → L // (∀ j, hermForm φ (r.1 j) v = 0) ∧ hermForm φ v v = 1}) :=
          Nat.card_le_card_of_injective g hg
      _ = ∑ r : HermFrames (n := n) φ s,
            Nat.card {v : n → L // (∀ j, hermForm φ (r.1 j) v = 0) ∧ hermForm φ v v = 1} :=
          Nat.card_sigma
      _ ≤ ∑ _r : HermFrames (n := n) φ s, (q + 1) * Nat.card L ^ (Fintype.card n - s - 1) :=
          Finset.sum_le_sum fun r _ => card_fibre_le φ hφ hq r.1 r.2
      _ = Nat.card (HermFrames (n := n) φ s) *
            ((q + 1) * Nat.card L ^ (Fintype.card n - s - 1)) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
      _ ≤ (q + 1) ^ s * Nat.card L ^ (∑ b ∈ Finset.range s, (Fintype.card n - b - 1)) *
            ((q + 1) * Nat.card L ^ (Fintype.card n - s - 1)) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [Finset.sum_range_succ, pow_add, pow_succ]; ring

end Count

section Unitary

theorem sum_range_sub_sub_one_mul_two (N : ℕ) :
    (∑ b ∈ Finset.range N, (N - b - 1)) * 2 = N * (N - 1) := by
  rw [← Finset.sum_range_id_mul_two, ← Finset.sum_range_reflect]
  congr 1
  refine Finset.sum_congr rfl fun b hb => ?_
  have := Finset.mem_range.1 hb
  omega

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K] [CharP K p]
  [IsAlgClosed K] {n : Type*} [Fintype n] [DecidableEq n]

omit [IsAlgClosed K] in
theorem mem_frobField_of_mem_glFixed {e : ℕ} {x : GL n K}
    (hx : x ∈ glFixed (iterateFrobenius K p e)) (i j : n) : x.val i j ∈ frobField p K e := by
  have := congrFun (congrFun ((mem_glFixed).1 hx) i) j
  rwa [Matrix.map_apply, iterateFrobenius_def] at this

omit [IsAlgClosed K] in
/-- Entries of `x ∈ GU_N(q)` lie in `F_{q²}`: `Fr²(x) = x`. -/
theorem mem_frobField_of_mem_guFixed {e : ℕ} {x : GL n K}
    (hx : x ∈ guFixed (iterateFrobenius K p e)) (i j : n) :
    x.val i j ∈ frobField p K (2 * e) := by
  set φ := iterateFrobenius K p e
  have h0 : x.val.map φ * x.valᵀ = 1 := (mem_guFixed).1 hx
  have h1 : (x.val.map φ)ᵀ * x.val = 1 := by
    have := mul_eq_one_comm.1 h0
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose this
  have h2 : (x.val.map φ).map φ * (x.val.map φ)ᵀ = 1 := by
    have := congrArg (fun M => M.map φ) h0
    simpa [Matrix.map_mul, Matrix.transpose_map] using this
  have h3 : (x.val.map φ).map φ = x.val := by
    calc (x.val.map φ).map φ = (x.val.map φ).map φ * ((x.val.map φ)ᵀ * x.val) := by
          rw [h1, Matrix.mul_one]
      _ = x.val := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  have := congrFun (congrFun h3 i) j
  rw [Matrix.map_apply, Matrix.map_apply] at this
  rw [mem_frobField, two_mul, pow_add, pow_mul]
  simpa only [φ, iterateFrobenius_def] using this

/-- **E4.** `|GL_N(q)| ≤ q^(N²)`, `q = p^e`. -/
theorem card_glFixed_le {e : ℕ} (he : 1 ≤ e) :
    Nat.card (glFixed (n := n) (iterateFrobenius K p e)) ≤ (p ^ e) ^ (Fintype.card n ^ 2) := by
  have : NeZero e := ⟨by omega⟩
  let f : glFixed (n := n) (iterateFrobenius K p e) → n → n → frobField p K e := fun x i j =>
    ⟨x.1.val i j, mem_frobField_of_mem_glFixed x.2 i j⟩
  have hf : Function.Injective f := fun x y hxy => Subtype.ext <| Units.ext <| Matrix.ext
    fun i j => congrArg Subtype.val (congrFun (congrFun hxy i) j)
  calc _ ≤ Nat.card (n → n → frobField p K e) := Nat.card_le_card_of_injective f hf
    _ = _ := by
      rw [Nat.card_fun, Nat.card_fun, natCard_frobField (by omega), Nat.card_eq_fintype_card,
        ← pow_mul, sq]

instance finite_glFixed (e : ℕ) [NeZero e] : Finite (glFixed (n := n) (iterateFrobenius K p e)) :=
  Finite.of_injective (fun x : glFixed (n := n) (iterateFrobenius K p e) =>
      fun i j => (⟨x.1.val i j, mem_frobField_of_mem_glFixed x.2 i j⟩ : frobField p K e))
    fun _ _ hxy => Subtype.ext <| Units.ext <| Matrix.ext
      fun i j => congrArg Subtype.val (congrFun (congrFun hxy i) j)

instance finite_guFixed (e : ℕ) [NeZero e] : Finite (guFixed (n := n) (iterateFrobenius K p e)) :=
  have : NeZero (2 * e) := ⟨by have := NeZero.ne e; omega⟩
  Finite.of_injective (fun x : guFixed (n := n) (iterateFrobenius K p e) =>
      fun i j => (⟨x.1.val i j, mem_frobField_of_mem_guFixed x.2 i j⟩ : frobField p K (2 * e)))
    fun _ _ hxy => Subtype.ext <| Units.ext <| Matrix.ext
      fun i j => congrArg Subtype.val (congrFun (congrFun hxy i) j)

/-- **E4.** `|GU_N(q)| ≤ (q + 1)^N q^(N(N-1))`, `q = p^e`: the rows of `x ∈ GU_N(q)` are an
orthonormal frame in `F_{q²}^N` for `h(u, v) = Σ u_k^q v_k` (`card_frames_le`). -/
theorem card_guFixed_le {e : ℕ} (he : 1 ≤ e) :
    Nat.card (guFixed (n := n) (iterateFrobenius K p e)) ≤
      (p ^ e + 1) ^ Fintype.card n * (p ^ e) ^ (Fintype.card n * (Fintype.card n - 1)) := by
  have : NeZero (2 * e) := ⟨by omega⟩
  set L := frobField p K (2 * e)
  have : CharP L p := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  set φL := iterateFrobenius L p e
  have hφL : ∀ z, φL z = z ^ p ^ e := fun z => iterateFrobenius_def p e z
  have hq : 1 ≤ p ^ e := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  set N := Fintype.card n
  set E : Fin N ≃ n := (Fintype.equivFin n).symm
  have hcoe : ∀ u v : n → L,
      ((hermForm φL u v : L) : K) = ∑ k, ((u k : K)) ^ p ^ e * (v k : K) := by
    intro u v
    simp [hermForm, hφL]
  let f : guFixed (n := n) (iterateFrobenius K p e) → HermFrames (n := n) φL N := fun x =>
    ⟨fun i k => ⟨x.1.val (E i) k, mem_frobField_of_mem_guFixed x.2 _ _⟩, fun i j => by
      apply Subtype.ext
      rw [hcoe]
      have h0 := congrFun (congrFun ((mem_guFixed).1 x.2) (E i)) (E j)
      rw [Matrix.mul_apply] at h0
      simp only [Matrix.map_apply, Matrix.transpose_apply, iterateFrobenius_def,
        Matrix.one_apply, E.injective.eq_iff] at h0
      rw [h0]
      split_ifs <;> simp⟩
  have hf : Function.Injective f := fun x y hxy => Subtype.ext <| Units.ext <| Matrix.ext
    fun i k => by
      have := congrArg Subtype.val (congrFun (congrFun (congrArg Subtype.val hxy) (E.symm i)) k)
      simpa [f] using this
  have hL : Nat.card L = (p ^ e) ^ 2 := by
    rw [natCard_frobField (by omega), ← pow_mul, mul_comm]
  calc _ ≤ Nat.card (HermFrames (n := n) φL N) := Nat.card_le_card_of_injective f hf
    _ ≤ (p ^ e + 1) ^ N * Nat.card L ^ (∑ b ∈ Finset.range N, (N - b - 1)) :=
        card_frames_le φL hφL hq N
    _ = _ := by rw [hL, ← pow_mul, mul_comm 2, sum_range_sub_sub_one_mul_two]

/-- `(q + 1)^k (q - k) ≤ q^(k + 1)` for `k ≤ q`. -/
theorem succ_pow_mul_sub_le {q : ℕ} : ∀ k, k ≤ q → (q + 1) ^ k * (q - k) ≤ q ^ (k + 1)
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := succ_pow_mul_sub_le (q := q) k (by omega)
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h1 : (k + 1 + t + 1) * (k + 1 + t - (k + 1)) ≤ (k + 1 + t) * (k + 1 + t - k) := by
      rw [show k + 1 + t - (k + 1) = t by omega, show k + 1 + t - k = t + 1 by omega]
      nlinarith
    calc (k + 1 + t + 1) ^ (k + 1) * (k + 1 + t - (k + 1))
        = (k + 1 + t + 1) ^ k * ((k + 1 + t + 1) * (k + 1 + t - (k + 1))) := by ring
      _ ≤ (k + 1 + t + 1) ^ k * ((k + 1 + t) * (k + 1 + t - k)) := Nat.mul_le_mul_left _ h1
      _ = (k + 1 + t) * ((k + 1 + t + 1) ^ k * (k + 1 + t - k)) := by ring
      _ ≤ (k + 1 + t) * (k + 1 + t) ^ (k + 1) := Nat.mul_le_mul_left _ ih
      _ = (k + 1 + t) ^ (k + 1 + 1) := by ring

/-- `(q + 1)^N ≤ 2 q^N` for `q ≥ 2N`. -/
theorem succ_pow_le_two_mul_pow {q N : ℕ} (hq : 2 * N ≤ q) (hq0 : 1 ≤ q) :
    (q + 1) ^ N ≤ 2 * q ^ N := by
  have h := succ_pow_mul_sub_le N (by omega : N ≤ q)
  have h2 : (q + 1) ^ N * q ≤ 2 * q ^ N * q := by
    calc (q + 1) ^ N * q ≤ (q + 1) ^ N * (2 * (q - N)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * ((q + 1) ^ N * (q - N)) := by ring
      _ ≤ 2 * q ^ (N + 1) := Nat.mul_le_mul_left _ h
      _ = 2 * q ^ N * q := by ring
  exact Nat.le_of_mul_le_mul_right h2 hq0

/-- **E4.** `|GU_N(q)| ≤ 2 q^(N²)` for `q ≥ 2N`. -/
theorem card_guFixed_le_two_mul {e : ℕ} (he : 1 ≤ e) (hq : 2 * Fintype.card n ≤ p ^ e) :
    Nat.card (guFixed (n := n) (iterateFrobenius K p e)) ≤
      2 * (p ^ e) ^ (Fintype.card n ^ 2) := by
  have hq0 : 1 ≤ p ^ e := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  calc _ ≤ _ := card_guFixed_le (K := K) (n := n) he
    _ ≤ 2 * (p ^ e) ^ Fintype.card n * (p ^ e) ^ (Fintype.card n * (Fintype.card n - 1)) :=
        Nat.mul_le_mul_right _ (succ_pow_le_two_mul_pow hq hq0)
    _ = _ := by
      rw [mul_assoc, ← pow_add]
      congr 2
      rcases Nat.eq_zero_or_pos (Fintype.card n) with h | h
      · rw [h]; rfl
      · obtain ⟨k, hk⟩ : ∃ k, Fintype.card n = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
        rw [hk, Nat.add_sub_cancel]; ring

/-- `|M| ≤ 2 q^(N²)` for `M = GL_N(q)` or `GU_N(q)`, `q ≥ 2N`. -/
theorem card_le_two_mul {e : ℕ} (he : 1 ≤ e) (hq : 2 * Fintype.card n ≤ p ^ e)
    {M : Subgroup (GL n K)}
    (hM : M = glFixed (iterateFrobenius K p e) ∨ M = guFixed (iterateFrobenius K p e)) :
    Nat.card M ≤ 2 * (p ^ e) ^ (Fintype.card n ^ 2) := by
  rcases hM with rfl | rfl
  · exact (card_glFixed_le he).trans (Nat.le_mul_of_pos_left _ two_pos)
  · exact card_guFixed_le_two_mul he hq

omit [IsAlgClosed K] in
/-- If `H ≤ GL_N` is finite and contains the scalars `c ∈ s`, then `|Ad H| · |s| ≤ |H|`. -/
theorem card_map_adGL_mul_le (o : n) (H : Subgroup (GL n K)) [Finite H] (s : Set Kˣ)
    (hs : ∀ c ∈ s, GeneralLinearGroup.scalar n c ∈ H) :
    Nat.card (H.map (adGL o)) * Nat.card s ≤ Nat.card H := by
  set φ := (adGL o).comp H.subtype
  have hr : φ.range = H.map (adGL o) := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have h1 := Subgroup.card_mul_index φ.ker
  rw [Subgroup.index_ker, hr] at h1
  rw [← h1, mul_comm (Nat.card φ.ker)]
  refine Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective
    (fun c => ⟨⟨_, hs c.1 c.2⟩, by simp [φ, adGL_scalar]⟩) fun c d hcd => ?_)
  have h := congrArg (fun x : φ.ker => ((x : H) : GL n K).val o o) hcd
  simp only [scalar_val, Matrix.diagonal_apply_eq] at h
  exact Subtype.ext (Units.ext h)

/-- `F_q^×`, as scalars: at least `q - 1` of them lie in `GL_N(q)`. -/
theorem exists_scalars_glFixed {e : ℕ} (he : 1 ≤ e) :
    ∃ s : Set Kˣ, p ^ e - 1 ≤ Nat.card s ∧
      ∀ c ∈ s, GeneralLinearGroup.scalar n c ∈ glFixed (iterateFrobenius K p e) := by
  have : NeZero e := ⟨by omega⟩
  refine ⟨{c | (c : K) ∈ frobField p K e}, ?_, fun c hc => ?_⟩
  · let f : (frobField p K e)ˣ → {c : Kˣ | (c : K) ∈ frobField p K e} := fun u =>
      ⟨Units.map ((algebraMap (frobField p K e) K : frobField p K e →+* K) :
        frobField p K e →* K) u, by simp⟩
    have hf : Function.Injective f := fun u v huv => Units.ext <| Subtype.ext <| by
      have := congrArg (fun x : {c : Kˣ | (c : K) ∈ frobField p K e} => ((x : Kˣ) : K)) huv
      simpa [f] using this
    have : Finite {c : Kˣ | (c : K) ∈ frobField p K e} :=
      Finite.of_injective (fun c => (⟨(c.1 : K), c.2⟩ : frobField p K e)) fun c d h =>
        Subtype.ext (Units.ext (congrArg Subtype.val h))
    have := Nat.card_le_card_of_injective f hf
    rwa [Nat.card_units, natCard_frobField (by omega)] at this
  · rw [mem_glFixed, scalar_val, Matrix.diagonal_map (map_zero _)]
    congr 1
    funext i
    exact (iterateFrobenius_def p e _).trans hc

omit [Algebra (ZMod p) K] in
/-- `μ_{q+1}`, as scalars: `q + 1 ≥ q - 1` of them lie in `GU_N(q)`. -/
theorem exists_scalars_guFixed {e : ℕ} (he : 1 ≤ e) :
    ∃ s : Set Kˣ, p ^ e - 1 ≤ Nat.card s ∧
      ∀ c ∈ s, GeneralLinearGroup.scalar n c ∈ guFixed (iterateFrobenius K p e) := by
  classical
  refine ⟨{c | (c : K) ^ (p ^ e + 1) = 1}, ?_, fun c hc => ?_⟩
  · set P : Polynomial K := Polynomial.X ^ (p ^ e + 1) - Polynomial.C 1
    have hcast : ((p ^ e + 1 : ℕ) : K) ≠ 0 := by
      rw [Nat.cast_add, Nat.cast_pow, CharP.cast_eq_zero K p, zero_pow (by omega), zero_add,
        Nat.cast_one]
      exact one_ne_zero
    have hsep : P.Separable := Polynomial.separable_X_pow_sub_C 1 hcast one_ne_zero
    have hP0 : P ≠ 0 := hsep.ne_zero
    have hcard := Polynomial.card_rootSet_eq_natDegree (K := K) hsep (IsAlgClosed.splits _)
    have hdeg : P.natDegree = p ^ e + 1 := by
      simp only [P, map_one]
      exact Polynomial.natDegree_X_pow_sub_C
    have hmem : ∀ z ∈ P.rootSet K, z ^ (p ^ e + 1) = 1 := fun z hz => by
      rw [Polynomial.mem_rootSet] at hz
      simpa [P, sub_eq_zero] using hz.2
    let f : P.rootSet K → {c : Kˣ | (c : K) ^ (p ^ e + 1) = 1} := fun z =>
      ⟨Units.mk0 z.1 fun h0 => by
        have := hmem z.1 z.2
        rw [h0, zero_pow (by omega)] at this
        exact zero_ne_one this, hmem z.1 z.2⟩
    have hf : Function.Injective f := fun z w hzw => Subtype.ext <| by
      have := congrArg (fun x : {c : Kˣ | (c : K) ^ (p ^ e + 1) = 1} => ((x : Kˣ) : K)) hzw
      simpa [f] using this
    have : Finite {c : Kˣ | (c : K) ^ (p ^ e + 1) = 1} :=
      Finite.of_injective (fun c => (⟨(c.1 : K), by
          rw [Polynomial.mem_rootSet]
          refine ⟨hP0, ?_⟩
          have hc : (c.1 : K) ^ (p ^ e + 1) = 1 := c.2
          simp [P, hc]⟩ : P.rootSet K)) fun c d h =>
        Subtype.ext (Units.ext (congrArg Subtype.val h))
    have := Nat.card_le_card_of_injective f hf
    rw [Nat.card_eq_fintype_card (α := P.rootSet K), hcard, hdeg] at this
    omega
  · rw [mem_guFixed, scalar_val, Matrix.diagonal_map (map_zero _), Matrix.diagonal_transpose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    rw [iterateFrobenius_def, ← pow_succ]
    exact hc

/-- **E4.** `|Ad(g⁻¹ M g)| ≤ 4 q^(N² - 1)` for `M = GL_N(q)` or `GU_N(q)`, `q = p^e ≥ 2N`:
`|M| ≤ 2 q^(N²)` and `M` contains at least `q - 1` scalars. -/
theorem card_map_adGL_conj_le {e : ℕ} (he : 1 ≤ e) (hq : 2 * Fintype.card n ≤ p ^ e) (o : n)
    (g : SpecialLinearGroup n K) {M : Subgroup (GL n K)}
    (hM : M = glFixed (iterateFrobenius K p e) ∨ M = guFixed (iterateFrobenius K p e)) :
    Nat.card ((M.map (MulAut.conj (SpecialLinearGroup.toGL g)⁻¹).toMonoidHom).map (adGL o)) ≤
      4 * (p ^ e) ^ (Fintype.card n ^ 2 - 1) := by
  have : NeZero e := ⟨by omega⟩
  have hfin : Finite M := by rcases hM with rfl | rfl <;> infer_instance
  set M' := M.map (MulAut.conj (SpecialLinearGroup.toGL g)⁻¹).toMonoidHom
  have hM' : Nat.card M' = Nat.card M :=
    Subgroup.card_map_of_injective (MulEquiv.injective _)
  have : Finite M' := Nat.finite_of_card_ne_zero (by rw [hM']; exact Nat.card_pos.ne')
  obtain ⟨s, hs, hsM⟩ : ∃ s : Set Kˣ, p ^ e - 1 ≤ Nat.card s ∧
      ∀ c ∈ s, GeneralLinearGroup.scalar n c ∈ M := by
    rcases hM with rfl | rfl
    · exact exists_scalars_glFixed he
    · exact exists_scalars_guFixed he
  have hsM' : ∀ c ∈ s, GeneralLinearGroup.scalar n c ∈ M' := fun c hc =>
    ⟨_, hsM c hc, by
      have hcomm : (SpecialLinearGroup.toGL g)⁻¹ * GeneralLinearGroup.scalar n c =
          GeneralLinearGroup.scalar n c * (SpecialLinearGroup.toGL g)⁻¹ :=
        Units.ext (by rw [Units.val_mul, Units.val_mul, scalar_val, ← Matrix.smul_one_eq_diagonal,
          Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul])
      rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hcomm, mul_inv_cancel_right]⟩
  have h1 := card_map_adGL_mul_le o M' s hsM'
  have h2 := card_le_two_mul (K := K) he hq hM
  set q := p ^ e
  have hq2 : 2 ≤ q := (Fact.out : p.Prime).two_le.trans
    (by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos he)
  have hN : 1 ≤ Fintype.card n ^ 2 := Nat.one_le_pow _ _ (Fintype.card_pos_iff.2 ⟨o⟩)
  set X := q ^ (Fintype.card n ^ 2 - 1)
  have hqX : q ^ (Fintype.card n ^ 2) = q * X := by
    rw [← pow_succ', Nat.sub_add_cancel hN]
  have key : Nat.card (M'.map (adGL o)) * (q - 1) ≤ 4 * X * (q - 1) :=
    calc Nat.card (M'.map (adGL o)) * (q - 1) ≤ Nat.card (M'.map (adGL o)) * Nat.card s :=
          Nat.mul_le_mul_left _ hs
      _ ≤ Nat.card M' := h1
      _ ≤ 2 * (q * X) := by rw [hM', ← hqX]; exact h2
      _ ≤ 4 * X * (q - 1) := by
          have : q ≤ 2 * (q - 1) := by omega
          nlinarith
  exact Nat.le_of_mul_le_mul_right key (by omega)

end Unitary

section Assembly

/-- **E3 + E4.** For `α` as in `exists_fixedPGL_eq_of_iterate`: `Fix α = Ad(g⁻¹ M g)` with
`M = GL_N(q)` or `GU_N(q)`, `q = p^e`, `e m = a`, and `|Fix α| ≤ 4 q^(N² - 1)` once `q ≥ 2N`. -/
theorem exists_fixedPGL_eq_and_card_le (p : ℕ) [Fact p.Prime] {n : Type} [Fintype n]
    [DecidableEq n] (o : n) (hn : 3 ≤ Fintype.card n)
    (α : PGL (AlgebraicClosure (ZMod p)) o ≃* PGL (AlgebraicClosure (ZMod p)) o) {m a : ℕ}
    (hm : 1 ≤ m) (ha : 1 ≤ a)
    (hit : ∀ A, α^[m] A = pglMapEquiv o (iterateFrobeniusEquiv _ p a) A) :
    ∃ (g : SpecialLinearGroup n (AlgebraicClosure (ZMod p))) (e : ℕ)
      (M : Subgroup (GL n (AlgebraicClosure (ZMod p)))), 1 ≤ e ∧ e * m = a ∧
      (M = glFixed (iterateFrobenius _ p e) ∨ M = guFixed (iterateFrobenius _ p e)) ∧
      fixedPGL o (α : PGL (AlgebraicClosure (ZMod p)) o →* PGL (AlgebraicClosure (ZMod p)) o) =
        (M.map (MulAut.conj (SpecialLinearGroup.toGL g)⁻¹).toMonoidHom).map (adGL o) ∧
      (2 * Fintype.card n ≤ p ^ e → Nat.card (fixedPGL o
        (α : PGL (AlgebraicClosure (ZMod p)) o →* PGL (AlgebraicClosure (ZMod p)) o)) ≤
          4 * (p ^ e) ^ (Fintype.card n ^ 2 - 1)) := by
  obtain ⟨g, e, M, he, hem, hM, hfix⟩ := exists_fixedPGL_eq_of_iterate p o hn α hm ha hit
  exact ⟨g, e, M, he, hem, hM, hfix, fun hq => hfix ▸ card_map_adGL_conj_le he hq o g hM⟩

end Assembly

end Cited.BajpaiDona
