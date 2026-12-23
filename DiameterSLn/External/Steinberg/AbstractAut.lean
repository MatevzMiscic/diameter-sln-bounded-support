import DiameterSLn.External.Steinberg.RootGroups
import DiameterSLn.External.Steinberg.FrobPower

/-!
# Abstract automorphisms of `PGL_N` (steps C6 and C7)

Let `F` be algebraically closed, `N = |n| ≥ 3`, and let `σ` be an automorphism of the abstract
group `PGL_N(F)` that preserves `U`, `U⁻` and `T`. Then `σ = Int(h) ∘ f̃ ∘ γ^ε` with
`h ∈ GL_N(F)`, `f ∈ Aut F` and `ε ∈ ℕ` (in fact `ε ≤ 1`). This is Steinberg, *Lectures on
Chevalley groups*, Thm 30, steps (4)–(5), in type `A`; the form of the conclusion is the one
expected by `FrobPower.lean`.

## Proof

By `exists_normalize_roots` (S3) we may replace `σ` by `σ ∘ τ`, `τ ∈ {id, γ'}`, `γ' = Int(w₀) ∘ γ`,
and assume `σ X_ij = X_ij` and `σ X_ji = X_ji` for every `i ⋖ j`. Then
(`exists_conj_pglMapEquiv_of_fix`):

* C6. `σ x_ij(s) = x_ij(φ_ij s)` with `φ_ij` an additive bijection
  (`exists_addEquiv_of_map_rootPGL`). The commutator relation `⁅x_ij(s), x_jk(t)⁆ = x_ik(st)`
  shows that `φ_ij(s) φ_jk(t)` depends only on `st` (`mul_eq_mul_of_commutator`). For the first
  two simple roots this makes `f = φ_ij / φ_ij(1)` a field automorphism
  (`exists_ringEquiv_of_addEquiv`), and along the chain of simple roots it gives
  `φ_ij = φ_ij(1) f` for every `i ⋖ j`. A diagonal `D` with `D_i / D_j = φ_ij(1)` is built along
  the chain, and `ρ = (Int(D) ∘ f̃)⁻¹ ∘ σ` fixes every `x_ij(s)`, `i ⋖ j`.
* C7. `ρ` maps `X_ji` into itself. The braid relation `x_ij(s) x_ji(t) x_ij(s) =
  x_ji(t) x_ij(s) x_ji(t)` holds for `st = -1` (`braid`), and for `s ≠ 0` it holds in `PGL` only
  if `st = -1` (`mul_eq_neg_one_of_braid`; the `(i,i)` and `(i,j)` entries of the two sides are
  `1 + st, s(2 + st)` and `1 + st, s`). Hence `ρ` fixes every `x_ji(u)` (`fix_neg_of_fix_pos`).
  The simple `±` root elements generate `PGL` (commutators and `closure_transvection`), so
  `ρ = id` (`eq_of_fix_simple`).

## Main results (namespace `Cited.Steinberg`)

* `braid`, `mul_eq_neg_one_of_braid` (braid relation and its converse);
* `exists_addEquiv_of_map_rootPGL`, `mul_eq_mul_of_commutator`, `exists_ringEquiv_of_addEquiv`;
* `fix_neg_of_fix_pos`, `fix_xPGL_of_fix_simple`, `eq_of_fix_simple` (generation);
* `exists_conj_pglMapEquiv_of_fix` (`σ` fixing the simple `±` root groups is `Int(h) ∘ f̃`);
* `gammaPrime_symm_apply`, **`exists_decomp_of_preserves`** (the interface for Main.lean).
-/

open Matrix
open scoped commutatorElement

namespace Cited.Steinberg

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

local notation "scalar" => GeneralLinearGroup.scalar n

section Braid

variable {i j : n}

theorem braid_val (h : i ≠ j) (s t : F) :
    (rootElt i j s * rootElt j i t * rootElt i j s).val =
      1 + single i j (2 * s + s * t * s) + single j i t + single i i (s * t) +
        single j j (t * s) := by
  rw [Units.val_mul, Units.val_mul, rootElt_val h, rootElt_val h.symm]
  simp only [mul_add, add_mul, one_mul, mul_one, single_mul_single_same,
    single_mul_single_of_ne _ i j i h.symm, add_zero]
  rw [two_mul, single_add, single_add]
  abel

theorem braid_val' (h : i ≠ j) (s t : F) :
    (rootElt j i t * rootElt i j s * rootElt j i t).val =
      1 + single j i (2 * t + t * s * t) + single i j s + single j j (t * s) +
        single i i (s * t) :=
  braid_val h.symm t s

theorem braid_apply_ii (h : i ≠ j) (s t : F) :
    (rootElt i j s * rootElt j i t * rootElt i j s).val i i = 1 + s * t := by
  rw [braid_val h]; simp [one_apply, h.symm]

theorem braid_apply_ij (h : i ≠ j) (s t : F) :
    (rootElt i j s * rootElt j i t * rootElt i j s).val i j = 2 * s + s * t * s := by
  rw [braid_val h]; simp [one_apply, h, h.symm]

theorem braid_apply_ii' (h : i ≠ j) (s t : F) :
    (rootElt j i t * rootElt i j s * rootElt j i t).val i i = 1 + s * t := by
  rw [braid_val' h]; simp [one_apply, h.symm]

theorem braid_apply_ij' (h : i ≠ j) (s t : F) :
    (rootElt j i t * rootElt i j s * rootElt j i t).val i j = s := by
  rw [braid_val' h]; simp [one_apply, h, h.symm]

/-- The braid relation `x_ij(s) x_ji(t) x_ij(s) = x_ji(t) x_ij(s) x_ji(t)` for `st = -1`. -/
theorem braid (h : i ≠ j) {s t : F} (hst : s * t = -1) :
    rootElt i j s * rootElt j i t * rootElt i j s =
      rootElt j i t * rootElt i j s * rootElt j i t := by
  refine Units.ext ?_
  rw [braid_val h, braid_val' h]
  have h1 : 2 * s + s * t * s = s := by linear_combination s * hst
  have h2 : 2 * t + t * s * t = t := by linear_combination t * hst
  rw [h1, h2, mul_comm t s]
  abel

/-- Conversely, if the two sides of the braid relation agree in `PGL` and `s ≠ 0`, then
`st = -1`. -/
theorem mul_eq_neg_one_of_braid [IsAlgClosed F] (o : n) (h : i ≠ j) {s t : F} (hs : s ≠ 0)
    (H : toPGL o (rootElt i j s * rootElt j i t * rootElt i j s) =
      toPGL o (rootElt j i t * rootElt i j s * rootElt j i t)) : s * t = -1 := by
  obtain ⟨c, hc⟩ := (toPGL_eq_toPGL_iff o).1 H
  have e1 := congrArg (fun x : GL n F => x.val i i) hc
  have e2 := congrArg (fun x : GL n F => x.val i j) hc
  simp only [scalar_mul_val, Matrix.smul_apply, smul_eq_mul, braid_apply_ii h, braid_apply_ij h,
    braid_apply_ii' h, braid_apply_ij' h] at e1 e2
  by_contra hne
  have h1 : 1 + s * t ≠ 0 := fun h0 => hne (by linear_combination h0)
  have hc1 : (c : F) = 1 := by
    have : (1 + s * t) * (1 - c) = 0 := by linear_combination e1
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 h1
    · linear_combination -h0
  rw [hc1] at e2
  have : s * (1 + s * t) = 0 := by linear_combination e2
  rcases mul_eq_zero.1 this with h0 | h0
  · exact hs h0
  · exact h1 h0

end Braid

/-! ### Simple root groups fixed setwise: additive bijections and the field automorphism -/

section Field

variable [IsAlgClosed F] (o : n)

/-- If `σ X_ij = X_ij`, then `σ x_ij(s) = x_ij(φ s)` for an additive bijection `φ`. -/
theorem exists_addEquiv_of_map_rootPGL (σ : PGL F o ≃* PGL F o) {i j : n} (hij : i ≠ j)
    (hX : (rootPGL o i j).map σ.toMonoidHom = rootPGL o i j) :
    ∃ φ : F ≃+ F, ∀ s, σ (xPGL o i j s) = xPGL o i j (φ s) := by
  have hmem : ∀ s, ∃ v, σ (xPGL o i j s) = xPGL o i j v := by
    intro s
    have : σ (xPGL o i j s) ∈ rootPGL o i j := hX ▸ ⟨_, xPGL_mem_rootPGL o i j s, rfl⟩
    obtain ⟨v, hv⟩ := (mem_rootPGL o).1 this
    exact ⟨v, hv.symm⟩
  choose φ hφ using hmem
  have hadd : ∀ s t, φ (s + t) = φ s + φ t := fun s t =>
    xPGL_injective o hij (by rw [← hφ, xPGL_add, map_mul, hφ, hφ, xPGL_add])
  have hinj : Function.Injective φ := fun s t hst =>
    xPGL_injective o hij (σ.injective (by rw [hφ, hφ, hst]))
  have hsurj : Function.Surjective φ := by
    intro u
    have : xPGL o i j u ∈ (rootPGL o i j).map σ.toMonoidHom :=
      hX.symm ▸ xPGL_mem_rootPGL o i j u
    obtain ⟨B, hB, hBu⟩ := this
    obtain ⟨s, rfl⟩ := (mem_rootPGL o).1 hB
    exact ⟨s, xPGL_injective o hij (by rw [← hφ]; exact hBu)⟩
  exact ⟨AddEquiv.ofBijective (AddMonoidHom.mk' φ hadd) ⟨hinj, hsurj⟩, hφ⟩

/-- The commutator relation `[x_ij(s), x_jk(t)] = x_ik(st)`, transported by `σ`: the product
`φ s * ψ t` only depends on `s t`. -/
theorem mul_eq_mul_of_commutator (σ : PGL F o →* PGL F o) {i j k : n} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) {φ ψ : F → F} (hφ : ∀ s, σ (xPGL o i j s) = xPGL o i j (φ s))
    (hψ : ∀ t, σ (xPGL o j k t) = xPGL o j k (ψ t)) {s t s' t' : F} (h : s * t = s' * t') :
    φ s * ψ t = φ s' * ψ t' := by
  have key : ∀ s t, σ (xPGL o i k (s * t)) = xPGL o i k (φ s * ψ t) := fun s t => by
    rw [← commutatorElement_xPGL o hij hjk hik, map_commutatorElement, hφ, hψ,
      commutatorElement_xPGL o hij hjk hik]
  exact xPGL_injective o hik (by rw [← key, ← key, h])

end Field

omit [Fintype n] [DecidableEq n] in
/-- An additive bijection `φ` with `φ(st) φ(1) = φ(s) φ(t)` is `φ 1` times a field
automorphism. -/
theorem exists_ringEquiv_of_addEquiv (φ : F ≃+ F) (hmul : ∀ s t, φ (s * t) * φ 1 = φ s * φ t) :
    ∃ f : F ≃+* F, ∀ s, φ s = φ 1 * f s := by
  have h1 : φ 1 ≠ 0 := fun h0 => one_ne_zero (φ.injective (h0.trans (map_zero φ).symm))
  refine ⟨{ toFun := fun s => φ s / φ 1
            invFun := fun u => φ.symm (u * φ 1)
            left_inv := fun s => by simp [div_mul_cancel₀ _ h1]
            right_inv := fun u => by simp [mul_div_cancel_right₀ _ h1]
            map_mul' := fun s t => by
              field_simp
              linear_combination hmul s t
            map_add' := fun s t => by simp [add_div] }, fun s => ?_⟩
  change φ s = φ 1 * (φ s / φ 1)
  field_simp

/-! ### Generation: an endomorphism fixing the simple root elements is the identity -/

section Generation

variable [IsAlgClosed F] [LinearOrder n] (o : n)

omit [DecidableEq n] in
theorem covBy_posIso {a : ℕ} (ha : a + 1 < Fintype.card n) :
    posIso n ⟨a, by omega⟩ ⋖ posIso n ⟨a + 1, ha⟩ := by
  rw [covBy_iff_rootPos, rootPos_posIso, rootPos_posIso]

omit [LinearOrder n] in
/-- C7: if `ρ` fixes `x_ij(s)` (`i ⋖ j`) and maps `X_ji` into itself, it fixes `x_ji(u)`
(braid relation, Steinberg's Lemma 59 in the form `x(s) y(t) x(s) = y(t) x(s) y(t) ⟺ st = -1`). -/
theorem fix_neg_of_fix_pos (ρ : PGL F o →* PGL F o) {i j : n} (hij : i ≠ j)
    (hpos : ∀ s, ρ (xPGL o i j s) = xPGL o i j s)
    (hneg : ∀ u, ∃ v, ρ (xPGL o j i u) = xPGL o j i v) (u : F) :
    ρ (xPGL o j i u) = xPGL o j i u := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [xPGL_zero, map_one]
  obtain ⟨v, hv⟩ := hneg u
  set s : F := -u⁻¹ with hs_def
  have hs : s ≠ 0 := neg_ne_zero.2 (inv_ne_zero hu)
  have hsu : s * u = -1 := by rw [hs_def, neg_mul, inv_mul_cancel₀ hu]
  have hb := congrArg (fun x => ρ (toPGL o x)) (braid hij hsu)
  simp only [map_mul] at hb
  change ρ (xPGL o i j s) * ρ (xPGL o j i u) * ρ (xPGL o i j s) =
    ρ (xPGL o j i u) * ρ (xPGL o i j s) * ρ (xPGL o j i u) at hb
  rw [hpos, hv] at hb
  have hsv : s * v = -1 := mul_eq_neg_one_of_braid o hij hs (by simp only [map_mul]; exact hb)
  rw [hv, mul_left_cancel₀ hs (hsv.trans hsu.symm)]

/-- If `ρ` fixes every `x_ij(s)` and `x_ji(s)` with `i ⋖ j`, it fixes every root element. -/
theorem fix_xPGL_of_fix_simple (ρ : PGL F o →* PGL F o)
    (hpos : ∀ i j : n, i ⋖ j → ∀ s, ρ (xPGL o i j s) = xPGL o i j s)
    (hneg : ∀ i j : n, i ⋖ j → ∀ s, ρ (xPGL o j i s) = xPGL o j i s) {i j : n} (hij : i ≠ j)
    (s : F) : ρ (xPGL o i j s) = xPGL o i j s := by
  have hcomm : ∀ {i k j : n}, i ≠ k → k ≠ j → i ≠ j → (∀ s, ρ (xPGL o i k s) = xPGL o i k s) →
      (∀ s, ρ (xPGL o k j s) = xPGL o k j s) → ∀ s, ρ (xPGL o i j s) = xPGL o i j s := by
    intro i k j hik hkj hij h1 h2 s
    rw [← mul_one s, ← commutatorElement_xPGL o hik hkj hij, map_commutatorElement, h1, h2]
  -- positive roots, by induction on the position of `j`
  have hP : ∀ m, ∀ i j : n, i < j → rootPos j = m → ∀ s, ρ (xPGL o i j s) = xPGL o i j s := by
    intro m
    induction m with
    | zero => intro i j hij hj; have := lt_iff_rootPos.1 hij; omega
    | succ m ih =>
      intro i j hij hj
      have hi := lt_iff_rootPos.1 hij
      have hm : m < Fintype.card n := by have := rootPos_lt j; omega
      set k := posIso n ⟨m, hm⟩
      have hk : rootPos k = m := rootPos_posIso hm
      have hkj : k ⋖ j := covBy_iff_rootPos.2 (by omega)
      rcases eq_or_ne (rootPos i) m with him | him
      · have : i = k := rootPos_injective (him.trans hk.symm)
        subst this
        exact hpos _ _ hkj
      · have hik : i < k := lt_iff_rootPos.2 (by omega)
        exact hcomm hik.ne hkj.1.ne hij.ne (ih i k hik hk) (hpos k j hkj)
  -- negative roots, by induction on the position of `i`
  have hN : ∀ m, ∀ i j : n, j < i → rootPos i = m → ∀ s, ρ (xPGL o i j s) = xPGL o i j s := by
    intro m
    induction m with
    | zero => intro i j hij hi; have := lt_iff_rootPos.1 hij; omega
    | succ m ih =>
      intro i j hji hi
      have hj := lt_iff_rootPos.1 hji
      have hm : m < Fintype.card n := by have := rootPos_lt i; omega
      set k := posIso n ⟨m, hm⟩
      have hk : rootPos k = m := rootPos_posIso hm
      have hki : k ⋖ i := covBy_iff_rootPos.2 (by omega)
      rcases eq_or_ne (rootPos j) m with hjm | hjm
      · have : j = k := rootPos_injective (hjm.trans hk.symm)
        subst this
        exact hneg _ _ hki
      · have hjk : j < k := lt_iff_rootPos.2 (by omega)
        exact hcomm hki.1.ne' hjk.ne' hji.ne' (hneg k i hki) (ih k j hjk hk)
  rcases lt_or_gt_of_ne hij with h | h
  · exact hP _ i j h rfl s
  · exact hN _ i j h rfl s

/-- The simple root groups `X_{i,i+1}`, `X_{i+1,i}` generate `PGL`: an endomorphism of `PGL`
that fixes all their elements is the identity. -/
theorem eq_of_fix_simple (ρ : PGL F o →* PGL F o)
    (hpos : ∀ i j : n, i ⋖ j → ∀ s, ρ (xPGL o i j s) = xPGL o i j s)
    (hneg : ∀ i j : n, i ⋖ j → ∀ s, ρ (xPGL o j i s) = xPGL o j i s) (A : PGL F o) :
    ρ A = A := by
  obtain ⟨g, rfl⟩ := exists_toPGL_toGL_eq o A
  have := MonoidHom.eq_of_eqOn_dense Matrix.SpecialLinearGroup.closure_transvection
    (f := ρ.comp ((toPGL o).comp SpecialLinearGroup.toGL))
    (g := (toPGL o).comp SpecialLinearGroup.toGL) (by
      rintro _ ⟨i, j, hij, c, rfl⟩
      have hx : SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij c) =
          rootElt i j c := Units.ext (by
        rw [rootElt_val hij]
        rfl)
      simp only [MonoidHom.comp_apply, hx]
      exact fix_xPGL_of_fix_simple o ρ hpos hneg hij c)
  exact DFunLike.congr_fun this g

end Generation

/-! ### The decomposition -/

section Decomp

variable [IsAlgClosed F] [LinearOrder n] (o : n)

/-- C6 + C7: an automorphism of `PGL_N(F)` (`N ≥ 3`) mapping every simple root group `X_ij` and
every negative simple root group `X_ji` (`i ⋖ j`) onto itself is `Int(h) ∘ f̃`. -/
theorem exists_conj_pglMapEquiv_of_fix (hn : 3 ≤ Fintype.card n) (σ : PGL F o ≃* PGL F o)
    (hfix : ∀ i j : n, i ⋖ j → (rootPGL o i j).map σ.toMonoidHom = rootPGL o i j ∧
      (rootPGL o j i).map σ.toMonoidHom = rootPGL o j i) :
    ∃ (h : GL n F) (f : F ≃+* F), σ = MulAut.conj (toPGL o h) * pglMapEquiv o f := by
  -- the field automorphism, from the first two simple roots
  have h01 := covBy_posIso (n := n) (a := 0) (by omega)
  have h12 := covBy_posIso (n := n) (a := 1) (by omega)
  obtain ⟨φ₀, hφ₀⟩ := exists_addEquiv_of_map_rootPGL o σ h01.1.ne (hfix _ _ h01).1
  obtain ⟨ψ₀, hψ₀⟩ := exists_addEquiv_of_map_rootPGL o σ h12.1.ne (hfix _ _ h12).1
  have hik₀ := (h01.1.trans h12.1).ne
  have hψ1 : ψ₀ 1 ≠ 0 := fun h0 => one_ne_zero (ψ₀.injective (h0.trans (map_zero ψ₀).symm))
  obtain ⟨f, hf⟩ := exists_ringEquiv_of_addEquiv φ₀ fun s t => by
    have ha := mul_eq_mul_of_commutator o σ.toMonoidHom h01.1.ne h12.1.ne hik₀ hφ₀ hψ₀
      (s := t) (t := 1) (s' := 1) (t' := t) (by ring)
    have hb := mul_eq_mul_of_commutator o σ.toMonoidHom h01.1.ne h12.1.ne hik₀ hφ₀ hψ₀
      (s := s * t) (t := 1) (s' := s) (t' := t) (by ring)
    apply mul_right_cancel₀ hψ1
    linear_combination φ₀ 1 * hb - φ₀ s * ha
  -- the diagonal normalisation, built along the chain of simple roots
  have hD : ∀ a : ℕ, ∃ D : n → Fˣ, ∀ i j : n, i ⋖ j → rootPos i < a →
      ∀ s, σ (xPGL o i j s) = xPGL o i j (D i * f s * ((D j)⁻¹ : Fˣ)) := by
    intro a
    induction a with
    | zero => exact ⟨1, fun i j _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ a ih =>
      obtain ⟨D, hD⟩ := ih
      by_cases ha : a + 1 < Fintype.card n
      swap
      · refine ⟨D, fun i j hij hi s => hD i j hij ?_ s⟩
        have := covBy_iff_rootPos.1 hij
        have := rootPos_lt j
        omega
      have hij := covBy_posIso (n := n) ha
      set i := posIso n ⟨a, by omega⟩
      set j := posIso n ⟨a + 1, ha⟩
      have hpi : rootPos i = a := rootPos_posIso _
      have hpj : rootPos j = a + 1 := rootPos_posIso _
      obtain ⟨φ, hφ⟩ := exists_addEquiv_of_map_rootPGL o σ hij.1.ne (hfix _ _ hij).1
      have hφ1 : φ 1 ≠ 0 := fun h0 => one_ne_zero (φ.injective (h0.trans (map_zero φ).symm))
      have hφf : ∀ s, φ s = φ 1 * f s := by
        rcases Nat.eq_zero_or_pos a with rfl | hapos
        · intro s
          have e : ∀ s, φ s = φ₀ s := fun s => xPGL_injective o hij.1.ne (by rw [← hφ, ← hφ₀])
          rw [e, e, hf]
        · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
          have hhi := covBy_posIso (n := n) (a := b) (by omega)
          set h := posIso n ⟨b, by omega⟩
          have hph : rootPos h = b := rootPos_posIso _
          have hD' := hD h i hhi (by omega)
          intro s
          have hc := mul_eq_mul_of_commutator o σ.toMonoidHom hhi.1.ne hij.1.ne
            (hhi.1.trans hij.1).ne hD' hφ (s := s) (t := 1) (s' := 1) (t' := s) (by ring)
          rw [map_one f, mul_one] at hc
          have hu : (D h : F) * ((D i)⁻¹ : Fˣ) ≠ 0 := by simp
          apply mul_left_cancel₀ hu
          linear_combination -hc
      set c : Fˣ := Units.mk0 (φ 1) hφ1
      refine ⟨Function.update D j (D i * c⁻¹), fun i' j' hij' hi' s => ?_⟩
      have hpij' := covBy_iff_rootPos.1 hij'
      rcases eq_or_ne (rootPos i') a with hia | hia
      · have e1 : i' = i := rootPos_injective (hia.trans hpi.symm)
        have e2 : j' = j := rootPos_injective (by omega)
        subst e1 e2
        rw [Function.update_of_ne hij.1.ne, Function.update_self, hφ, hφf]
        congr 1
        simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul, c, Units.val_mk0]
        rw [Units.val_inv_eq_inv_val]
        field_simp
      · have hi'j : i' ≠ j := fun e => by
          have h1 : rootPos i' = rootPos j := congrArg rootPos e
          omega
        have hj'j : j' ≠ j := fun e => by
          have h1 : rootPos j' = rootPos j := congrArg rootPos e
          omega
        rw [Function.update_of_ne hi'j, Function.update_of_ne hj'j]
        exact hD i' j' hij' (by omega) s
  obtain ⟨D, hD⟩ := hD (Fintype.card n)
  have hD : ∀ i j : n, i ⋖ j → ∀ s, σ (xPGL o i j s) = xPGL o i j (D i * f s * ((D j)⁻¹ : Fˣ)) :=
    fun i j hij => hD i j hij (rootPos_lt i)
  -- `ρ = X⁻¹ σ` with `X = Int(D) ∘ f̃` fixes the simple root elements
  set X : MulAut (PGL F o) := MulAut.conj (toPGL o (diagHom D)) * pglMapEquiv o f
  have hX : ∀ i j s, X (xPGL o i j s) = xPGL o i j (D i * f s * ((D j)⁻¹ : Fˣ)) := by
    intro i j s
    simp only [X, MulAut.mul_apply, pglMapEquiv_xPGL, diagHom_conj_xPGL]
  set ρ : MulAut (PGL F o) := X⁻¹ * σ
  have hρ : ∀ A, ρ A = X.symm (σ A) := fun A => rfl
  have hpos : ∀ i j : n, i ⋖ j → ∀ s, ρ (xPGL o i j s) = xPGL o i j s := by
    intro i j hij s
    rw [hρ, hD i j hij, ← hX, MulEquiv.symm_apply_apply]
  have hneg : ∀ i j : n, i ⋖ j → ∀ u, ∃ v, ρ (xPGL o j i u) = xPGL o j i v := by
    intro i j hij u
    obtain ⟨ψ, hψ⟩ := exists_addEquiv_of_map_rootPGL o σ hij.1.ne' (hfix _ _ hij).2
    refine ⟨f.symm (((D j)⁻¹ : Fˣ) * ψ u * D i), ?_⟩
    rw [hρ, hψ, MulEquiv.symm_apply_eq, hX, RingEquiv.apply_symm_apply]
    congr 1
    simp only [Units.val_inv_eq_inv_val]
    field_simp
  have hid : ∀ A, ρ.toMonoidHom A = A := eq_of_fix_simple o ρ.toMonoidHom hpos
    (fun i j hij => fix_neg_of_fix_pos o ρ.toMonoidHom hij.1.ne (hpos i j hij) (hneg i j hij))
  refine ⟨diagHom D, f, MulEquiv.ext fun A => ?_⟩
  have := hid A
  change X.symm (σ A) = A at this
  rw [MulEquiv.symm_apply_eq] at this
  exact this

/-- `γ'⁻¹ = Int((w₀⁻¹)⁻ᵀ) ∘ γ`. -/
theorem gammaPrime_symm_apply (A : PGL F o) :
    (gammaPrime o).symm A =
      (MulAut.conj (toPGL o (invTranspose (w0⁻¹ : GL n F))) * gammaPGL o : MulAut (PGL F o)) A := by
  obtain ⟨x, rfl⟩ := toPGL_surjective o A
  rw [MulEquiv.symm_apply_eq, MulAut.mul_apply, gammaPGL_toPGL, ← toPGL_conj, gammaPrime_toPGL]
  congr 1
  simp only [map_mul, map_inv, invTranspose_invTranspose]
  group

/-- **C6 + C7 (Steinberg, *Lectures*, Thm 30, type A).** An automorphism of `PGL_N(F)`
(`F` algebraically closed, `N ≥ 3`) preserving `U`, `U⁻` and `T` is `Int(h) ∘ f̃ ∘ γ^ε`. -/
theorem exists_decomp_of_preserves (hn : 3 ≤ Fintype.card n) (σ : PGL F o ≃* PGL F o)
    (hU : (uPGL o).map σ.toMonoidHom = uPGL o)
    (hU' : (uMinusPGL o).map σ.toMonoidHom = uMinusPGL o)
    (hT : (tPGL o).map σ.toMonoidHom = tPGL o) :
    ∃ (h : GL n F) (f : F ≃+* F) (ε : ℕ),
      ∀ A, σ A = (MulAut.conj (toPGL o h) * pglMapEquiv o f * gammaPGL o ^ ε :
        MulAut (PGL F o)) A := by
  obtain ⟨τ, hτ, -, -, -, hroots⟩ := exists_normalize_roots o σ hU hU' hT
  obtain ⟨h, f, hhf⟩ := exists_conj_pglMapEquiv_of_fix o hn (τ.trans σ) hroots
  rcases hτ with rfl | rfl
  · refine ⟨h, f, 0, fun A => ?_⟩
    rw [pow_zero, mul_one, ← hhf]
    rfl
  · refine ⟨h * mapGLEquiv f (invTranspose (w0⁻¹ : GL n F)), f, 1, fun A => ?_⟩
    have e : σ A = ((gammaPrime o).trans σ) ((gammaPrime o).symm A) := by
      rw [MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
    rw [e, hhf, gammaPrime_symm_apply, pow_one, ← MulAut.mul_apply, mul_assoc, ← mul_assoc
      (pglMapEquiv o f), pglMapEquiv_mul_conj, map_mul, map_mul]
    simp only [mul_assoc]

end Decomp

end Cited.Steinberg
