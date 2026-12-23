import DiameterSLn.External.BajpaiDona.Alpha
import DiameterSLn.External.BajpaiDona.Commutator
import DiameterSLn.External.BajpaiDona.AdIrred
import DiameterSLn.External.BajpaiDona.TupleEst

/-!
# Bajpai–Dona, type A: the end game modulo the L-chain

* **The bundle.** `FieldData p Γ i j F r`: `i ≠ j`, `r ≥ 1`, `x^(p^r) = x` on `F`, `|F| = p^r`
  (`F = F_V`, `q_V = p^r`), `τ_ij(Γ) ⊆ F` (L11.2), and L8.5's `q / c_V < q_V ≤ C_1 q`
  (`q = |Γ|^(1/δ)`) as `q_V^δ ≤ C_1^δ |Γ|` and `|Γ| < (c_V q_V)^δ`. `LChainOutput p H`: this holds
  for `Γ = c H c⁻¹` for some `c ∈ SL_N(F̄_p)` (L8.1, L8.2, L8.5 conjugate). `LChainThm`: for
  `N ≥ 4`, every finite `H` with `IsSufficientlyGeneral (constB N) (constK N) o H` has
  `LChainOutput p H`. The L-chain may use everything in `IsSufficientlyGeneral`; in particular
  `constK N < |Ad H| ≤ |H|`, i.e. `q > Q_0(N)`, which covers R1–R8 (`constR_lt_constQ0`,
  `Cstar_lt_constQ0`, `constCV_mul_Q0A_two_lt` (R7), `constCV_mul_M_lt` (R8), `pow_lt_constK`),
  and `AdIrred H` (`adIrred_of_isSufficientlyGeneral` with `Bstab_le_constB`).
* **F1** (conjugation invariance): `adIrred_map_conj`, `map_adSL_map_conj`, `conjEndo`
  (`Int(A) ∘ σ ∘ Int(A)⁻¹`), `fixedPGL_conjEndo`, `isSteinberg_conjEndo` (the iterate: if
  `σ^m = Fr^a` then `(Int(A) σ Int(A)⁻¹)^(m j) = Fr^(a j)` once `Fr^(a j)` fixes the entries of
  `A^{±1}`).
* **E1–E5** (`endGame_of_fieldData`): `α` from `exists_alpha_isSteinberg` (needs
  `|Γ| > C_*^δ`, from `C_* < Q_0`); `Fix α = Ad(g⁻¹ M g)` with exponent `e = r` (from
  `e s = r s` of `exists_fixedPGL_eq_and_card_le`, `(m, a) = (s, rs)`); R8 `m² < q_V` from
  `(c_V m²)^δ < K < |Γ| < (c_V q_V)^δ`; R8a `2N ≤ q_V` since `m ≥ 4N`; the index
  `|Fix α| ≤ 4 q_V^δ ≤ 4 C_1^δ |Γ| ≤ 4 N C_1^δ |Ad Γ| = m |Ad Γ|` (E4 and
  `card_le_mul_card_map_adSL`: `|Γ| ≤ N |Ad Γ|`, the kernel being scalars `c 1` with `c^N = 1`);
  E5 is `commutator_fixed_le`.
* **F3** (`endGame_of_lChainOutput`, `bajpaiDona_of_lChainThm`): transport back along `c`.
* **F2** (constants, §2.2): `constCT`, `constCV`, `constM`, `constR`, `constQ0A`, `constQ0`,
  `constK2`, `constB = (2N)^(N²)`, `constK = Q_0^δ`; growth: `constB_growth` (`c = 2`) and
  `constK_growth` (`c = 18`), via `Q_0(N) ≤ T(N)^(2N²+64)`, `T(N) = 2^(N^(2N³+6)) ≥ C_tup`
  (`CtupN_le`), hence `K(N) ≤ 2^(N^(2N³+16))`.
-/

open Matrix BDH

namespace Cited.BajpaiDona


section ConjEndo

open Cited.Steinberg

variable {n : Type} [Fintype n] [DecidableEq n] {F : Type} [Field F]

variable (o : n) in
/-- `Int(A) ∘ σ ∘ Int(A)⁻¹` for an endomorphism `σ` of `PGL_N(F)` and `A ∈ PGL_N(F)`. -/
noncomputable def conjEndo (A : PGL F o) (σ : PGL F o →* PGL F o) : PGL F o →* PGL F o :=
  (MulAut.conj A).toMonoidHom.comp (σ.comp (MulAut.conj A⁻¹).toMonoidHom)

variable {o : n}

theorem conjEndo_apply (A : PGL F o) (σ : PGL F o →* PGL F o) (X : PGL F o) :
    conjEndo o A σ X = A * σ (A⁻¹ * X * A) * A⁻¹ := by
  simp [conjEndo, MulAut.conj_apply]

theorem conjEndo_iterate (A : PGL F o) (σ : PGL F o →* PGL F o) (k : ℕ) (X : PGL F o) :
    (conjEndo o A σ)^[k] X = A * σ^[k] (A⁻¹ * X * A) * A⁻¹ := by
  induction k with
  | zero => simp [mul_assoc]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, conjEndo_apply, Function.iterate_succ_apply']
    congr 3
    group

/-- `Fix(Int(A) ∘ σ ∘ Int(A)⁻¹) = A Fix(σ) A⁻¹`. -/
theorem fixedPGL_conjEndo (A : PGL F o) (σ : PGL F o →* PGL F o) :
    fixedPGL o (conjEndo o A σ) =
      (fixedPGL o σ).map (MulAut.conj (A : GL (SlIndex o) F)).toMonoidHom := by
  ext X
  constructor
  · intro h
    obtain ⟨hX, hfix⟩ := (mem_fixedPGL o).1 h
    set Y : PGL F o := A⁻¹ * ⟨X, hX⟩ * A with hY
    have hσY : σ Y = Y := by
      rw [conjEndo_apply] at hfix
      rw [hY]
      calc σ (A⁻¹ * ⟨X, hX⟩ * A) = A⁻¹ * (A * σ (A⁻¹ * ⟨X, hX⟩ * A) * A⁻¹) * A := by group
        _ = A⁻¹ * ⟨X, hX⟩ * A := by rw [hfix]
    refine ⟨Y.1, (mem_fixedPGL o).2 ⟨Y.2, hσY⟩, ?_⟩
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hY]
    simp [mul_assoc]
  · rintro ⟨Y, hYfix, rfl⟩
    obtain ⟨hY, hfix⟩ := (mem_fixedPGL o).1 hYfix
    have hmem : (MulAut.conj (A : GL (SlIndex o) F)).toMonoidHom Y =
        ((A * ⟨Y, hY⟩ * A⁻¹ : PGL F o) : GL (SlIndex o) F) := by
      simp [MulAut.conj_apply]
    rw [hmem]
    have hZ : conjEndo o A σ (A * ⟨Y, hY⟩ * A⁻¹) = A * ⟨Y, hY⟩ * A⁻¹ := by
      rw [conjEndo_apply, show A⁻¹ * (A * ⟨Y, hY⟩ * A⁻¹) * A = ⟨Y, hY⟩ by group, hfix]
    exact Subgroup.mem_map_of_mem (PGL F o).subtype (show _ ∈ (conjEndo o A σ).eqLocus
      (MonoidHom.id _) from hZ)

end ConjEndo

section ConjSteinberg

open Cited.Steinberg

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n] {o : n}

local notation "𝕂" => AlgebraicClosure (ZMod p)

/-- **F1, the Steinberg part.** If `σ` is a Steinberg endomorphism of `PGL_N(F̄_p)` then so is
`Int(A) ∘ σ ∘ Int(A)⁻¹`: it is polynomial (conjugation is linear), and if `σ^m = Fr^a` entrywise,
then `(Int(A) σ Int(A)⁻¹)^(m j) = Fr^(a j)` entrywise once `Fr^(a j)` fixes the entries of `A` and
`A⁻¹`. -/
theorem isSteinberg_conjEndo (A : PGL 𝕂 o) {σ : PGL 𝕂 o →* PGL 𝕂 o} (hσ : IsSteinberg p o σ) :
    IsSteinberg p o (conjEndo o A σ) := by
  obtain ⟨⟨f, hf⟩, m, a, hm, ha, hit⟩ := hσ
  refine ⟨?_, ?_⟩
  · have hpoly : IsPolyPGL o ⇑(conjEndo o A σ) := by
      have e : ⇑(conjEndo o A σ) = ⇑(MulAut.conj A) ∘ ⇑σ ∘ ⇑(MulAut.conj A⁻¹) := rfl
      rw [e]
      refine isPolyPGL_comp (isPolyPGL_of_linear (A : GL (SlIndex o) 𝕂).val
        ((A⁻¹ : PGL 𝕂 o) : GL (SlIndex o) 𝕂).val fun g => ?_)
        (isPolyPGL_comp ⟨f, hf⟩ (isPolyPGL_of_linear ((A⁻¹ : PGL 𝕂 o) : GL (SlIndex o) 𝕂).val
          ((A⁻¹⁻¹ : PGL 𝕂 o) : GL (SlIndex o) 𝕂).val fun g => ?_))
      · simp [MulAut.conj_apply]
      · simp only [MulAut.conj_apply]
        rfl
    exact hpoly
  · have hitj : ∀ j (Y : PGL 𝕂 o) i k, (σ^[m * j] Y).1.val i k = Y.1.val i k ^ p ^ (a * j) := by
      intro j
      induction j with
      | zero => intro Y i k; simp
      | succ j ih =>
        intro Y i k
        rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, hit, ih, ← pow_mul, ← pow_add,
          Nat.mul_succ]
    set A₁ := (A : GL (SlIndex o) 𝕂).val
    set A₂ := ((A⁻¹ : PGL 𝕂 o) : GL (SlIndex o) 𝕂).val
    obtain ⟨d, hd, hdA⟩ := exists_matrix_pow_eq_self (p := p) A₁
    obtain ⟨d', hd', hdA'⟩ := exists_matrix_pow_eq_self (p := p) A₂
    set j := d * d'
    have hj : 1 ≤ j := Nat.mul_pos hd hd'
    set φ := iterateFrobenius 𝕂 p (a * j)
    have hφ : ∀ x, φ x = x ^ p ^ (a * j) := fun x => iterateFrobenius_def _ _ x
    have hA₁ : A₁.map φ = A₁ := Matrix.ext fun i k => by
      rw [Matrix.map_apply, hφ]
      exact pow_pow_eq_of_dvd (hdA i k) ⟨a * d', by simp only [j]; ring⟩
    have hA₂ : A₂.map φ = A₂ := Matrix.ext fun i k => by
      rw [Matrix.map_apply, hφ]
      exact pow_pow_eq_of_dvd (hdA' i k) ⟨a * d, by simp only [j]; ring⟩
    have h12 : A₁ * A₂ = 1 := by
      have := congrArg (fun B : PGL 𝕂 o => (B : GL (SlIndex o) 𝕂).val) (mul_inv_cancel A)
      simp only [Subgroup.coe_mul, Units.val_mul, OneMemClass.coe_one, Units.val_one] at this
      exact this
    have h21 : A₂ * A₁ = 1 := by
      have := congrArg (fun B : PGL 𝕂 o => (B : GL (SlIndex o) 𝕂).val) (inv_mul_cancel A)
      simp only [Subgroup.coe_mul, Units.val_mul, OneMemClass.coe_one, Units.val_one] at this
      exact this
    refine ⟨m * j, a * j, Nat.mul_pos hm hj, Nat.mul_pos ha hj, fun X i k => ?_⟩
    have hW : (σ^[m * j] (A⁻¹ * X * A)).1.val = (A₂ * X.1.val * A₁).map φ := by
      refine Matrix.ext fun x y => ?_
      rw [hitj, Matrix.map_apply, hφ]
      simp [A₁, A₂]
    rw [conjEndo_iterate]
    simp only [Subgroup.coe_mul, Units.val_mul]
    rw [hW, Matrix.map_mul, Matrix.map_mul, hA₁, hA₂]
    change (A₁ * (A₂ * X.1.val.map φ * A₁) * A₂) i k = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h12, Matrix.one_mul, Matrix.mul_assoc, h12,
      Matrix.mul_one, Matrix.map_apply, hφ]

end ConjSteinberg

section Card

open Cited.Steinberg

variable {n : Type} [Fintype n] [DecidableEq n] {F : Type} [Field F]

/-- `Ad(c Γ c⁻¹) = Ad(c) Ad(Γ) Ad(c)⁻¹`. -/
theorem map_adSL_map_conj (o : n) (H : Subgroup (SpecialLinearGroup n F))
    (c : SpecialLinearGroup n F) :
    (H.map (MulAut.conj c).toMonoidHom).map (adSL o) =
      (H.map (adSL o)).map (MulAut.conj (adSL o c)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  refine MonoidHom.ext fun γ => ?_
  simp [MulAut.conj_apply, map_mul, map_inv]

/-- An element of `SL_N(F)` in the kernel of `Ad` is the scalar given by its `(o, o)` entry. -/
theorem eq_smul_one_of_adSL_eq_one (o : n) {g : SpecialLinearGroup n F} (hg : adSL o g = 1) :
    (g : Matrix n n F) = (g : Matrix n n F) o o • (1 : Matrix n n F) := by
  obtain ⟨c, hc⟩ := (mem_ker_adGL o).1 (show SpecialLinearGroup.toGL g ∈ (adGL o).ker from hg)
  have hv : (g : Matrix n n F) = Matrix.diagonal fun _ => (c : F) := by
    have := congrArg Units.val hc
    rwa [scalar_val] at this
  rw [hv, Matrix.diagonal_apply_eq, Matrix.smul_one_eq_diagonal]

/-- `|Γ| ≤ N |Ad Γ|`: the kernel of `Ad` on `Γ` consists of scalars `c 1` with `c^N = 1`. -/
theorem card_le_mul_card_map_adSL (o : n) (Γ : Subgroup (SpecialLinearGroup n F)) [Finite Γ] :
    Nat.card Γ ≤ Fintype.card n * Nat.card (Γ.map (adSL o)) := by
  classical
  set f := (adSL o).comp Γ.subtype
  have h1 := f.ker.card_mul_index
  rw [Subgroup.index_ker] at h1
  have h2 : Nat.card f.range = Nat.card (Γ.map (adSL o)) := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have hN : 0 < Fintype.card n := Fintype.card_pos_iff.2 ⟨o⟩
  have hkey : ∀ x : f.ker, ((x : Γ) : Matrix n n F) =
      ((x : Γ) : Matrix n n F) o o • (1 : Matrix n n F) := fun x =>
    eq_smul_one_of_adSL_eq_one o (show f x = 1 from x.2)
  have h3 : Nat.card f.ker ≤ Fintype.card n := by
    let g : f.ker → Polynomial.nthRootsFinset (Fintype.card n) (1 : F) := fun x =>
      ⟨((x : Γ) : Matrix n n F) o o, by
        rw [Polynomial.mem_nthRootsFinset hN]
        have hdet := ((x : Γ) : SpecialLinearGroup n F).2
        rw [hkey x, Matrix.det_smul, Matrix.det_one, mul_one] at hdet
        exact hdet⟩
    have hg : Function.Injective g := fun x y hxy => by
      have e : ((x : Γ) : Matrix n n F) o o = ((y : Γ) : Matrix n n F) o o :=
        congrArg Subtype.val hxy
      refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
      rw [hkey x, hkey y, e]
    calc Nat.card f.ker ≤ Nat.card (Polynomial.nthRootsFinset (Fintype.card n) (1 : F)) :=
          Nat.card_le_card_of_injective g hg
      _ = (Polynomial.nthRootsFinset (Fintype.card n) (1 : F)).card := Nat.card_eq_finsetCard _
      _ ≤ Fintype.card n := by
          rw [Polynomial.nthRootsFinset_def]
          exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  rw [← h1, h2]
  exact Nat.mul_le_mul_right _ h3

end Card

/-! ### F2: the constants -/

section Constants

/-- `c_T = C_*³ · 2^(3 (N-1)!)` (`= C_*³ / ε`, L8.3). -/
def constCT (N : ℕ) : ℕ := Cstar N ^ 3 * 2 ^ (3 * (N - 1).factorial)

/-- `c_V = c_T C_*` (L8.5: `q_V > q / c_V`). -/
def constCV (N : ℕ) : ℕ := constCT N * Cstar N

/-- `m = 4 N C_1^δ`, the bound for the index `[Fix α : Ad Γ]` (E4). -/
def constM (N : ℕ) : ℕ := 4 * N * Cone N ^ (N ^ 2 - 1)

/-- The maximum of the terms R1–R6 of `Q_0^A(N)`:
`C_*`, `(N!+2) C_* C_tup`, `C_*²`, `c_T C_*`, `C_1 c_V²`, `2 c_V² c_T²`. -/
def constR (N : ℕ) : ℕ :=
  max (max (Cstar N) ((N.factorial + 2) * Cstar N * CtupN N))
    (max (max (Cstar N ^ 2) (constCT N * Cstar N))
      (max (Cone N * constCV N ^ 2) (2 * constCV N ^ 2 * constCT N ^ 2)))

/-- `Q_0^A(N) = 1 + max{R1–R6 terms}`. -/
def constQ0A (N : ℕ) : ℕ := 1 + constR N

/-- `Q_0(N)`: `Q_0^A(N)` for `N ≤ 3`, and `1 + max{R1–R6 terms, c_V Q_0^A(2)², c_V m²}` for
`N ≥ 4` (R7, R8). -/
def constQ0 (N : ℕ) : ℕ :=
  if N ≤ 3 then constQ0A N
  else 1 + max (constR N) (max (constCV N * constQ0A 2 ^ 2) (constCV N * constM N ^ 2))

/-- `K_2 = Q_0^A(2)³`, the threshold of Thm A1 (used by L11.2, not by the end game). -/
def constK2 : ℕ := constQ0A 2 ^ 3

/-- `B(N) = (2N)^(N²)`. -/
def constB (N : ℕ) : ℕ := (2 * N) ^ (N ^ 2)

/-- `K(N) = Q_0(N)^δ`, `δ = N² - 1`. -/
def constK (N : ℕ) : ℕ := constQ0 N ^ (N ^ 2 - 1)

theorem Bstab_le_constB (N : ℕ) : Bstab N ≤ constB N := Bstab_le N

theorem constR_lt_constQ0 (N : ℕ) : constR N < constQ0 N := by
  unfold constQ0 constQ0A
  split_ifs <;> omega

theorem Cstar_lt_constQ0 (N : ℕ) : Cstar N < constQ0 N :=
  lt_of_le_of_lt (le_max_left _ _ |>.trans (le_max_left _ _)) (constR_lt_constQ0 N)

/-- R7: `c_V Q_0^A(2)² < Q_0(N)` for `N ≥ 4`. -/
theorem constCV_mul_Q0A_two_lt (N : ℕ) (hN : 4 ≤ N) : constCV N * constQ0A 2 ^ 2 < constQ0 N := by
  unfold constQ0
  split_ifs with h
  · omega
  · have := le_max_left (constCV N * constQ0A 2 ^ 2) (constCV N * constM N ^ 2)
    have := le_max_right (constR N) (max (constCV N * constQ0A 2 ^ 2) (constCV N * constM N ^ 2))
    omega

/-- R8: `c_V m² < Q_0(N)` for `N ≥ 4`. -/
theorem constCV_mul_M_lt (N : ℕ) (hN : 4 ≤ N) : constCV N * constM N ^ 2 < constQ0 N := by
  unfold constQ0
  split_ifs with h
  · omega
  · have := le_max_right (constCV N * constQ0A 2 ^ 2) (constCV N * constM N ^ 2)
    have := le_max_right (constR N) (max (constCV N * constQ0A 2 ^ 2) (constCV N * constM N ^ 2))
    omega

theorem one_le_Cone {N : ℕ} (hN : 2 ≤ N) : 1 ≤ Cone N := by
  have : 4 ≤ N ^ 2 := by nlinarith
  exact Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (by omega))

theorem le_constM {N : ℕ} (hN : 2 ≤ N) : 4 * N ≤ constM N :=
  Nat.le_mul_of_pos_right _ (pow_pos (one_le_Cone hN) _)

/-- `x < Q_0 ⇒ x^δ < K`. -/
theorem pow_lt_constK {N x : ℕ} (hN : 2 ≤ N) (hx : x < constQ0 N) :
    x ^ (N ^ 2 - 1) < constK N := by
  have : 4 ≤ N ^ 2 := by nlinarith
  exact Nat.pow_lt_pow_left hx (by omega)

end Constants

/-! ### The output of the L-chain (L7, L8, A1T, L11.2) -/

section Bundle

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]

local notation "𝕂" => AlgebraicClosure (ZMod p)

variable (p) in
/-- **What the L-chain provides for a (conjugate of a) group `Γ`** (L8.5 and L11.2): indices
`i ≠ j`, the field `F = F_V` with `q_V = |F| = p^r`, `τ_ij(Γ) ⊆ F`, and the size relation of L8.5,
`q / c_V < q_V ≤ C_1 q` with `q = |Γ|^(1/δ)`, in the form `q_V^δ ≤ C_1^δ |Γ|` and
`|Γ| < (c_V q_V)^δ`. -/
structure FieldData (Γ : Subgroup (SpecialLinearGroup n 𝕂)) (i j : n) (F : Subfield 𝕂) (r : ℕ) :
    Prop where
  ne : i ≠ j
  one_le : 1 ≤ r
  pow_eq : ∀ x ∈ F, x ^ p ^ r = x
  card_eq : Nat.card F = p ^ r
  tau_mem : ∀ γ ∈ Γ, tau i j γ ∈ F
  card_le : (p ^ r) ^ slDim n ≤ Cone (Fintype.card n) ^ slDim n * Nat.card Γ
  card_lt : Nat.card Γ < (constCV (Fintype.card n) * p ^ r) ^ slDim n

variable (p) in
/-- The output of the L-chain for `H`: after conjugating `H` by some `c ∈ SL_N(F̄_p)`, the data of
`FieldData`. -/
def LChainOutput (H : Subgroup (SpecialLinearGroup n 𝕂)) : Prop :=
  ∃ (c : SpecialLinearGroup n 𝕂) (i j : n) (F : Subfield 𝕂) (r : ℕ),
    FieldData p (H.map (MulAut.conj c).toMonoidHom) i j F r

end Bundle

/-- **The statement the L-chain (L7–L8–A1T–L11.2) must prove**, for the constants `B = constB`,
`K = constK`: for `N ≥ 4` and finite `H ≤ SL_N(F̄_p)` with `IsSufficientlyGeneral B(N) K(N) o H`,
`LChainOutput p H` holds. -/
def LChainThm : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : Type) [Fintype n] [DecidableEq n] (o : n), 4 ≤ Fintype.card n →
    ∀ H : Subgroup (SpecialLinearGroup n (AlgebraicClosure (ZMod p))), Finite H →
      IsSufficientlyGeneral (constB (Fintype.card n)) (constK (Fintype.card n)) o H →
        LChainOutput p H

/-! ### E1–E5: the end game for the conjugated group -/

section Core

open Cited.Steinberg

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]

local notation "𝕂" => AlgebraicClosure (ZMod p)

/-- **E1–E5.** Let `N ≥ 4`, `Γ ≤ SL_N(F̄_p)` finite and `AdIrred` with `K(N) < |Γ|`, and let
`FieldData p Γ i j F r` hold. Then there is a Steinberg endomorphism `σ` with
`[Fix σ, Fix σ] ≤ Ad Γ ≤ Fix σ`. -/
theorem endGame_of_fieldData (o : n) (hn : 4 ≤ Fintype.card n)
    (Γ : Subgroup (SpecialLinearGroup n 𝕂)) [Finite Γ]
    (hΓ : AdIrred (Γ : Set (SpecialLinearGroup n 𝕂))) {i j : n} {F : Subfield 𝕂} {r : ℕ}
    (hD : FieldData p Γ i j F r) (hK : constK (Fintype.card n) < Nat.card Γ) :
    ∃ σ : PGL 𝕂 o →* PGL 𝕂 o, IsSteinberg p o σ ∧
      ⁅fixedPGL o σ, fixedPGL o σ⁆ ≤ Γ.map (adSL o) ∧ Γ.map (adSL o) ≤ fixedPGL o σ := by
  set N := Fintype.card n with hNdef
  have hδ : slDim n = N ^ 2 - 1 := rfl
  have hN2 : 16 ≤ N ^ 2 := by nlinarith
  have : Nontrivial n := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨o', hoo⟩ := exists_ne o
  have hcard : Cstar N ^ slDim n < Nat.card Γ :=
    (pow_lt_constK (by omega) (Cstar_lt_constQ0 N)).trans hK
  obtain ⟨α, -, s, hs, -, hit, hSt, hfix⟩ :=
    exists_alpha_isSteinberg (by omega) hoo hD.ne F hD.one_le hD.pow_eq Γ hΓ hD.tau_mem hcard
  obtain ⟨g, e, M, he, hem, hM, hFix, hFixcard⟩ :=
    exists_fixedPGL_eq_and_card_le p o (by omega) α hs (Nat.mul_pos hD.one_le hs) hit
  have her : e = r := Nat.eq_of_mul_eq_mul_right hs hem
  subst her
  set m := constM N
  -- R8: `m² < q_V`
  have hmq : m ^ 2 < p ^ e := by
    have h1 : (constCV N * m ^ 2) ^ slDim n < (constCV N * p ^ e) ^ slDim n :=
      ((pow_lt_constK (by omega) (constCV_mul_M_lt N hn)).trans hK).trans hD.card_lt
    have h2 := lt_of_pow_lt_pow_left₀ _ (Nat.zero_le _) h1
    exact lt_of_mul_lt_mul_left h2 (Nat.zero_le _)
  -- R8a: `2N ≤ q_V`
  have h2N : 2 * N ≤ p ^ e := by
    have := le_constM (N := N) (by omega)
    have : m ≤ m ^ 2 := Nat.le_self_pow two_ne_zero m
    omega
  have hFixle := hFixcard h2N
  -- E4: `[Fix α : Ad Γ] ≤ m`
  have hindex : Nat.card (fixedPGL o (α : PGL 𝕂 o →* PGL 𝕂 o)) ≤
      m * Nat.card (Γ.map (adSL o)) := by
    have hAd := card_le_mul_card_map_adSL o Γ
    calc Nat.card (fixedPGL o (α : PGL 𝕂 o →* PGL 𝕂 o)) ≤ 4 * (p ^ e) ^ (N ^ 2 - 1) := hFixle
      _ ≤ 4 * (Cone N ^ (N ^ 2 - 1) * Nat.card Γ) := Nat.mul_le_mul_left _ hD.card_le
      _ ≤ 4 * (Cone N ^ (N ^ 2 - 1) * (N * Nat.card (Γ.map (adSL o)))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hAd)
      _ = m * Nat.card (Γ.map (adSL o)) := by simp only [m, constM]; ring
  -- E5
  have hcomm := commutator_fixed_le o (by omega) he hmq g hM (A := Γ.map (adSL o))
    (hFix ▸ hfix) (hFix ▸ hindex)
  refine ⟨α, hSt, ?_, hfix⟩
  rw [hFix]
  exact hcomm

end Core

/-! ### F3: assembly modulo the L-chain -/

section Main

open Cited.Steinberg

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]

local notation "𝕂" => AlgebraicClosure (ZMod p)

/-- **F1 + E1–E5.** Let `N ≥ 4` and `H ≤ SL_N(F̄_p)` finite with
`IsSufficientlyGeneral B(N) K(N) o H` and `LChainOutput p H`. Then the conclusion of Theorem 6.1
holds for `H`. -/
theorem endGame_of_lChainOutput (o : n) (hn : 4 ≤ Fintype.card n)
    (H : Subgroup (SpecialLinearGroup n 𝕂)) [Finite H]
    (hH : IsSufficientlyGeneral (constB (Fintype.card n)) (constK (Fintype.card n)) o H)
    (hL : LChainOutput p H) :
    ∃ σ : PGL 𝕂 o →* PGL 𝕂 o, IsSteinberg p o σ ∧
      ⁅fixedPGL o σ, fixedPGL o σ⁆ ≤ H.map (adSL o) ∧ H.map (adSL o) ≤ fixedPGL o σ := by
  obtain ⟨c, i, j, F, r, hD⟩ := hL
  have hirr := adIrred_of_isSufficientlyGeneral o (by omega) hH (Bstab_le_constB _)
  set Γ := H.map (MulAut.conj c).toMonoidHom with hΓdef
  have hΓH : Nat.card Γ = Nat.card H := Subgroup.card_map_of_injective (MulEquiv.injective _)
  have : Finite Γ := Nat.finite_of_card_ne_zero (by rw [hΓH]; exact Nat.card_pos.ne')
  have hK : constK (Fintype.card n) < Nat.card Γ := by
    rw [hΓH]
    exact hH.lt_card.trans_le (Nat.le_of_dvd Nat.card_pos (Subgroup.card_map_dvd _ _))
  obtain ⟨σ', hSt, hcomm, hle⟩ :=
    endGame_of_fieldData o hn Γ (adIrred_map_conj hirr c) hD hK
  set A : PGL 𝕂 o := (⟨adSL o c, c, rfl⟩ : PGL 𝕂 o)⁻¹
  set φ := (MulAut.conj (A : GL (SlIndex o) 𝕂)).toMonoidHom
  have hAd : (Γ.map (adSL o)).map φ = H.map (adSL o) := by
    rw [hΓdef, map_adSL_map_conj, Subgroup.map_map]
    have e : φ.comp (MulAut.conj (adSL o c)).toMonoidHom = MonoidHom.id _ :=
      MonoidHom.ext fun x => by simp [φ, A, MulAut.conj_apply, mul_assoc]
    rw [e, Subgroup.map_id]
  refine ⟨conjEndo o A σ', isSteinberg_conjEndo A hSt, ?_, ?_⟩
  · rw [fixedPGL_conjEndo, ← Subgroup.map_commutator, ← hAd]
    exact Subgroup.map_mono hcomm
  · rw [fixedPGL_conjEndo, ← hAd]
    exact Subgroup.map_mono hle

/-- **Theorem 6.1 for `N ≥ 4`, the third conjunct of `BajpaiDonaThm constB constK`, modulo the
L-chain.** -/
theorem bajpaiDona_main_of_lChainThm (hL : LChainThm) :
    ∀ (p : ℕ) [Fact p.Prime] (n : Type) [Fintype n] [DecidableEq n] (o : n),
      4 ≤ Fintype.card n →
      ∀ H : Subgroup (SpecialLinearGroup n (AlgebraicClosure (ZMod p))), Finite H →
        IsSufficientlyGeneral (constB (Fintype.card n)) (constK (Fintype.card n)) o H →
        ∃ σ : PGL (AlgebraicClosure (ZMod p)) o →* PGL (AlgebraicClosure (ZMod p)) o,
          IsSteinberg p o σ ∧
          ⁅fixedPGL o σ, fixedPGL o σ⁆ ≤ H.map (adSL o) ∧ H.map (adSL o) ≤ fixedPGL o σ :=
  fun p _ n _ _ o hn H hfin hH =>
    endGame_of_lChainOutput o hn H hH (hL p n o hn H hfin hH)

end Main

/-! ### F2: growth of `B` and `K` -/

section Growth

/-- `T(N) = 2^(N^(2N³+6))`, the bound for `C_tup` (`CtupN_le`); every constant of §2.2 is a
power of `T(N)`. -/
def constT (N : ℕ) : ℕ := 2 ^ N ^ (2 * N ^ 3 + 6)

theorem two_le_constT {N : ℕ} (hN : 2 ≤ N) : 2 ≤ constT N := by
  unfold constT
  calc 2 = 2 ^ 1 := rfl
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_iff_ne_zero.2 (by positivity))

theorem constT_mono {N N' : ℕ} (hN : 1 ≤ N) (h : N ≤ N') : constT N ≤ constT N' := by
  unfold constT
  refine Nat.pow_le_pow_right (by norm_num) ((Nat.pow_le_pow_left h _).trans
    (Nat.pow_le_pow_right (by omega) ?_))
  have := Nat.pow_le_pow_left h 3
  omega

theorem pow_le_pow_constT {N a b : ℕ} (hN : 2 ≤ N) (h : a ≤ b) : constT N ^ a ≤ constT N ^ b :=
  Nat.pow_le_pow_right (by have := two_le_constT hN; omega) h

theorem Cstar_le_constT {N : ℕ} (hN : 2 ≤ N) : Cstar N ≤ constT N :=
  (Cstar_le_CtupN N).trans (CtupN_le N hN)

theorem CtupN_le_constT {N : ℕ} (hN : 2 ≤ N) : CtupN N ≤ constT N := CtupN_le N hN

theorem Cone_le_constT {N : ℕ} (hN : 2 ≤ N) : Cone N ≤ constT N := by
  have h4 : 4 ≤ N ^ 2 := by nlinarith
  rw [← C1_one_one]
  exact (C1_le_Cstar hN (by omega) (one_le_Dstar (by omega))).trans (Cstar_le_constT hN)

theorem factorial_le_constT_exp {N : ℕ} (hN : 2 ≤ N) : N.factorial ≤ N ^ (2 * N ^ 3 + 6) :=
  (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_right (by omega) (by
    have : N ≤ N ^ 3 := Nat.le_self_pow (by norm_num) N
    omega))

theorem lt_constT {N x : ℕ} (hx : x ≤ N ^ (2 * N ^ 3 + 6)) : x < constT N :=
  hx.trans_lt (@Nat.lt_two_pow_self (N ^ (2 * N ^ 3 + 6)))

theorem constCT_le {N : ℕ} (hN : 2 ≤ N) : constCT N ≤ constT N ^ 6 := by
  unfold constCT
  have h1 : 2 ^ (3 * (N - 1).factorial) ≤ constT N ^ 3 := by
    rw [mul_comm, pow_mul]
    refine Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) ?_) 3
    exact (Nat.factorial_le (Nat.sub_le N 1)).trans (factorial_le_constT_exp hN)
  calc Cstar N ^ 3 * 2 ^ (3 * (N - 1).factorial) ≤ constT N ^ 3 * constT N ^ 3 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (Cstar_le_constT hN) 3) h1
    _ = constT N ^ 6 := by ring

theorem constCV_le {N : ℕ} (hN : 2 ≤ N) : constCV N ≤ constT N ^ 7 := by
  unfold constCV
  calc constCT N * Cstar N ≤ constT N ^ 6 * constT N := Nat.mul_le_mul (constCT_le hN)
        (Cstar_le_constT hN)
    _ = constT N ^ 7 := by ring

theorem constM_le {N : ℕ} (hN : 2 ≤ N) : constM N ≤ constT N ^ (N ^ 2) := by
  unfold constM
  have h4 : 4 ≤ N ^ 2 := by nlinarith
  have h4N : 4 * N ≤ constT N := (lt_constT (show 4 * N ≤ _ from
    (show 4 * N ≤ N ^ 3 by nlinarith).trans (Nat.pow_le_pow_right (by omega) (by nlinarith)))).le
  calc 4 * N * Cone N ^ (N ^ 2 - 1) ≤ constT N * constT N ^ (N ^ 2 - 1) :=
        Nat.mul_le_mul h4N (Nat.pow_le_pow_left (Cone_le_constT hN) _)
    _ = constT N ^ (N ^ 2) := by rw [← pow_succ']; congr 1; omega

theorem constR_le {N : ℕ} (hN : 2 ≤ N) : constR N ≤ constT N ^ 27 := by
  set T := constT N
  have hT := two_le_constT hN
  have hCs := Cstar_le_constT hN
  have hCt := CtupN_le_constT hN
  have hCo := Cone_le_constT hN
  have hcT := constCT_le hN
  have hcV := constCV_le hN
  have hNf : N.factorial + 2 ≤ T ^ 2 := by
    have := lt_constT (factorial_le_constT_exp hN)
    nlinarith
  have hP : ∀ a, a ≤ 27 → T ^ a ≤ T ^ 27 := fun a ha => pow_le_pow_constT hN ha
  unfold constR
  refine max_le (max_le ?_ ?_) (max_le (max_le ?_ ?_) (max_le ?_ ?_))
  · exact hCs.trans (by simpa using hP 1 (by norm_num))
  · calc (N.factorial + 2) * Cstar N * CtupN N ≤ T ^ 2 * T * T :=
          Nat.mul_le_mul (Nat.mul_le_mul hNf hCs) hCt
      _ = T ^ 4 := by ring
      _ ≤ _ := hP 4 (by norm_num)
  · exact (Nat.pow_le_pow_left hCs 2).trans (hP 2 (by norm_num))
  · calc constCT N * Cstar N ≤ T ^ 6 * T := Nat.mul_le_mul hcT hCs
      _ = T ^ 7 := by ring
      _ ≤ _ := hP 7 (by norm_num)
  · calc Cone N * constCV N ^ 2 ≤ T * (T ^ 7) ^ 2 := Nat.mul_le_mul hCo (Nat.pow_le_pow_left hcV 2)
      _ = T ^ 15 := by ring
      _ ≤ _ := hP 15 (by norm_num)
  · calc 2 * constCV N ^ 2 * constCT N ^ 2 ≤ T * (T ^ 7) ^ 2 * (T ^ 6) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul hT (Nat.pow_le_pow_left hcV 2))
            (Nat.pow_le_pow_left hcT 2)
      _ = T ^ 27 := by ring

theorem one_add_pow_le_pow_succ {T a : ℕ} (hT : 2 ≤ T) : 1 + T ^ a ≤ T ^ (a + 1) := by
  have : 1 ≤ T ^ a := Nat.one_le_pow _ _ (by omega)
  rw [pow_succ]
  nlinarith

theorem constQ0A_le {N : ℕ} (hN : 2 ≤ N) : constQ0A N ≤ constT N ^ 28 :=
  (Nat.add_le_add_left (constR_le hN) 1).trans (one_add_pow_le_pow_succ (two_le_constT hN))

theorem constQ0_le {N : ℕ} (hN : 2 ≤ N) : constQ0 N ≤ constT N ^ (2 * N ^ 2 + 64) := by
  set T := constT N
  have hT := two_le_constT hN
  unfold constQ0
  split_ifs with h3
  · exact (constQ0A_le hN).trans (pow_le_pow_constT hN (by omega))
  · have hA2 : constQ0A 2 ≤ T ^ 28 :=
      (constQ0A_le le_rfl).trans (Nat.pow_le_pow_left (constT_mono (by norm_num) hN) 28)
    have hM : max (constR N) (max (constCV N * constQ0A 2 ^ 2) (constCV N * constM N ^ 2)) ≤
        T ^ (2 * N ^ 2 + 63) := by
      refine max_le ((constR_le hN).trans (pow_le_pow_constT hN (by omega))) (max_le ?_ ?_)
      · calc constCV N * constQ0A 2 ^ 2 ≤ T ^ 7 * (T ^ 28) ^ 2 :=
            Nat.mul_le_mul (constCV_le hN) (Nat.pow_le_pow_left hA2 2)
          _ = T ^ 63 := by ring
          _ ≤ _ := pow_le_pow_constT hN (by omega)
      · calc constCV N * constM N ^ 2 ≤ T ^ 7 * (T ^ (N ^ 2)) ^ 2 :=
            Nat.mul_le_mul (constCV_le hN) (Nat.pow_le_pow_left (constM_le hN) 2)
          _ = T ^ (2 * N ^ 2 + 7) := by ring
          _ ≤ _ := pow_le_pow_constT hN (by omega)
    exact (Nat.add_le_add_left hM 1).trans (one_add_pow_le_pow_succ hT)

/-- `K(N) ≤ 2^(N^(2N³+16))`. -/
theorem constK_le {N : ℕ} (hN : 2 ≤ N) : constK N ≤ 2 ^ N ^ (2 * N ^ 3 + 16) := by
  unfold constK
  have h4 : 4 ≤ N ^ 2 := by nlinarith
  have h6 : 18 ≤ N ^ 6 := by
    have : 2 ^ 6 ≤ N ^ 6 := Nat.pow_le_pow_left hN 6
    omega
  have hexp : (2 * N ^ 2 + 64) * (N ^ 2 - 1) ≤ N ^ 10 :=
    calc (2 * N ^ 2 + 64) * (N ^ 2 - 1) ≤ (18 * N ^ 2) * N ^ 2 :=
          Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
      _ = 18 * N ^ 4 := by ring
      _ ≤ N ^ 6 * N ^ 4 := Nat.mul_le_mul_right _ h6
      _ = N ^ 10 := by ring
  calc constQ0 N ^ (N ^ 2 - 1) ≤ (constT N ^ (2 * N ^ 2 + 64)) ^ (N ^ 2 - 1) :=
        Nat.pow_le_pow_left (constQ0_le hN) _
    _ = 2 ^ (N ^ (2 * N ^ 3 + 6) * ((2 * N ^ 2 + 64) * (N ^ 2 - 1))) := by
        rw [constT, ← pow_mul, ← pow_mul]
    _ ≤ 2 ^ (N ^ (2 * N ^ 3 + 6) * N ^ 10) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hexp)
    _ = 2 ^ N ^ (2 * N ^ 3 + 16) := by rw [← pow_add]

/-- `log N ≤ log₂ N` for `N ≥ 1`. -/
theorem log_le_logb_two_natCast {N : ℕ} (hN : 1 ≤ N) : Real.log N ≤ Real.logb 2 N := by
  have h0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h21 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  rw [Real.logb, le_div_iff₀ h2]
  nlinarith

/-- `N^k = exp(k log N)`. -/
theorem natCast_pow_eq_exp_mul_log {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    ((N ^ k : ℕ) : ℝ) = Real.exp (k * Real.log N) := by
  rw [Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hN)]
  push_cast
  ring

/-- **F2: the growth of `B`.** `B(N) ≤ exp(2 N⁶ log₂ N)`. -/
theorem constB_growth : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N →
    (constB N : ℝ) ≤ Real.exp (c * (N ^ 6 * Real.logb 2 N)) := by
  refine ⟨2, by norm_num, fun N hN => ?_⟩
  have h1 : constB N ≤ N ^ (2 * N ^ 2) := by
    unfold constB
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith) _
  have h2 : (constB N : ℝ) ≤ Real.exp ((2 * N ^ 2 : ℕ) * Real.log N) := by
    rw [← natCast_pow_eq_exp_mul_log (by omega)]
    exact_mod_cast h1
  refine h2.trans (Real.exp_le_exp.2 ?_)
  have hl := log_le_logb_two_natCast (N := N) (by omega)
  have h0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hN2 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 6 :=
    pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
  push_cast
  calc 2 * (N : ℝ) ^ 2 * Real.log N ≤ 2 * (N : ℝ) ^ 6 * Real.logb 2 N := by
        apply mul_le_mul (by linarith) hl h0 (by positivity)
    _ = 2 * ((N : ℝ) ^ 6 * Real.logb 2 N) := by ring

/-- **F2: the growth of `K`.** `K(N) ≤ exp(exp(18 N¹⁰ log₂ N))`. -/
theorem constK_growth : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N →
    (constK N : ℝ) ≤ Real.exp (Real.exp (c * (N ^ 10 * Real.logb 2 N))) := by
  refine ⟨18, by norm_num, fun N hN => ?_⟩
  set X : ℕ := N ^ (2 * N ^ 3 + 16)
  have h1 : (constK N : ℝ) ≤ (2 : ℝ) ^ X := by exact_mod_cast constK_le hN
  have h2 : (2 : ℝ) ^ X ≤ Real.exp X := by
    calc (2 : ℝ) ^ X ≤ Real.exp 1 ^ X := by
          apply pow_le_pow_left₀ (by norm_num)
          have := Real.add_one_le_exp 1
          linarith
      _ = Real.exp X := by rw [← Real.exp_nat_mul, mul_one]
  refine h1.trans (h2.trans (Real.exp_le_exp.2 ?_))
  rw [natCast_pow_eq_exp_mul_log (by omega)]
  refine Real.exp_le_exp.2 ?_
  have hl := log_le_logb_two_natCast (N := N) (by omega)
  have h0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN3 : (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 10 := pow_le_pow_right₀ hN1 (by norm_num)
  have hN0 : (1 : ℝ) ≤ (N : ℝ) ^ 10 := one_le_pow₀ hN1
  push_cast
  calc (2 * (N : ℝ) ^ 3 + 16) * Real.log N ≤ 18 * (N : ℝ) ^ 10 * Real.logb 2 N := by
        apply mul_le_mul (by linarith) hl h0 (by positivity)
    _ = 18 * ((N : ℝ) ^ 10 * Real.logb 2 N) := by ring

end Growth

/-- **Theorem 6.1 (`BajpaiDonaThm`) modulo the L-chain.** With `B = constB`, `K = constK`,
`LChainThm` implies `BajpaiDonaThm B K`. -/
theorem bajpaiDona_of_lChainThm (hL : LChainThm) : BajpaiDonaThm constB constK :=
  ⟨constB_growth, constK_growth, bajpaiDona_main_of_lChainThm hL⟩

end Cited.BajpaiDona
