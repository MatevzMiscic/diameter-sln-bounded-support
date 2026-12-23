import DiameterSLn.External.BajpaiDona.Principal
import DiameterSLn.External.BoundedRank.Growth.ConjTori
import DiameterSLn.External.BoundedRank.Growth.EscapeRegSS

/-!
# Bajpai–Dona, type A: regular semisimple elements, tori, centralisers, Weyl group

Over a field `K` (algebraically closed where stated), `SL = SL_N(K)`, `c : GL_N(K)` (a unit of
`Mat_N(K)`; its columns are a basis of `K^N`), `conjM c x = c⁻¹ x c`.

## Interface (for L7.2–L7.6)

* **rss.** `BDH.IsRegSS g := g.charpoly.Separable` (the definition) is the official
  notion. `isRegSS_iff_exists_eigenbasis` (`K` alg. closed): `IsRegSS g ↔ g = c diag(λ) c⁻¹` with
  `λ` injective. `isRegSS_conj_diagonal_iff` (any field): `IsRegSS (c diag(λ) c⁻¹) ↔ λ injective`.
  `isRegSS_iff_eval_discPoly`: `IsRegSS x ↔ disc(x) ≠ 0` (the polynomial `BDH.discPoly`), so the
  non-rss locus is the hypersurface `{disc = 0}`.
* **Groups.** `blockSub blk c ≤ SL` (`G_Λ = c S(∏ GL_{n_b}) c⁻¹`, `blk : n → β`) and
  `torusSub c = blockSub id c` (`c T c⁻¹`); their points are G1's varieties:
  `mem_blockSub_iff_matPt`, `blockGroup_eq_image`. `torusSub_le_blockSub`, `torusSub_commute`,
  `exists_isRegSS_mem_torusSub` (`K` alg. closed: `c T c⁻¹` contains an rss element; with
  `torusSub_le_blockSub` every `G_Λ` does), `blockSub_congr` (only the partition matters).
* **Toric sets.** `exists_torusSub_of_commute(_of_pow)` (`K` alg. closed): pairwise commuting
  semisimple elements (e.g. `x ^ m = 1`, `(m : K) ≠ 0`, i.e. `p'`-elements) lie in one `c T c⁻¹`.
  For `Λ ⊆ c T c⁻¹`, `centralizer_eq_blockSub : C(Λ) = blockSub (eigPat c Λ) c`, where
  `eigPat c l i = (a ↦ (c⁻¹ l_a c)_ii)` is the joint eigenvalue pattern; `Λ = ∅` gives the constant
  pattern, i.e. `SL_N`. Variety form: `centralizerVar_eq_blockGroup`.
* **C(γ), γ rss.** `centralizer_eq_torusSub` (`γ = c diag(λ) c⁻¹`, any field),
  `exists_centralizer_eq_torusSub` (`K` alg. closed; also `torusVar c` = points of `C(γ)`),
  `centralizerVar_isRegSS` (variety form), `centralizer_eq_torusSub_of_mem` (an rss element of
  `c T c⁻¹` has centraliser `c T c⁻¹`), `centralizer_eq_centralizer_singleton` (L7.3:
  `γ ∈ S` rss commuting with `S` gives `C(S) = C(γ)`).
* **Weyl group.** `weylHom c : N(c T c⁻¹) →* Perm n` (`g c_j ∈ K c_{σ_g(j)}`), with
  `ker_weylHom : ker = c T c⁻¹` (so `N(T)/T ↪ S_N`). For a finite torus:
  `normalizer_le_normalizer_torusSub` (`Θ ≤ c T c⁻¹` with an rss element: `N(Θ) ≤ N(c T c⁻¹)`),
  and, for `Θ ≤ Γ`, `γ ∈ Θ` rss and `Θ = Γ ⊓ C(γ)` (L7.3: every maximal toric `Θ` of `Γ` is
  `Γ ∩ T_Θ` with `T_Θ = C(γ)`): `exists_weyl_embedding : ∃ φ : N_Γ(Θ) →* S_N, ker φ = Θ` and
  `relIndex_normalizer_dvd_factorial : [N_Γ(Θ) : Θ] ∣ N!` (the form used in L7.4). Here
  `N_Γ(Θ) = Γ ⊓ normalizer Θ`.
-/

open Matrix BDH

namespace Cited.BajpaiDona

section LinAlg

variable {K : Type} [Field K] {n : Type} [Fintype n] [DecidableEq n]

/-- Conjugation into the basis `c`: `c⁻¹ x c`. -/
def conjM (c : (Matrix n n K)ˣ) (x : Matrix n n K) : Matrix n n K := c⁻¹.val * x * c.val

theorem isUnit_det_units (c : (Matrix n n K)ˣ) : IsUnit (c : Matrix n n K).det :=
  (isUnit_iff_isUnit_det _).1 c.isUnit

theorem conjM_mul (c : (Matrix n n K)ˣ) (x y : Matrix n n K) :
    conjM c (x * y) = conjM c x * conjM c y := by
  simp only [conjM, mul_assoc, Units.mul_inv_cancel_left]

theorem conjM_one (c : (Matrix n n K)ˣ) : conjM c 1 = 1 := by
  simp [conjM]

theorem conjM_unconj (c : (Matrix n n K)ˣ) (x : Matrix n n K) :
    c.val * conjM c x * c⁻¹.val = x := by
  simp only [conjM, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]

theorem conjM_injective (c : (Matrix n n K)ˣ) : Function.Injective (conjM c) := fun x y h => by
  rw [← conjM_unconj c x, h, conjM_unconj]

theorem conjM_conj_diagonal (c : (Matrix n n K)ˣ) (lam : n → K) :
    conjM c (c.val * diagonal lam * c⁻¹.val) = diagonal lam := by
  simp only [conjM, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]

theorem commute_conjM_iff (c : (Matrix n n K)ˣ) (x y : Matrix n n K) :
    x * y = y * x ↔ conjM c x * conjM c y = conjM c y * conjM c x := by
  rw [← conjM_mul, ← conjM_mul]
  exact (conjM_injective c).eq_iff.symm

/-- `y` commutes with `diagonal μ` iff `y i j = 0` whenever `μ i ≠ μ j`. -/
theorem mul_diagonal_eq_iff {y : Matrix n n K} {μ : n → K} :
    y * diagonal μ = diagonal μ * y ↔ ∀ i j, μ i ≠ μ j → y i j = 0 := by
  constructor
  · intro h i j hij
    have h1 := congrFun (congrFun h i) j
    rw [mul_diagonal, diagonal_mul] at h1
    have h2 : (μ i - μ j) * y i j = 0 := by linear_combination -h1
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hij)
  · intro h
    ext i j
    rw [mul_diagonal, diagonal_mul]
    by_cases hij : μ i = μ j
    · rw [hij, mul_comm]
    · rw [h i j hij, zero_mul, mul_zero]

/-- A matrix is block diagonal for `blk` iff it commutes with every `diagonal (f ∘ blk)`. -/
theorem blockDiag_iff_forall_commute {β : Type} (blk : n → β) {y : Matrix n n K} :
    (∀ i j, blk i ≠ blk j → y i j = 0) ↔
      ∀ f : β → K, y * diagonal (f ∘ blk) = diagonal (f ∘ blk) * y := by
  classical
  simp only [mul_diagonal_eq_iff, Function.comp_apply]
  constructor
  · intro h f i j hij
    exact h i j fun e => hij (by rw [e])
  · intro h i j hij
    refine h (fun b => if b = blk i then 1 else 0) i j ?_
    simp [Ne.symm hij]

/-! ### Regular semisimple elements -/

/-- `c diag(λ) c⁻¹` is regular semisimple (separable characteristic polynomial) iff the `λ_i`
are distinct. Any field. -/
theorem isRegSS_conj_diagonal_iff (c : (Matrix n n K)ˣ) (lam : n → K) :
    IsRegSS (c.val * diagonal lam * c⁻¹.val) ↔ Function.Injective lam := by
  rw [IsRegSS, Matrix.coe_units_inv, charpoly_units_conj, charpoly_diagonal]
  exact Polynomial.separable_prod_X_sub_C_iff

/-- **L7.1 (rss).** Over an algebraically closed field, `g` has separable characteristic
polynomial iff it is diagonalisable with `N` distinct eigenvalues: `g = c diag(λ) c⁻¹`,
`λ` injective. -/
theorem isRegSS_iff_exists_eigenbasis [IsAlgClosed K] {g : Matrix n n K} :
    IsRegSS g ↔ ∃ (c : (Matrix n n K)ˣ) (lam : n → K),
      Function.Injective lam ∧ g = c.val * diagonal lam * c⁻¹.val := by
  constructor
  · intro hg
    obtain ⟨U, d, hd, hU⟩ :=
      exists_units_conj_diagonal (IsAlgClosed.splits _) (Polynomial.nodup_roots hg)
    refine ⟨U, d, hd, ?_⟩
    rw [← hU]
    simp only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
  · rintro ⟨c, lam, hlam, rfl⟩
    exact (isRegSS_conj_diagonal_iff c lam).2 hlam

/-- **L7.1 (rss), the discriminant form.** `x` is regular semisimple iff `disc(χ_x) ≠ 0`, where
`discPoly` is the polynomial `Res(χ, χ')` in the entries (degree `≤ N(2N-1)`, `EscapeRegSS`). -/
theorem isRegSS_iff_eval_discPoly (x : n × n → K) :
    IsRegSS (toMat x) ↔ MvPolynomial.eval x (discPoly n K) ≠ 0 :=
  (eval_discPoly_ne_zero_iff (toMat x)).symm

end LinAlg

/-! ### Block groups and tori as subgroups of `SL_N(K)` -/

section Groups

variable {K : Type} [Field K] {n : Type} [Fintype n] [DecidableEq n] {β : Type}

local notation "SL" => Matrix.SpecialLinearGroup n K

theorem conjM_inv_mul (c : (Matrix n n K)ˣ) (x : SL) :
    conjM c (x⁻¹ : SL).val * conjM c x.val = 1 := by
  rw [← conjM_mul, ← conjM_one c]
  exact congrArg (conjM c) (congrArg Subtype.val (inv_mul_cancel x))

theorem conjM_mul_inv (c : (Matrix n n K)ˣ) (x : SL) :
    conjM c x.val * conjM c (x⁻¹ : SL).val = 1 := by
  rw [← conjM_mul, ← conjM_one c]
  exact congrArg (conjM c) (congrArg Subtype.val (mul_inv_cancel x))

/-- **The block group** `G_Λ = c · S(∏_b GL_{n_b}) · c⁻¹` as a subgroup of `SL_N(K)`: the `x`
with `c⁻¹ x c` block diagonal for the partition of `n` into the fibres of `blk`. Its points are
`blockGroup blk c` (`mem_blockSub_iff_matPt`). -/
def blockSub (blk : n → β) (c : (Matrix n n K)ˣ) : Subgroup SL where
  carrier := {x | ∀ i j, blk i ≠ blk j → conjM c x.val i j = 0}
  mul_mem' {x y} hx hy := by
    have hx' := (blockDiag_iff_forall_commute blk).1 hx
    have hy' := (blockDiag_iff_forall_commute blk).1 hy
    refine (blockDiag_iff_forall_commute blk).2 fun f => ?_
    change conjM c (x.val * y.val) * _ = _ * conjM c (x.val * y.val)
    rw [conjM_mul, mul_assoc, hy' f, ← mul_assoc, hx' f, mul_assoc]
  one_mem' := by
    intro i j hij
    change conjM c (1 : Matrix n n K) i j = 0
    rw [conjM_one, one_apply_ne (fun h => hij (by rw [h]))]
  inv_mem' {x} hx := by
    have hx' := (blockDiag_iff_forall_commute blk).1 hx
    refine (blockDiag_iff_forall_commute blk).2 fun f => ?_
    have h1 : conjM c (x⁻¹ : SL).val * conjM c x.val = 1 := conjM_inv_mul c x
    have h2 : conjM c x.val * conjM c (x⁻¹ : SL).val = 1 := conjM_mul_inv c x
    change conjM c (x⁻¹ : SL).val * _ = _ * conjM c (x⁻¹ : SL).val
    calc conjM c (x⁻¹ : SL).val * diagonal (f ∘ blk)
        = conjM c (x⁻¹ : SL).val * diagonal (f ∘ blk) *
            (conjM c x.val * conjM c (x⁻¹ : SL).val) := by rw [h2, mul_one]
      _ = conjM c (x⁻¹ : SL).val * (conjM c x.val * diagonal (f ∘ blk)) *
            conjM c (x⁻¹ : SL).val := by rw [hx' f]; simp only [mul_assoc]
      _ = diagonal (f ∘ blk) * conjM c (x⁻¹ : SL).val := by rw [← mul_assoc, h1, one_mul]

theorem mem_blockSub_iff (blk : n → β) (c : (Matrix n n K)ˣ) (x : SL) :
    x ∈ blockSub blk c ↔ ∀ i j, blk i ≠ blk j → conjM c x.val i j = 0 := Iff.rfl

/-- The subgroup `blockSub` has the points of the variety `blockGroup` of G1. -/
theorem mem_blockSub_iff_matPt (blk : n → β) (c : (Matrix n n K)ˣ) (x : SL) :
    x ∈ blockSub blk c ↔ matPt x.val ∈ blockGroup blk c.val := by
  simp only [mem_blockSub_iff, blockGroup, Set.mem_ofPred_eq, toMat_matPt, conjM,
    ← Matrix.coe_units_inv]
  exact ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩

/-- `blockGroup blk c` consists of the points of `blockSub blk c`. -/
theorem blockGroup_eq_image (blk : n → β) (c : (Matrix n n K)ˣ) :
    blockGroup blk c.val = matPt '' ((fun x : SL => x.val) '' (blockSub blk c : Set SL)) := by
  ext x
  constructor
  · intro hx
    refine ⟨toMat x, ⟨(⟨toMat x, hx.1⟩ : SL), ?_, rfl⟩, matPt_toMat x⟩
    exact (mem_blockSub_iff_matPt blk c _).2 hx
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact (mem_blockSub_iff_matPt blk c y).1 hy

/-- `G_Λ` depends only on the partition. -/
theorem blockSub_congr {β' : Type} {blk : n → β} {blk' : n → β'}
    (h : ∀ i j, blk i = blk j ↔ blk' i = blk' j) (c : (Matrix n n K)ˣ) :
    blockSub blk c = blockSub blk' c := by
  ext x
  simp only [mem_blockSub_iff, ne_eq, h]

/-- **The torus** `c T c⁻¹ ⊆ SL_N(K)`: the `x` with `c⁻¹ x c` diagonal. Its points are
`torusVar c` of G1. -/
abbrev torusSub (c : (Matrix n n K)ˣ) : Subgroup SL := blockSub (id : n → n) c

theorem mem_torusSub_iff (c : (Matrix n n K)ˣ) (x : SL) :
    x ∈ torusSub c ↔ (conjM c x.val).IsDiag :=
  ⟨fun h _ _ hij => h _ _ hij, fun h _ _ hij => h hij⟩

theorem mem_torusSub_iff' (c : (Matrix n n K)ˣ) (x : SL) :
    x ∈ torusSub c ↔ x.val = c.val * diagonal (conjM c x.val).diag * c⁻¹.val := by
  rw [mem_torusSub_iff]
  constructor
  · intro h
    rw [h.diagonal_diag, conjM_unconj]
  · intro h
    rw [h, conjM_conj_diagonal]
    exact isDiag_diagonal _

theorem torusSub_le_blockSub (blk : n → β) (c : (Matrix n n K)ˣ) :
    torusSub c ≤ blockSub blk c := fun _ hx i j hij =>
  hx i j fun h => hij (by rw [show i = j from h])

/-- The torus is commutative. -/
theorem torusSub_commute {c : (Matrix n n K)ˣ} {x y : SL} (hx : x ∈ torusSub c)
    (hy : y ∈ torusSub c) : x * y = y * x := by
  rw [mem_torusSub_iff] at hx hy
  apply Subtype.ext
  change x.val * y.val = y.val * x.val
  rw [commute_conjM_iff c,
    ← hx.diagonal_diag, ← hy.diagonal_diag]
  exact (commute_diagonal _ _).eq

/-- `T` contains a regular semisimple element: `c diag(λ) c⁻¹` with distinct `λ_i`,
`∏ λ_i = 1`. -/
theorem exists_isRegSS_mem_torusSub [IsAlgClosed K] (c : (Matrix n n K)ˣ) :
    ∃ γ ∈ torusSub c, IsRegSS γ.val := by
  obtain ⟨lam, hlam, hprod⟩ := exists_injective_prod_eq_one (K := K) (n := n)
  have hdet : (c.val * diagonal lam * c⁻¹.val).det = 1 := by
    rw [det_units_conj, det_diagonal, hprod]
  let γ : SL := ⟨_, hdet⟩
  refine ⟨γ, (mem_torusSub_iff c γ).2 ?_, (isRegSS_conj_diagonal_iff c lam).2 hlam⟩
  change (conjM c (c.val * diagonal lam * c⁻¹.val)).IsDiag
  rw [conjM_conj_diagonal]
  exact isDiag_diagonal _

/-! ### Centralisers of toric sets -/

/-- **The eigenvalue pattern** of a family `l : ι → Mat_N` in the basis `c`:
`i ↦ (a ↦ (c⁻¹ l_a c)_{ii})`. For a family in `c T c⁻¹` the fibres of `eigPat c l` are the joint
eigenspaces (in the basis `c`). -/
def eigPat {ι : Type} (c : (Matrix n n K)ˣ) (l : ι → Matrix n n K) (i : n) : ι → K :=
  fun a => conjM c (l a) i i

/-- A matrix commutes with every member of a family diagonal in the basis `c` iff in the basis
`c` it is block diagonal for the eigenvalue pattern. -/
theorem forall_commute_iff {ι : Type} (c : (Matrix n n K)ˣ) {l : ι → Matrix n n K}
    (hl : ∀ a, (conjM c (l a)).IsDiag) (x : Matrix n n K) :
    (∀ a, l a * x = x * l a) ↔ ∀ i j, eigPat c l i ≠ eigPat c l j → conjM c x i j = 0 := by
  have key : ∀ a, l a * x = x * l a ↔
      ∀ i j, eigPat c l i a ≠ eigPat c l j a → conjM c x i j = 0 := by
    intro a
    rw [eq_comm, commute_conjM_iff c, ← (hl a).diagonal_diag, mul_diagonal_eq_iff]
    rfl
  simp only [key]
  constructor
  · intro h i j hij
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hij
    exact h a i j ha
  · intro h a i j hij
    exact h i j fun e => hij (congrFun e a)

/-- **L7.1, toric sets (group form).** If `Λ ⊆ c T c⁻¹`, then
`G_Λ = C_{SL_N}(Λ) = c S(∏ GL(E_b)) c⁻¹` is the block group of the eigenvalue pattern of `Λ`. -/
theorem centralizer_eq_blockSub {c : (Matrix n n K)ˣ} {Λ : Set SL} (hΛ : Λ ⊆ torusSub c) :
    Subgroup.centralizer Λ = blockSub (eigPat c fun a : Λ => a.1.val) c := by
  ext x
  rw [Subgroup.mem_centralizer_iff, mem_blockSub_iff,
    ← forall_commute_iff c (fun a => (mem_torusSub_iff c _).1 (hΛ a.2))]
  constructor
  · intro h a
    exact congrArg Subtype.val (h a.1 a.2)
  · intro h a ha
    exact Subtype.ext (h ⟨a, ha⟩)

/-- **L7.1, toric sets (variety form).** If every `l_a` is diagonal in the basis `c`, then
`{x ∈ SL_N : x l_a = l_a x ∀ a}` is the variety `blockGroup` (G1) of the eigenvalue pattern. -/
theorem centralizerVar_eq_blockGroup {ι : Type} (c : (Matrix n n K)ˣ)
    {l : ι → Matrix n n K} (hl : ∀ a, (conjM c (l a)).IsDiag) :
    {x | x ∈ SLvar n K ∧ ∀ a, l a * toMat x = toMat x * l a} = blockGroup (eigPat c l) c.val := by
  ext x
  simp only [Set.mem_ofPred_eq, blockGroup, forall_commute_iff c hl, conjM,
    ← Matrix.coe_units_inv]

/-- The pattern of a single element with distinct eigenvalues separates all indices. -/
theorem eigPat_singleton_iff {c : (Matrix n n K)ˣ} {lam : n → K} (hlam : Function.Injective lam)
    (i j : n) :
    eigPat c (fun _ : Unit => c.val * diagonal lam * c⁻¹.val) i =
      eigPat c (fun _ : Unit => c.val * diagonal lam * c⁻¹.val) j ↔ id i = id j := by
  constructor
  · intro h
    have := congrFun h ()
    simp only [eigPat, conjM_conj_diagonal, diagonal_apply_eq] at this
    exact hlam this
  · intro h
    rw [show i = j from h]

/-- **L7.1, rss (variety form).** For `g = c diag(λ) c⁻¹` with distinct `λ_i`,
`C_{SL_N}(g) = torusVar c = c T c⁻¹`. -/
theorem centralizerVar_isRegSS {c : (Matrix n n K)ˣ} {lam : n → K}
    (hlam : Function.Injective lam) :
    {x | x ∈ SLvar n K ∧ toMat x * (c.val * diagonal lam * c⁻¹.val) =
        (c.val * diagonal lam * c⁻¹.val) * toMat x} = torusVar c.val := by
  classical
  have hl : ∀ a : Unit, (conjM c ((fun _ : Unit => c.val * diagonal lam * c⁻¹.val) a)).IsDiag :=
    fun _ => by rw [conjM_conj_diagonal]; exact isDiag_diagonal _
  ext x
  have h := forall_commute_iff c hl (toMat x)
  have h1 : toMat x * (c.val * diagonal lam * c⁻¹.val) = (c.val * diagonal lam * c⁻¹.val) * toMat x
      ↔ ∀ a : Unit, (fun _ : Unit => c.val * diagonal lam * c⁻¹.val) a * toMat x =
        toMat x * (fun _ : Unit => c.val * diagonal lam * c⁻¹.val) a :=
    ⟨fun h _ => h.symm, fun h => (h ()).symm⟩
  simp only [Set.mem_ofPred_eq, torusVar, blockGroup, h1, h, ne_eq, eigPat_singleton_iff hlam,
    conjM, ← Matrix.coe_units_inv]


/-- **L7.1, rss (group form).** For `γ = c diag(λ) c⁻¹ ∈ SL_N(K)` with distinct `λ_i`,
`C(γ) = c T c⁻¹`. Any field. -/
theorem centralizer_eq_torusSub {c : (Matrix n n K)ˣ} {lam : n → K}
    (hlam : Function.Injective lam) {γ : SL} (hγ : γ.val = c.val * diagonal lam * c⁻¹.val) :
    Subgroup.centralizer {γ} = torusSub c := by
  have hγT : γ ∈ torusSub c := by
    rw [mem_torusSub_iff, hγ, conjM_conj_diagonal]
    exact isDiag_diagonal _
  rw [centralizer_eq_blockSub (Set.singleton_subset_iff.2 hγT)]
  apply blockSub_congr
  intro i j
  constructor
  · intro h
    have := congrFun h ⟨γ, rfl⟩
    simp only [eigPat, hγ, conjM_conj_diagonal, diagonal_apply_eq] at this
    exact hlam this
  · intro h
    rw [show i = j from h]

/-- A regular semisimple element of `c T c⁻¹` has centraliser `c T c⁻¹`. Any field. -/
theorem centralizer_eq_torusSub_of_mem {c : (Matrix n n K)ˣ} {δ : SL} (hδ : δ ∈ torusSub c)
    (hrss : IsRegSS δ.val) : Subgroup.centralizer {δ} = torusSub c := by
  rw [mem_torusSub_iff'] at hδ
  rw [hδ, isRegSS_conj_diagonal_iff] at hrss
  exact centralizer_eq_torusSub hrss hδ

/-- **L7.1 (rss), existence.** Over an algebraically closed field the centraliser of a regular
semisimple `γ ∈ SL_N(K)` is a conjugate `c T c⁻¹` of the diagonal torus, both as a subgroup and
as a variety (`torusVar c` of G1, irreducible of dimension `N - 1`). -/
theorem exists_centralizer_eq_torusSub [IsAlgClosed K] {γ : SL} (hγ : IsRegSS γ.val) :
    ∃ c : (Matrix n n K)ˣ, γ ∈ torusSub c ∧ Subgroup.centralizer {γ} = torusSub c ∧
      torusVar c.val = matPt '' ((fun x : SL => x.val) '' (Subgroup.centralizer {γ} : Set SL)) := by
  obtain ⟨c, lam, hlam, hγc⟩ := isRegSS_iff_exists_eigenbasis.1 hγ
  have hC := centralizer_eq_torusSub hlam hγc
  refine ⟨c, ?_, hC, ?_⟩
  · rw [← hC]
    exact Subgroup.mem_centralizer_singleton_iff.2 rfl
  · rw [hC]
    exact blockGroup_eq_image _ c

/-- **L7.3, the centraliser of a toric set containing an rss element.** If `γ ∈ S` is regular
semisimple and commutes with every element of `S`, then `C(S) = C(γ)` (`= c T c⁻¹`). -/
theorem centralizer_eq_centralizer_singleton [IsAlgClosed K] {S : Set SL} {γ : SL} (hγS : γ ∈ S)
    (hrss : IsRegSS γ.val) (hS : ∀ s ∈ S, s * γ = γ * s) :
    Subgroup.centralizer S = Subgroup.centralizer {γ} := by
  obtain ⟨c, -, hC, -⟩ := exists_centralizer_eq_torusSub hrss
  refine le_antisymm (Subgroup.centralizer_le (Set.singleton_subset_iff.2 hγS)) ?_
  intro t ht
  rw [Subgroup.mem_centralizer_iff]
  intro s hs
  have hsT : s ∈ torusSub c := by
    rw [← hC]
    exact Subgroup.mem_centralizer_singleton_iff.2 (hS s hs)
  rw [hC] at ht
  exact torusSub_commute hsT ht

/-! ### The Weyl group `N(T)/T ↪ S_N` -/

open Classical in
/-- The row of the (first) nonzero entry in column `j` of `y`. For a monomial matrix this is the
permutation of the coordinate lines effected by `y`. -/
noncomputable def colPerm (y : Matrix n n K) (j : n) : n :=
  if h : ∃ i, y i j ≠ 0 then h.choose else j

/-- Every column has exactly one nonzero entry. -/
def IsMonomial (y : Matrix n n K) : Prop := ∀ j, ∃! i, y i j ≠ 0

omit [DecidableEq n] in
theorem colPerm_spec {y : Matrix n n K} (hy : IsMonomial y) {i j : n} :
    y i j ≠ 0 ↔ colPerm y j = i := by
  obtain ⟨i₀, hi₀, huniq⟩ := hy j
  have hex : ∃ i, y i j ≠ 0 := ⟨i₀, hi₀⟩
  have hc : colPerm y j = hex.choose := by simp only [colPerm, hex, ↓reduceDIte]
  have hc' : colPerm y j = i₀ := hc.trans (huniq _ hex.choose_spec)
  rw [hc']
  exact ⟨fun h => (huniq i h).symm, fun h => h ▸ hi₀⟩

omit [DecidableEq n] in
theorem mul_apply_of_isMonomial (y : Matrix n n K) {z : Matrix n n K} (hz : IsMonomial z)
    (i k : n) : (y * z) i k = y i (colPerm z k) * z (colPerm z k) k := by
  rw [mul_apply, Finset.sum_eq_single (colPerm z k)]
  · intro j _ hj
    have : z j k = 0 := by
      by_contra h
      exact hj ((colPerm_spec hz).1 h).symm
    rw [this, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [DecidableEq n] in
theorem isMonomial_mul {y z : Matrix n n K} (hy : IsMonomial y) (hz : IsMonomial z) :
    IsMonomial (y * z) ∧ colPerm (y * z) = colPerm y ∘ colPerm z := by
  have hz0 : ∀ k, z (colPerm z k) k ≠ 0 := fun k => (colPerm_spec hz).2 rfl
  have key : ∀ i k, (y * z) i k ≠ 0 ↔ colPerm y (colPerm z k) = i := by
    intro i k
    rw [mul_apply_of_isMonomial y hz, mul_ne_zero_iff, ← colPerm_spec hy]
    exact ⟨fun h => h.1, fun h => ⟨h, hz0 k⟩⟩
  refine ⟨fun k => ⟨colPerm y (colPerm z k), (key _ _).2 rfl, fun i h => ((key i k).1 h).symm⟩,
    ?_⟩
  have hm : IsMonomial (y * z) :=
    fun k => ⟨colPerm y (colPerm z k), (key _ _).2 rfl, fun i h => ((key i k).1 h).symm⟩
  funext k
  exact (colPerm_spec hm).1 ((key _ _).2 rfl)

omit [Fintype n] in
theorem isMonomial_one : IsMonomial (1 : Matrix n n K) := fun j =>
  ⟨j, by simp, fun i h => by_contra fun hij => h (one_apply_ne hij)⟩

theorem colPerm_one : colPerm (1 : Matrix n n K) = id := by
  funext j
  exact (colPerm_spec isMonomial_one).1 (by rw [id, one_apply_eq]; exact one_ne_zero)

/-- An invertible `y` with `y diag(λ) = diag(λ') y`, `λ'` injective, is monomial: column `j`
is supported in the unique row `i` with `λ'_i = λ_j`. -/
theorem isMonomial_of_mul_diagonal {y : Matrix n n K} (hy : IsUnit y) {lam lam' : n → K}
    (hlam' : Function.Injective lam') (h : y * diagonal lam = diagonal lam' * y) :
    IsMonomial y := by
  have hent : ∀ i j, y i j ≠ 0 → lam' i = lam j := by
    intro i j hij
    have h1 := congrFun (congrFun h i) j
    rw [mul_diagonal, diagonal_mul] at h1
    exact (mul_left_cancel₀ hij (h1.trans (mul_comm _ _))).symm
  intro j
  have hdet : y.det ≠ 0 := ((isUnit_iff_isUnit_det y).1 hy).ne_zero
  obtain ⟨i, hi⟩ : ∃ i, y i j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hdet (det_eq_zero_of_column_eq_zero j hall)
  exact ⟨i, hi, fun i' hi' => hlam' ((hent i' j hi').trans (hent i j hi).symm)⟩

theorem isUnit_conjM (c : (Matrix n n K)ˣ) (x : SL) : IsUnit (conjM c x.val) :=
  ⟨⟨_, _, conjM_mul_inv c x, conjM_inv_mul c x⟩, rfl⟩

/-- An element normalising `c T c⁻¹` is monomial in the basis `c`: it permutes the eigenlines. -/
theorem isMonomial_of_mem_normalizer [IsAlgClosed K] {c : (Matrix n n K)ˣ} {g : SL}
    (hg : g ∈ (Subgroup.normalizer (torusSub c : Set SL))) : IsMonomial (conjM c g.val) := by
  obtain ⟨γ, hγT, hγ⟩ := exists_isRegSS_mem_torusSub c
  have hδT : g * γ * g⁻¹ ∈ torusSub c := (Subgroup.mem_normalizer_iff.1 hg γ).1 hγT
  have hδ : IsRegSS (g * γ * g⁻¹).val := by
    rw [IsRegSS, charpoly_conj]; exact hγ
  rw [mem_torusSub_iff'] at hγT hδT
  rw [hγT, isRegSS_conj_diagonal_iff] at hγ
  rw [hδT, isRegSS_conj_diagonal_iff] at hδ
  refine isMonomial_of_mul_diagonal (isUnit_conjM c g) hδ (lam := (conjM c γ.val).diag) ?_
  have e1 : conjM c γ.val = diagonal (conjM c γ.val).diag := by
    conv_lhs => rw [hγT, conjM_conj_diagonal]
  have e2 : conjM c (g * γ * g⁻¹ : SL).val = diagonal (conjM c (g * γ * g⁻¹ : SL).val).diag := by
    conv_lhs => rw [hδT, conjM_conj_diagonal]
  rw [← e1, ← e2, ← conjM_mul, ← conjM_mul]
  congr 1
  change g.val * γ.val = (g.val * γ.val * (g⁻¹ : SL).val) * g.val
  rw [mul_assoc _ (g⁻¹ : SL).val, show (g⁻¹ : SL).val * g.val = 1 from
    congrArg Subtype.val (inv_mul_cancel g), mul_one]

/-- **L7.1, the Weyl group.** The action of `N(c T c⁻¹)` on the `N` eigenlines `K c_j` of
`c T c⁻¹` (the columns of `c`): `g c_j ∈ K c_{σ_g(j)}`. -/
noncomputable def weylHom [IsAlgClosed K] (c : (Matrix n n K)ˣ) :
    (Subgroup.normalizer (torusSub c : Set SL)) →* Equiv.Perm n where
  toFun g :=
    { toFun := colPerm (conjM c g.1.val)
      invFun := colPerm (conjM c (g⁻¹).1.val)
      left_inv := fun j => by
        have h := (isMonomial_mul (isMonomial_of_mem_normalizer (g⁻¹).2)
          (isMonomial_of_mem_normalizer g.2)).2
        rw [← conjM_mul, show (g⁻¹).1.val * g.1.val = 1 from
          congrArg Subtype.val (inv_mul_cancel g.1), conjM_one, colPerm_one] at h
        exact (congrFun h j).symm
      right_inv := fun j => by
        have h := (isMonomial_mul (isMonomial_of_mem_normalizer g.2)
          (isMonomial_of_mem_normalizer (g⁻¹).2)).2
        rw [← conjM_mul, show g.1.val * (g⁻¹).1.val = 1 from
          congrArg Subtype.val (mul_inv_cancel g.1), conjM_one, colPerm_one] at h
        exact (congrFun h j).symm }
  map_one' := by
    ext j
    change colPerm (conjM c (1 : Matrix n n K)) j = j
    rw [conjM_one, colPerm_one, id]
  map_mul' g h := by
    ext j
    change colPerm (conjM c (g.1.val * h.1.val)) j = colPerm (conjM c g.1.val)
      (colPerm (conjM c h.1.val) j)
    rw [conjM_mul, (isMonomial_mul (isMonomial_of_mem_normalizer g.2)
      (isMonomial_of_mem_normalizer h.2)).2, Function.comp_apply]

theorem weylHom_apply [IsAlgClosed K] (c : (Matrix n n K)ˣ)
    (g : (Subgroup.normalizer (torusSub c : Set SL)))
    (j : n) : weylHom c g j = colPerm (conjM c g.1.val) j := rfl

/-- The kernel of the Weyl action is the torus: `N(T)/T ↪ S_N`. -/
theorem weylHom_eq_one_iff [IsAlgClosed K] (c : (Matrix n n K)ˣ)
    (g : (Subgroup.normalizer (torusSub c : Set SL))) :
    weylHom c g = 1 ↔ g.1 ∈ torusSub c := by
  have hm := isMonomial_of_mem_normalizer g.2
  rw [mem_torusSub_iff]
  constructor
  · intro h i j hij
    by_contra hne
    have := (colPerm_spec hm).1 hne
    rw [← weylHom_apply, h, Equiv.Perm.one_apply] at this
    exact hij this.symm
  · intro h
    ext j
    rw [weylHom_apply, Equiv.Perm.one_apply]
    obtain ⟨i, hi, -⟩ := hm j
    have hij : i = j := by_contra fun hij => hi (h hij)
    subst hij
    exact (colPerm_spec hm).1 hi

theorem ker_weylHom [IsAlgClosed K] (c : (Matrix n n K)ˣ) :
    (weylHom c).ker = (torusSub c).subgroupOf (Subgroup.normalizer (torusSub c : Set SL)) := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, weylHom_eq_one_iff]

/-- If `Θ ≤ c T c⁻¹` contains a regular semisimple element, then `N(Θ) ≤ N(c T c⁻¹)`. -/
theorem normalizer_le_normalizer_torusSub [IsAlgClosed K] {c : (Matrix n n K)ˣ}
    {Θ : Subgroup SL} (hΘ : Θ ≤ torusSub c) {γ : SL} (hγ : γ ∈ Θ) (hrss : IsRegSS γ.val) :
    Subgroup.normalizer (Θ : Set SL) ≤ (Subgroup.normalizer (torusSub c : Set SL)) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro t
  have hδ : g * γ * g⁻¹ ∈ Θ := (Subgroup.mem_normalizer_iff.1 hg γ).1 hγ
  have hδrss : IsRegSS (g * γ * g⁻¹).val := by rw [IsRegSS, charpoly_conj]; exact hrss
  have h1 := centralizer_eq_torusSub_of_mem (hΘ hγ) hrss
  have h2 := centralizer_eq_torusSub_of_mem (hΘ hδ) hδrss
  have key : ∀ a b : SL, g * a * g⁻¹ * (g * b * g⁻¹) = g * (a * b) * g⁻¹ := by
    intro a b; group
  calc t ∈ torusSub c ↔ t ∈ Subgroup.centralizer {γ} := by rw [h1]
    _ ↔ g * t * g⁻¹ ∈ Subgroup.centralizer {g * γ * g⁻¹} := by
      rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff, key, key,
        mul_left_inj, mul_right_inj]
    _ ↔ g * t * g⁻¹ ∈ torusSub c := by rw [h2]

/-- **L7.1, Weyl group of a finite torus (the form used in L7.4).** Let `Θ ≤ Γ ≤ SL_N(K)` and
`γ ∈ Θ` regular semisimple with `Θ = Γ ∩ C(γ)` (by L7.3 this holds for every maximal toric
subgroup `Θ` of `Γ`, with `T_Θ = C(γ)`). Then `N_Γ(Θ)/Θ` embeds in `S_N`. -/
theorem exists_weyl_embedding [IsAlgClosed K] {Γ Θ : Subgroup SL} {γ : SL} (hγ : γ ∈ Θ)
    (hrss : IsRegSS γ.val) (hΘ : Θ = Γ ⊓ Subgroup.centralizer {γ}) :
    ∃ φ : ↥(Γ ⊓ Subgroup.normalizer (Θ : Set SL)) →* Equiv.Perm n,
      φ.ker = Θ.subgroupOf (Γ ⊓ Subgroup.normalizer (Θ : Set SL)) := by
  obtain ⟨c, -, hC, -⟩ := exists_centralizer_eq_torusSub hrss
  have hΘT : Θ ≤ torusSub c := hΘ ▸ hC ▸ inf_le_right
  have hle : Γ ⊓ Subgroup.normalizer (Θ : Set SL) ≤ (Subgroup.normalizer (torusSub c : Set SL)) :=
    inf_le_right.trans (normalizer_le_normalizer_torusSub hΘT hγ hrss)
  refine ⟨(weylHom c).comp (Subgroup.inclusion hle), ?_⟩
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, weylHom_eq_one_iff, Subgroup.mem_subgroupOf]
  change g.1 ∈ torusSub c ↔ g.1 ∈ Θ
  constructor
  · intro h
    exact (SetLike.ext_iff.1 hΘ _).2 ⟨(Subgroup.mem_inf.1 g.2).1, hC ▸ h⟩
  · intro h
    exact hΘT h

/-- **L7.1, consequence used in L7.4.** Under the hypotheses of `exists_weyl_embedding`,
`[N_Γ(Θ) : Θ]` divides `N!`. -/
theorem relIndex_normalizer_dvd_factorial [IsAlgClosed K] {Γ Θ : Subgroup SL} {γ : SL}
    (hγ : γ ∈ Θ) (hrss : IsRegSS γ.val) (hΘ : Θ = Γ ⊓ Subgroup.centralizer {γ}) :
    Θ.relIndex (Γ ⊓ Subgroup.normalizer (Θ : Set SL)) ∣ (Fintype.card n).factorial := by
  obtain ⟨φ, hφ⟩ := exists_weyl_embedding hγ hrss hΘ
  rw [Subgroup.relIndex, ← hφ, Subgroup.index_ker, ← Fintype.card_perm, ← Nat.card_eq_fintype_card]
  exact Subgroup.card_subgroup_dvd_card φ.range

/-! ### Toric sets lie in a torus (simultaneous diagonalisation) -/

/-- A matrix with `x ^ m = 1`, `m ≠ 0` in `K` (a `p'`-element), is semisimple. -/
theorem isSemisimple_of_pow_eq_one {x : Matrix n n K} {m : ℕ} (hm : (m : K) ≠ 0)
    (hx : x ^ m = 1) : Module.End.IsSemisimple (toLin' x) := by
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C (1 : K) hm one_ne_zero).squarefree ?_
  have : toLin' x = toLinAlgEquiv' x := rfl
  rw [this, Polynomial.aeval_algHom_apply]
  simp [hx]

/-- **Toric sets (L7, conventions).** A set of pairwise commuting semisimple elements of
`SL_N(K)` lies in a torus `c T c⁻¹` (simultaneous diagonalisation). -/
theorem exists_torusSub_of_commute [IsAlgClosed K] {S : Set SL}
    (hcomm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x)
    (hss : ∀ x ∈ S, Module.End.IsSemisimple (toLin' x.val)) :
    ∃ c : (Matrix n n K)ˣ, S ⊆ torusSub c := by
  classical
  let f : S → Module.End K (n → K) := fun s => toLin' s.1.val
  have hcf : ∀ i j : S, Commute (f i) (f j) := by
    intro i j
    have e : ∀ a b : Matrix n n K, toLin' a * toLin' b = toLin' (a * b) :=
      fun a b => (toLin'_mul a b).symm
    change toLin' (i.1 : SL).val * toLin' (j.1 : SL).val =
      toLin' (j.1 : SL).val * toLin' (i.1 : SL).val
    rw [e, e]
    exact congrArg (fun z : SL => toLin' z.val) (hcomm _ i.2 _ j.2)
  have hmaps : ∀ i j φ,
      Set.MapsTo (f i) ((f j).maxGenEigenspace φ) ((f j).maxGenEigenspace φ) :=
    fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hcf j i) φ
  let W : (S → K) → Submodule K (n → K) := fun χ => ⨅ i, (f i).maxGenEigenspace (χ i)
  have hind : iSupIndep W :=
    Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f hmaps
  have htop : iSup W = ⊤ := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo f hmaps
    (fun i => Module.End.iSup_maxGenEigenspace_eq_top _)
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop
  let b := hint.collectedBasis fun χ => Module.finBasis K (W χ)
  let b' := b.reindex (b.indexEquiv (Pi.basisFun K n))
  have hmem : ∀ j, ∃ χ : S → K, b' j ∈ W χ := by
    intro j
    rw [Module.Basis.reindex_apply]
    exact ⟨_, hint.collectedBasis_mem _ _⟩
  choose χ hχ using hmem
  have heig : ∀ (s : S) j, s.1.val *ᵥ b' j = χ j s • b' j := by
    intro s j
    have h1 : b' j ∈ (f s).maxGenEigenspace (χ j s) := (Submodule.mem_iInf _).1 (hχ j) s
    rw [(hss s.1 s.2).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace,
      Module.End.mem_eigenspace_iff] at h1
    rw [← toLin'_apply]
    exact h1
  let P : Matrix n n K := (of fun j a => b' j a)ᵀ
  have hP : IsUnit P := by
    rw [← linearIndependent_cols_iff_isUnit]
    simpa [P] using b'.linearIndependent
  obtain ⟨u, hu⟩ := hP
  refine ⟨u, fun s hs => (mem_torusSub_iff _ s).2 ?_⟩
  have hsP : s.val * P = P * diagonal fun j => χ j ⟨s, hs⟩ := by
    ext a j
    have := congrFun (heig ⟨s, hs⟩ j) a
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [mul_diagonal]
    simp [P, mul_apply, this, mul_comm]
  have : conjM u s.val = diagonal fun j => χ j ⟨s, hs⟩ := by
    rw [conjM, mul_assoc, hu, hsP, ← mul_assoc, ← hu, Units.inv_mul, one_mul]
  rw [this]
  exact isDiag_diagonal _

/-- **Toric sets, `p'`-form.** A set of pairwise commuting elements of `SL_N(K)` of orders prime
to the characteristic (`x ^ m = 1` with `m ≠ 0` in `K`) lies in a torus `c T c⁻¹`. -/
theorem exists_torusSub_of_commute_of_pow [IsAlgClosed K] {S : Set SL}
    (hcomm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x)
    (hss : ∀ x ∈ S, ∃ m : ℕ, (m : K) ≠ 0 ∧ x ^ m = 1) :
    ∃ c : (Matrix n n K)ˣ, S ⊆ torusSub c := by
  refine exists_torusSub_of_commute hcomm fun x hx => ?_
  obtain ⟨m, hm, hxm⟩ := hss x hx
  refine isSemisimple_of_pow_eq_one hm ?_
  have h1 : ((x ^ m : SL) : Matrix n n K) = (x : Matrix n n K) ^ m :=
    Matrix.SpecialLinearGroup.coe_pow x m
  rw [← h1, hxm]
  rfl

end Groups

end Cited.BajpaiDona
