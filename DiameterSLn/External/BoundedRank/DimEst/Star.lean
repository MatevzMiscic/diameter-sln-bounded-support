import DiameterSLn.External.BoundedRank.DimEst.VarBasic
import DiameterSLn.External.BoundedRank.DimEst.InvSubspace
import DiameterSLn.External.BoundedRank.DimEst.AdIrred
import DiameterSLn.External.BoundedRank.Textbook

/-!
# (★): no connected subgroup of intermediate dimension is normalised by `SL_n(F)`, `|F| ≥ 3`

Inputs: the invariant-subspace lemma §3.3 (`BDH.scalar_or_traceZero_le`), `TangentDimThm`
(`dim T_e H = dim H`) and elementary matrix facts.
-/

open MvPolynomial

namespace BDH

/-! ### Auxiliary facts (also used by `Chain.lean`) -/

namespace StarAux

section General

variable {K : Type*} [Field K] {ι κ : Type*}

theorem mem_vanishingIdeal' {S : Set (ι → K)} {f : MvPolynomial ι K} :
    f ∈ vanishingIdeal K S ↔ ∀ x ∈ S, eval x f = 0 := by
  simp [mem_vanishingIdeal_iff, aeval_eq_eval]

theorem mem_of_isZariskiClosed {Z : Set (ι → K)} (hZ : IsZariskiClosed Z) {x : ι → K}
    (h : ∀ f ∈ vanishingIdeal K Z, eval x f = 0) : x ∈ Z := by
  rw [← hZ]
  exact mem_zeroLocus_iff.2 fun f hf => by rw [aeval_eq_eval]; exact h f hf

theorem subset_zcl' (S : Set (ι → K)) : S ⊆ zcl S := zeroLocus_vanishingIdeal_le S

theorem zcl_eq_of_closed {S : Set (ι → K)} (hS : IsZariskiClosed S) : zcl S = S := hS

theorem zcl_subset' {S Z : Set (ι → K)} (hZ : IsZariskiClosed Z) (h : S ⊆ Z) : zcl S ⊆ Z := by
  intro x hx
  refine mem_of_isZariskiClosed hZ fun f hf => ?_
  have := mem_zeroLocus_iff.1 hx f (vanishingIdeal_anti_mono h hf)
  rwa [aeval_eq_eval] at this

theorem eval_bind₁' (φ : PolyMap K ι κ) (x : ι → K) (p : MvPolynomial κ K) :
    eval x (bind₁ φ p) = eval (φ.eval x) p := by
  induction p using MvPolynomial.induction_on <;> simp_all [PolyMap.eval]

theorem isZariskiClosed_iInter' {α : Sort*} (Z : α → Set (ι → K))
    (hZ : ∀ i, IsZariskiClosed (Z i)) : IsZariskiClosed (⋂ i, Z i) := by
  rw [isZariskiClosed_iff]
  refine ⟨⋃ i, (vanishingIdeal K (Z i) : Set (MvPolynomial ι K)), fun x => ?_⟩
  simp only [Set.mem_iInter, Set.mem_iUnion, SetLike.mem_coe, forall_exists_index]
  constructor
  · intro h f i hf
    exact mem_vanishingIdeal'.1 hf x (h i)
  · intro h i
    exact mem_of_isZariskiClosed (hZ i) fun f hf => h f i hf

theorem isZariskiClosed_inter' {X Y : Set (ι → K)} (hX : IsZariskiClosed X)
    (hY : IsZariskiClosed Y) : IsZariskiClosed (X ∩ Y) := by
  rw [Set.inter_eq_iInter]
  exact isZariskiClosed_iInter' _ (by rintro (_ | _) <;> assumption)

theorem isZariskiClosed_preimage (φ : PolyMap K ι κ) {Z : Set (κ → K)}
    (hZ : IsZariskiClosed Z) : IsZariskiClosed {x | φ.eval x ∈ Z} := by
  rw [isZariskiClosed_iff]
  refine ⟨bind₁ φ '' (vanishingIdeal K Z : Set _), fun x => ?_⟩
  simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, forall_exists_index, and_imp]
  constructor
  · rintro h f p hp rfl
    rw [eval_bind₁']
    exact mem_vanishingIdeal'.1 hp _ h
  · intro h
    exact mem_of_isZariskiClosed hZ fun f hf => by rw [← eval_bind₁']; exact h _ f hf rfl

theorem isZariskiClosed_zeroSet' (P : MvPolynomial ι K) : IsZariskiClosed (zeroSet P) := by
  rw [isZariskiClosed_iff]
  exact ⟨{P}, fun x => by simp [zeroSet]⟩

/-- An irreducible variety inside the union of two closed sets lies in one of them. -/
theorem subset_or_subset_of_subset_union {H C₁ C₂ : Set (ι → K)} (hH : IsIrreducibleVariety H)
    (h1 : IsZariskiClosed C₁) (h2 : IsZariskiClosed C₂) (h : H ⊆ C₁ ∪ C₂) :
    H ⊆ C₁ ∨ H ⊆ C₂ := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨x, hxH, hx1⟩ := Set.not_subset.1 hcon.1
  obtain ⟨y, hyH, hy2⟩ := Set.not_subset.1 hcon.2
  obtain ⟨f, hf, hfx⟩ : ∃ f ∈ vanishingIdeal K C₁, eval x f ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hx1 (mem_of_isZariskiClosed h1 hc)
  obtain ⟨g, hg, hgy⟩ : ∃ g ∈ vanishingIdeal K C₂, eval y g ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hy2 (mem_of_isZariskiClosed h2 hc)
  have hfg : f * g ∈ vanishingIdeal K H := mem_vanishingIdeal'.2 fun z hz => by
    rcases h hz with hz | hz
    · simp [mem_vanishingIdeal'.1 hf z hz]
    · simp [mem_vanishingIdeal'.1 hg z hz]
  rcases hH.2.mem_or_mem hfg with h' | h'
  · exact hfx (mem_vanishingIdeal'.1 h' x hxH)
  · exact hgy (mem_vanishingIdeal'.1 h' y hyH)

/-- A finite irreducible variety has at most one point. -/
theorem subsingleton_of_finite {H : Set (ι → K)} (hH : IsIrreducibleVariety H)
    (hfin : H.Finite) : H.Subsingleton := by
  intro p hp q hq
  by_contra hpq
  have hsplit : H ⊆ {p} ∪ (H \ {p}) := fun z hz => by
    by_cases hzp : z = p
    · exact Or.inl hzp
    · exact Or.inr ⟨hz, hzp⟩
  rcases subset_or_subset_of_subset_union hH (isZariskiClosed_of_finite (Set.finite_singleton p))
    (isZariskiClosed_of_finite hfin.sdiff) hsplit with h | h
  · exact hpq (h hq).symm
  · exact (h hp).2 rfl

end General

section Dim

variable {K : Type} [Field K] [IsAlgClosed K] {ι κ : Type} [Fintype ι] [Fintype κ]

theorem zero_le_vdim {S : Set (ι → K)} (hS : S.Nonempty) : (0 : WithBot ℕ∞) ≤ vdim S := by
  obtain ⟨d, -, hd⟩ := exists_vdim_eq_nat hS
  rw [hd]
  exact_mod_cast Nat.zero_le d

/-- `dim closure f(X) ≤ dim X` (from the generic fibre theorem). -/
theorem vdim_zcl_image_le (hGF : GenericFibreThm) {X : Set (ι → K)}
    (hX : IsIrreducibleVariety X) (f : PolyMap K ι κ) : vdim (zcl (f.eval '' X)) ≤ vdim X := by
  obtain ⟨Z', -, hZ', hgen⟩ := hGF K ι κ X f hX
  obtain ⟨y, hy, hyZ⟩ := Set.not_subset.1 hZ'
  obtain ⟨⟨x, hx⟩, hC⟩ := hgen y hy hyZ
  have hfib := isZariskiClosed_fib hX.1 f y
  rw [eq_sUnion_isIrredComponent hfib] at hx
  obtain ⟨C, hCc, hxC⟩ := hx
  rw [← hC C hCc]
  exact le_add_of_nonneg_left (zero_le_vdim ⟨x, hxC⟩)

/-- The image of an irreducible variety under a polynomial automorphism is an irreducible variety
of the same dimension. -/
theorem image_of_inverse (hGF : GenericFibreThm) (f g : PolyMap K ι ι)
    (hgf : ∀ x, g.eval (f.eval x) = x) (hfg : ∀ y, f.eval (g.eval y) = y) {V : Set (ι → K)}
    (hV : IsIrreducibleVariety V) :
    IsIrreducibleVariety (f.eval '' V) ∧ vdim (f.eval '' V) = vdim V := by
  have himg : f.eval '' V = {y | g.eval y ∈ V} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change g.eval (f.eval x) ∈ V
      rwa [hgf]
    · intro hy
      exact ⟨g.eval y, hy, hfg y⟩
  have hcl : IsZariskiClosed (f.eval '' V) := himg ▸ isZariskiClosed_preimage g hV.1
  have hirr : IsIrreducibleVariety (f.eval '' V) := by
    have := isIrreducibleVariety_zcl_image hV f
    rwa [zcl_eq_of_closed hcl] at this
  refine ⟨hirr, le_antisymm ?_ ?_⟩
  · have := vdim_zcl_image_le hGF hV f
    rwa [zcl_eq_of_closed hcl] at this
  · have h1 := (vdim_mono (subset_zcl' _)).trans (vdim_zcl_image_le hGF hirr g)
    have : g.eval '' (f.eval '' V) = V := by
      rw [Set.image_image]
      simp [hgf]
    rwa [this] at h1

end Dim

noncomputable section Mat

open Matrix

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n] {ι : Type*}

theorem toMat_matPt' (M : Matrix n n K) : toMat (matPt M) = M := rfl

theorem matPt_toMat' (x : n × n → K) : matPt (toMat x) = x := rfl

theorem matPt_injective : Function.Injective (matPt : Matrix n n K → n × n → K) :=
  fun M N h => by rw [← toMat_matPt' M, h, toMat_matPt']

/-- Matrices as points, linearly. -/
def matPtLin : Matrix n n K →ₗ[K] (n × n → K) where
  toFun := matPt
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A matrix of polynomials as a polynomial map. -/
def pmat (P : Matrix n n (MvPolynomial ι K)) : PolyMap K ι (n × n) := matPt P

theorem pmat_eval (P : Matrix n n (MvPolynomial ι K)) (x : ι → K) :
    (pmat P).eval x = matPt (P.map (eval x)) := rfl

/-- The matrix of coordinate functions. -/
def Xmat : Matrix n n (MvPolynomial (n × n) K) := Matrix.of fun i j => X (i, j)

theorem Xmat_map (x : n × n → K) :
    (Xmat : Matrix n n (MvPolynomial (n × n) K)).map (eval x) = toMat x := by
  ext i j
  simp [Xmat, toMat]

/-- A constant matrix. -/
def Cmat (M : Matrix n n K) : Matrix n n (MvPolynomial ι K) := M.map C

theorem Cmat_map (M : Matrix n n K) (x : ι → K) :
    (Cmat M : Matrix n n (MvPolynomial ι K)).map (eval x) = M := by
  ext
  simp [Cmat]

/-- The map `x ↦ P x Q`. -/
def conjPM (P Q : Matrix n n K) : PolyMap K (n × n) (n × n) := pmat (Cmat P * Xmat * Cmat Q)

theorem conjPM_eval (P Q : Matrix n n K) (x : n × n → K) :
    (conjPM P Q).eval x = matPt (P * toMat x * Q) := by
  simp [conjPM, pmat_eval, Matrix.map_mul, Xmat_map, Cmat_map]

theorem sl_mul_inv {R : Type*} [CommRing R] (u : SpecialLinearGroup n R) :
    (u : Matrix n n R) * ((u⁻¹ : SpecialLinearGroup n R) : Matrix n n R) = 1 := by
  exact congrArg (fun v : SpecialLinearGroup n R => (v : Matrix n n R)) (mul_inv_cancel u)

theorem sl_inv_mul {R : Type*} [CommRing R] (u : SpecialLinearGroup n R) :
    ((u⁻¹ : SpecialLinearGroup n R) : Matrix n n R) * (u : Matrix n n R) = 1 := by
  exact congrArg (fun v : SpecialLinearGroup n R => (v : Matrix n n R)) (inv_mul_cancel u)

/-- The points of `SL_n`. -/
theorem mem_SLvar_iff (x : n × n → K) : x ∈ SLvar n K ↔ (toMat x).det = 1 := Iff.rfl

theorem matPt_mem_SLvar (u : SpecialLinearGroup n K) : matPt (u : Matrix n n K) ∈ SLvar n K :=
  u.2

theorem mem_sgSet_iff (H : Subgroup (SpecialLinearGroup n K)) (x : n × n → K) :
    x ∈ sgSet H ↔ ∃ h ∈ H, matPt (h : Matrix n n K) = x := by
  simp [sgSet, slSet]

theorem matPt_mem_sgSet_iff (H : Subgroup (SpecialLinearGroup n K))
    (u : SpecialLinearGroup n K) : matPt (u : Matrix n n K) ∈ sgSet H ↔ u ∈ H := by
  rw [mem_sgSet_iff]
  constructor
  · rintro ⟨h, hh, he⟩
    have : h = u := Subtype.ext (matPt_injective he)
    exact this ▸ hh
  · intro hu
    exact ⟨u, hu, rfl⟩

theorem sgSet_subset_SLvar (H : Subgroup (SpecialLinearGroup n K)) : sgSet H ⊆ SLvar n K := by
  rintro x hx
  obtain ⟨h, -, rfl⟩ := (mem_sgSet_iff H x).1 hx
  exact matPt_mem_SLvar h

/-- A point of `SL_n` as an element of the group. -/
def toSL (x : n × n → K) (hx : x ∈ SLvar n K) : SpecialLinearGroup n K := ⟨toMat x, hx⟩

theorem matPt_toSL (x : n × n → K) (hx : x ∈ SLvar n K) :
    matPt ((toSL x hx : SpecialLinearGroup n K) : Matrix n n K) = x := rfl

theorem mem_sgSet_iff' (H : Subgroup (SpecialLinearGroup n K)) (x : n × n → K) :
    x ∈ sgSet H ↔ ∃ hx : x ∈ SLvar n K, toSL x hx ∈ H := by
  constructor
  · intro h
    have hx := sgSet_subset_SLvar H h
    refine ⟨hx, ?_⟩
    rwa [← matPt_mem_sgSet_iff, matPt_toSL]
  · rintro ⟨hx, h⟩
    rwa [← matPt_mem_sgSet_iff, matPt_toSL] at h

/-- `sgSet H` is closed if membership in `H` is a closed condition. -/
theorem isZariskiClosed_sgSet (H : Subgroup (SpecialLinearGroup n K)) (Z : Set (n × n → K))
    (hZ : IsZariskiClosed Z)
    (hH : ∀ u : SpecialLinearGroup n K, u ∈ H ↔ matPt (u : Matrix n n K) ∈ Z) :
    IsZariskiClosed (sgSet H) := by
  have : sgSet H = SLvar n K ∩ Z := by
    ext x
    rw [mem_sgSet_iff']
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx, (hH _).1 h⟩
    · rintro ⟨hx, h⟩
      exact ⟨hx, (hH _).2 h⟩
  rw [this]
  refine isZariskiClosed_inter' ?_ hZ
  have : SLvar n K = zeroSet ((Xmat : Matrix n n (MvPolynomial (n × n) K)).det - 1) := by
    ext x
    simp only [zeroSet, mem_SLvar_iff, Set.mem_ofPred_eq, map_sub, map_one, sub_eq_zero]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Xmat_map]
  rw [this]
  exact isZariskiClosed_zeroSet' _

theorem one_mem_sgSet' (H : Subgroup (SpecialLinearGroup n K)) :
    matPt (1 : Matrix n n K) ∈ sgSet H :=
  (matPt_mem_sgSet_iff H 1).2 H.one_mem

end Mat

section Tangent

variable {K : Type*} [Field K] {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem differential_apply' (f : MvPolynomial ι K) (p v : ι → K) :
    differential f p v = ∑ i, eval p (pderiv i f) * v i := by
  simp [differential]

theorem differential_add' (f g : MvPolynomial ι K) (p v : ι → K) :
    differential (f + g) p v = differential f p v + differential g p v := by
  simp [differential_apply', add_mul, Finset.sum_add_distrib]

theorem differential_mul' (f g : MvPolynomial ι K) (p v : ι → K) :
    differential (f * g) p v = eval p f * differential g p v + eval p g * differential f p v := by
  simp only [differential_apply', Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem differential_C' (a : K) (p v : ι → K) :
    differential (C a : MvPolynomial ι K) p v = 0 := by
  simp [differential_apply']

theorem differential_X' (k : ι) (p v : ι → K) :
    differential (X k : MvPolynomial ι K) p v = v k := by
  classical
  simp [differential_apply', pderiv_X, Pi.single_apply]

theorem differential_sum' {α : Type*} (s : Finset α) (f : α → MvPolynomial ι K) (p v : ι → K) :
    differential (∑ a ∈ s, f a) p v = ∑ a ∈ s, differential (f a) p v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differential_apply']
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, differential_add', ih]

/-- The chain rule. -/
theorem differential_bind₁' (c : PolyMap K κ ι) (f : MvPolynomial ι K) (p v : κ → K) :
    differential (bind₁ c f) p v =
      differential f (c.eval p) (fun j => differential (c j) p v) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [differential_C']
  | add f g hf hg => rw [map_add, differential_add', differential_add', hf, hg]
  | mul_X f k hf =>
    rw [map_mul, bind₁_X_right, differential_mul', differential_mul', hf, differential_X',
      eval_bind₁', eval_X]
    rfl

theorem differential_conjPM {n : Type*} [Fintype n] [DecidableEq n] (P Q : Matrix n n K)
    (p v : n × n → K) :
    (fun j => differential (conjPM P Q j) p v) = matPt (P * toMat v * Q) := by
  funext ⟨a, b⟩
  simp [conjPM, pmat, matPt, Cmat, Xmat, Matrix.mul_apply, differential_sum', differential_mul',
    differential_C', differential_X', toMat, mul_comm]

/-- The tangent space at `1` is stable under a conjugation preserving the variety. -/
theorem conj_mem_tangentSpace {n : Type*} [Fintype n] [DecidableEq n] {H : Set (n × n → K)}
    (P Q : Matrix n n K) (hPQ : P * Q = 1)
    (hH : ∀ x ∈ H, matPt (P * toMat x * Q) ∈ H) {v : n × n → K}
    (hv : v ∈ tangentSpace H (matPt (1 : Matrix n n K))) :
    matPt (P * toMat v * Q) ∈ tangentSpace H (matPt (1 : Matrix n n K)) := by
  simp only [tangentSpace, Submodule.mem_iInf, LinearMap.mem_ker] at hv ⊢
  intro f hf
  have hf' : bind₁ (conjPM P Q) f ∈ vanishingIdeal K H := mem_vanishingIdeal'.2 fun x hx => by
    rw [eval_bind₁', conjPM_eval]
    exact mem_vanishingIdeal'.1 hf _ (hH x hx)
  have := hv _ hf'
  rwa [differential_bind₁', differential_conjPM, conjPM_eval, toMat_matPt', Matrix.mul_one,
    hPQ] at this

end Tangent

section DimOne

open Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {L : Type} [Field L] [IsAlgClosed L]

theorem infinite_of_vdim_pos {ι : Type} [Fintype ι] {Y : Set (ι → L)}
    (hY : IsIrreducibleVariety Y) (h : 0 < vdim Y) : Y.Infinite := by
  intro hfin
  obtain ⟨y, hy⟩ := BDH.IsIrreducibleVariety.nonempty hY
  have hsub : Y ⊆ {y} := fun z hz => subsingleton_of_finite hY hfin hz hy
  exact (not_lt.2 ((vdim_mono hsub).trans_eq (vdim_singleton y))) h

theorem isZariskiClosed_trace (c : L) :
    IsZariskiClosed {y : n × n → L | trace (toMat y) = c} := by
  have : {y : n × n → L | trace (toMat y) = c} =
      zeroSet ((∑ i, X (i, i) : MvPolynomial (n × n) L) - C c) := by
    ext y
    simp [zeroSet, sub_eq_zero, Matrix.trace, toMat]
  rw [this]
  exact isZariskiClosed_zeroSet' _

theorem isZariskiClosed_comm (U : Matrix n n L) :
    IsZariskiClosed {y : n × n → L | toMat y * U = U * toMat y} := by
  have : {y : n × n → L | toMat y * U = U * toMat y} = ⋂ p : n × n,
      zeroSet ((Xmat * Cmat U - Cmat U * Xmat : Matrix n n (MvPolynomial (n × n) L)) p.1 p.2) := by
    ext y
    have key : ∀ p : n × n, eval y ((Xmat * Cmat U - Cmat U * Xmat :
        Matrix n n (MvPolynomial (n × n) L)) p.1 p.2) = (toMat y * U - U * toMat y) p.1 p.2 := by
      intro p
      change ((eval y).mapMatrix (Xmat * Cmat U - Cmat U * Xmat :
        Matrix n n (MvPolynomial (n × n) L))) p.1 p.2 = _
      rw [map_sub, map_mul, map_mul]
      simp only [RingHom.mapMatrix_apply, Xmat_map, Cmat_map]
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, zeroSet, key]
    constructor
    · intro h p
      rw [h, sub_self]
      rfl
    · intro h
      rw [← sub_eq_zero]
      ext a b
      exact h (a, b)
  rw [this]
  exact isZariskiClosed_iInter' _ fun p => isZariskiClosed_zeroSet' _

/-- The case `dim H = 1` of (★): a one-dimensional irreducible subgroup normalised by a set `Γ` with
`AdIrred Γ` does not exist (proof of (★), second half). -/
theorem dim_one_false_of_adIrred (hn : 2 ≤ Fintype.card n) (H : Subgroup (SpecialLinearGroup n L))
    (hH : IsIrreducibleVariety (sgSet H)) (hpos : 0 < vdim (sgSet H))
    (hle : vdim (sgSet H) ≤ 1) {Γ : Set (SpecialLinearGroup n L)} (hΓ : AdIrred Γ)
    (hnorm : ∀ γ ∈ Γ, ∀ h ∈ H, γ * h * γ⁻¹ ∈ H) :
    False := by
  classical
  have hinf : (sgSet H).Infinite := infinite_of_vdim_pos hH hpos
  set M : Set (Matrix n n L) :=
    (fun h : SpecialLinearGroup n L => (h : Matrix n n L)) '' (H : Set _) with hM
  set Sp := Submodule.span L M with hSp
  -- The span of `H` is stable under conjugation by `Γ`.
  have hinv : ∀ γ ∈ Γ, ∀ Z ∈ Sp,
      (γ : Matrix n n L) * Z * ((γ⁻¹ : SpecialLinearGroup n L) : Matrix n n L) ∈ Sp := by
    intro γ hγ Z hZ
    let f : Matrix n n L →ₗ[L] Matrix n n L :=
      (LinearMap.mulLeft L (γ : Matrix n n L)).comp
        (LinearMap.mulRight L ((γ⁻¹ : SpecialLinearGroup n L) : Matrix n n L))
    have hle' : Sp ≤ Sp.comap f := by
      rw [hSp, Submodule.span_le]
      rintro _ ⟨h, hh, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap, f, LinearMap.comp_apply,
        LinearMap.mulLeft_apply, LinearMap.mulRight_apply, ← Matrix.mul_assoc]
      exact Submodule.subset_span ⟨γ * h * γ⁻¹, hnorm γ hγ h hh, rfl⟩
    have := hle' hZ
    simpa [f, Matrix.mul_assoc] using this
  -- `H` is not contained in the scalars.
  have hnonscalar : ¬ ∀ Z ∈ Sp, ∃ c : L, Z = c • (1 : Matrix n n L) := by
    intro hall
    apply hinf
    have hfin : {c : L | c ^ Fintype.card n = 1}.Finite := by
      apply (Polynomial.nthRoots (Fintype.card n) (1 : L)).toFinset.finite_toSet.subset
      intro c hc
      simp only [Finset.mem_coe, Multiset.mem_toFinset]
      exact (Polynomial.mem_nthRoots (by omega)).2 hc
    refine (hfin.image fun c => matPt (c • (1 : Matrix n n L))).subset ?_
    intro x hx
    obtain ⟨h, hh, rfl⟩ := (mem_sgSet_iff H x).1 hx
    obtain ⟨c, hc⟩ := hall _ (Submodule.subset_span ⟨h, hh, rfl⟩)
    replace hc : (h : Matrix n n L) = c • 1 := hc
    refine ⟨c, ?_, by rw [hc]⟩
    have hdet : (h : Matrix n n L).det = 1 := h.2
    rwa [hc, Matrix.det_smul, det_one, mul_one] at hdet
  have hsl : ∀ Z : Matrix n n L, Z.trace = 0 → Z ∈ Sp :=
    (hΓ Sp hinv).resolve_left hnonscalar
  have hmul : ∀ Y ∈ Sp, ∀ Z ∈ Sp, Y * Z ∈ Sp := by
    have : Sp * Sp ≤ Sp := by
      rw [hSp, Submodule.span_mul_span]
      apply Submodule.span_mono
      rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a * b, H.mul_mem ha hb, rfl⟩
    exact fun Y hY Z hZ => this (Submodule.mul_mem_mul hY hZ)
  obtain ⟨i, j, hij⟩ : ∃ i j : n, i ≠ j := Fintype.one_lt_card_iff.mp hn
  have hEij : single i j (1 : L) ∈ Sp := hsl _ (by simp [Matrix.trace, hij])
  have hEji : single j i (1 : L) ∈ Sp := hsl _ (by simp [Matrix.trace, hij.symm])
  have hEii : single i i (1 : L) ∈ Sp := by
    have := hmul _ hEij _ hEji
    rwa [single_mul_single_same, one_mul] at this
  -- The span of `H` is everything.
  have htop : ∀ Y : Matrix n n L, Y ∈ Sp := by
    intro Y
    have h1 : Y - Y.trace • single i i (1 : L) ∈ Sp := hsl _ (by simp [trace_sub])
    have := Sp.add_mem h1 (Sp.smul_mem Y.trace hEii)
    rwa [sub_add_cancel] at this
  -- `H` is not commutative.
  have hnc : ∃ x ∈ H, ∃ h ∈ H, x * h ≠ h * x := by
    by_contra hc
    push Not at hc
    have hcomm1 : ∀ x ∈ H, ∀ Z ∈ Sp, (x : Matrix n n L) * Z = Z * x := by
      intro x hx Z hZ
      let f : Matrix n n L →ₗ[L] Matrix n n L :=
        LinearMap.mulLeft L (x : Matrix n n L) - LinearMap.mulRight L (x : Matrix n n L)
      have : Sp ≤ LinearMap.ker f := by
        rw [hSp, Submodule.span_le]
        rintro _ ⟨h, hh, rfl⟩
        simp only [SetLike.mem_coe, LinearMap.mem_ker, f, LinearMap.sub_apply,
          LinearMap.mulLeft_apply, LinearMap.mulRight_apply, sub_eq_zero]
        exact congrArg (fun v : SpecialLinearGroup n L => (v : Matrix n n L)) (hc x hx h hh)
      have := this hZ
      simpa [f, sub_eq_zero] using this
    have hcomm2 : ∀ Y ∈ Sp, ∀ Z ∈ Sp, Y * Z = Z * Y := by
      intro Y hY Z hZ
      let f : Matrix n n L →ₗ[L] Matrix n n L := LinearMap.mulLeft L Z - LinearMap.mulRight L Z
      have : Sp ≤ LinearMap.ker f := by
        rw [hSp, Submodule.span_le]
        rintro _ ⟨h, hh, rfl⟩
        simp only [SetLike.mem_coe, LinearMap.mem_ker, f, LinearMap.sub_apply,
          LinearMap.mulLeft_apply, LinearMap.mulRight_apply, sub_eq_zero]
        exact (hcomm1 h hh Z hZ).symm
      have := this hY
      simp only [LinearMap.mem_ker, f, LinearMap.sub_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, sub_eq_zero] at this
      exact this.symm
    have := hcomm2 _ hEij _ hEji
    simp only [single_mul_single_same, one_mul] at this
    have := congrFun (congrFun this i) i
    simp [single_apply] at this
    exact hij this.symm
  -- Non-central elements have the trace of `1`.
  have hcl := hH.1
  have htr_nc : ∀ h₀ ∈ H, (∃ x ∈ H, x * h₀ ≠ h₀ * x) →
      trace (toMat (matPt (h₀ : Matrix n n L))) = trace (1 : Matrix n n L) := by
    rintro h₀ hh₀ ⟨x, hx, hxh⟩
    set φ : PolyMap L (n × n) (n × n) :=
      pmat (Xmat * Cmat (h₀ : Matrix n n L) * (Xmat : Matrix n n (MvPolynomial (n × n) L)).adjugate)
      with hφdef
    have hφ : ∀ u : SpecialLinearGroup n L, φ.eval (matPt (u : Matrix n n L)) =
        matPt ((u * h₀ * u⁻¹ : SpecialLinearGroup n L) : Matrix n n L) := by
      intro u
      have hadj : (Xmat : Matrix n n (MvPolynomial (n × n) L)).adjugate.map
          (eval (matPt (u : Matrix n n L))) =
          ((Xmat : Matrix n n (MvPolynomial (n × n) L)).map
            (eval (matPt (u : Matrix n n L)))).adjugate :=
        RingHom.map_adjugate _ _
      rw [hφdef, pmat_eval, Matrix.map_mul, Matrix.map_mul, hadj, Xmat_map, Cmat_map]
      rfl
    set Y := zcl (φ.eval '' sgSet H) with hY
    have hYirr : IsIrreducibleVariety Y := isIrreducibleVariety_zcl_image hH φ
    have hYsub : Y ⊆ sgSet H := zcl_subset' hcl (by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨u, hu, rfl⟩ := (mem_sgSet_iff H y).1 hy
      rw [hφ, matPt_mem_sgSet_iff]
      exact H.mul_mem (H.mul_mem hu hh₀) (H.inv_mem hu))
    have hmem1 : matPt (h₀ : Matrix n n L) ∈ Y :=
      subset_zcl' _ ⟨matPt ((1 : SpecialLinearGroup n L) : Matrix n n L),
        (matPt_mem_sgSet_iff H 1).2 H.one_mem, by rw [hφ]; simp⟩
    have hmemx : matPt ((x * h₀ * x⁻¹ : SpecialLinearGroup n L) : Matrix n n L) ∈ Y :=
      subset_zcl' _ ⟨_, (matPt_mem_sgSet_iff H x).2 hx, hφ x⟩
    have hYeq : Y = sgSet H := by
      by_contra hne
      have hlt := (vdim_lt_of_ssubset hH hYirr.1 hYsub hne).trans_le hle
      have hfin := finite_of_vdim_le_zero hYirr.1 (Order.le_of_lt_succ hlt)
      have h' : h₀ = x * h₀ * x⁻¹ :=
        Subtype.ext (matPt_injective (subsingleton_of_finite hYirr hfin hmem1 hmemx))
      apply hxh
      have : x * h₀ * x⁻¹ * x = h₀ * x := by rw [← h']
      simpa using this
    have hTsub : Y ⊆ {y | trace (toMat y) = trace (h₀ : Matrix n n L)} :=
      zcl_subset' (isZariskiClosed_trace _) (by
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨u, hu, rfl⟩ := (mem_sgSet_iff H y).1 hy
        rw [hφ]
        change trace ((u : Matrix n n L) * (h₀ : Matrix n n L) *
          ((u⁻¹ : SpecialLinearGroup n L) : Matrix n n L)) = _
        rw [Matrix.trace_mul_cycle, sl_inv_mul, Matrix.one_mul])
    have := hTsub (hYeq ▸ one_mem_sgSet' H)
    exact this.symm
  -- Hence every element of `H` has the trace of `1` (irreducibility).
  obtain ⟨x₀, hx₀, h₀, hh₀, hne₀⟩ := hnc
  have hall : sgSet H ⊆ {y | trace (toMat y) = trace (1 : Matrix n n L)} := by
    have hsplit : sgSet H ⊆ {y | trace (toMat y) = trace (1 : Matrix n n L)} ∪
        ⋂ u : H, {y | toMat y * ((u : SpecialLinearGroup n L) : Matrix n n L) =
          ((u : SpecialLinearGroup n L) : Matrix n n L) * toMat y} := by
      intro y hy
      obtain ⟨h, hh, rfl⟩ := (mem_sgSet_iff H y).1 hy
      by_cases hc : ∃ x ∈ H, x * h ≠ h * x
      · exact Or.inl (htr_nc h hh hc)
      · push Not at hc
        refine Or.inr (Set.mem_iInter.2 fun u => ?_)
        exact congrArg (fun v : SpecialLinearGroup n L => (v : Matrix n n L)) (hc u u.2).symm
    rcases subset_or_subset_of_subset_union hH (isZariskiClosed_trace _)
      (isZariskiClosed_iInter' _ fun u => isZariskiClosed_comm _) hsplit with h | h
    · exact h
    · exfalso
      apply hne₀
      have := Set.mem_iInter.1 (h ((matPt_mem_sgSet_iff H h₀).2 hh₀)) ⟨x₀, hx₀⟩
      exact Subtype.ext this.symm
  -- The trace form: `h - 1` is orthogonal to the span of `H`, which is everything.
  have htriv : ∀ h ∈ H, (h : Matrix n n L) = 1 := by
    intro h hh
    let f : Matrix n n L →ₗ[L] L :=
      (Matrix.traceLinearMap n L L).comp (LinearMap.mulLeft L ((h : Matrix n n L) - 1))
    have hker : Sp ≤ LinearMap.ker f := by
      rw [hSp, Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩
      have h1 := hall ((matPt_mem_sgSet_iff H (h * y)).2 (H.mul_mem hh hy))
      have h2 := hall ((matPt_mem_sgSet_iff H y).2 hy)
      change trace ((h : Matrix n n L) * (y : Matrix n n L)) = _ at h1
      change trace (y : Matrix n n L) = _ at h2
      simp only [SetLike.mem_coe, LinearMap.mem_ker, f, LinearMap.comp_apply,
        LinearMap.mulLeft_apply, Matrix.traceLinearMap_apply, Matrix.sub_mul, Matrix.one_mul,
        Matrix.trace_sub, h1, h2, sub_self]
    ext a b
    have := hker (htop (single b a 1))
    simp only [LinearMap.mem_ker, f, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      Matrix.traceLinearMap_apply] at this
    simpa [Matrix.trace, Matrix.mul_apply, single_apply, ite_and, sub_eq_zero] using this
  apply hinf
  refine (Set.finite_singleton (matPt (1 : Matrix n n L))).subset ?_
  intro y hy
  obtain ⟨h, hh, rfl⟩ := (mem_sgSet_iff H y).1 hy
  rw [Set.mem_singleton_iff, htriv h hh]

/-- The case `dim H = 1` of (★): a one-dimensional irreducible subgroup normalised by enough
transvections does not exist (proof of (★), second half). -/
theorem dim_one_false (hn : 2 ≤ Fintype.card n) (H : Subgroup (SpecialLinearGroup n L))
    (hH : IsIrreducibleVariety (sgSet H)) (hpos : 0 < vdim (sgSet H))
    (hle : vdim (sgSet H) ≤ 1) {t₁ t₂ : L} (h₁ : t₁ ≠ 0) (h₂ : t₂ ≠ 0) (h₁₂ : t₁ ≠ t₂)
    (hnorm : ∀ i j : n, i ≠ j → ∀ t ∈ ({t₁, t₂} : Set L), ∀ h ∈ H, ∃ h' ∈ H,
      (h' : Matrix n n L) =
        (1 + t • single i j (1 : L)) * (h : Matrix n n L) * (1 - t • single i j (1 : L))) :
    False := by
  refine dim_one_false_of_adIrred hn H hH hpos hle (adIrred_transvSet hn h₁ h₂ h₁₂) ?_
  rintro γ ⟨i, j, hij, t, ht, hγ⟩ h hh
  obtain ⟨h', hh', he⟩ := hnorm i j hij t ht h hh
  have : γ * h * γ⁻¹ = h' := Subtype.ext (by
    change (γ : Matrix n n L) * (h : Matrix n n L) * ((γ⁻¹ : SpecialLinearGroup n L) :
      Matrix n n L) = _
    rw [he, hγ, coe_inv_eq_one_sub_smul_single hij hγ])
  rw [this]
  exact hh'

end DimOne

end StarAux

/-- **(★) for an `AdIrred` set**. Let `L` be algebraically closed, `n ≥ 2`, `δ = n² - 1`, and `Γ ⊆
SL_n(L)` with `AdIrred Γ`. No connected (= irreducible) closed subgroup `H` of `SL_n(L)` with `0 <
dim H < δ` is normalised by `Γ`: some `γ ∈ Γ` and `h ∈ H` have `γ h γ⁻¹ ∉ H`. -/
theorem exists_conj_not_mem_of_adIrred (hT : TextbookFacts) {n : Type} [Fintype n]
    [DecidableEq n] (hn : 2 ≤ Fintype.card n) {L : Type} [Field L] [IsAlgClosed L]
    {Γ : Set (Matrix.SpecialLinearGroup n L)} (hΓ : AdIrred Γ)
    (H : Subgroup (Matrix.SpecialLinearGroup n L))
    (hH : IsIrreducibleVariety (sgSet H)) (hpos : 0 < vdim (sgSet H))
    (hlt : vdim (sgSet H) < (slDim n : WithBot ℕ∞)) :
    ∃ γ ∈ Γ, ∃ h ∈ H, γ * h * γ⁻¹ ∉ H := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hTD⟩ := hT
  by_contra hcon
  push Not at hcon
  -- The tangent space `𝔥` of `H` at `1`, as a subspace of `Mat_n(L)`.
  have hcl : IsZariskiClosed (sgSet H) := hH.1
  have hdim := hTD L n H hcl
  set 𝔥 := tangentSpace (sgSet H) (matPt (1 : Matrix n n L)) with h𝔥
  let mp : Matrix n n L →ₗ[L] (n × n → L) :=
    { toFun := matPt, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hmp_inj : Function.Injective mp := StarAux.matPt_injective
  set 𝔥' := 𝔥.comap mp with h𝔥'
  have hinv : ∀ γ ∈ Γ, ∀ Z ∈ 𝔥', (γ : Matrix n n L) * Z *
      ((γ⁻¹ : Matrix.SpecialLinearGroup n L) : Matrix n n L) ∈ 𝔥' := by
    intro γ hγ Z hZ
    exact StarAux.conj_mem_tangentSpace _ _ (StarAux.sl_mul_inv _) (fun x hx => by
      obtain ⟨u, hu, rfl⟩ := (StarAux.mem_sgSet_iff H x).1 hx
      exact (StarAux.matPt_mem_sgSet_iff H _).2 (hcon γ hγ u hu)) hZ
  rcases hΓ 𝔥' hinv with hsc | hsl
  · -- `𝔥` consists of scalars: `dim H ≤ 1`.
    have hle : vdim (sgSet H) ≤ 1 := by
      rw [← hdim]
      have hsp : 𝔥 ≤ Submodule.span L {matPt (1 : Matrix n n L)} := by
        intro v hv
        obtain ⟨c, hc⟩ := hsc (toMat v) hv
        rw [Submodule.mem_span_singleton]
        refine ⟨c, ?_⟩
        rw [← StarAux.matPt_toMat' v, hc]
        rfl
      have h1 := Submodule.finrank_mono hsp
      have h2 : Module.finrank L (Submodule.span L ({matPt (1 : Matrix n n L)} :
          Set (n × n → L))) ≤ 1 := by
        have hne : matPt (1 : Matrix n n L) ≠ 0 := fun h => by
          obtain ⟨i, -⟩ : ∃ i j : n, i ≠ j := Fintype.one_lt_card_iff.mp hn
          have := congrFun h (i, i)
          simp [matPt] at this
        exact (finrank_span_singleton hne).le
      exact_mod_cast h1.trans h2
    exact StarAux.dim_one_false_of_adIrred hn H hH hpos hle hΓ hcon
  · -- `𝔥 ⊇ 𝔰𝔩_n`: `dim H ≥ δ`.
    have hker : Module.finrank L (LinearMap.ker (Matrix.traceLinearMap n L L)) =
        Fintype.card n * Fintype.card n - 1 := by
      obtain ⟨i, -⟩ : ∃ i j : n, i ≠ j := Fintype.one_lt_card_iff.mp hn
      have hsurj : Function.Surjective (Matrix.traceLinearMap n L L) := fun c =>
        ⟨c • Matrix.single i i 1, by simp⟩
      have := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap n L L)
      rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self,
        Module.finrank_matrix, Module.finrank_self, mul_one] at this
      omega
    have h1 : (LinearMap.ker (Matrix.traceLinearMap n L L)).map mp ≤ 𝔥 := by
      rintro _ ⟨Z, hZ, rfl⟩
      exact hsl Z (by simpa using hZ)
    have h2 := Submodule.finrank_mono h1
    rw [← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective mp hmp_inj _), hker] at h2
    rw [← hdim] at hlt
    have h3 : Module.finrank L 𝔥 < slDim n := by exact_mod_cast hlt
    unfold slDim at h3
    rw [sq] at h3
    omega

/-- **(★)**. Let `F` be a field with at least `3` elements, `L` an algebraically closed extension of
`F`, `n ≥ 2`, `δ = n² - 1`. No connected (= irreducible) closed subgroup `H` of `SL_n(L)` with `0 <
dim H < δ` is normalised by `SL_n(F)`: some `γ ∈ SL_n(F)` and `h ∈ H` have `γ h γ⁻¹ ∉ H`. -/
theorem exists_conj_not_mem (hT : TextbookFacts) {n : Type} [Fintype n] [DecidableEq n]
    (hn : 2 ≤ Fintype.card n) {F L : Type} [Field F] [Field L] [IsAlgClosed L] [Algebra F L]
    (hF : 3 ≤ ENat.card F) (H : Subgroup (Matrix.SpecialLinearGroup n L))
    (hH : IsIrreducibleVariety (sgSet H)) (hpos : 0 < vdim (sgSet H))
    (hlt : vdim (sgSet H) < (slDim n : WithBot ℕ∞)) :
    ∃ γ : Matrix.SpecialLinearGroup n F, ∃ h ∈ H,
      slMap n F L γ * h * (slMap n F L γ)⁻¹ ∉ H := by
  obtain ⟨_, ⟨γ, rfl⟩, h, hh, hne⟩ :=
    exists_conj_not_mem_of_adIrred hT hn (adIrred_range_slMap hn hF) H hH hpos hlt
  exact ⟨γ, h, hh, hne⟩

end BDH
