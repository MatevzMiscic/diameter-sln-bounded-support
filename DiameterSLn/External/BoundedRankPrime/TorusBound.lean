import DiameterSLn.External.BoundedRankPrime.YBound
import DiameterSLn.External.BoundedRankPrime.CarveFibre
import DiameterSLn.External.BoundedRankPrime.UniformEscape
import DiameterSLn.External.BoundedRankPrime.SLPoints
import DiameterSLn.External.BoundedRankPrime.Textbook

/-!
# [BDH21] Theorem 5.5': the dimensional estimate for the subtori `T'_{ac}`

Notation: `N = |n|`, `ℓ = N + 1`, `T' = subtorus b a c ⊆ SL_N(L)`, `G = SL_N(F)`,
`σ : G → SL_N(L)`. The estimate is obtained by escaping in the conjugating tuple `γ⃗`, with one fixed
short set (`exists_uniform_escape`) that works for every `τ⃗` simultaneously.
-/

open scoped Pointwise

namespace BDH21

open BDH BDH.StarAux MvPolynomial Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {L : Type} [Field L]

namespace TorusBoundAux

/-! ### The transport and the product in the group -/

section Group

variable {G : Type*} [Group G] {m : ℕ}

/-- `c_j = γ_j τ_{j+1} γ_j⁻¹`. -/
def cF (γ : Fin (m + 1) → G) (τ : Fin (m + 2) → G) (j : Fin (m + 1)) : G :=
  γ j * τ j.succ * (γ j)⁻¹

/-- `Q_k = τ₀ c₀ ⋯ c_{k-1}`. -/
def QF (γ : Fin (m + 1) → G) (τ : Fin (m + 2) → G) (k : Fin (m + 1)) : G :=
  τ 0 * ((List.ofFn (cF γ τ)).take k).prod

/-- `Ψ_k = Q_k γ_k`. -/
def ΨF (γ : Fin (m + 1) → G) (τ : Fin (m + 2) → G) (k : Fin (m + 1)) : G := QF γ τ k * γ k

/-- `φ_γ(τ⃗) = τ₀ c₀ ⋯ c_m`. -/
def φF (γ : Fin (m + 1) → G) (τ : Fin (m + 2) → G) : G := τ 0 * (List.ofFn (cF γ τ)).prod

theorem take_ofFn_congr {α : Type*} {m k : ℕ} {f f' : Fin m → α}
    (h : ∀ i : Fin m, (i : ℕ) < k → f i = f' i) :
    (List.ofFn f).take k = (List.ofFn f').take k := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_ofFn]
    simp only [List.length_take, List.length_ofFn] at h1
    exact h _ (by simp only; omega)

theorem QF_congr {γ γ' : Fin (m + 1) → G} (τ : Fin (m + 2) → G) (k : Fin (m + 1))
    (h : ∀ i : Fin (m + 1), (i : ℕ) < k → γ i = γ' i) : QF γ τ k = QF γ' τ k := by
  unfold QF
  rw [take_ofFn_congr (f' := cF γ' τ) fun i hi => by simp only [cF, h i hi]]

theorem map_ΨF {H : Type*} [Group H] (f : G →* H) (γ : Fin (m + 1) → G) (τ : Fin (m + 2) → G)
    (k : Fin (m + 1)) : ΨF (fun j => f (γ j)) (fun j => f (τ j)) k = f (ΨF γ τ k) := by
  simp only [ΨF, QF, map_mul, map_list_prod, List.map_take, List.map_ofFn]
  congr 4
  exact congrArg List.ofFn (funext fun j => by simp [cF])

theorem map_φF {H : Type*} [Group H] (f : G →* H) (γ : Fin (m + 1) → G) (τ : Fin (m + 2) → G) :
    φF (fun j => f (γ j)) (fun j => f (τ j)) = f (φF γ τ) := by
  simp only [φF, map_mul, map_list_prod, List.map_ofFn]
  congr 2
  exact congrArg List.ofFn (funext fun j => by simp [cF])

/-- A product of `len` elements of `B^e` lies in `B^(len * e)`. -/
theorem list_prod_mem_pow {B : Set G} {e : ℕ} :
    ∀ l : List G, (∀ x ∈ l, x ∈ B ^ e) → l.prod ∈ B ^ (l.length * e)
  | [], _ => by simp
  | x :: l, h => by
    rw [List.prod_cons, List.length_cons, show (l.length + 1) * e = e + l.length * e by ring,
      pow_add]
    exact Set.mul_mem_mul (h x List.mem_cons_self)
      (list_prod_mem_pow l fun y hy => h y (List.mem_cons_of_mem x hy))

end Group

/-! ### `ψ` and `φ` of Prop 5.4 at group elements -/

section Mat

/-- The coercion `SL_N(L) → Mat_N(L)` as a monoid hom. -/
def coeHom : SpecialLinearGroup n L →* Matrix n n L where
  toFun g := g
  map_one' := Matrix.SpecialLinearGroup.coe_one
  map_mul' := Matrix.SpecialLinearGroup.coe_mul

theorem coe_inv' (g : SpecialLinearGroup n L) :
    ((g⁻¹ : SpecialLinearGroup n L) : Matrix n n L) = (g : Matrix n n L)⁻¹ := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.inv_def, g.2, Ring.inverse_one, one_smul]

theorem psiTuple_coe (γ : Fin (Fintype.card n + 1) → SpecialLinearGroup n L)
    (τ : Fin (Fintype.card n + 2) → SpecialLinearGroup n L) :
    psiTuple (fun k => (γ k : Matrix n n L)) (fun j => (τ j : Matrix n n L)) =
      fun k => ((ΨF γ τ k : SpecialLinearGroup n L) : Matrix n n L) := by
  funext k
  have h : ((List.ofFn fun j : Fin (Fintype.card n + 1) =>
      (γ j : Matrix n n L) * τ j.succ * (γ j : Matrix n n L)⁻¹).take k).prod =
      coeHom ((List.ofFn (cF γ τ)).take k).prod := by
    rw [map_list_prod, List.map_take, List.map_ofFn]
    exact congrArg (fun l => (List.take k l).prod)
      (congrArg List.ofFn (funext fun j => by
        simp only [cF, coeHom, MonoidHom.coe_mk, OneHom.coe_mk, Function.comp_apply,
          Matrix.SpecialLinearGroup.coe_mul, coe_inv']))
  simp only [psiTuple, h, ΨF, QF, Matrix.SpecialLinearGroup.coe_mul]
  rfl

theorem phiMap_eval (γ : Fin (Fintype.card n + 1) → SpecialLinearGroup n L)
    (τ : Fin (Fintype.card n + 2) → SpecialLinearGroup n L) :
    (phiMap fun k => (γ k : Matrix n n L)).eval
        (fun p => (τ p.1 : Matrix n n L) p.2.1 p.2.2) =
      matPt ((φF γ τ : SpecialLinearGroup n L) : Matrix n n L) := by
  set x : Fin (Fintype.card n + 2) × (n × n) → L := fun p => (τ p.1 : Matrix n n L) p.2.1 p.2.2
  have hx : ∀ j, (toMat fun q => x (j, q)) = (τ j : Matrix n n L) := fun j => by ext; rfl
  have hc : ∀ k, (conjFactor (fun k => (γ k : Matrix n n L)) k).map (eval x) =
      coeHom (cF γ τ k) := fun k => by
    rw [conjFactor, Matrix.map_mul, Matrix.map_mul, TorusMinor.map_C_eval,
      TorusMinor.map_slotMat, TorusMinor.map_C_eval, hx]
    simp only [cF, coeHom, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.SpecialLinearGroup.coe_mul,
      coe_inv']
  have hm : (slotMat (n := n) (L := L) 0 * (List.ofFn fun k =>
      conjFactor (fun k => (γ k : Matrix n n L)) k).prod).map (eval x) =
      ((φF γ τ : SpecialLinearGroup n L) : Matrix n n L) := by
    rw [Matrix.map_mul, TorusMinor.map_slotMat, TorusMinor.map_prod_ofFn, hx]
    simp only [hc]
    change _ = coeHom (φF γ τ)
    rw [φF, map_mul, map_list_prod, List.map_ofFn]
    rfl
  funext p
  have := congrFun₂ hm p.1 p.2
  simpa [PolyMap.eval, phiMap, matPt] using this

omit [DecidableEq n] in
/-- Entry degrees of a product of polynomial matrices. -/
theorem totalDegree_mul_entry {ι : Type*} {A B : Matrix n n (MvPolynomial ι L)} {d e : ℕ}
    (hA : ∀ i j, (A i j).totalDegree ≤ d) (hB : ∀ i j, (B i j).totalDegree ≤ e) (i j : n) :
    ((A * B) i j).totalDegree ≤ d + e := by
  rw [Matrix.mul_apply]
  exact totalDegree_finsetSum_le fun k _ =>
    (totalDegree_mul _ _).trans (add_le_add (hA _ _) (hB _ _))

theorem totalDegree_list_prod_entry {ι : Type*} :
    ∀ l : List (Matrix n n (MvPolynomial ι L)),
      (∀ M ∈ l, ∀ i j, (M i j).totalDegree ≤ 1) → ∀ i j, (l.prod i j).totalDegree ≤ l.length
  | [], _ => fun i j => by
    rw [List.prod_nil, Matrix.one_apply]
    split_ifs <;> simp
  | M :: l, h => fun i j => by
    rw [List.prod_cons, List.length_cons, add_comm]
    exact totalDegree_mul_entry (h M List.mem_cons_self)
      (totalDegree_list_prod_entry l fun M' hM' => h M' (List.mem_cons_of_mem M hM')) i j

omit [Fintype n] [DecidableEq n] in
theorem totalDegree_C_entry {ι : Type*} (M : Matrix n n L) (i j : n) :
    ((M.map C : Matrix n n (MvPolynomial ι L)) i j).totalDegree ≤ 0 := by
  simp

omit [Fintype n] [DecidableEq n] in
theorem totalDegree_slotMat_entry {κ : Type} (k : κ) (i j : n) :
    ((slotMat (n := n) (L := L) k) i j).totalDegree ≤ 1 := by
  simp [slotMat, totalDegree_X]

/-- `mdeg φ_{g⃗} ≤ N + 2`. -/
theorem mdeg_phiMap_le (gs : Fin (Fintype.card n + 1) → Matrix n n L) :
    (phiMap gs).mdeg ≤ Fintype.card n + 2 := by
  refine Finset.sup_le fun p _ => ?_
  have h1 : ∀ k, ∀ i j, ((conjFactor gs k) i j).totalDegree ≤ 1 := fun k i j => by
    have := totalDegree_mul_entry (totalDegree_mul_entry (totalDegree_C_entry (gs k))
      (totalDegree_slotMat_entry k.succ)) (totalDegree_C_entry (gs k)⁻¹) i j
    simpa [conjFactor] using this
  have h2 := totalDegree_list_prod_entry (List.ofFn fun k => conjFactor gs k)
    (fun M hM => by obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hM; exact h1 k)
  have := totalDegree_mul_entry (totalDegree_slotMat_entry (L := L) (n := n)
    (0 : Fin (Fintype.card n + 2))) h2 p.1 p.2
  simp only [List.length_ofFn] at this
  simpa [phiMap, add_comm, add_left_comm] using this

end Mat

/-! ### `T'` is closed of degree `≤ N`; degrees of powers -/

section Geom

/-- The coefficients of `x ↦ (b⁻¹ x b)_{ij}`. -/
noncomputable def wco (b : Matrix n n L) (i j : n) : n × n → L := fun q => b⁻¹ i q.1 * b q.2 j

theorem sum_wco (b : Matrix n n L) (i j : n) (x : n × n → L) :
    ∑ q, wco b i j q * x q = (b⁻¹ * toMat x * b) i j := by
  simp only [wco, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul, toMat, of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The linear equations of `T'` inside `SL_N`, one for each `p ∈ n × n`. -/
noncomputable def tco (b : Matrix n n L) (a c : n) (p : n × n) : n × n → L :=
  if p.1 ≠ p.2 then wco b p.1 p.2 else if p.1 = a then wco b a a - wco b c c else 0

/-- The linear subspace `b · {diag σ : σ_a = σ_c} · b⁻¹`. -/
noncomputable def tLin (b : Matrix n n L) (a c : n) : Submodule L (n × n → L) where
  carrier := {x | ∀ p, ∑ q, tco b a c p q * x q = 0}
  add_mem' {x y} hx hy p := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, mul_add, Finset.sum_add_distrib] at hx hy ⊢
    rw [hx p, hy p, add_zero]
  zero_mem' p := by simp
  smul_mem' r x hx p := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hx ⊢
    rw [show ∑ q, tco b a c p q * (r * x q) = r * ∑ q, tco b a c p q * x q by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, hx p, mul_zero]

theorem mem_tLin_iff (b : Matrix n n L) (a c : n) (x : n × n → L) :
    x ∈ tLin b a c ↔ (∀ i j, i ≠ j → (b⁻¹ * toMat x * b) i j = 0) ∧
      (b⁻¹ * toMat x * b) a a = (b⁻¹ * toMat x * b) c c := by
  classical
  have key : ∀ p : n × n, ∑ q, tco b a c p q * x q =
      if p.1 ≠ p.2 then (b⁻¹ * toMat x * b) p.1 p.2 else if p.1 = a then
        (b⁻¹ * toMat x * b) a a - (b⁻¹ * toMat x * b) c c else 0 := fun p => by
    unfold tco
    split_ifs
    · exact sum_wco b _ _ x
    · simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, sum_wco]
    · simp
  change (∀ p, ∑ q, tco b a c p q * x q = 0) ↔ _
  simp only [key]
  constructor
  · intro h
    refine ⟨fun i j hij => by simpa [hij] using h (i, j), ?_⟩
    have := h (a, a)
    simp only [ne_eq, not_true_eq_false, ite_false, ite_true] at this
    exact sub_eq_zero.1 this
  · rintro ⟨h1, h2⟩ ⟨i, j⟩
    dsimp only
    split_ifs with hij hia
    · exact h1 i j hij
    · exact sub_eq_zero.2 h2
    · rfl

theorem subtorus_eq (b : Matrix n n L) (a c : n) :
    subtorus b a c = SLvar n L ∩ ((tLin b a c).toAffineSubspace : Set (n × n → L)) := by
  ext x
  change _ ↔ x ∈ SLvar n L ∧ x ∈ (tLin b a c).toAffineSubspace
  rw [Submodule.mem_toAffineSubspace, mem_tLin_iff]
  rfl

theorem isZariskiClosed_subtorus (b : Matrix n n L) (a c : n) :
    IsZariskiClosed (subtorus b a c) := by
  have h : ((tLin b a c).toAffineSubspace : Set (n × n → L)) =
      ⋂ p, hyperplane (tco b a c p) 0 := by
    ext x
    change x ∈ (tLin b a c).toAffineSubspace ↔ _
    rw [Submodule.mem_toAffineSubspace]
    simp only [Set.mem_iInter, hyperplane]
    rfl
  rw [subtorus_eq, h]
  exact isZariskiClosed_inter isZariskiClosed_SLvar
    (isZariskiClosed_iInter' _ fun p => isZariskiClosed_hyperplane' _ _)

theorem varietyDegree_SLvar_le [IsAlgClosed L] (hn : 1 ≤ Fintype.card n) :
    varietyDegree (SLvar n L) ≤ Fintype.card n := by
  have hS : SLvar n L =
      zeroSet ((Matrix.of fun i j => (X (i, j) : MvPolynomial (n × n) L)).det - 1) := by
    ext x
    simp only [SLvar, zeroSet, Set.mem_ofPred_eq, map_sub, map_one, sub_eq_zero, RingHom.map_det]
    congr! 2
    ext i j
    simp [toMat]
  rw [hS]
  refine (varietyDegree_zeroSet_le _).trans ?_
  have hd : ((Matrix.of fun i j => (X (i, j) : MvPolynomial (n × n) L)).det - 1).totalDegree ≤
      Fintype.card n := by
    refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
    refine (totalDegree_det_le _ 1 fun i j => ?_).trans (le_of_eq (mul_one _))
    simp [totalDegree_X]
  exact_mod_cast max_le hn hd

theorem varietyDegree_subtorus_le [IsAlgClosed L] (hn : 1 ≤ Fintype.card n)
    (b : Matrix n n L) (a c : n) : varietyDegree (subtorus b a c) ≤ Fintype.card n := by
  rw [subtorus_eq]
  exact (varietyDegree_inter_affineSubspace_le isZariskiClosed_SLvar _).trans
    (varietyDegree_SLvar_le hn)

end Geom

section Pow

variable {K : Type} [Field K] {ι : Type}

/-- The coordinate map `(𝔸^ι)^j × 𝔸^ι → (𝔸^ι)^(j+1)` (new block last). -/
noncomputable def snocMap (j : ℕ) : PolyMap K ((Fin j × ι) ⊕ ι) (Fin (j + 1) × ι) :=
  fun q => if h : (q.1 : ℕ) < j then X (Sum.inl (⟨q.1, h⟩, q.2)) else X (Sum.inr q.2)

theorem snocMap_eval (j : ℕ) (z : (Fin j × ι) ⊕ ι → K) (q : Fin (j + 1) × ι) :
    (snocMap j).eval z q =
      if h : (q.1 : ℕ) < j then z (Sum.inl (⟨q.1, h⟩, q.2)) else z (Sum.inr q.2) := by
  simp only [PolyMap.eval, snocMap]
  split_ifs <;> simp

theorem mdeg_snocMap_le [Fintype ι] (j : ℕ) : (snocMap (K := K) (ι := ι) j).mdeg ≤ 1 := by
  refine Finset.sup_le fun q _ => ?_
  simp only [snocMap]
  split_ifs <;> exact (totalDegree_X _).le

theorem powSet_succ_eq (j : ℕ) (V : Set (ι → K)) :
    powSet (j + 1) V = (snocMap j).eval '' prodSet (powSet j V) V := by
  ext z
  constructor
  · intro hz
    refine ⟨Sum.elim (fun q => z (Fin.castSucc q.1, q.2)) (fun p => z (Fin.last j, p)),
      ⟨fun i => by simpa using hz (Fin.castSucc i), by simpa using hz (Fin.last j)⟩, ?_⟩
    funext ⟨t, p⟩
    rw [snocMap_eval]
    split_ifs with h
    · rfl
    · have : t = Fin.last j := Fin.ext (by have := t.2; simp at h; simp; omega)
      subst this; rfl
  · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩ i
    by_cases h : (i : ℕ) < j
    · have : (fun p => (snocMap j).eval w (i, p)) = fun p => w (Sum.inl (⟨i, h⟩, p)) := by
        funext p; rw [snocMap_eval, dite_eq_left h]
      rw [this]; exact hw1 ⟨i, h⟩
    · have : (fun p => (snocMap j).eval w (i, p)) = fun p => w (Sum.inr p) := by
        funext p; rw [snocMap_eval, dite_eq_right h]
      rw [this]; exact hw2

theorem vdim_le_card' {σ : Type} [Fintype σ] (S : Set (σ → K)) :
    vdim S ≤ (Fintype.card σ : WithBot ℕ∞) := by
  refine (ringKrullDim_quotient_le _).trans ?_
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card]

/-- `deg V^j ≤ (deg V)^j` for closed `V` (by `DegreeImageThm` and `DegreeProdThm`). -/
theorem varietyDegree_powSet_le [IsAlgClosed K] [Fintype ι] {V : Set (ι → K)}
    (hV : IsZariskiClosed V) : ∀ j, varietyDegree (powSet j V) ≤ varietyDegree V ^ j
  | 0 => by
    have h : powSet 0 V = Set.univ := by ext z; simp [powSet]
    rw [h, varietyDegree_univ, pow_zero]
  | j + 1 => by
    have ih := varietyDegree_powSet_le hV j
    obtain ⟨-, -, -, -, hImg, -, hDP, -⟩ := textbookFacts
    have hcl : zcl ((snocMap j).eval '' prodSet (powSet j V) V) = powSet (j + 1) V := by
      rw [← powSet_succ_eq]; exact zcl_eq_of_closed (isZariskiClosed_powSet hV _)
    have h := hImg K _ _ _ (snocMap j)
      (isZariskiClosed_prodSet (isZariskiClosed_powSet hV j) hV) _ (vdim_le_card' _)
    rw [hcl, max_eq_left (mdeg_snocMap_le j), Nat.cast_one, one_pow, mul_one] at h
    refine h.trans ((hDP K _ _ _ _ (isZariskiClosed_powSet hV j) hV).trans ?_)
    rw [pow_succ]
    gcongr

end Pow

end TorusBoundAux

open TorusBoundAux in
/-- **Theorem 5.5'** (BDH). Let `N ≥ 3`, `q > N⁷`, `N ≠ 0` in `F_q`, `A` a symmetric generating
set of `SL_N(F_q)`, `g` regular semisimple with `b⁻¹ g b` diagonal (over `L ⊇ F_q`
algebraically closed), `a ≠ c`. For `t ≥ 1`: `|A^t ∩ T'_{ac}| ≤ toC₁ · |A^{(N+2)t + 2(N+1)
toM}|^{1/(N+2)}`. -/
theorem ncard_pow_inter_subtorus_le {F : Type} [Field F] [Fintype F] [IsAlgClosed L]
    [Algebra F L] (hn : 3 ≤ Fintype.card n) (hq : qMin (Fintype.card n) < Fintype.card F)
    (hchar : ((Fintype.card n : ℕ) : F) ≠ 0)
    {A : Set (SpecialLinearGroup n F)} (hA : IsSymmGen A)
    {g : SpecialLinearGroup n F} (hg : IsRegSS (g : Matrix n n F)) {b : Matrix n n L}
    (hb : IsUnit b)
    (hdiag : ∀ i j, i ≠ j → (b⁻¹ * (slMap n F L g : Matrix n n L) * b) i j = 0)
    {a c : n} (hac : a ≠ c) {t : ℕ} (ht : 1 ≤ t) :
    ((ptsIn L (A ^ t) (subtorus b a c)).ncard : ℝ) ≤ toC₁ (Fintype.card n) *
      ((A ^ ((Fintype.card n + 2) * t + torB (Fintype.card n))).ncard : ℝ) ^
        ((1 : ℝ) / (Fintype.card n + 2)) := by
  classical
  set N := Fintype.card n with hN
  set σ := slMap n F L with hσ
  have hN1 : 1 ≤ N := by omega
  -- Step 1: the minor of Prop 5.4
  have hcharL : (N : L) ≠ 0 := by
    have := (algebraMap F L).injective.ne hchar
    rwa [map_natCast, map_zero] at this
  obtain ⟨Fp, hFdeg, hFy, hFns, -⟩ := exists_torus_minor hcharL hb hac
  -- Step 2: a rational point off `{F = 0}` (Cor 2.10')
  have hq' : (N + 1) * toDegF N + N < Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    refine lt_of_le_of_lt ?_ hq
    unfold toDegF qMin
    have h2 : (N + 1) * (N * (N - 2)) + N ≤ (N + 1) * (N * N) + N := by
      gcongr; exact Nat.sub_le _ _
    have h3 : (N + 1) * (N * N) + N ≤ N ^ 4 := by
      have h5 : N * N * 3 ≤ N * N * N := Nat.mul_le_mul_left _ hn
      nlinarith
    have h4 : N ^ 4 ≤ N ^ 7 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  obtain ⟨x₀, hx₀⟩ := exists_sl_eval_ne_zero Fp hFdeg hq' hFy
  -- Step 3: the short set `R` (H3)
  obtain ⟨R, hRcard, hRA, hResc⟩ := exists_uniform_escape (n := n) textbookFacts σ hA (toDegF N)
  let ev : (Fin (N + 1) → SpecialLinearGroup n F) → L := fun x =>
    eval (fun p => ((σ (x p.1) : SpecialLinearGroup n L) : Matrix n n L) p.2.1 p.2.2) Fp
  have hx₀' : ev x₀ ≠ 0 := hx₀
  -- Step 4: every `τ⃗` has a good `γ⃗ ∈ R^{N+1}`, slot by slot
  have hgood : ∀ τ : Fin (N + 2) → SpecialLinearGroup n F,
      ∃ γ : Fin (N + 1) → SpecialLinearGroup n F, (∀ k, γ k ∈ R) ∧
        ev (fun k => ΨF γ τ k) ≠ 0 := by
    intro τ
    have key : ∀ m ≤ N + 1, ∃ γ x : Fin (N + 1) → SpecialLinearGroup n F,
        (∀ k : Fin (N + 1), (k : ℕ) < m → γ k ∈ R ∧ x k = ΨF γ τ k) ∧ ev x ≠ 0 := by
      intro m
      induction m with
      | zero => exact fun _ => ⟨1, x₀, fun k hk => absurd hk (Nat.not_lt_zero _), hx₀'⟩
      | succ m ih =>
        intro hm
        obtain ⟨γ, x, hγx, hx⟩ := ih (by omega)
        set k : Fin (N + 1) := ⟨m, by omega⟩ with hk
        set Q := QF γ τ k with hQ
        set cpt : Fin (N + 1) × (n × n) → L :=
          fun p => ((σ (x p.1) : SpecialLinearGroup n L) : Matrix n n L) p.2.1 p.2.2 with hcpt
        have hP : (freeze k cpt Fp).totalDegree ≤ toDegF N :=
          (totalDegree_freeze_le k cpt Fp).trans (hFdeg k)
        have hev : ∀ y : SpecialLinearGroup n F,
            eval (matPt (((σ Q : SpecialLinearGroup n L) : Matrix n n L) *
              ((σ y : SpecialLinearGroup n L) : Matrix n n L))) (freeze k cpt Fp) =
              ev (Function.update x k (Q * y)) := by
          intro y
          rw [eval_freeze]
          refine congrArg (fun v => eval v Fp) (funext fun p => ?_)
          split_ifs with hp
          · rw [hp, Function.update_self]
            simp [matPt, map_mul]
          · rw [Function.update_of_ne hp]
        obtain ⟨r, hrR, hr⟩ := hResc _ hP ((σ Q : SpecialLinearGroup n L) : Matrix n n L)
          ⟨Q⁻¹ * x k, by rw [hev, mul_inv_cancel_left, Function.update_eq_self]; exact hx⟩
        rw [hev] at hr
        refine ⟨Function.update γ k r, Function.update x k (Q * r), fun j hj => ?_, hr⟩
        have hQ' : ∀ j : Fin (N + 1), (j : ℕ) ≤ m → QF (Function.update γ k r) τ j = QF γ τ j :=
          fun j hj => QF_congr τ j fun i hi => Function.update_of_ne (fun h => by
            rw [h] at hi; simp only [hk] at hi; omega) _ _
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
        · have hjk : j ≠ k := fun h => by rw [h] at hj; simp only [hk] at hj; omega
          rw [Function.update_of_ne hjk, Function.update_of_ne hjk, ΨF, hQ' j hj.le,
            Function.update_of_ne hjk]
          exact hγx j hj
        · have hjk : j = k := Fin.ext hj
          rw [hjk, Function.update_self, Function.update_self, ΨF, hQ' k le_rfl,
            Function.update_self]
          exact ⟨hrR, rfl⟩
    obtain ⟨γ, x, hγx, hx⟩ := key (N + 1) le_rfl
    refine ⟨γ, fun k => (hγx k k.2).1, ?_⟩
    have : x = fun k => ΨF γ τ k := funext fun k => (hγx k k.2).2
    rwa [this] at hx
  -- Step 5: splitting and counting
  choose γf hγR hγF using hgood
  set S := ptsIn L (A ^ t) (subtorus b a c) with hS
  set M := (N + 2) * t + torB N with hM
  let sF := (Set.toFinite S).toFinset
  let Sτ := Fintype.piFinset fun _ : Fin (N + 2) => sF
  let BF := (Set.toFinite (A ^ M)).toFinset
  let Tg := (Fintype.piFinset fun _ : Fin (N + 1) => R) ×ˢ BF
  let Φ : (Fin (N + 2) → SpecialLinearGroup n F) →
      (Fin (N + 1) → SpecialLinearGroup n F) × SpecialLinearGroup n F :=
    fun τ => (γf τ, φF (γf τ) τ)
  have hinv : ∀ {k : ℕ} {y : SpecialLinearGroup n F}, y ∈ A ^ k → y⁻¹ ∈ A ^ k := by
    intro k y hy
    have : (A ^ k)⁻¹ = A ^ k := by rw [← inv_pow, hA.inv_eq]
    rw [← this]
    exact Set.inv_mem_inv.2 hy
  have hmaps : ∀ τ ∈ Sτ, Φ τ ∈ Tg := by
    intro τ hτ
    have hτ' : ∀ j, τ j ∈ A ^ t := fun j =>
      ((Set.Finite.mem_toFinset _).1 (Fintype.mem_piFinset.1 hτ j)).1
    refine Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 (hγR τ), (Set.Finite.mem_toFinset _).2 ?_⟩
    have hc : ∀ x ∈ List.ofFn (cF (γf τ) τ), x ∈ A ^ (toM N + t + toM N) := by
      intro x hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
      rw [pow_add, pow_add]
      exact Set.mul_mem_mul (Set.mul_mem_mul (hRA _ (hγR τ j)) (hτ' _)) (hinv (hRA _ (hγR τ j)))
    have := list_prod_mem_pow _ hc
    rw [List.length_ofFn] at this
    have hM' : M = t + (N + 1) * (toM N + t + toM N) := by simp only [hM, torB]; ring
    rw [hM', pow_add]
    exact Set.mul_mem_mul (hτ' 0) this
  have hfib : ∀ y ∈ Tg, (Sτ.filter fun τ => Φ τ = y).card ≤ toFib N := by
    rintro ⟨γ, w⟩ -
    set Fib := Sτ.filter fun τ => Φ τ = (γ, w) with hFib
    rcases Fib.eq_empty_or_nonempty with he | ⟨τ₀, hτ₀⟩
    · rw [he]; exact Nat.zero_le _
    let gsL : Fin (N + 1) → SpecialLinearGroup n L := fun k => σ (γ k)
    let f := phiMap fun k => (gsL k : Matrix n n L)
    let X := powSet (N + 2) (subtorus b a c)
    let E : Set (Fin (N + 2) × (n × n) → L) := {z | eval (fun p => psiTuple
      (fun k => (gsL k : Matrix n n L)) (fun j => toMat fun q => z (j, q)) p.1 p.2.1 p.2.2) Fp = 0}
    let pt : (Fin (N + 2) → SpecialLinearGroup n F) → Fin (N + 2) × (n × n) → L :=
      fun τ p => ((σ (τ p.1) : SpecialLinearGroup n L) : Matrix n n L) p.2.1 p.2.2
    have hpt_inj : Function.Injective pt := by
      intro τ τ' h
      funext j
      apply slPt_injective (L := L)
      funext q
      exact congrFun h (j, q)
    have hΦ : ∀ τ ∈ Fib, γf τ = γ ∧ φF (γf τ) τ = w := fun τ hτ => by
      have h1 := (Finset.mem_filter.1 hτ).2
      simp only [Φ, Prod.mk.injEq] at h1
      exact h1
    have hfe : ∀ τ ∈ Fib, f.eval (pt τ) =
        matPt ((σ w : SpecialLinearGroup n L) : Matrix n n L) := by
      intro τ hτ
      obtain ⟨h1, h2⟩ := hΦ τ hτ
      have := phiMap_eval gsL (fun j => σ (τ j))
      rw [map_φF] at this
      rw [← h2, h1]
      exact this
    have hmem : ∀ τ ∈ Fib, pt τ ∈ fib X f (f.eval (pt τ₀)) \ E := by
      intro τ hτ
      refine ⟨⟨fun j => ?_, (hfe τ hτ).trans (hfe τ₀ hτ₀).symm⟩, ?_⟩
      · exact ((Set.Finite.mem_toFinset _).1
          (Fintype.mem_piFinset.1 (Finset.mem_filter.1 hτ).1 j)).2
      · intro hE
        apply hγF τ
        rw [(hΦ τ hτ).1]
        have hE' : eval (fun p => psiTuple (fun k => (gsL k : Matrix n n L))
            (fun j => ((σ (τ j) : SpecialLinearGroup n L) : Matrix n n L))
              p.1 p.2.1 p.2.2) Fp = 0 := hE
        rw [psiTuple_coe] at hE'
        refine (congrArg (fun v => eval v Fp) (funext fun p => ?_)).trans hE'
        change ((σ (ΨF γ τ p.1) : SpecialLinearGroup n L) : Matrix n n L) p.2.1 p.2.2 = _
        rw [← map_ΨF σ γ τ]
    have hns : ∀ z ∈ X, z ∉ E → IsNonsingAt X f z := fun z hz hzE => hFns gsL z hz hzE
    obtain ⟨hdim, hdeg⟩ := carve_fibre textbookFacts
      (isZariskiClosed_powSet (isZariskiClosed_subtorus b a c) _) f E hns
      (hmem τ₀ hτ₀).1.1 (hmem τ₀ hτ₀).2
    set Z := zcl (fib X f (f.eval (pt τ₀)) \ E) with hZ
    have hZfin : Z.Finite := finite_of_vdim_le_zero (isZariskiClosed_zcl _) hdim
    have hsub : ((Fib.image pt : Finset _) : Set (Fin (N + 2) × (n × n) → L)) ⊆ Z := by
      intro z hz
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hz
      exact subset_zcl _ (hmem τ hτ)
    have hX : varietyDegree X ≤ (N : ℕ∞) ^ (N + 2) :=
      (varietyDegree_powSet_le (isZariskiClosed_subtorus b a c) _).trans
        (by gcongr; exact varietyDegree_subtorus_le hN1 b a c)
    have hmd : max 1 f.mdeg ≤ N + 2 := max_le (by omega) (mdeg_phiMap_le _)
    have hcard : ((Fib.card : ℕ) : ℕ∞) ≤ (toFib N : ℕ) := by
      calc ((Fib.card : ℕ) : ℕ∞) = ((Fib.image pt).card : ℕ∞) := by
            rw [Finset.card_image_of_injective _ hpt_inj]
        _ = ((Fib.image pt : Finset _) : Set (Fin (N + 2) × (n × n) → L)).encard :=
            (Set.encard_coe_eq_coe_finsetCard _).symm
        _ ≤ Z.encard := Set.encard_le_encard hsub
        _ = varietyDegree Z := (varietyDegree_of_finite hZfin).symm
        _ ≤ varietyDegree X * (max 1 f.mdeg : ℕ) ^ Fintype.card (n × n) := hdeg
        _ ≤ (N : ℕ∞) ^ (N + 2) * ((N + 2 : ℕ) : ℕ∞) ^ (N ^ 2) := by
            have hnn : Fintype.card (n × n) = N ^ 2 := by rw [Fintype.card_prod, sq]
            rw [hnn]
            gcongr
        _ = (toFib N : ℕ) := by simp [toFib]
    exact_mod_cast hcard
  have hmain := Finset.card_le_mul_card_image_of_maps_to hmaps (toFib N) hfib
  have hSτ : Sτ.card = S.ncard ^ (N + 2) := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Set.ncard_eq_toFinset_card]
  have hTg : Tg.card ≤ (toM N + 1) ^ (N + 1) * (A ^ M).ncard := by
    rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Set.ncard_eq_toFinset_card]
    gcongr
    exact hRcard
  have hnat : S.ncard ^ (N + 2) ≤ ((toM N + 1) ^ (N + 1) * toFib N) * (A ^ M).ncard := by
    rw [← hSτ]
    calc Sτ.card ≤ toFib N * Tg.card := hmain
      _ ≤ toFib N * ((toM N + 1) ^ (N + 1) * (A ^ M).ncard) := Nat.mul_le_mul_left _ hTg
      _ = _ := by ring
  have hreal : (S.ncard : ℝ) ^ (N + 2) ≤
      (((toM N + 1) ^ (N + 1) * toFib N : ℕ) : ℝ) * ((A ^ M).ncard : ℝ) := by
    exact_mod_cast hnat
  have he : (1 : ℝ) / ((N : ℝ) + 2) = ((N + 2 : ℕ) : ℝ)⁻¹ := by push_cast; rw [one_div]
  unfold toC₁
  rw [he, ← Real.mul_rpow (by positivity) (by positivity)]
  calc (S.ncard : ℝ) = ((S.ncard : ℝ) ^ (N + 2)) ^ ((N + 2 : ℕ) : ℝ)⁻¹ :=
        (Real.pow_rpow_inv_natCast (by positivity) (by omega)).symm
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hreal (by positivity)

end BDH21
