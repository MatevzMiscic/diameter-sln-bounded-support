import DiameterSLn.Paper.Classical
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RepresentationTheory.Basic

/-!
# Landázuri–Seitz for `SL_n(F_q)`, `n ≥ 3`

Landázuri–Seitz, *On the minimal degrees of projective representations of the finite Chevalley
groups*, J. Algebra 32 (1974), Lemma 3.1 (with Lemma 2.2): a nontrivial representation of
`SL_n(F_q)`, `n ≥ 3`, over an algebraically closed field `K` of characteristic different from
`p = char F_q` has dimension at least `q ^ (n - 1) - 1`.

We follow their proof. Fix `i ≠ k`. The unipotent radical of the stabiliser of the line
`⟨e_i⟩` is the elementary abelian group `Q = {1 + e_i a^T : a_i = 0} ≅ F_q ^ (n - 1)`.
Fix a nontrivial additive character `ψ : F_q → K`; the characters of `Q` are
`a ↦ ψ (a ⬝ w)`, `w_i = 0` (Lemma 2.2). Since `|Q|` is invertible in `K`, `V` is the sum of the
eigenspaces of these characters. An element `g` with `g e_i = e_i` normalises `Q` and maps the
`w`-eigenspace to the `g w`-eigenspace, and such elements move any `w ≠ 0` to any other
(Levi factor acting transitively). If only the trivial character occurred, `Q`, hence the root
subgroup `E_ik ⊆ Q`, hence its normal closure `SL_n(F_q)`, would act trivially. So all
`q ^ (n - 1) - 1` nontrivial characters occur, and eigenvectors of distinct characters are
linearly independent.
-/

open Matrix

namespace Cited

namespace LS

section SL

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

/-- A normal subgroup of `SL_n`, `n ≥ 3`, containing one root subgroup is everything. -/
lemma eq_top_of_normal_of_transvection_mem (hn : 3 ≤ Fintype.card n)
    (N : Subgroup (SpecialLinearGroup n F)) [N.Normal] {i k : n} (hik : i ≠ k)
    (h : ∀ b : F, SpecialLinearGroup.transvection hik b ∈ N) : N = ⊤ := by
  let P : n → n → Prop := fun a c => ∀ (hac : a ≠ c) (b : F),
    SpecialLinearGroup.transvection hac b ∈ N
  -- commutator relation `[E_ac x, E_cd y] = E_ad (x y)`
  have comm : ∀ {a c d : n} (hac : a ≠ c) (hcd : c ≠ d) (had : a ≠ d) (x y : F),
      SpecialLinearGroup.transvection had (x * y) =
        SpecialLinearGroup.transvection hac x * SpecialLinearGroup.transvection hcd y *
          (SpecialLinearGroup.transvection hac x)⁻¹ *
          (SpecialLinearGroup.transvection hcd y)⁻¹ := by
    intro a c d hac hcd had x y
    rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq]
    apply Subtype.ext
    simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.transvection_coe, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.single_mul_single_of_ne _ _ _ _ hcd.symm,
      Matrix.single_mul_single_of_ne _ _ _ _ had.symm,
      Matrix.single_mul_single_same, add_zero]
    abel
  have right : ∀ {a c d : n}, a ≠ c → d ≠ a → d ≠ c → P a c → P a d := by
    intro a c d hac hda hdc hP had b
    have := comm hac hdc.symm had b 1
    rw [mul_one] at this
    rw [this, mul_assoc, mul_assoc, ← mul_assoc (SpecialLinearGroup.transvection hdc.symm 1)]
    exact N.mul_mem (hP hac b) (Subgroup.Normal.conj_mem inferInstance _ (N.inv_mem (hP hac b)) _)
  have left : ∀ {a c d : n}, a ≠ c → d ≠ a → d ≠ c → P a c → P d c := by
    intro a c d hac hda hdc hP hdc' b
    have := comm hda hac hdc' 1 b
    rw [one_mul] at this
    rw [this]
    exact N.mul_mem (Subgroup.Normal.conj_mem inferInstance _ (hP hac b) _)
      (N.inv_mem (hP hac b))
  have hPik : P i k := fun _ b => h b
  have row : ∀ c, i ≠ c → P i c := by
    intro c hic
    by_cases hck : c = k
    · subst hck
      exact hPik
    · exact right hik hic.symm hck hPik
  have off : ∀ a c, a ≠ c → c ≠ i → P a c := by
    intro a c hac hci
    by_cases hai : a = i
    · subst hai
      exact row c hac
    · exact left hci.symm hai hac (row c hci.symm)
  have all : ∀ a c, a ≠ c → P a c := by
    intro a c hac
    by_cases hci : c = i
    · subst hci
      obtain ⟨e, he⟩ : ∃ e, e ∉ ({a, c} : Finset n) := by
        apply Finset.exists_mem_notMem_of_card_lt_card (s := {a, c}) (t := Finset.univ)
          (lt_of_le_of_lt Finset.card_le_two (by rw [Finset.card_univ]; omega)) |>.imp
        exact fun _ h => h.2
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at he
      exact right (Ne.symm he.1) hac.symm (Ne.symm he.2) (off a e (Ne.symm he.1) he.2)
    · exact off a c hac hci
  rw [eq_top_iff, ← Matrix.SpecialLinearGroup.closure_transvection, Subgroup.closure_le]
  rintro _ ⟨a, c, hac, b, rfl⟩
  exact all a c hac hac b

/-- `1 + ∑_j a_j E_{ij}`, for a row vector `a` with `a i = 0`: the elements of `Q`. -/
def rowElt (i : n) (a : n → F) (ha : a i = 0) : SpecialLinearGroup n F :=
  ⟨1 + vecMulVec (Pi.single i 1) a, by
    rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, dotProduct_single, ha,
      zero_mul, add_zero]⟩

/-- `1 + ∑_j t_j E_{jk}`, for a column vector `t` with `t k = 0`. -/
def colElt (k : n) (t : n → F) (ht : t k = 0) : SpecialLinearGroup n F :=
  ⟨1 + vecMulVec t (Pi.single k 1), by
    rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, single_dotProduct, ht,
      mul_zero, add_zero]⟩

lemma rowElt_coe {i : n} {a : n → F} (ha : a i = 0) :
    (rowElt i a ha : Matrix n n F) = 1 + vecMulVec (Pi.single i 1) a := rfl

lemma colElt_coe {k : n} {t : n → F} (ht : t k = 0) :
    (colElt k t ht : Matrix n n F) = 1 + vecMulVec t (Pi.single k 1) := rfl

lemma rowElt_add {i : n} {a b : n → F} (ha : a i = 0) (hb : b i = 0)
    (hab : (a + b) i = 0) : rowElt i (a + b) hab = rowElt i a ha * rowElt i b hb := by
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_mul, rowElt_coe, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, Matrix.one_mul, vecMulVec_mul_vecMulVec, dotProduct_single, ha, zero_mul,
    zero_smul, vecMulVec_zero, add_zero, vecMulVec_add]
  abel

lemma rowElt_single {i k : n} (hik : i ≠ k) (b : F)
    (h : (Pi.single k b : n → F) i = 0) :
    rowElt i (Pi.single k b) h = SpecialLinearGroup.transvection hik b := by
  apply Subtype.ext
  rw [rowElt_coe, SpecialLinearGroup.transvection_coe]
  congr 1
  ext x y
  simp only [vecMulVec_apply, Pi.single_apply, Matrix.single_apply, eq_comm (a := i),
    eq_comm (a := k)]
  split_ifs <;> simp_all

/-- An element fixing `e_i` normalises `Q`: `u(a) g = g u(a g)`. -/
lemma rowElt_mul_of_fix {i : n} {a : n → F} (ha : a i = 0) (g : SpecialLinearGroup n F)
    (hg : (g : Matrix n n F) *ᵥ Pi.single i 1 = Pi.single i 1)
    (ha' : (a ᵥ* (g : Matrix n n F)) i = 0) :
    rowElt i a ha * g = g * rowElt i _ ha' := by
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_mul, rowElt_coe, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, vecMulVec_mul, mul_vecMulVec, hg]

lemma vecMul_apply_of_fix {i : n} {a : n → F} (ha : a i = 0) {g : Matrix n n F}
    (hg : g *ᵥ Pi.single i 1 = Pi.single i 1) : (a ᵥ* g) i = 0 := by
  have h : (a ᵥ* g) ⬝ᵥ Pi.single i 1 = a ⬝ᵥ Pi.single i 1 := by
    rw [← dotProduct_mulVec, hg]
  simpa [dotProduct_single, ha] using h

lemma colElt_fix {i k : n} (hik : i ≠ k) {t : n → F} (ht : t k = 0) :
    (colElt k t ht : Matrix n n F) *ᵥ Pi.single i 1 = Pi.single i 1 := by
  rw [colElt_coe, add_mulVec, one_mulVec, vecMulVec_mulVec, single_dotProduct,
    Pi.single_eq_of_ne hik.symm]
  simp

lemma colElt_mulVec {k : n} {t : n → F} (ht : t k = 0) (v : n → F) :
    (colElt k t ht : Matrix n n F) *ᵥ v = v + v k • t := by
  rw [colElt_coe, add_mulVec, one_mulVec, vecMulVec_mulVec, single_dotProduct, one_mul,
    op_smul_eq_smul]

lemma transvection_fix {i k l : n} (hkl : k ≠ l) (hli : l ≠ i) (c : F) :
    ((SpecialLinearGroup.transvection hkl c : SpecialLinearGroup n F) : Matrix n n F) *ᵥ
      Pi.single i 1 = Pi.single i 1 := by
  rw [SpecialLinearGroup.transvection_coe, add_mulVec, one_mulVec, single_mulVec_eq,
    Pi.single_eq_of_ne hli]
  simp

lemma transvection_mulVec {k l : n} (hkl : k ≠ l) (c : F) (v : n → F) :
    ((SpecialLinearGroup.transvection hkl c : SpecialLinearGroup n F) : Matrix n n F) *ᵥ v =
      v + Pi.single k (c * v l) := by
  rw [SpecialLinearGroup.transvection_coe, add_mulVec, one_mulVec, single_mulVec_eq,
    ← Pi.single_smul, smul_eq_mul, mul_one]

end SL

section Rep

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F] [Fintype F]
  {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- The (additive) group of row vectors with `i`-th coordinate zero, i.e. `Q`. -/
def A (n F : Type*) [Field F] (i : n) : AddSubgroup (n → F) :=
  (Pi.evalAddMonoidHom (fun _ : n => F) i).ker

omit [Fintype n] [DecidableEq n] [Fintype F] in
lemma mem_A {i : n} {a : n → F} : a ∈ A n F i ↔ a i = 0 := Iff.rfl

noncomputable instance (i : n) : Fintype (A n F i) := Fintype.ofFinite _

/-- The embedding of `A` onto `Q`. -/
def u (i : n) (a : A n F i) : SpecialLinearGroup n F := rowElt i a.1 (mem_A.1 a.2)

omit [Fintype F] in
lemma u_add (i : n) (a b : A n F i) : u i (a + b) = u i a * u i b := rowElt_add _ _ _

omit [Fintype F] in
lemma u_zero (i : n) : u i (0 : A n F i) = 1 := by
  have h := u_add i (0 : A n F i) 0
  rw [add_zero] at h
  exact mul_left_cancel (a := u i 0) (by rw [mul_one]; exact h.symm)

variable (ψ : AddChar F K) (ρ : Representation K (SpecialLinearGroup n F) V)

omit [DecidableEq n] in
/-- Character sums over `A` (Lemma 2.2 in disguise): `∑_{a ∈ A} ψ(a ⬝ d) = 0` unless `d` vanishes
off `i`. -/
lemma sum_A_eq_zero {i : n} {b : F} (hb : ψ b ≠ 1) {d : n → F} {j : n} (hji : j ≠ i)
    (hdj : d j ≠ 0) : ∑ a : A n F i, ψ (a.1 ⬝ᵥ d) = 0 := by
  classical
  let e : A n F i := ⟨Pi.single j (b / d j), by rw [mem_A, Pi.single_eq_of_ne hji.symm]⟩
  refine eq_zero_of_mul_eq_self_left hb ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft e) _ _ fun a => ?_
  simp only [Equiv.coe_addLeft, AddSubgroup.coe_add, add_dotProduct, AddChar.map_add_eq_mul, e,
    single_dotProduct]
  rw [div_mul_cancel₀ _ hdj]

/-- Up to `|A|`, the projection onto the `ψ(· ⬝ w)`-eigenspace of `Q`. -/
noncomputable def rowProj (i : n) (w : n → F) (x : V) : V :=
  ∑ a : A n F i, ψ (-(a.1 ⬝ᵥ w)) • ρ (u i a) x

lemma rho_proj (i : n) (w : n → F) (x : V) (b : A n F i) :
    ρ (u i b) (rowProj ψ ρ i w x) = ψ (b.1 ⬝ᵥ w) • rowProj ψ ρ i w x := by
  rw [rowProj, map_sum, Finset.smul_sum]
  simp_rw [map_smul, ← Module.End.mul_apply, ← map_mul, ← u_add, smul_smul]
  refine Fintype.sum_equiv (Equiv.addLeft b) _ _ fun a => ?_
  simp only [Equiv.coe_addLeft, AddSubgroup.coe_add, add_dotProduct]
  rw [← AddChar.map_add_eq_mul, neg_add, add_neg_cancel_left]

open Classical in
lemma proj_of_eig {i : n} {b : F} (hb : ψ b ≠ 1) {w w' : n → F} (hw : w i = 0) (hw' : w' i = 0)
    {x : V} (hx : ∀ a : A n F i, ρ (u i a) x = ψ (a.1 ⬝ᵥ w') • x) :
    rowProj ψ ρ i w x = (if w = w' then (Fintype.card (A n F i) : K) else 0) • x := by
  simp_rw [rowProj, hx, smul_smul, ← Finset.sum_smul, ← AddChar.map_add_eq_mul, neg_add_eq_sub,
    ← dotProduct_sub]
  split_ifs with h
  · simp [h]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    have hji : j ≠ i := fun hji => hj (by rw [hji, hw, hw'])
    rw [sum_A_eq_zero ψ hb hji (d := w' - w) (by simpa [sub_eq_zero] using Ne.symm hj)]

lemma sum_proj {i : n} {b : F} (hb : ψ b ≠ 1) (x : V) :
    ∑ w : A n F i, rowProj ψ ρ i w.1 x = (Fintype.card (A n F i) : K) • x := by
  simp only [rowProj]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  rw [Finset.sum_eq_single (0 : A n F i)]
  · simp [u_zero]
  · intro a _ ha
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (fun h => ha (Subtype.ext h))
    have hji : j ≠ i := fun hji => hj (by rw [hji]; exact mem_A.1 a.2)
    have : ∑ w : A n F i, ψ (-(a.1 ⬝ᵥ w.1)) = ∑ w : A n F i, ψ (w.1 ⬝ᵥ (-a.1)) := by
      simp_rw [dotProduct_neg, dotProduct_comm]
    rw [this, sum_A_eq_zero ψ hb hji (by simpa using hj), zero_smul]
  · simp

/-- Eigenvectors of `Q` with distinct characters are linearly independent. -/
lemma linearIndependent_eig {i : n} {b : F} (hb : ψ b ≠ 1)
    (hA : (Fintype.card (A n F i) : K) ≠ 0) {ι : Type*} (y : ι → V) (θ : ι → A n F i)
    (hθ : Function.Injective θ) (hy : ∀ j, y j ≠ 0)
    (heig : ∀ j a, ρ (u i a) (y j) = ψ (a.1 ⬝ᵥ (θ j).1) • y j) : LinearIndependent K y := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum j hj
  have h := congrArg (rowProj ψ ρ i (θ j).1) hsum
  have hlin : ∀ (t : Finset ι) (c : ι → K), rowProj ψ ρ i (θ j).1 (∑ l ∈ t, c l • y l) =
      ∑ l ∈ t, c l • rowProj ψ ρ i (θ j).1 (y l) := by
    intro t c
    simp only [rowProj, map_sum, map_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    simp_rw [smul_comm (c _)]
  rw [hlin] at h
  simp_rw [proj_of_eig ψ ρ hb (θ j).2 (θ _).2 (heig _), smul_smul] at h
  rw [Finset.sum_eq_single j (fun l _ hlj => by
      simp [show (θ j).1 ≠ (θ l).1 from fun h => hlj (hθ (Subtype.ext h)).symm])
    (fun h' => absurd hj h')] at h
  have h0 : rowProj ψ ρ i (θ j).1 0 = 0 := by simp [rowProj]
  simp only [ite_true, h0] at h
  rcases smul_eq_zero.1 h with h | h
  · exact (mul_eq_zero.1 h).resolve_right hA
  · exact absurd h (hy j)

/-- The character `ψ(· ⬝ w)` of `Q` occurs in `V`. -/
def Occ (i : n) (w : n → F) : Prop :=
  ∃ x : V, x ≠ 0 ∧ ∀ a : A n F i, ρ (u i a) x = ψ (a.1 ⬝ᵥ w) • x

omit [Fintype F] in
/-- An element `g` with `g e_i = e_i` moves the `w`-eigenspace to the `g w`-eigenspace. -/
lemma Occ.mulVec {i : n} {w : n → F} (h : Occ ψ ρ i w) (g : SpecialLinearGroup n F)
    (hg : (g : Matrix n n F) *ᵥ Pi.single i 1 = Pi.single i 1) :
    Occ ψ ρ i ((g : Matrix n n F) *ᵥ w) := by
  obtain ⟨x, hx0, hx⟩ := h
  refine ⟨ρ g x, fun h0 => hx0 ?_, fun a => ?_⟩
  · have := congrArg (ρ g⁻¹) h0
    rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
      map_zero] at this
  · have ha' := vecMul_apply_of_fix (mem_A.1 a.2) hg
    have hc := rowElt_mul_of_fix (mem_A.1 a.2) g hg ha'
    rw [← Module.End.mul_apply, ← map_mul, u, hc, map_mul, Module.End.mul_apply]
    have := hx ⟨_, mem_A.2 ha'⟩
    simp only [u] at this
    rw [this, map_smul, dotProduct_mulVec]

omit [Fintype F] in
/-- The Levi factor acts transitively on the nontrivial characters (via transvections fixing
`e_i`): if one character nontrivial on `E_ik` occurs, every nontrivial character occurs. -/
lemma occ_of_occ (hn : 3 ≤ Fintype.card n) {i k : n} (hik : i ≠ k) {v : n → F}
    (hv : Occ ψ ρ i v) (hvk : v k ≠ 0) {w : n → F} (hwi : w i = 0) (hw : w ≠ 0) :
    Occ ψ ρ i w := by
  -- step A: change all coordinates but the `k`-th
  have stepA : ∀ {v w : n → F}, Occ ψ ρ i v → v k ≠ 0 → w k = v k → Occ ψ ρ i w := by
    intro v w hv hvk hwk
    have ht : ((v k)⁻¹ • (w - v)) k = 0 := by simp [hwk]
    have := Occ.mulVec ψ ρ hv (colElt k _ ht) (colElt_fix hik ht)
    rwa [colElt_mulVec, smul_smul, mul_inv_cancel₀ hvk, one_smul, add_sub_cancel] at this
  -- step B: a transvection `E_kl(c)`, `l ≠ i`
  have stepB : ∀ {v : n → F} {l : n} (hkl : k ≠ l), l ≠ i → ∀ c : F, Occ ψ ρ i v →
      Occ ψ ρ i (v + Pi.single k (c * v l)) := by
    intro v l hkl hli c hv
    have := Occ.mulVec ψ ρ hv (SpecialLinearGroup.transvection hkl c) (transvection_fix hkl hli c)
    rwa [transvection_mulVec] at this
  by_cases hwk : w k = 0
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hw
    have hji : j ≠ i := fun h => hj (by rw [h, hwi]; rfl)
    have hkj : k ≠ j := fun h => hj (by rw [← h, hwk]; rfl)
    have h1 := stepA (w := w + Pi.single k (v k)) hv hvk (by simp [hwk])
    have h2 := stepB hkj hji (-(v k) / w j) h1
    convert h2 using 1
    have hwj : w j ≠ 0 := hj
    rw [Pi.add_apply, Pi.single_eq_of_ne hkj.symm, add_zero, div_mul_cancel₀ _ hwj, add_assoc,
      ← Pi.single_add, add_neg_cancel, Pi.single_zero, add_zero]
  · obtain ⟨l, hl⟩ : ∃ l, l ∉ ({i, k} : Finset n) := by
      apply Finset.exists_mem_notMem_of_card_lt_card (s := {i, k}) (t := Finset.univ)
        (lt_of_le_of_lt Finset.card_le_two (by rw [Finset.card_univ]; omega)) |>.imp
      exact fun _ h => h.2
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    have hkl : k ≠ l := Ne.symm hl.2
    have h1 := stepA (w := Pi.single k (v k) + Pi.single l 1) hv hvk
      (by simp [Pi.single_eq_of_ne hkl])
    have h2 := stepB hkl hl.1 (w k - v k) h1
    have hval : (Pi.single k (v k) + Pi.single l 1 : n → F) +
        Pi.single k ((w k - v k) * (Pi.single k (v k) + Pi.single l 1 : n → F) l) =
        Pi.single k (w k) + Pi.single l 1 := by
      rw [Pi.add_apply, Pi.single_eq_of_ne hkl.symm, Pi.single_eq_same, zero_add, mul_one,
        add_right_comm, ← Pi.single_add, add_sub_cancel]
    rw [hval] at h2
    exact stepA h2 (by simpa [Pi.single_eq_of_ne hkl] using hwk) (by
      simp [Pi.single_eq_of_ne hkl])

omit [DecidableEq n] in
lemma card_A (i : n) : Fintype.card (A n F i) = Fintype.card F ^ (Fintype.card n - 1) := by
  classical
  let e : A n F i ≃ ({j : n // j ≠ i} → F) :=
    { toFun := fun a j => a.1 j
      invFun := fun t => ⟨fun j => if h : j ≠ i then t ⟨j, h⟩ else 0, by simp [mem_A]⟩
      left_inv := fun a => by
        apply Subtype.ext
        funext j
        by_cases h : j = i
        · subst h
          simp [(mem_A.1 a.2).symm]
        · simp [h]
      right_inv := fun t => by
        funext j
        simp [j.2] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

end Rep

end LS

open LS in
/-- **Landázuri–Seitz, Lemma 3.1 (`n ≥ 3`)**, for linear representations of `SL_n(F_q)`: a
nontrivial representation over an algebraically closed field of characteristic `≠ p` has
dimension at least `q ^ (n - 1) - 1`. -/
theorem LS.card_pow_sub_one_le_finrank {n : Type} [Fintype n] [DecidableEq n]
    (hn : 3 ≤ Fintype.card n) {F : Type} [Field F] [Finite F] {K : Type} [Field K]
    [IsAlgClosed K] (hp : (ringChar F : K) ≠ 0) {V : Type} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ρ : Representation K (SpecialLinearGroup n F) V) (hρ : ρ ≠ 1) :
    Nat.card F ^ (Fintype.card n - 1) - 1 ≤ Module.finrank K V := by
  classical
  have := Fintype.ofFinite F
  -- a nontrivial additive character `ψ : F → K`
  have hchar : ringChar K ≠ ringChar F := fun h => hp (by rw [← h, ringChar.Nat.cast_ringChar])
  obtain ⟨ψ, b, hb⟩ : ∃ ψ : AddChar F K, ∃ b, ψ b ≠ 1 := by
    let ψ' := AddChar.FiniteField.primitiveChar F K hchar
    have : FiniteDimensional K (CyclotomicField ψ'.n K) :=
      inferInstanceAs (FiniteDimensional K (Polynomial.cyclotomic ψ'.n K).SplittingField)
    let φ : CyclotomicField ψ'.n K →ₐ[K] K := IsAlgClosed.lift
    obtain ⟨b, hb⟩ := AddChar.ne_one_iff.1 (ψ'.prim (a := 1) one_ne_zero)
    refine ⟨φ.toRingHom.toMonoidHom.compAddChar ψ'.char, b, fun h => hb ?_⟩
    simp only [AddChar.mulShift_apply, one_mul] at hb ⊢
    exact φ.toRingHom.injective (by simpa using h)
  -- `|Q| = q ^ (n - 1)` is invertible in `K`
  obtain ⟨i, k, hik⟩ := Fintype.exists_pair_of_one_lt_card (α := n) (by omega)
  have hA : (Fintype.card (A n F i) : K) ≠ 0 := by
    have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
    obtain ⟨m, _, hm⟩ := FiniteField.card F (ringChar F)
    rw [card_A, hm, ← pow_mul, Nat.cast_pow]
    exact pow_ne_zero _ hp
  -- some transvection `E_ik(b₀)` acts nontrivially (else the kernel is everything)
  obtain ⟨b₀, f, hf⟩ : ∃ b₀ : F, ∃ f : V,
      ρ (SpecialLinearGroup.transvection hik b₀) f ≠ f := by
    by_contra! hfix
    apply hρ
    have hker : ρ.ker = ⊤ := eq_top_of_normal_of_transvection_mem hn ρ.ker hik fun b =>
      MonoidHom.mem_ker.2 (LinearMap.ext (hfix b))
    exact MonoidHom.ext fun g => MonoidHom.mem_ker.1 (hker ▸ Subgroup.mem_top g)
  have hz : (Pi.single k b₀ : n → F) ∈ A n F i := by rw [mem_A, Pi.single_eq_of_ne hik]
  have huz : u i ⟨_, hz⟩ = SpecialLinearGroup.transvection hik b₀ := rowElt_single hik b₀ _
  -- so a character nontrivial on `E_ik` occurs
  obtain ⟨w, hwk, hw⟩ : ∃ w : A n F i, w.1 k ≠ 0 ∧ rowProj ψ ρ i w.1 f ≠ 0 := by
    by_contra! h
    apply hf
    have hfix : ∀ w : A n F i, ρ (SpecialLinearGroup.transvection hik b₀) (rowProj ψ ρ i w.1 f) =
        rowProj ψ ρ i w.1 f := by
      intro w
      by_cases hwk : w.1 k = 0
      · rw [← huz, rho_proj, single_dotProduct, hwk, mul_zero, AddChar.map_zero_eq_one, one_smul]
      · rw [h w hwk, map_zero]
    have hsum := congrArg (ρ (SpecialLinearGroup.transvection hik b₀)) (sum_proj ψ ρ (i := i) hb f)
    rw [map_sum, Finset.sum_congr rfl fun w _ => hfix w, sum_proj ψ ρ hb, map_smul] at hsum
    exact smul_right_injective V hA hsum.symm
  have hocc : Occ ψ ρ i w.1 := ⟨_, hw, rho_proj ψ ρ i w.1 f⟩
  -- every nontrivial character of `Q` occurs; count them
  have hall : ∀ w' : {w' : A n F i // w' ≠ 0}, Occ ψ ρ i w'.1.1 := fun w' =>
    occ_of_occ ψ ρ hn hik hocc hwk (mem_A.1 w'.1.2) fun h => w'.2 (Subtype.ext h)
  choose y hy0 hy using hall
  have hli := linearIndependent_eig ψ ρ hb hA y (fun w' => w'.1) Subtype.val_injective hy0 hy
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, card_A] at hcard
  rwa [Nat.card_eq_fintype_card]

end Cited
