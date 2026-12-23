import DiameterSLn.Paper.ProjectiveLinear
import DiameterSLn.External.Gerhardt.ZclSub
import DiameterSLn.External.BoundedRankPrime.Textbook
import DiameterSLn.External.BoundedRankPrime.TorusBound

/-!
# Images of polynomial homomorphisms of `SL_N` are closed

**Lemma.** Let `k` be algebraically closed and let `f : SL_N(k) → GL_m(k)` be a group
homomorphism given by polynomials of degree `≤ e` in the matrix entries. Then `S := f(SL_N)` is
Zariski closed in `Mat_m`, `dim S ≤ N² - 1`, and `deg S ≤ N · max(1, e)^d` for every `d ≥ dim S`.

*Proof.*
1. `det ∘ f = 1`. For a transvection `x_{ij}(t) = 1 + t E_{ij}`, `t ↦ det f(x_{ij}(t))` is a
   polynomial in `t` without zeros on `k`, hence constant (`k` is algebraically closed), equal to
   its value `1` at `t = 0`. The transvections generate `SL_N(k)`. (This argument is
   characteristic-free; argument via the order `p` of a transvection needs
   `char k = p > 0`.) So `f` lands in `SL_m(k)`.
2. The closure `Y` of `S` meets `SL_m` in a group (`Cited.Gerhardt.zclSub`); since `det = 1` on
   `S`, `Y ⊆ SL_m`, so `Y` is that group.
3. `Y` is irreducible, the closure of the image of the irreducible `SLvar` under `Φ`.
4. By the generic fibre theorem there is a closed `Z'` with `Y ⊄ Z'` and `Y \ Z' ⊆ S`.
5. Let `y ∈ Y`, and `ψ(z) = y · adj(z)` (`= y z⁻¹` on `Y`). If `y ∉ S`, then
   `Y ⊆ Z' ∪ ψ⁻¹(Z')`: a point `z` outside both has `z ∈ S` and `y z⁻¹ ∈ S`. By irreducibility
   `Y ⊆ ψ⁻¹(Z')`; but `z = o⁻¹ y` with `o ∈ Y \ Z'` gives `ψ(z) = o ∉ Z'`.
6. The degree bound is `DegreeImageThm` applied to `SLvar`, with `deg SLvar ≤ N`.

**Application.** `Ad : SL_N → GL(sl_N)` is given by the polynomials `adMat o X (adj X)` of degree
`≤ N`, so the Lean `PGL k o` is Zariski closed in `End(sl_N)` with degree `≤ N^{δ+1}`,
`δ = N² - 1`.

## Interface

* `glPt x`: an element of `GL_m(k)` as a point of `ι × ι → k` (the points of `entrySet`).
* `IsPolyRep f Φ`: `f` is given by the polynomial map `Φ` in the matrix entries.
* `det_eq_one_of_isPolyRep`: step 1.
* `isZariskiClosed_entrySet_range`, `vdim_entrySet_range_le`, `varietyDegree_entrySet_range_le`,
  `closedImage`: the lemma.
* `adPoly`, `isPolyRep_adSL`, `mdeg_adPoly_le`: `Ad` is polynomial of degree `≤ N`.
* `isZariskiClosed_entrySet_PGL`, `varietyDegree_entrySet_PGL_le`,
  `isAlgebraicSubgroupPGL_PGL`: the application.
-/

open MvPolynomial Matrix BDH BDH.StarAux

namespace Cited.BajpaiDona

variable {k : Type} [Field k] {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι]
  [DecidableEq ι]

/-- An element of `GL_m(k)` as a point of the affine space `ι × ι → k`; `entrySet H` is the image
of `H` under this map. -/
def glPt (x : GL ι k) : ι × ι → k := fun p => x.val p.1 p.2

/-- `f : SL_N(k) → GL_m(k)` is given by the polynomial map `Φ : 𝔸^(n × n) → 𝔸^(ι × ι)` in the
matrix entries. -/
def IsPolyRep (f : SpecialLinearGroup n k →* GL ι k) (Φ : PolyMap k (n × n) (ι × ι)) : Prop :=
  ∀ g : SpecialLinearGroup n k, Φ.eval (matPt (g : Matrix n n k)) = glPt (f g)

theorem entrySet_eq_image (H : Subgroup (GL ι k)) : entrySet H = glPt '' (H : Set (GL ι k)) :=
  rfl

namespace ClosedImageAux

/-! ### Step 1: `det ∘ f = 1` -/

/-- The determinant of the matrix of polynomials `Φ`. -/
noncomputable def detPoly (Φ : PolyMap k (n × n) (ι × ι)) : MvPolynomial (n × n) k :=
  (Matrix.of fun a b => Φ (a, b)).det

omit [Fintype n] [DecidableEq n] in
theorem eval_detPoly (Φ : PolyMap k (n × n) (ι × ι)) (x : n × n → k) :
    eval x (detPoly Φ) = (Matrix.of fun a b => Φ.eval x (a, b)).det := by
  rw [detPoly, RingHom.map_det]
  rfl

/-- The restriction of a polynomial on `Mat_N` to the line `t ↦ 1 + t E_ij`. -/
noncomputable def linePoly (i j : n) (P : MvPolynomial (n × n) k) : Polynomial k :=
  aeval (fun ab : n × n => Polynomial.C ((1 : Matrix n n k) ab.1 ab.2) +
    if ab = (i, j) then Polynomial.X else 0) P

theorem eval_linePoly {i j : n} (hij : i ≠ j) (t : k) (P : MvPolynomial (n × n) k) :
    (linePoly i j P).eval t =
      eval (matPt ((SpecialLinearGroup.transvection hij t : SpecialLinearGroup n k) :
        Matrix n n k)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [linePoly]
  | add p q hp hq => simp only [linePoly, map_add, Polynomial.eval_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p ab hp =>
    simp only [linePoly, map_mul, Polynomial.eval_mul, aeval_X] at hp ⊢
    rw [hp]
    congr 1
    obtain ⟨a, b⟩ := ab
    rw [eval_X]
    change _ = ((1 : Matrix n n k) + Matrix.single i j t) a b
    rw [Matrix.add_apply, Matrix.single_apply, Polynomial.eval_add, Polynomial.eval_C]
    by_cases h : (a, b) = (i, j)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp
    · have h' : ¬ (i = a ∧ j = b) := fun ⟨h1, h2⟩ => h (by rw [h1, h2])
      simp [h, h']

variable [IsAlgClosed k]

/-- **Step 1.** A homomorphism `SL_N(k) → GL_m(k)` given by polynomials lands in `SL_m(k)`. -/
theorem det_eq_one_of_isPolyRep {f : SpecialLinearGroup n k →* GL ι k}
    {Φ : PolyMap k (n × n) (ι × ι)} (hΦ : IsPolyRep f Φ) (g : SpecialLinearGroup n k) :
    (f g).val.det = 1 := by
  have hval : ∀ g : SpecialLinearGroup n k,
      eval (matPt (g : Matrix n n k)) (detPoly Φ) = (f g).val.det := fun g => by
    rw [eval_detPoly, hΦ g]
    rfl
  suffices h : (GeneralLinearGroup.det.comp f).ker = ⊤ by
    have hg : g ∈ (GeneralLinearGroup.det.comp f).ker := h ▸ Subgroup.mem_top g
    have := congrArg Units.val (MonoidHom.mem_ker.1 hg)
    simpa using this
  rw [eq_top_iff, ← Matrix.SpecialLinearGroup.closure_transvection, Subgroup.closure_le]
  rintro _ ⟨i, j, hij, c, rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker]
  apply Units.ext
  set Q := linePoly i j (detPoly Φ)
  have hQ : ∀ t, Q.eval t = (f (SpecialLinearGroup.transvection hij t)).val.det := fun t => by
    rw [eval_linePoly hij, hval]
  have hne : ∀ t, Q.eval t ≠ 0 := fun t => by
    rw [hQ]
    exact GeneralLinearGroup.det_ne_zero _
  have hdeg : Q.degree = 0 := by
    by_contra hd
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root Q hd
    exact hne t ht
  have hc : ∀ t, Q.eval t = Q.eval 0 := fun t => by
    rw [Polynomial.eq_C_of_degree_eq_zero hdeg, Polynomial.eval_C, Polynomial.eval_C]
  have h0 : Q.eval 0 = 1 := by
    rw [hQ, SpecialLinearGroup.transvection_coeff_zero, map_one, Units.val_one, Matrix.det_one]
  change (f (SpecialLinearGroup.transvection hij c)).val.det = 1
  rw [← hQ, hc, h0]

end ClosedImageAux

open ClosedImageAux Cited.Gerhardt

variable [IsAlgClosed k]

/-- `f`, as a homomorphism to `SL_m(k)`. -/
noncomputable def toSLHom (f : SpecialLinearGroup n k →* GL ι k)
    (hdet : ∀ g, (f g).val.det = 1) : SpecialLinearGroup n k →* SpecialLinearGroup ι k where
  toFun g := ⟨(f g).val, hdet g⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (show (f (a * b)).val = (f a).val * (f b).val by
    rw [map_mul, Units.val_mul])

namespace ClosedImageAux

variable {f : SpecialLinearGroup n k →* GL ι k} {Φ : PolyMap k (n × n) (ι × ι)}

theorem entrySet_range_eq_sgSet (hΦ : IsPolyRep f Φ) :
    entrySet f.range = sgSet (toSLHom f (det_eq_one_of_isPolyRep hΦ)).range := by
  ext x
  simp only [entrySet_eq_image, Set.mem_image, SetLike.mem_coe, MonoidHom.mem_range]
  rw [mem_sgSet_iff]
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨_, ⟨g, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨_, ⟨g, rfl⟩, rfl⟩

omit [IsAlgClosed k] in
theorem image_SLvar_eq (hΦ : IsPolyRep f Φ) : Φ.eval '' SLvar n k = entrySet f.range := by
  ext x
  simp only [entrySet_eq_image, Set.mem_image, SetLike.mem_coe, MonoidHom.mem_range]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨f (toSL y hy), ⟨_, rfl⟩, (hΦ (toSL y hy)).symm⟩
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨_, matPt_mem_SLvar g, hΦ g⟩

/-- `ψ(z) = y · adj(z)`. -/
noncomputable def leftDivPM (y : Matrix ι ι k) : PolyMap k (ι × ι) (ι × ι) :=
  pmat (Cmat y * (Xmat : Matrix ι ι (MvPolynomial (ι × ι) k)).adjugate)

omit [IsAlgClosed k] in
theorem leftDivPM_eval (y : Matrix ι ι k) (z : ι × ι → k) :
    (leftDivPM y).eval z = matPt (y * (toMat z).adjugate) := by
  rw [leftDivPM, pmat_eval, Matrix.map_mul, Cmat_map, ← RingHom.mapMatrix_apply,
    RingHom.map_adjugate, RingHom.mapMatrix_apply, Xmat_map]

/-- **Steps 2–5.** The image is closed. -/
theorem zclSub_range_le (hΦ : IsPolyRep f Φ) :
    zclSub (toSLHom f (det_eq_one_of_isPolyRep hΦ)).range ≤
      (toSLHom f (det_eq_one_of_isPolyRep hΦ)).range := by
  set H := (toSLHom f (det_eq_one_of_isPolyRep hΦ)).range
  have hS : Φ.eval '' SLvar n k = sgSet H := by
    rw [image_SLvar_eq hΦ, entrySet_range_eq_sgSet hΦ]
  have hirr : IsIrreducibleVariety (zcl (sgSet H)) := by
    rw [← hS]
    exact isIrreducibleVariety_zcl_image (sLIrredDimThm k n).1 Φ
  obtain ⟨Z', hZ'c, hYZ', hgen⟩ := genericFibreThm k (n × n) (ι × ι) (SLvar n k) Φ
    (sLIrredDimThm k n).1
  rw [hS] at hYZ' hgen
  -- the open dense set `Y \ Z'` lies in `S`
  have hO : ∀ z ∈ zcl (sgSet H), z ∉ Z' → z ∈ sgSet H := fun z hz hzZ => by
    obtain ⟨x, hx, hxz⟩ := (hgen z hz hzZ).1
    rw [← hS]
    exact ⟨x, hx, hxz⟩
  intro u hu
  by_contra huH
  obtain ⟨o, hoY, hoZ⟩ := Set.not_subset.1 hYZ'
  obtain ⟨h₀, hh₀, rfl⟩ := (mem_sgSet_iff H o).1 (hO o hoY hoZ)
  set ψ := leftDivPM (u : Matrix ι ι k)
  have hcov : zcl (sgSet H) ⊆ Z' ∪ {z | ψ.eval z ∈ Z'} := by
    intro z hz
    by_contra hz'
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hz'
    obtain ⟨h, hh, rfl⟩ := (mem_sgSet_iff H z).1 (hO z hz hz'.1)
    have hψ : ψ.eval (matPt (h : Matrix ι ι k)) =
        matPt ((u * h⁻¹ : SpecialLinearGroup ι k) : Matrix ι ι k) := by
      rw [leftDivPM_eval, toMat_matPt']
      congr 1
    have hmem : u * h⁻¹ ∈ zclSub H :=
      (zclSub H).mul_mem hu ((zclSub H).inv_mem (le_zclSub H hh))
    have h1 := hO _ (by rw [hψ]; exact hmem) hz'.2
    rw [hψ, matPt_mem_sgSet_iff] at h1
    exact huH (by simpa using H.mul_mem h1 hh)
  rcases subset_or_subset_of_subset_union hirr hZ'c (isZariskiClosed_preimage ψ hZ'c) hcov with
    h | h
  · exact hYZ' h
  · have hz : h₀⁻¹ * u ∈ zclSub H := (zclSub H).mul_mem ((zclSub H).inv_mem (le_zclSub H hh₀)) hu
    have := h hz
    simp only [Set.mem_ofPred_eq] at this
    have e : (u : Matrix ι ι k) * ((h₀⁻¹ * u : SpecialLinearGroup ι k) : Matrix ι ι k).adjugate =
        h₀ := by
      have e1 : ((h₀⁻¹ * u : SpecialLinearGroup ι k) : Matrix ι ι k).adjugate =
          (((h₀⁻¹ * u)⁻¹ : SpecialLinearGroup ι k) : Matrix ι ι k) :=
        (Matrix.SpecialLinearGroup.coe_inv _).symm
      rw [e1]
      exact congrArg (fun v : SpecialLinearGroup ι k => (v : Matrix ι ι k))
        (show u * (h₀⁻¹ * u)⁻¹ = h₀ by group)
    rw [leftDivPM_eval, toMat_matPt', e] at this
    exact hoZ this

end ClosedImageAux

variable {f : SpecialLinearGroup n k →* GL ι k} {Φ : PolyMap k (n × n) (ι × ι)}

/-- **A1, closedness.** The image of a homomorphism `SL_N(k) → GL_m(k)` given by polynomials is
Zariski closed in `Mat_m`. -/
theorem isZariskiClosed_entrySet_range (hΦ : IsPolyRep f Φ) :
    IsZariskiClosed (entrySet f.range) := by
  rw [ClosedImageAux.entrySet_range_eq_sgSet hΦ, ← zclSub_eq_self_iff]
  exact le_antisymm (ClosedImageAux.zclSub_range_le hΦ) (le_zclSub _)

/-- The image is the closure of `Φ(SLvar)`. -/
theorem entrySet_range_eq_zcl (hΦ : IsPolyRep f Φ) :
    entrySet f.range = zcl (Φ.eval '' SLvar n k) := by
  rw [ClosedImageAux.image_SLvar_eq hΦ]
  exact (isZariskiClosed_entrySet_range hΦ).symm

/-- **A1, dimension.** `dim f(SL_N) ≤ N² - 1`. -/
theorem vdim_entrySet_range_le (hΦ : IsPolyRep f Φ) :
    vdim (entrySet f.range) ≤ (slDim n : WithBot ℕ∞) := by
  rw [entrySet_range_eq_zcl hΦ, ← (sLIrredDimThm k n).2]
  exact vdim_zcl_image_le_of_irred (sLIrredDimThm k n).1 Φ

/-- **A1, degree.** `deg f(SL_N) ≤ N · max(1, e)^d` for every `d ≥ dim f(SL_N)`, where `e` is the
largest degree of the polynomials `Φ`. -/
theorem varietyDegree_entrySet_range_le [Nonempty n] (hΦ : IsPolyRep f Φ) (d : ℕ)
    (hd : vdim (entrySet f.range) ≤ d) :
    varietyDegree (entrySet f.range) ≤ (Fintype.card n * (max 1 Φ.mdeg) ^ d : ℕ) := by
  have hImg : DegreeImageThm := degreeImageThm_of_hyp (degreeHypersurfaceThm_of_prod degreeProdThm)
  rw [entrySet_range_eq_zcl hΦ] at hd ⊢
  refine (hImg k (n × n) (ι × ι) (SLvar n k) Φ (sLIrredDimThm k n).1.1 d hd).trans ?_
  push_cast
  gcongr
  exact BDH21.TorusBoundAux.varietyDegree_SLvar_le Fintype.card_pos

/-- (§4 Part A). Let `k` be algebraically closed and let `f : SL_N(k) → GL_m(k)` be a homomorphism
given by the polynomial map `Φ` in the matrix entries. Then `f(SL_N(k))` is Zariski closed in
`Mat_m(k)`, of dimension `≤ N² - 1`, and of degree `≤ N · max(1, deg Φ)^(N² - 1)`. -/
theorem closedImage [Nonempty n] (hΦ : IsPolyRep f Φ) :
    IsZariskiClosed (entrySet f.range) ∧ vdim (entrySet f.range) ≤ (slDim n : WithBot ℕ∞) ∧
      varietyDegree (entrySet f.range) ≤ (Fintype.card n * (max 1 Φ.mdeg) ^ slDim n : ℕ) :=
  ⟨isZariskiClosed_entrySet_range hΦ, vdim_entrySet_range_le hΦ,
    varietyDegree_entrySet_range_le hΦ _ (by exact_mod_cast vdim_entrySet_range_le hΦ)⟩

/-! ### Application: `PGL_N = Ad(SL_N)` is closed -/

section PGL

variable (o : n)

/-- `Ad` as a matrix of polynomials in the entries: `Z ↦ X Z adj(X)` in the standard basis of
`sl_N`. -/
noncomputable def adPoly : PolyMap k (n × n) (SlIndex o × SlIndex o) :=
  fun p => adMat o (Xmat : Matrix n n (MvPolynomial (n × n) k)) (Xmat.adjugate) p.1 p.2

omit [IsAlgClosed k] in
theorem isPolyRep_adSL : IsPolyRep (adSL (F := k) o) (adPoly o) := by
  intro g
  funext p
  have h1 := congrFun (congrFun (adMat_map (eval (matPt (g : Matrix n n k))) o
    (Xmat : Matrix n n (MvPolynomial (n × n) k)) Xmat.adjugate) p.1) p.2
  have hX : (Xmat : Matrix n n (MvPolynomial (n × n) k)).map (eval (matPt (g : Matrix n n k))) =
      (g : Matrix n n k) := Xmat_map _
  have hX' : (Xmat : Matrix n n (MvPolynomial (n × n) k)).adjugate.map
      (eval (matPt (g : Matrix n n k))) = ((g⁻¹ : SpecialLinearGroup n k) : Matrix n n k) := by
    rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply, hX]
    exact (Matrix.SpecialLinearGroup.coe_inv _).symm
  rw [hX, hX'] at h1
  change eval _ (adMat o _ _ p.1 p.2) = (adSL o g).val p.1 p.2
  rw [coe_adSL]
  exact h1

namespace ClosedImageAux

omit [IsAlgClosed k] in
theorem totalDegree_det_le_rows {κ σ : Type} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ (MvPolynomial σ k)) (e : κ → ℕ) (h : ∀ r c, (M r c).totalDegree ≤ e r) :
    M.det.totalDegree ≤ ∑ r, e r := by
  rw [det_apply']
  refine totalDegree_finsetSum_le fun τ _ => (totalDegree_mul _ _).trans ?_
  have h1 : (((Equiv.Perm.sign τ : ℤ) : MvPolynomial σ k)).totalDegree = 0 := by
    rw [show ((Equiv.Perm.sign τ : ℤ) : MvPolynomial σ k) =
      C ((Equiv.Perm.sign τ : ℤ) : k) from (map_intCast _ _).symm]
    exact totalDegree_C _
  rw [h1, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i, (M (τ i) i).totalDegree ≤ ∑ i, e (τ i) := Finset.sum_le_sum fun i _ => h _ _
    _ = ∑ r, e r := Equiv.sum_comp τ e

omit [IsAlgClosed k] in
/-- The entries of `adj(X)` have degree `≤ N - 1`. -/
theorem totalDegree_adjugate_le (a b : n) :
    ((Xmat : Matrix n n (MvPolynomial (n × n) k)).adjugate a b).totalDegree ≤
      Fintype.card n - 1 := by
  rw [adjugate_apply]
  refine (totalDegree_det_le_rows _ (fun r => if r = b then 0 else 1) fun r c => ?_).trans
    (le_of_eq ?_)
  · rw [updateRow_apply]
    split_ifs with h
    · rcases eq_or_ne c a with h' | h'
      · subst h'; rw [Pi.single_eq_same, totalDegree_one]
      · rw [Pi.single_eq_of_ne h', totalDegree_zero]
    · simp only [Xmat, of_apply]; rw [totalDegree_X]
  · rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

end ClosedImageAux

omit [IsAlgClosed k] in
open ClosedImageAux in
/-- The polynomials of `Ad` have degree `≤ N`. -/
theorem mdeg_adPoly_le : (adPoly (k := k) o).mdeg ≤ Fintype.card n := by
  have hpos : 1 ≤ Fintype.card n := Fintype.card_pos_iff.2 ⟨o⟩
  refine Finset.sup_le fun p _ => ?_
  change (adMat o (Xmat : Matrix n n (MvPolynomial (n × n) k)) Xmat.adjugate p.1 p.2).totalDegree
    ≤ _
  simp only [adMat, of_apply, mul_apply]
  refine totalDegree_finsetSum_le fun c _ => (totalDegree_mul _ _).trans ?_
  have h2 := totalDegree_adjugate_le (k := k) c p.1.1.2
  have h1 : (∑ j, (Xmat : Matrix n n (MvPolynomial (n × n) k)) p.1.1.1 j *
      slElem (MvPolynomial (n × n) k) o p.2 j c).totalDegree ≤ 1 := by
    refine totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans ?_
    have h3 : (slElem (MvPolynomial (n × n) k) o p.2 j c).totalDegree = 0 := by
      rw [← slElem_map (C : k →+* MvPolynomial (n × n) k), map_apply, totalDegree_C]
    rw [h3, add_zero]
    simp only [Xmat, of_apply]
    rw [totalDegree_X]
  omega

/-- **A1 for `Ad`.** `PGL_N(k) = Ad(SL_N(k))` is Zariski closed in `End(sl_N)`. -/
theorem isZariskiClosed_entrySet_PGL : IsZariskiClosed (entrySet (PGL k o)) :=
  isZariskiClosed_entrySet_range (isPolyRep_adSL o)

/-- `PGL_N(k)` is an algebraic subgroup of itself. -/
theorem isAlgebraicSubgroupPGL_PGL : IsAlgebraicSubgroupPGL o (PGL k o) :=
  ⟨le_rfl, isZariskiClosed_entrySet_PGL o⟩

/-- **A1 for `Ad`, degree.** `deg PGL_N(k) ≤ N^{δ+1}`, `δ = N² - 1`. -/
theorem varietyDegree_entrySet_PGL_le :
    varietyDegree (entrySet (PGL k o)) ≤ (Fintype.card n ^ (slDim n + 1) : ℕ) := by
  have : Nonempty n := ⟨o⟩
  have hpos : 1 ≤ Fintype.card n := Fintype.card_pos
  refine ((closedImage (isPolyRep_adSL o)).2.2).trans ?_
  have hm : max 1 (adPoly (k := k) o).mdeg ≤ Fintype.card n := max_le hpos (mdeg_adPoly_le o)
  have : Fintype.card n * max 1 (adPoly (k := k) o).mdeg ^ slDim n ≤
      Fintype.card n ^ (slDim n + 1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)
  exact_mod_cast this

/-- `dim PGL_N(k) ≤ N² - 1`. -/
theorem vdim_entrySet_PGL_le : vdim (entrySet (PGL k o)) ≤ (slDim n : WithBot ℕ∞) :=
  vdim_entrySet_range_le (isPolyRep_adSL o)

end PGL

namespace G2Aux

/-! ### Degrees of entries of polynomial matrices -/

section Deg

variable {K : Type} [Field K] {ι : Type} {n : Type} [Fintype n] [DecidableEq n]

/-- All entries of `A` have total degree `≤ d`. -/
def DegLe (A : Matrix n n (MvPolynomial ι K)) (d : ℕ) : Prop := ∀ i j, (A i j).totalDegree ≤ d

theorem DegLe.mono {A : Matrix n n (MvPolynomial ι K)} {d e : ℕ} (h : DegLe A d) (hde : d ≤ e) :
    DegLe A e := fun i j => (h i j).trans hde

theorem DegLe.mul {A B : Matrix n n (MvPolynomial ι K)} {a b : ℕ} (hA : DegLe A a)
    (hB : DegLe B b) : DegLe (A * B) (a + b) := fun i j => by
  rw [mul_apply]
  exact totalDegree_finsetSum_le fun k _ =>
    (totalDegree_mul _ _).trans (add_le_add (hA _ _) (hB _ _))

theorem DegLe.add {A B : Matrix n n (MvPolynomial ι K)} {d : ℕ} (hA : DegLe A d)
    (hB : DegLe B d) : DegLe (A + B) d := fun i j => by
  rw [Matrix.add_apply]
  exact (totalDegree_add _ _).trans (max_le (hA _ _) (hB _ _))

theorem DegLe.sub {A B : Matrix n n (MvPolynomial ι K)} {d : ℕ} (hA : DegLe A d)
    (hB : DegLe B d) : DegLe (A - B) d := fun i j => by
  rw [Matrix.sub_apply]
  exact (totalDegree_sub _ _).trans (max_le (hA _ _) (hB _ _))

theorem degLe_one (d : ℕ) : DegLe (1 : Matrix n n (MvPolynomial ι K)) d := fun i j => by
  rw [one_apply]
  split_ifs <;> simp

theorem degLe_Cmat (M : Matrix n n K) (d : ℕ) : DegLe (Cmat M : Matrix n n (MvPolynomial ι K)) d :=
  fun i j => by simp [Cmat]

theorem degLe_Xmat : DegLe (Xmat : Matrix n n (MvPolynomial (n × n) K)) 1 := fun i j => by
  simp [Xmat]

theorem DegLe.pow {A : Matrix n n (MvPolynomial ι K)} {d : ℕ} (hA : DegLe A d) :
    ∀ m : ℕ, DegLe (A ^ m) (m * d)
  | 0 => by rw [pow_zero]; exact degLe_one _
  | m + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact (DegLe.pow hA m).mul hA

theorem eval_entry (w : ι → K) (A : Matrix n n (MvPolynomial ι K)) (i j : n) :
    eval w (A i j) = (A.map (eval w)) i j := rfl

end Deg

end G2Aux

end Cited.BajpaiDona
