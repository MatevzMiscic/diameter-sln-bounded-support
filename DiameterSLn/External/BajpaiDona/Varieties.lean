import DiameterSLn.External.BajpaiDona.Principal
import DiameterSLn.External.BajpaiDona.DimEst
import DiameterSLn.External.BajpaiDona.ClosedImage
import DiameterSLn.External.BajpaiDona.SL2Sub
import DiameterSLn.External.BajpaiDona.Borel
import DiameterSLn.External.Steinberg.Kolchin
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.GenericFibre.Main
import DiameterSLn.External.BoundedRank.Growth.EscapeRegSS

/-!
# Bajpai–Dona, type A: the explicit subvarieties of `SL_N`

Varieties are sets of points `n × n → K` (`toMat`, `matPt`, `SLvar`, `vdim`, `varietyDegree` of
`External/BoundedRank/DimEst/VarDefs.lean`), `K` algebraically closed, `N = |n|`, `δ = slDim n = N²
- 1`, `D_* = Dstar N`.

## Interface (for D1, D3, L7, L8)

* `𝒰`, `𝒰^nr`: `unipVar n K m = {g ∈ SL_N : (g - 1)^m = 0}` (`m = N`, resp. `m = N - 1`).
  `isZariskiClosed_unipVar`, `unipVar_subset_SLvar`,
  `varietyDegree_unipVar_le : ≤ N · max(1,m)^(N²)`, `varietyDegree_unipVar_le_Dstar` (`m ≤ N`),
  `vdim_unipVar_le : vdim (unipVar n K N) ≤ δ + 1 - N`,
  `vdim_unipVar_pred_le : vdim (unipVar n K (N-1)) ≤ δ - N` (`1 ≤ N`).
* `V = {1 + t E_ij}`: `lineVar n K i j` (`= lineAff i j`, an affine line);
  `isZariskiClosed_lineVar`, `lineVar_subset_SLvar (i ≠ j)`, `vdim_lineVar : = 1`,
  `varietyDegree_lineVar : = 1`, `isIrreducibleVariety_lineVar`.
* `C(x⃗)`: `centVar n K xs = {g ∈ SL_N : g x_k = x_k g ∀ k}` (`xs : ι → Matrix`);
  `isZariskiClosed_centVar`, `centVar_subset_SLvar`, `varietyDegree_centVar_le : ≤ N`,
  `varietyDegree_centVar_le_Dstar`. For `u` regular unipotent (`(u-1)^N = 0`, `(u-1)^(N-1) ≠ 0`):
  `vdim_centVar_regUnip : vdim (centVar n K (fun _ : Unit => u)) = N - 1`.
* `Ω^c = {τ = 0}`: `omegaCVar n K i j = {g ∈ SL_N : g_ji (adj g)_ji = 0}`,
  `matPt_mem_omegaCVar_iff : matPt g ∈ Ω^c ↔ tau i j g = 0` (`tau` of `SL2Sub`);
  `isZariskiClosed_omegaCVar`, `omegaCVar_subset_SLvar`, `varietyDegree_omegaCVar_le : ≤ N²`,
  `varietyDegree_omegaCVar_le_Dstar`, `vdim_omegaCVar_le (i ≠ j) : ≤ δ - 1`.
* Orbit closures in `SL_N^k` (coordinates `Fin k × (n × n)`, as `powSet`):
  `orbitVar n K xs = closure {(g x_i g⁻¹)_i : g ∈ SL_N}`; `isZariskiClosed_orbitVar`,
  `orbitVar_subset_powSet` (if all `det x_i = 1`), `varietyDegree_orbitVar_le : ≤ N^(δ+1)`
  (`pow_succ_slDim_le_Dstar : N^(δ+1) ≤ D_*`), `vdim_centVar_add_vdim_orbitVar :
  dim C(x⃗) + dim O(x⃗) = δ`, `vdim_orbitVar_le_of : e ≤ dim C(x⃗) → dim O(x⃗) ≤ δ - e`,
  `vdim_orbitVar_regUnip_le : dim O(u) ≤ δ - (N - 1)`.
* `G_Λ ∖ rss`: `blockNonRSSVar blk c = {x ∈ blockGroup blk c : ¬ IsRegSS x}` (`= G_Λ ∩
  {disc(charpoly) = 0}`, `BDH.discPoly`); `isZariskiClosed_blockNonRSSVar`,
  `varietyDegree_blockNonRSSVar_le : ≤ N · N(2N-1)`, `varietyDegree_blockNonRSSVar_le_Dstar`,
  `vdim_blockNonRSSVar_le' (IsUnit c.det) : ≤ |BlkPos| - 2 = dim G_Λ - 1`.
* `T ∩ ker χ`: `torusKerVar n K i j = {t ∈ T : t_ii = t_jj}`; `isZariskiClosed_torusKerVar`,
  `varietyDegree_torusKerVar_le : ≤ N`, `vdim_torusKerVar_le (i ≠ j) : ≤ N - 2`.
-/

open MvPolynomial Matrix BDH BDH.StarAux

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace Cited.BajpaiDona

namespace G2Aux

/-! ### Intersections with hypersurfaces; finite unions -/

section Inter

variable {K : Type} [Field K] [IsAlgClosed K] {ι κ : Type} [Fintype ι]

theorem hypThm : DegreeHypersurfaceThm := degreeHypersurfaceThm_of_prod degreeProdThm

/-- `V ∩ ⋂_{k ∈ s} {P_k = 0}` is closed of degree `≤ deg V · max(1, d)^|s|`. -/
theorem inter_zeroSets {V : Set (ι → K)} (hV : IsZariskiClosed V) (P : κ → MvPolynomial ι K)
    {d : ℕ} (hP : ∀ k, (P k).totalDegree ≤ d) (s : Finset κ) :
    IsZariskiClosed (V ∩ ⋂ k ∈ s, zeroSet (P k)) ∧
      varietyDegree (V ∩ ⋂ k ∈ s, zeroSet (P k)) ≤ varietyDegree V * (max 1 d : ℕ) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hV
  | insert a s ha ih =>
    have he : V ∩ ⋂ k ∈ insert a s, zeroSet (P k) =
        (V ∩ ⋂ k ∈ s, zeroSet (P k)) ∩ zeroSet (P a) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun k hk => h2 k (Or.inr hk)⟩, h2 a (Or.inl rfl)⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, fun k hk => hk.elim (fun h => h ▸ h3) (h2 k)⟩
    rw [he, Finset.card_insert_of_notMem ha]
    refine ⟨isZariskiClosed_inter ih.1 (isZariskiClosed_zeroSet _), ?_⟩
    refine (hypThm K ι _ (P a) ih.1).trans ?_
    calc varietyDegree (V ∩ ⋂ k ∈ s, zeroSet (P k)) * (max 1 (P a).totalDegree : ℕ)
        ≤ varietyDegree V * (max 1 d : ℕ) ^ s.card * (max 1 d : ℕ) := by
          gcongr
          · exact ih.2
          · exact hP a
      _ = _ := by rw [pow_succ, mul_assoc]

/-- A finite union of sets of dimension `≤ e` has dimension `≤ e`. -/
theorem vdim_biUnion_le {α : Type*} (s : Finset α) {Z : α → Set (ι → K)}
    (hZ : ∀ a ∈ s, IsZariskiClosed (Z a)) {e : WithBot ℕ∞} (he : ∀ a ∈ s, vdim (Z a) ≤ e) :
    vdim (⋃ a ∈ s, Z a) ≤ e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vdim_eq_bot_iff.2 rfl]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    have hZs : IsZariskiClosed (⋃ b ∈ s, Z b) :=
      isZariskiClosed_biUnion s fun b hb => hZ b (Finset.mem_insert_of_mem hb)
    have hZa := hZ a (Finset.mem_insert_self _ _)
    rw [vdim_le_iff_components (isZariskiClosed_union hZa hZs)]
    intro C hC
    rcases IsIrreducibleVariety.subset_or_subset_of_subset_union hC.1 hZa hZs hC.2.1 with h | h
    · exact (vdim_mono h).trans (he a (Finset.mem_insert_self _ _))
    · exact (vdim_mono h).trans
        (ih (fun b hb => hZ b (Finset.mem_insert_of_mem hb))
          (fun b hb => he b (Finset.mem_insert_of_mem hb)))

end Inter

end G2Aux

/-! ### The unipotent varieties `𝒰 = {(g-1)^N = 0}` and `𝒰^nr = {(g-1)^(N-1) = 0}` -/

section UnipDef

variable (n : Type) [Fintype n] [DecidableEq n] (K : Type) [Field K]

/-- `{g ∈ SL_N : (g - 1)^m = 0}`. For `m = N` this is the unipotent variety `𝒰`, for `m = N - 1`
the non-regular unipotent variety `𝒰^nr`. -/
def unipVar (m : ℕ) : Set (n × n → K) := {x | (toMat x).det = 1 ∧ (toMat x - 1) ^ m = 0}

theorem unipVar_subset_SLvar (m : ℕ) : unipVar n K m ⊆ SLvar n K := fun _ hx => hx.1

theorem map_eval_unipPoly (x : n × n → K) (m : ℕ) :
    (((Xmat : Matrix n n (MvPolynomial (n × n) K)) - 1) ^ m).map (eval x) = (toMat x - 1) ^ m := by
  rw [← RingHom.mapMatrix_apply, map_pow, map_sub, map_one, RingHom.mapMatrix_apply, Xmat_map]

open G2Aux in
theorem unipVar_eq (m : ℕ) : unipVar n K m = SLvar n K ∩ ⋂ p ∈ (Finset.univ : Finset (n × n)),
    zeroSet ((((Xmat : Matrix n n (MvPolynomial (n × n) K)) - 1) ^ m) p.1 p.2) := by
  ext x
  simp only [unipVar, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_univ,
    true_implies, zeroSet, eval_entry, map_eval_unipPoly]
  rw [mem_SLvar_iff]
  refine and_congr Iff.rfl ⟨fun h p => by rw [h]; rfl, fun h => ?_⟩
  ext i j
  exact h (i, j)

variable {n K}

theorem isZariskiClosed_unipVar (m : ℕ) : IsZariskiClosed (unipVar n K m) := by
  rw [unipVar_eq]
  exact isZariskiClosed_inter isZariskiClosed_SLvar
    (isZariskiClosed_iInter' _ fun p =>
      isZariskiClosed_iInter' _ fun _ => isZariskiClosed_zeroSet _)

open G2Aux in
/-- `deg {g ∈ SL_N : (g - 1)^m = 0} ≤ N · max(1, m)^(N²)` (Bézout: `SL_N` has degree `≤ N`, and
the `N²` equations have degree `≤ m`). -/
theorem varietyDegree_unipVar_le [IsAlgClosed K] (hn : 1 ≤ Fintype.card n) (m : ℕ) :
    varietyDegree (unipVar n K m) ≤
      Fintype.card n * (max 1 m : ℕ) ^ (Fintype.card n * Fintype.card n) := by
  rw [unipVar_eq]
  have hP : ∀ p : n × n, ((((Xmat : Matrix n n (MvPolynomial (n × n) K)) - 1) ^ m) p.1
      p.2).totalDegree ≤ m := fun p => by
    simpa using (degLe_Xmat.sub (degLe_one 1)).pow m p.1 p.2
  refine ((inter_zeroSets isZariskiClosed_SLvar _ hP Finset.univ).2).trans ?_
  rw [Finset.card_univ, Fintype.card_prod]
  gcongr
  exact BDH21.TorusBoundAux.varietyDegree_SLvar_le hn

theorem le_Dstar_of_le {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N) :
    N * (max 1 m) ^ (N * N) ≤ Dstar N := by
  have h1 : max 1 m ≤ 2 * N := by omega
  have h2 : N * N + 1 ≤ 2 * N ^ 4 := by nlinarith [Nat.pow_le_pow_left hN 2]
  calc N * (max 1 m) ^ (N * N) ≤ (2 * N) * (2 * N) ^ (N * N) := by gcongr; omega
    _ = (2 * N) ^ (N * N + 1) := by ring
    _ ≤ (2 * N) ^ (2 * N ^ 4) := Nat.pow_le_pow_right (by omega) h2

/-- **G2, `𝒰` and `𝒰^nr`: degree.** For `m ≤ N`, `deg {(g - 1)^m = 0} ≤ D_*`. -/
theorem varietyDegree_unipVar_le_Dstar [IsAlgClosed K] (hn : 1 ≤ Fintype.card n) {m : ℕ}
    (hm : m ≤ Fintype.card n) : varietyDegree (unipVar n K m) ≤ Dstar (Fintype.card n) :=
  (varietyDegree_unipVar_le hn m).trans (by exact_mod_cast le_Dstar_of_le hn hm)

end UnipDef

/-! ### The dimension of `𝒰` and `𝒰^nr`: the fibre argument

For a set `P` of strictly upper triangular positions, which is stable under conjugation by `B`
(hypothesis `hP`), let `Y_P = {(g, X, s) : det g · s = 1} ≅ GL_N × 𝔫_P` and
`Φ(g, X, s) = g (1 + X) g⁻¹`. The fibre of `Φ` through `(g₀, X₀)` contains the `B`-orbit
`{(g₀ b, b⁻¹ X₀ b)}`, of dimension `dim B = N(N+1)/2`. By the generic fibre theorem,
`dim closure Φ(Y_P) ≤ N² + |P| - N(N+1)/2`. -/

namespace G2Aux

section Fibre

variable {K : Type} [Field K] {N : ℕ} (P : Fin N × Fin N → Prop) [DecidablePred P]

/-- Coordinates of `Y_P`: the entries of `g`, and the entries of `X` at the positions in `P`. -/
abbrev Pos := (Fin N × Fin N) ⊕ {p : Fin N × Fin N // P p}

/-- The matrix `g` of coordinate functions. -/
noncomputable def gMat : Matrix (Fin N) (Fin N) (MvPolynomial (Option (Pos P)) K) :=
  of fun i j => X (some (Sum.inl (i, j)))

/-- The matrix `X` of coordinate functions (zero off `P`). -/
noncomputable def xMat : Matrix (Fin N) (Fin N) (MvPolynomial (Option (Pos P)) K) :=
  of fun i j => if h : P (i, j) then X (some (Sum.inr ⟨(i, j), h⟩)) else 0

/-- `det g`. -/
noncomputable def dPoly : MvPolynomial (Pos P) K :=
  (of fun i j => X (Sum.inl (i, j)) : Matrix (Fin N) (Fin N) (MvPolynomial (Pos P) K)).det

/-- `Y_P = {(g, X, s) : det g · s = 1}`. -/
def YP : Set (Option (Pos P) → K) := principalVar (dPoly (K := K) P)

/-- `Φ(g, X, s) = g (1 + X) (s · adj g)`. -/
noncomputable def phiPM : PolyMap K (Option (Pos P)) (Fin N × Fin N) :=
  pmat (gMat (K := K) P * (1 + xMat P) *
    ((X none : MvPolynomial (Option (Pos P)) K) • (gMat P).adjugate))

variable {P}

/-- The `g`-part of a point. -/
def gOf (z : Option (Pos P) → K) : Matrix (Fin N) (Fin N) K :=
  of fun i j => z (some (Sum.inl (i, j)))

/-- The `X`-part of a point. -/
def xOf (z : Option (Pos P) → K) : Matrix (Fin N) (Fin N) K :=
  of fun i j => if h : P (i, j) then z (some (Sum.inr ⟨(i, j), h⟩)) else 0

theorem gMat_map (z : Option (Pos P) → K) : (gMat (K := K) P).map (eval z) = gOf z := by
  ext i j; simp [gMat, gOf]

theorem xMat_map (z : Option (Pos P) → K) : (xMat (K := K) P).map (eval z) = xOf z := by
  ext i j; simp only [xMat, xOf, map_apply, of_apply]; split_ifs <;> simp

theorem xOf_eq_zero (z : Option (Pos P) → K) {i j : Fin N} (h : ¬ P (i, j)) : xOf z i j = 0 := by
  simp [xOf, h]

theorem mem_YP {z : Option (Pos P) → K} : z ∈ YP (K := K) P ↔ (gOf z).det * z none = 1 := by
  change eval (fun i => z (some i)) (dPoly P) * z none = 1 ↔ _
  rw [dPoly, RingHom.map_det, RingHom.mapMatrix_apply]
  congr! 3
  ext i j
  simp [gOf]

theorem map_smul_eval {ι : Type} (z : ι → K) (c : MvPolynomial ι K)
    (M : Matrix (Fin N) (Fin N) (MvPolynomial ι K)) :
    (c • M).map (eval z) = eval z c • M.map (eval z) := by
  ext i j; simp

theorem phiPM_eval (z : Option (Pos P) → K) :
    (phiPM (K := K) P).eval z = matPt (gOf z * (1 + xOf z) * (z none • (gOf z).adjugate)) := by
  rw [phiPM, pmat_eval]
  congr 1
  rw [Matrix.map_mul, Matrix.map_mul, map_smul_eval, gMat_map, eval_X,
    Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _), xMat_map,
    ← RingHom.mapMatrix_apply (eval z) (gMat P).adjugate, RingHom.map_adjugate,
    RingHom.mapMatrix_apply, gMat_map]

theorem smul_adjugate_eq_inv {g : Matrix (Fin N) (Fin N) K} {s : K} (h : g.det * s = 1) :
    s • g.adjugate = g⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', eq_inv_of_mul_eq_one_right h]

theorem phiPM_eval_of_mem {z : Option (Pos P) → K} (hz : z ∈ YP (K := K) P) :
    (phiPM (K := K) P).eval z = matPt (gOf z * (1 + xOf z) * (gOf z)⁻¹) := by
  rw [phiPM_eval, smul_adjugate_eq_inv (mem_YP.1 hz)]

/-! #### The Borel group `B ≅ {(b, t) : b upper triangular, (∏ b_ii) t = 1}` -/

variable (N) in
/-- Coordinates of `B`: the entries above the diagonal and the diagonal entries. -/
abbrev UT := {p : Fin N × Fin N // p.1 < p.2} ⊕ Fin N

variable (K N) in
/-- The upper triangular matrix of coordinate functions. -/
noncomputable def bMat : Matrix (Fin N) (Fin N) (MvPolynomial (Option (UT N)) K) :=
  of fun i j => if h : i < j then X (some (Sum.inl ⟨(i, j), h⟩))
    else if i = j then X (some (Sum.inr i)) else 0

/-- The upper triangular matrix of a point. -/
def bOf (w : Option (UT N) → K) : Matrix (Fin N) (Fin N) K :=
  of fun i j => if h : i < j then w (some (Sum.inl ⟨(i, j), h⟩))
    else if i = j then w (some (Sum.inr i)) else 0

theorem bMat_map (w : Option (UT N) → K) : (bMat K N).map (eval w) = bOf w := by
  ext i j; simp only [bMat, bOf, map_apply, of_apply]; split_ifs <;> simp

theorem bOf_blockTriangular (w : Option (UT N) → K) : (bOf w).BlockTriangular id := by
  intro i j hij
  simp only [id] at hij
  simp [bOf, not_lt.2 hij.le, hij.ne']

theorem det_bOf (w : Option (UT N) → K) : (bOf w).det = ∏ i, w (some (Sum.inr i)) := by
  rw [det_of_isUpperTriangular (bOf_blockTriangular w)]
  simp [bOf]

variable (K N) in
/-- `∏ b_ii`. -/
noncomputable def bPoly : MvPolynomial (UT N) K := ∏ i, X (Sum.inr i)

variable (K N) in
/-- `B ≅ {(b, t) : (∏ b_ii) t = 1}`. -/
def BP : Set (Option (UT N) → K) := principalVar (bPoly K N)

theorem mem_BP {w : Option (UT N) → K} : w ∈ BP K N ↔ (bOf w).det * w none = 1 := by
  change eval (fun i => w (some i)) (bPoly K N) * w none = 1 ↔ _
  rw [det_bOf, bPoly, map_prod]
  simp

theorem bPoly_ne_zero : bPoly K N ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => X_ne_zero _

/-! #### The maps `ψ : B → fibre` and `χ : fibre → B` -/

/-- `g₀ b` as a matrix of polynomials. -/
noncomputable def gbMat (g₀ : Matrix (Fin N) (Fin N) K) :
    Matrix (Fin N) (Fin N) (MvPolynomial (Option (UT N)) K) := Cmat g₀ * bMat K N

/-- `t adj(b) X₀ b` as a matrix of polynomials. -/
noncomputable def xbMat (X₀ : Matrix (Fin N) (Fin N) K) :
    Matrix (Fin N) (Fin N) (MvPolynomial (Option (UT N)) K) :=
  ((X none : MvPolynomial (Option (UT N)) K) • (bMat K N).adjugate) * Cmat X₀ * bMat K N

variable (P) in
/-- `g₀⁻¹ g` as a matrix of polynomials. -/
noncomputable def ggMat (g₀ : Matrix (Fin N) (Fin N) K) :
    Matrix (Fin N) (Fin N) (MvPolynomial (Option (Pos P)) K) := Cmat g₀⁻¹ * gMat P

/-- `ψ(b, t) = (g₀ b, t adj(b) X₀ b, s₀ t)`. -/
noncomputable def psiPM (g₀ X₀ : Matrix (Fin N) (Fin N) K) (s₀ : K) :
    PolyMap K (Option (UT N)) (Option (Pos P)) :=
  fun o => Option.elim o (C s₀ * X none)
    (Sum.elim (fun p => gbMat g₀ p.1 p.2) (fun q => xbMat X₀ q.1.1 q.1.2))

theorem map_eval_adj_smul {ι : Type} (w : ι → K) (c : MvPolynomial ι K)
    (M : Matrix (Fin N) (Fin N) (MvPolynomial ι K)) :
    (c • M.adjugate).map (eval w) = eval w c • (M.map (eval w)).adjugate := by
  rw [map_smul_eval, ← RingHom.mapMatrix_apply (eval w) M.adjugate, RingHom.map_adjugate,
    RingHom.mapMatrix_apply]

theorem psi_none (g₀ X₀ : Matrix (Fin N) (Fin N) K) (s₀ : K) (w : Option (UT N) → K) :
    (psiPM (P := P) g₀ X₀ s₀).eval w none = s₀ * w none := by
  simp [psiPM, PolyMap.eval]

theorem gOf_psi (g₀ X₀ : Matrix (Fin N) (Fin N) K) (s₀ : K) (w : Option (UT N) → K) :
    gOf ((psiPM (P := P) g₀ X₀ s₀).eval w) = g₀ * bOf w := by
  ext i j
  change eval w (gbMat g₀ i j) = _
  rw [eval_entry, gbMat, Matrix.map_mul, Cmat_map, bMat_map]

theorem xOf_psi (g₀ X₀ : Matrix (Fin N) (Fin N) K) (s₀ : K) (w : Option (UT N) → K) (i j : Fin N) :
    xOf ((psiPM (P := P) g₀ X₀ s₀).eval w) i j =
      if P (i, j) then ((w none • (bOf w).adjugate) * X₀ * bOf w) i j else 0 := by
  simp only [xOf, of_apply]
  split_ifs with h
  · change eval w (xbMat X₀ i j) = _
    rw [eval_entry, xbMat, Matrix.map_mul, Matrix.map_mul, map_eval_adj_smul, Cmat_map, bMat_map,
      eval_X]
  · rfl

/-- `χ(g, X, s) = (g₀⁻¹ g, s₀⁻¹ s)`. -/
noncomputable def chiPM (g₀ : Matrix (Fin N) (Fin N) K) (s₀ : K) :
    PolyMap K (Option (Pos P)) (Option (UT N)) :=
  fun o => Option.elim o (C s₀⁻¹ * X none)
    (Sum.elim (fun p => ggMat P g₀ p.1.1 p.1.2) (fun i => ggMat P g₀ i i))

theorem chi_eval (g₀ : Matrix (Fin N) (Fin N) K) (s₀ : K) (z : Option (Pos P) → K) :
    (chiPM g₀ s₀).eval z = fun o => Option.elim o (s₀⁻¹ * z none)
      (Sum.elim (fun p => (g₀⁻¹ * gOf z) p.1.1 p.1.2) (fun i => (g₀⁻¹ * gOf z) i i)) := by
  funext o
  rcases o with _ | p | i
  · simp [chiPM, PolyMap.eval]
  · change eval z (ggMat P g₀ p.1.1 p.1.2) = _
    rw [eval_entry, ggMat, Matrix.map_mul, Cmat_map, gMat_map]; rfl
  · change eval z (ggMat P g₀ i i) = _
    rw [eval_entry, ggMat, Matrix.map_mul, Cmat_map, gMat_map]; rfl

theorem dPoly_ne_zero : dPoly (K := K) P ≠ 0 := by
  intro h
  have := congrArg (eval (Sum.elim (fun p : Fin N × Fin N => (1 : Matrix (Fin N) (Fin N) K) p.1 p.2)
    (fun _ => 0))) h
  rw [dPoly, RingHom.map_det, RingHom.mapMatrix_apply] at this
  have h1 : (of fun i j => (X (Sum.inl (i, j)) : MvPolynomial (Pos P) K)).map
      (eval (Sum.elim (fun p : Fin N × Fin N => (1 : Matrix (Fin N) (Fin N) K) p.1 p.2)
        (fun _ => 0))) = 1 := by
    ext i j; simp
  rw [h1, det_one, map_zero] at this
  exact one_ne_zero this

theorem conj_eq {g₀ b X₀ : Matrix (Fin N) (Fin N) K} (hb : IsUnit b.det) :
    g₀ * b * (1 + b⁻¹ * X₀ * b) * (g₀ * b)⁻¹ = g₀ * (1 + X₀) * g₀⁻¹ := by
  have hbb : b * b⁻¹ = 1 := mul_nonsing_inv b hb
  rw [Matrix.mul_inv_rev]
  have : b * (1 + b⁻¹ * X₀ * b) * b⁻¹ = 1 + X₀ := by
    rw [Matrix.mul_add, Matrix.add_mul, mul_one, hbb, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hbb,
      one_mul, Matrix.mul_assoc, hbb, mul_one]
  calc g₀ * b * (1 + b⁻¹ * X₀ * b) * (b⁻¹ * g₀⁻¹)
      = g₀ * (b * (1 + b⁻¹ * X₀ * b) * b⁻¹) * g₀⁻¹ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [this]

/-- **The fibre bound.** If `P` is stable under conjugation by `B`, then
`dim closure Φ(Y_P) ≤ N² + |P| - dim B`. -/
theorem vdim_zcl_phi_le [IsAlgClosed K]
    (hP : ∀ (b Y : Matrix (Fin N) (Fin N) K), b.BlockTriangular id → IsUnit b.det →
      (∀ i j, ¬ P (i, j) → Y i j = 0) → ∀ i j, ¬ P (i, j) → (b⁻¹ * Y * b) i j = 0) :
    vdim (zcl ((phiPM (K := K) P).eval '' YP P)) ≤
      ((N * N + Fintype.card {p // P p} - Fintype.card (UT N) : ℕ) : WithBot ℕ∞) := by
  have hY : IsIrreducibleVariety (YP (K := K) P) := isIrreducibleVariety_principalVar dPoly_ne_zero
  have hvY : vdim (YP (K := K) P) = ((N * N + Fintype.card {p // P p} : ℕ) : WithBot ℕ∞) := by
    rw [YP, vdim_principalVar dPoly_ne_zero, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  obtain ⟨Z', -, hZ', hgen⟩ := genericFibreThm K (Option (Pos P)) (Fin N × Fin N) (YP P)
    (phiPM P) hY
  obtain ⟨y, hy, hyZ⟩ := Set.not_subset.1 hZ'
  obtain ⟨⟨z₀, hz₀⟩, hC⟩ := hgen y hy hyZ
  have hz₀Y : z₀ ∈ YP (K := K) P := hz₀.1
  have hz₀y : (phiPM (K := K) P).eval z₀ = y := hz₀.2
  have hdet : (gOf z₀).det * z₀ none = 1 := mem_YP.1 hz₀Y
  have hs₀ : z₀ none ≠ 0 := right_ne_zero_of_mul_eq_one hdet
  have hg₀ : IsUnit (gOf z₀).det := isUnit_iff_ne_zero.2 (left_ne_zero_of_mul_eq_one hdet)
  set ψ := psiPM (P := P) (gOf z₀) (xOf z₀) (z₀ none) with hψdef
  have hψ : ψ.eval '' BP K N ⊆ fib (YP P) (phiPM P) y := by
    rintro _ ⟨w, hw, rfl⟩
    have hw' := mem_BP.1 hw
    have hb : IsUnit (bOf w).det := isUnit_iff_ne_zero.2 (left_ne_zero_of_mul_eq_one hw')
    have hmem : ψ.eval w ∈ YP (K := K) P := by
      rw [mem_YP, gOf_psi, psi_none, det_mul]
      calc (gOf z₀).det * (bOf w).det * (z₀ none * w none)
          = ((gOf z₀).det * z₀ none) * ((bOf w).det * w none) := by ring
        _ = 1 := by rw [hdet, hw', one_mul]
    have hx : xOf (ψ.eval w) = (bOf w)⁻¹ * xOf z₀ * bOf w := by
      ext i j
      rw [xOf_psi, smul_adjugate_eq_inv hw']
      split_ifs with h
      · rfl
      · exact (hP _ _ (bOf_blockTriangular w) hb (fun i j h => xOf_eq_zero z₀ h) i j h).symm
    refine ⟨hmem, ?_⟩
    rw [phiPM_eval_of_mem hmem, ← hz₀y, phiPM_eval_of_mem hz₀Y, gOf_psi, hx, conj_eq hb]
  have hBirr : IsIrreducibleVariety (BP K N) := isIrreducibleVariety_principalVar bPoly_ne_zero
  have hWirr := isIrreducibleVariety_zcl_image hBirr ψ
  have hWfib : zcl (ψ.eval '' BP K N) ⊆ fib (YP P) (phiPM P) y :=
    zcl_subset_of_subset (isZariskiClosed_fib hY.1 _ y) hψ
  obtain ⟨C, hCc, hWC⟩ := exists_isIrredComponent_superset hWirr hWfib
  have h1 := hC C hCc
  have hchi : ∀ w ∈ BP K N, (chiPM (P := P) (gOf z₀) (z₀ none)).eval (ψ.eval w) = w := by
    intro w _
    rw [chi_eval]
    funext o
    rcases o with _ | p | i
    · change (z₀ none)⁻¹ * ψ.eval w none = w none
      rw [psi_none, inv_mul_cancel_left₀ hs₀]
    · change ((gOf z₀)⁻¹ * gOf (ψ.eval w)) p.1.1 p.1.2 = w (some (Sum.inl p))
      rw [gOf_psi, nonsing_inv_mul_cancel_left _ _ hg₀]
      simp [bOf, p.2]
    · change ((gOf z₀)⁻¹ * gOf (ψ.eval w)) i i = w (some (Sum.inr i))
      rw [gOf_psi, nonsing_inv_mul_cancel_left _ _ hg₀]
      simp [bOf]
  have hB : vdim (BP K N) ≤ vdim (zcl (ψ.eval '' BP K N)) :=
    vdim_le_of_subset_image (isZariskiClosed_zcl _) (chiPM (P := P) (gOf z₀) (z₀ none))
      fun w hw => ⟨ψ.eval w, subset_zcl _ ⟨w, hw, rfl⟩, hchi w hw⟩
  rw [BP, vdim_principalVar bPoly_ne_zero] at hB
  have hCB := hB.trans (vdim_mono hWC)
  obtain ⟨c, -, hc⟩ := exists_vdim_eq_nat (IsIrreducibleVariety.nonempty hCc.1)
  obtain ⟨d, -, hd⟩ := exists_vdim_eq_nat (K := K) ⟨y, hy⟩
  rw [hc, hd, hvY] at h1
  rw [hc] at hCB
  rw [hd]
  have h1' : c + d = N * N + Fintype.card {p // P p} := by exact_mod_cast h1
  have hCB' : Fintype.card (UT N) ≤ c := by exact_mod_cast hCB
  exact_mod_cast (by omega : d ≤ N * N + Fintype.card {p // P p} - Fintype.card (UT N))

end Fibre

/-! #### Triangular matrices -/

section Tri

variable {K : Type} [Field K] {N : ℕ}

/-- Strictly upper triangular. -/
def SUpper (Y : Matrix (Fin N) (Fin N) K) : Prop := ∀ i j, j ≤ i → Y i j = 0

theorem triple_apply_eq_zero {a Y c : Matrix (Fin N) (Fin N) K} (ha : a.BlockTriangular id)
    (hc : c.BlockTriangular id) (hY : SUpper Y) {i j : Fin N} (hji : j ≤ i) :
    (a * Y * c) i j = 0 := by
  simp only [mul_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun k _ => ?_
  by_cases hki : k < i
  · rw [ha hki, zero_mul, zero_mul]
  by_cases hlk : l ≤ k
  · rw [hY k l hlk, mul_zero, zero_mul]
  · rw [hc (show j < l by
      simp only [not_lt, not_le] at hki hlk; exact lt_of_le_of_lt (hji.trans hki) hlk), mul_zero]

theorem triple_apply_cover {a Y c : Matrix (Fin N) (Fin N) K} (ha : a.BlockTriangular id)
    (hc : c.BlockTriangular id) (hY : SUpper Y) {i j : Fin N}
    (hcov : ∀ k, i < k → k < j → False) :
    (a * Y * c) i j = a i i * Y i j * c j j := by
  simp only [mul_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with h | h
      · rw [ha h, zero_mul]
      · by_cases hkj : k < j
        · exact (hcov k h hkj).elim
        · rw [hY k j (not_lt.1 hkj), mul_zero]
    · simp
  · intro l _ hlj
    rcases lt_or_gt_of_ne hlj with h | h
    · rw [Finset.sum_eq_zero, zero_mul]
      intro k _
      by_cases hki : k < i
      · rw [ha hki, zero_mul]
      by_cases hlk : l ≤ k
      · rw [hY k l hlk, mul_zero]
      · simp only [not_lt, not_le] at hki hlk
        rcases eq_or_lt_of_le hki with rfl | hik
        · exact (hcov l hlk h).elim
        · exact (hcov k hik (hlk.trans h)).elim
    · rw [hc h, mul_zero]
  · simp

theorem inv_blockTriangular {b : Matrix (Fin N) (Fin N) K} (hb : b.BlockTriangular id)
    (hu : IsUnit b.det) : b⁻¹.BlockTriangular id := by
  let _ := b.invertibleOfIsUnitDet hu
  exact blockTriangular_inv_of_blockTriangular hb

theorem pow_apply_eq_zero {Y : Matrix (Fin N) (Fin N) K} (hY : SUpper Y) :
    ∀ (k : ℕ) (i j : Fin N), j.val < i.val + k → (Y ^ k) i j = 0
  | 0, i, j, h => by
    rw [pow_zero, one_apply_ne]
    intro e; subst e; omega
  | k + 1, i, j, h => by
    rw [pow_succ, mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : l.val < i.val + k
    · rw [pow_apply_eq_zero hY k i l hl, zero_mul]
    · rw [hY l j (Fin.le_def.2 (by omega)), mul_zero]

theorem pow_apply_ne_zero {Y : Matrix (Fin N) (Fin N) K} (hY : SUpper Y)
    (hsup : ∀ (t : Fin N) (h : t.val + 1 < N), Y t ⟨t.val + 1, h⟩ ≠ 0) :
    ∀ (k : ℕ) (hk : k < N), (Y ^ k) ⟨0, by omega⟩ ⟨k, hk⟩ ≠ 0
  | 0, hk => by simp
  | k + 1, hk => by
    rw [pow_succ, mul_apply, Finset.sum_eq_single ⟨k, by omega⟩]
    · exact mul_ne_zero (pow_apply_ne_zero hY hsup k (by omega)) (hsup ⟨k, by omega⟩ hk)
    · intro l _ hl
      rcases lt_or_gt_of_ne hl with h | h
      · rw [pow_apply_eq_zero hY k _ l (by simp only [Fin.lt_def] at h; simpa using h), zero_mul]
      · rw [hY l _ (Fin.le_def.2 (by simp only [Fin.lt_def] at h; simp; omega)), mul_zero]
    · simp

/-- A strictly upper triangular `Y` with `Y^(N-1) = 0` has a zero on the superdiagonal. -/
theorem exists_superdiag_eq_zero {Y : Matrix (Fin N) (Fin N) K} (hN : 1 ≤ N) (hY : SUpper Y)
    (h : Y ^ (N - 1) = 0) : ∃ (t : Fin N) (h : t.val + 1 < N), Y t ⟨t.val + 1, h⟩ = 0 := by
  by_contra hc
  push Not at hc
  exact pow_apply_ne_zero hY hc (N - 1) (by omega) (by rw [h]; rfl)

end Tri

/-! #### Assembly over `Fin N` -/

section FinDim

open Cited.Steinberg

variable {K : Type} [Field K] {N : ℕ}

theorem conj_pow {A M B : Matrix (Fin N) (Fin N) K} (h : B * A = 1) :
    ∀ k : ℕ, (A * M * B) ^ k = A * M ^ k * B
  | 0 => by
    rw [pow_zero, pow_zero, mul_one]
    exact (mul_eq_one_comm.1 h).symm
  | k + 1 => by
    rw [pow_succ, conj_pow h k, pow_succ]
    calc A * M ^ k * B * (A * M * B) = A * M ^ k * (B * A) * M * B := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h, mul_one]; simp only [Matrix.mul_assoc]

/-- **Triangularisation** (Kolchin, `Cited.Steinberg.exists_conj_mem_unipGL`): for `u` with
`u - 1` nilpotent there is `g` with `g⁻¹ u g - 1` strictly upper triangular. -/
theorem exists_triang [IsAlgClosed K] {u : Matrix (Fin N) (Fin N) K} (hu : IsUnit u)
    (hnil : IsNilpotent (u - 1)) :
    ∃ g : GL (Fin N) K, SUpper ((g⁻¹ : GL (Fin N) K).val * u * g.val - 1) := by
  set u' : GL (Fin N) K := hu.unit
  have hu' : IsUnip u' := hnil
  obtain ⟨g, hg⟩ := exists_conj_mem_unipGL (Subgroup.zpowers u') (by
    rintro x ⟨k, rfl⟩; exact isUnip_zpow hu' k)
  refine ⟨g, fun i j hji => ?_⟩
  have h := mem_unipGL.1 (hg u' (Subgroup.mem_zpowers u'))
  simp only [Units.val_mul, u', IsUnit.unit_spec] at h
  rw [Matrix.sub_apply]
  rcases eq_or_lt_of_le hji with rfl | hlt
  · rw [h.2, one_apply_eq, sub_self]
  · rw [h.1 i j hlt, one_apply_ne hlt.ne', sub_zero]

variable {P : Fin N × Fin N → Prop} [DecidablePred P]

/-- `g (1 + Y) g⁻¹ ∈ Φ(Y_P)` for `Y` supported on `P`. -/
theorem conj_mem_image (g : GL (Fin N) K) {Y : Matrix (Fin N) (Fin N) K}
    (hYP : ∀ i j, ¬ P (i, j) → Y i j = 0) :
    matPt (g.val * (1 + Y) * (g⁻¹ : GL (Fin N) K).val) ∈ (phiPM (K := K) P).eval '' YP P := by
  have hd : g.val.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  let z : Option (Pos P) → K := fun o => Option.elim o (g.val.det)⁻¹
    (Sum.elim (fun p => g.val p.1 p.2) (fun q => Y q.1.1 q.1.2))
  have hg : gOf z = g.val := by ext i j; rfl
  have hx : xOf z = Y := by
    ext i j
    simp only [xOf, of_apply]
    split_ifs with h
    · rfl
    · exact (hYP i j h).symm
  have hz : z ∈ YP (K := K) P := by
    rw [mem_YP, hg]; exact mul_inv_cancel₀ hd
  exact ⟨z, hz, by rw [phiPM_eval_of_mem hz, hg, hx, Matrix.coe_units_inv]⟩

theorem conj_eq_self (g : GL (Fin N) K) (u : Matrix (Fin N) (Fin N) K) :
    g.val * (1 + ((g⁻¹ : GL (Fin N) K).val * u * g.val - 1)) * (g⁻¹ : GL (Fin N) K).val = u := by
  have h1 : g.val * (g⁻¹ : GL (Fin N) K).val = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl
  rw [add_sub_cancel]
  calc g.val * ((g⁻¹ : GL (Fin N) K).val * u * g.val) * (g⁻¹ : GL (Fin N) K).val
      = (g.val * (g⁻¹ : GL (Fin N) K).val) * u * (g.val * (g⁻¹ : GL (Fin N) K).val) := by
        simp only [Matrix.mul_assoc]
    _ = u := by rw [h1, one_mul, mul_one]

theorem hP_upper (b Y : Matrix (Fin N) (Fin N) K) (hb : b.BlockTriangular id) (hu : IsUnit b.det)
    (hY : ∀ i j, ¬ (i, j).1 < (i, j).2 → Y i j = 0) :
    ∀ i j, ¬ (i, j).1 < (i, j).2 → (b⁻¹ * Y * b) i j = 0 := fun _ _ h =>
  triple_apply_eq_zero (inv_blockTriangular hb hu) hb (fun i j hji => hY i j (not_lt.2 hji))
    (not_lt.1 h)

/-- The positions above the diagonal except `(t, t+1)`. -/
def Pt (t : Fin N) (p : Fin N × Fin N) : Prop := p.1 < p.2 ∧ ¬ (p.1 = t ∧ p.2.val = t.val + 1)

instance (t : Fin N) : DecidablePred (Pt t) := fun p => by unfold Pt; infer_instance

theorem hP_Pt (t : Fin N) (b Y : Matrix (Fin N) (Fin N) K) (hb : b.BlockTriangular id)
    (hu : IsUnit b.det) (hY : ∀ i j, ¬ Pt t (i, j) → Y i j = 0) :
    ∀ i j, ¬ Pt t (i, j) → (b⁻¹ * Y * b) i j = 0 := by
  have hYs : SUpper Y := fun i j hji => hY i j fun h => (not_lt.2 hji) h.1
  intro i j h
  by_cases hij : i < j
  · have h' : i = t ∧ j.val = t.val + 1 := by
      by_contra hc; exact h ⟨hij, hc⟩
    rw [triple_apply_cover (inv_blockTriangular hb hu) hb hYs (fun k hik hkj => by
      rw [Fin.lt_def] at hik hkj; rw [h'.1] at hik; omega), hY i j h, mul_zero, zero_mul]
  · exact triple_apply_eq_zero (inv_blockTriangular hb hu) hb hYs (not_lt.1 hij)

theorem card_UT : Fintype.card (UT N) = Fintype.card {p : Fin N × Fin N // p.1 < p.2} + N := by
  rw [Fintype.card_sum, Fintype.card_fin]

theorem card_Pt_lt {t : Fin N} (ht : t.val + 1 < N) :
    Fintype.card {p // Pt t p} < Fintype.card {p : Fin N × Fin N // p.1 < p.2} := by
  refine Fintype.card_lt_of_injective_of_notMem (fun q => ⟨q.1, q.2.1⟩)
    (by
      intro a b h
      apply Subtype.ext
      have := congrArg Subtype.val h
      simpa using this) (b := ⟨(t, ⟨t.val + 1, ht⟩), by
      rw [Fin.lt_def]; simp⟩) ?_
  rintro ⟨q, hq⟩
  have := congrArg Subtype.val hq
  simp only at this
  exact q.2.2 ⟨by rw [this], by rw [this]⟩

/-- **`dim 𝒰 ≤ N² - N`** over `Fin N`. -/
theorem vdim_unipVar_fin [IsAlgClosed K] :
    vdim (unipVar (Fin N) K N) ≤ ((N * N - N : ℕ) : WithBot ℕ∞) := by
  have hsub : unipVar (Fin N) K N ⊆
      (phiPM (K := K) (fun p : Fin N × Fin N => p.1 < p.2)).eval '' YP _ := by
    intro x hx
    have hu : IsUnit (toMat x) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (by rw [hx.1]; exact isUnit_one)
    obtain ⟨g, hg⟩ := exists_triang hu ⟨N, hx.2⟩
    have := conj_mem_image (P := fun p : Fin N × Fin N => p.1 < p.2) g
      (Y := (g⁻¹ : GL (Fin N) K).val * toMat x * g.val - 1) (fun i j h => hg i j (not_lt.1 h))
    rwa [conj_eq_self, matPt_toMat] at this
  refine (vdim_mono hsub).trans ?_
  rw [← vdim_zcl]
  refine (vdim_zcl_phi_le hP_upper).trans ?_
  rw [card_UT]
  exact_mod_cast (by omega : N * N + Fintype.card {p : Fin N × Fin N // p.1 < p.2} -
    (Fintype.card {p : Fin N × Fin N // p.1 < p.2} + N) ≤ N * N - N)

/-- **`dim 𝒰^nr ≤ N² - N - 1`** over `Fin N`. -/
theorem vdim_unipVar_pred_fin [IsAlgClosed K] (hN : 1 ≤ N) :
    vdim (unipVar (Fin N) K (N - 1)) ≤ ((N * N - N - 1 : ℕ) : WithBot ℕ∞) := by
  classical
  have hsub : unipVar (Fin N) K (N - 1) ⊆ ⋃ t ∈ Finset.univ.filter (fun t : Fin N => t.val + 1 < N),
      zcl ((phiPM (K := K) (Pt t)).eval '' YP _) := by
    intro x hx
    have hu : IsUnit (toMat x) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (by rw [hx.1]; exact isUnit_one)
    obtain ⟨g, hg⟩ := exists_triang hu ⟨N - 1, hx.2⟩
    set Y := (g⁻¹ : GL (Fin N) K).val * toMat x * g.val - 1 with hYdef
    have hY' : Y = (g⁻¹ : GL (Fin N) K).val * (toMat x - 1) * g.val := by
      have h1 : (g⁻¹ : GL (Fin N) K).val * g.val = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
      rw [hYdef, Matrix.mul_sub, Matrix.sub_mul, mul_one, h1]
    have hpow : Y ^ (N - 1) = 0 := by
      have h1 : g.val * (g⁻¹ : GL (Fin N) K).val = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl
      rw [hY', conj_pow h1, hx.2, Matrix.mul_zero, Matrix.zero_mul]
    obtain ⟨t, ht, hYt⟩ := exists_superdiag_eq_zero hN hg hpow
    have hmem := conj_mem_image (P := Pt t) g (Y := Y) (fun i j h => by
      by_cases hij : i < j
      · have h' : i = t ∧ j.val = t.val + 1 := by
          by_contra hc; exact h ⟨hij, hc⟩
        have hj : j = ⟨t.val + 1, ht⟩ := Fin.ext h'.2
        rw [h'.1, hj]; exact hYt
      · exact hg i j (not_lt.1 hij))
    rw [hYdef, conj_eq_self, matPt_toMat] at hmem
    exact Set.mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩) (subset_zcl _ hmem)
  refine (vdim_mono hsub).trans (vdim_biUnion_le _ (fun _ _ => isZariskiClosed_zcl _) ?_)
  intro t ht
  have ht' := (Finset.mem_filter.1 ht).2
  refine (vdim_zcl_phi_le (hP_Pt t)).trans ?_
  rw [card_UT]
  have := card_Pt_lt ht'
  exact_mod_cast (by omega : N * N + Fintype.card {p // Pt t p} -
    (Fintype.card {p : Fin N × Fin N // p.1 < p.2} + N) ≤ N * N - N - 1)

end FinDim

end G2Aux

/-! ### G2: dimensions of `𝒰` and `𝒰^nr` -/

section UnipDim

open G2Aux

variable {n : Type} [Fintype n] [DecidableEq n] {K : Type} [Field K] [IsAlgClosed K]

theorem vdim_unipVar_le_fin (m : ℕ) :
    vdim (unipVar n K m) ≤ vdim (unipVar (Fin (Fintype.card n)) K m) := by
  set e := Fintype.equivFin n
  refine vdim_le_of_subset_image (isZariskiClosed_unipVar m)
    (fun p => X (e p.1, e p.2) : PolyMap K (Fin (Fintype.card n) × Fin (Fintype.card n)) (n × n))
    fun x hx => ⟨fun q => x (e.symm q.1, e.symm q.2), ?_, ?_⟩
  · have ht : toMat (fun q : Fin (Fintype.card n) × Fin (Fintype.card n) =>
        x (e.symm q.1, e.symm q.2)) = reindexAlgEquiv K K e (toMat x) := by
      ext i j; rfl
    refine ⟨?_, ?_⟩
    · rw [ht, coe_reindexAlgEquiv, det_reindex_self]; exact hx.1
    · rw [ht, ← map_one (reindexAlgEquiv K K e), ← map_sub, ← map_pow, hx.2, map_zero]
  · funext p
    simp [PolyMap.eval]

/-- **G2, `𝒰`: dimension.** `dim {g ∈ SL_N : (g - 1)^N = 0} ≤ δ - N + 1 = N² - N`. -/
theorem vdim_unipVar_le :
    vdim (unipVar n K (Fintype.card n)) ≤ ((slDim n + 1 - Fintype.card n : ℕ) : WithBot ℕ∞) := by
  refine (vdim_unipVar_le_fin _).trans (vdim_unipVar_fin.trans ?_)
  have : Fintype.card n * Fintype.card n - Fintype.card n ≤ slDim n + 1 - Fintype.card n := by
    unfold slDim
    rcases Nat.eq_zero_or_pos (Fintype.card n) with h | h
    · simp [h]
    · have : 1 ≤ Fintype.card n ^ 2 := Nat.one_le_pow _ _ h
      rw [sq]; omega
  exact_mod_cast this

/-- **G2, `𝒰^nr`: dimension.** `dim {g ∈ SL_N : (g - 1)^(N-1) = 0} ≤ δ - N = N² - N - 1`. -/
theorem vdim_unipVar_pred_le (hn : 1 ≤ Fintype.card n) :
    vdim (unipVar n K (Fintype.card n - 1)) ≤ ((slDim n - Fintype.card n : ℕ) : WithBot ℕ∞) := by
  refine (vdim_unipVar_le_fin _).trans ((vdim_unipVar_pred_fin hn).trans ?_)
  have : Fintype.card n * Fintype.card n - Fintype.card n - 1 ≤ slDim n - Fintype.card n := by
    unfold slDim; rw [sq]; omega
  exact_mod_cast this

end UnipDim

/-! ### Linear algebra of a regular nilpotent matrix -/

namespace G2Aux

section Cyclic

variable {n : Type} [Fintype n] [DecidableEq n] {K : Type} [Field K]

/-- For `Y^N = 0` and `Y^(N-1) v ≠ 0`, the vectors `Y^k v` (`k < N`) are linearly independent. -/
theorem linIndep_iter {Y : Matrix n n K} {v : n → K} (hY : Y ^ Fintype.card n = 0)
    (hv : (Y ^ (Fintype.card n - 1)) *ᵥ v ≠ 0) :
    LinearIndependent K (fun k : Fin (Fintype.card n) => (Y ^ (k : ℕ)) *ᵥ v) := by
  classical
  set N := Fintype.card n
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  have hS : (Finset.univ.filter fun k => c k ≠ 0).Nonempty := by
    obtain ⟨k, hk⟩ := hne; exact ⟨k, by simpa using hk⟩
  set k₀ := (Finset.univ.filter fun k => c k ≠ 0).min' hS
  have hk₀ : c k₀ ≠ 0 := by
    have := Finset.min'_mem _ hS; simpa using this
  have hmin : ∀ k, k < k₀ → c k = 0 := by
    intro k hk; by_contra h
    exact absurd (Finset.min'_le _ k (by simpa using h)) (not_le.2 hk)
  have h := congrArg (fun w => (Y ^ (N - 1 - (k₀ : ℕ))) *ᵥ w) hc
  simp only [mulVec_sum, mulVec_smul, mulVec_mulVec, ← pow_add, mulVec_zero] at h
  rw [Finset.sum_eq_single k₀] at h
  · have he : N - 1 - (k₀ : ℕ) + k₀ = N - 1 := by have := k₀.2; omega
    rw [he] at h
    exact hk₀ ((smul_eq_zero.1 h).resolve_right hv)
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h' | h'
    · rw [hmin k h', zero_smul]
    · rw [pow_eq_zero_of_le (by rw [Fin.lt_def] at h'; have := k.2; omega) hY, zero_mulVec,
        smul_zero]
  · simp

theorem exists_cyclic {Y : Matrix n n K} (hreg : Y ^ (Fintype.card n - 1) ≠ 0) :
    ∃ v : n → K, (Y ^ (Fintype.card n - 1)) *ᵥ v ≠ 0 := by
  by_contra h
  push Not at h
  exact hreg (ext_of_mulVec_single fun i => by rw [h, zero_mulVec])

theorem span_iter_eq_top {Y : Matrix n n K} {v : n → K} (hY : Y ^ Fintype.card n = 0)
    (hv : (Y ^ (Fintype.card n - 1)) *ᵥ v ≠ 0) :
    Submodule.span K (Set.range fun k : Fin (Fintype.card n) => (Y ^ (k : ℕ)) *ᵥ v) = ⊤ :=
  (linIndep_iter hY hv).span_eq_top_of_card_eq_finrank' (by simp)

/-- **The commutant of a regular nilpotent `Y` is `K[Y]`.** -/
theorem mem_span_pow_of_commute {Y M : Matrix n n K} (hY : Y ^ Fintype.card n = 0)
    (hreg : Y ^ (Fintype.card n - 1) ≠ 0) (hM : M * Y = Y * M) :
    M ∈ Submodule.span K (Set.range fun k : Fin (Fintype.card n) => Y ^ (k : ℕ)) := by
  obtain ⟨v, hv⟩ := exists_cyclic hreg
  have htop := span_iter_eq_top hY hv
  have hMv : M *ᵥ v ∈ Submodule.span K
      (Set.range fun k : Fin (Fintype.card n) => (Y ^ (k : ℕ)) *ᵥ v) := by rw [htop]; trivial
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hMv
  set p := ∑ k, a k • Y ^ (k : ℕ)
  have hpv : p *ᵥ v = M *ᵥ v := by
    rw [← ha]; simp only [p, sum_mulVec, smul_mulVec]
  have hcM : ∀ j : ℕ, M * Y ^ j = Y ^ j * M := fun j => ((Commute.pow_right hM j))
  have hcp : ∀ j : ℕ, p * Y ^ j = Y ^ j * p := fun j => by
    simp only [p, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← pow_add,
      add_comm]
  have hz : ∀ w, (M - p) *ᵥ w = 0 := by
    intro w
    have hw : w ∈ Submodule.span K
        (Set.range fun k : Fin (Fintype.card n) => (Y ^ (k : ℕ)) *ᵥ v) := by rw [htop]; trivial
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      rw [mulVec_mulVec, Matrix.sub_mul, hcM, hcp, ← Matrix.mul_sub, ← mulVec_mulVec, sub_mulVec,
        hpv, sub_self, mulVec_zero]
    | zero => exact mulVec_zero _
    | add x y _ _ hx hy => rw [mulVec_add, hx, hy, add_zero]
    | smul c x _ hx => rw [mulVec_smul, hx, smul_zero]
  have : M = p := sub_eq_zero.1 (ext_of_mulVec_single fun i => by rw [hz, zero_mulVec])
  rw [this]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

end Cyclic

end G2Aux

/-! ### Centralisers `C(x⃗) = {g ∈ SL_N : g x_i = x_i g}` -/

section Cent

variable {n : Type} [Fintype n] [DecidableEq n] {K : Type} [Field K] {ι : Type}

theorem toMat_add' (x y : n × n → K) : toMat (x + y) = toMat x + toMat y := by ext; rfl

theorem toMat_smul' (c : K) (x : n × n → K) : toMat (c • x) = c • toMat x := by ext; rfl

theorem toMat_zero' : toMat (0 : n × n → K) = 0 := by ext; rfl

/-- The commutant `{x : x x_i = x_i x ∀ i}`, a linear subspace. -/
def commLin (xs : ι → Matrix n n K) : Submodule K (n × n → K) where
  carrier := {x | ∀ k, toMat x * xs k = xs k * toMat x}
  add_mem' {a b} ha hb k := by rw [toMat_add', Matrix.add_mul, Matrix.mul_add, ha k, hb k]
  zero_mem' k := by rw [toMat_zero', Matrix.zero_mul, Matrix.mul_zero]
  smul_mem' c x hx k := by rw [toMat_smul', Matrix.smul_mul, Matrix.mul_smul, hx k]

variable (n K) in
/-- **The centraliser variety** `C(x⃗) = {g ∈ SL_N : g x_i = x_i g for all i}`. -/
def centVar (xs : ι → Matrix n n K) : Set (n × n → K) :=
  {x | (toMat x).det = 1 ∧ ∀ k, toMat x * xs k = xs k * toMat x}

theorem centVar_eq (xs : ι → Matrix n n K) :
    centVar n K xs = SLvar n K ∩
      ((AffineSubspace.mk' (0 : n × n → K) (commLin xs) : AffineSubspace K _) :
        Set (n × n → K)) := by
  ext x
  simp only [centVar, Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe,
    AffineSubspace.mem_mk', vsub_eq_sub, sub_zero, mem_SLvar_iff]
  rfl

theorem centVar_subset_SLvar (xs : ι → Matrix n n K) : centVar n K xs ⊆ SLvar n K :=
  fun _ hx => hx.1

theorem isZariskiClosed_centVar [Fintype ι] (xs : ι → Matrix n n K) :
    IsZariskiClosed (centVar n K xs) := by
  rw [centVar_eq]
  exact isZariskiClosed_inter isZariskiClosed_SLvar (isZariskiClosed_affineSubspace _)

/-- **G2, `C(x⃗)`: degree.** `deg C(x⃗) ≤ N` (a linear section of `SL_N`). -/
theorem varietyDegree_centVar_le [IsAlgClosed K] (hn : 1 ≤ Fintype.card n)
    (xs : ι → Matrix n n K) : varietyDegree (centVar n K xs) ≤ Fintype.card n := by
  rw [centVar_eq]
  exact (varietyDegree_inter_affineSubspace_le isZariskiClosed_SLvar _).trans
    (BDH21.TorusBoundAux.varietyDegree_SLvar_le hn)

theorem varietyDegree_centVar_le_Dstar [IsAlgClosed K] (hn : 1 ≤ Fintype.card n)
    (xs : ι → Matrix n n K) : varietyDegree (centVar n K xs) ≤ Dstar (Fintype.card n) :=
  (varietyDegree_centVar_le hn xs).trans (by
    have := le_Dstar_of_le (m := 1) hn hn
    simp only [max_self, one_pow, mul_one] at this
    exact_mod_cast this)

end Cent

section CentReg

open G2Aux

variable {n : Type} [Fintype n] [DecidableEq n] {K : Type} [Field K] [IsAlgClosed K]

theorem vdim_le_pred_of_lt {a b : WithBot ℕ∞} {m : ℕ} (h : a < b) (hb : b ≤ (m : WithBot ℕ∞)) :
    a ≤ ((m - 1 : ℕ) : WithBot ℕ∞) := by
  rcases a with _ | a
  · exact bot_le
  rcases b with _ | b
  · exact absurd h (not_lt.2 bot_le)
  have h' : a < b := WithBot.coe_lt_coe.1 h
  have hb' : b ≤ (m : ℕ∞) := WithBot.coe_le_coe.1 hb
  have : a + 1 ≤ (m : ℕ∞) := (Order.add_one_le_of_lt h').trans hb'
  have ha : a ≠ ⊤ := ne_top_of_lt (h'.trans_le hb' |>.trans_le le_top) |> fun _ =>
    ne_top_of_le_ne_top (ENat.natCast_ne_top m) (le_trans le_self_add this)
  lift a to ℕ using ha
  have : a + 1 ≤ m := by exact_mod_cast this
  exact WithBot.coe_le_coe.2 (by exact_mod_cast (by omega : a ≤ m - 1))

/-- **G2, `C(u)` for `u` regular unipotent: dimension `N - 1`.** Here `u` regular unipotent means
`(u - 1)^N = 0` and `(u - 1)^(N-1) ≠ 0`; `C(u) = SL_N ∩ K[u]`. -/
theorem vdim_centVar_regUnip (hn : 1 ≤ Fintype.card n) {u : Matrix n n K}
    (hu : (u - 1) ^ Fintype.card n = 0) (hreg : (u - 1) ^ (Fintype.card n - 1) ≠ 0) :
    vdim (centVar n K (fun _ : Unit => u)) = ((Fintype.card n - 1 : ℕ) : WithBot ℕ∞) := by
  classical
  have : Nonempty n := Fintype.card_pos_iff.1 hn
  set N := Fintype.card n with hN
  set Y := u - 1 with hYdef
  have hcY : ∀ M : Matrix n n K, M * u = u * M ↔ M * Y = Y * M := fun M => by
    rw [hYdef, Matrix.mul_sub, Matrix.sub_mul, mul_one, one_mul, sub_left_inj]
  refine le_antisymm ?_ ?_
  · -- upper bound: `C(u) ⊆ K[Y] ∩ SL_N ⊊ K[Y]`
    set S := Submodule.span K (Set.range fun k : Fin N => matPt (Y ^ (k : ℕ)))
    set A := AffineSubspace.mk' (0 : n × n → K) S
    have hmemA : ∀ x, x ∈ A ↔ x ∈ S := fun x => by
      rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_zero]
    have hsub : centVar n K (fun _ : Unit => u) ⊆ (A : Set (n × n → K)) ∩ SLvar n K := by
      intro x hx
      refine ⟨(hmemA x).2 ?_, hx.1⟩
      have hm := G2Aux.mem_span_pow_of_commute hu hreg ((hcY _).1 (hx.2 ()))
      have := Submodule.mem_map_of_mem (f := (matPtLin : Matrix n n K →ₗ[K] _)) hm
      rw [Submodule.map_span, ← Set.range_comp] at this
      exact this
    have hAne : (A : Set (n × n → K)).Nonempty := ⟨0, (hmemA 0).2 S.zero_mem⟩
    have hAirr := isIrreducibleVariety_affineSubspace A hAne
    have hAcl := isZariskiClosed_affineSubspace A
    have hss : (A : Set (n × n → K)) ∩ SLvar n K ≠ A := by
      intro h
      have h0 : (0 : n × n → K) ∈ (A : Set (n × n → K)) ∩ SLvar n K := by
        rw [h]; exact (hmemA 0).2 S.zero_mem
      have h1 := h0.2
      rw [mem_SLvar_iff, toMat_zero', det_zero] at h1
      exact zero_ne_one h1
    have hlt := vdim_lt_of_ssubset hAirr (isZariskiClosed_inter hAcl isZariskiClosed_SLvar)
      Set.inter_subset_left hss
    have hA : vdim (A : Set (n × n → K)) ≤ (N : WithBot ℕ∞) := by
      rw [vdim_affineSubspace A hAne, AffineSubspace.direction_mk']
      have := finrank_span_le_card (R := K) (Set.range fun k : Fin N => matPt (Y ^ (k : ℕ)))
      have h2 : (Set.range fun k : Fin N => matPt (Y ^ (k : ℕ))).toFinset.card ≤ N := by
        rw [Set.toFinset_range]
        exact Finset.card_image_le.trans (by simp [N])
      exact_mod_cast this.trans h2
    exact (vdim_mono hsub).trans (vdim_le_pred_of_lt hlt hA)
  · -- lower bound: `1 + span{Y, …, Y^(N-1)} ⊆ C(u)`
    obtain ⟨v, hv⟩ := exists_cyclic hreg
    have hli := linIndep_iter hu hv
    let f : Fin (N - 1) → Fin N := fun k => ⟨k + 1, by have := k.2; omega⟩
    have hf : Function.Injective f := fun a b h => Fin.ext (by
      have := congrArg Fin.val h; simp only [f] at this; omega)
    have hli' := hli.comp f hf
    let L : Matrix n n K →ₗ[K] (n → K) :=
      { toFun := fun M => M *ᵥ v
        map_add' := fun _ _ => add_mulVec _ _ _
        map_smul' := fun _ _ => smul_mulVec _ _ _ }
    have hliM : LinearIndependent K (fun k : Fin (N - 1) => Y ^ ((k : ℕ) + 1)) :=
      LinearIndependent.of_comp L (by simpa [L, f, Function.comp_def] using hli')
    have hliP : LinearIndependent K (fun k : Fin (N - 1) => matPt (Y ^ ((k : ℕ) + 1))) :=
      hliM.map' matPtLin (LinearMap.ker_eq_bot.2 matPt_injective)
    set S' := Submodule.span K (Set.range fun k : Fin (N - 1) => matPt (Y ^ ((k : ℕ) + 1)))
    set A' := AffineSubspace.mk' (matPt (1 : Matrix n n K)) S'
    have hA'ne : (A' : Set (n × n → K)).Nonempty := ⟨_, AffineSubspace.self_mem_mk' _ _⟩
    have hsub : (A' : Set (n × n → K)) ⊆ centVar n K (fun _ : Unit => u) := by
      intro x hx
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at hx
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hx
      set W := ∑ k : Fin (N - 1), c k • Y ^ (k : ℕ)
      have hx' : toMat x = 1 + Y * W := by
        have : x = matPt 1 + matPt (Y * W) := by
          rw [← sub_eq_iff_eq_add', ← hc]
          change _ = matPtLin (Y * W)
          simp only [W, Matrix.mul_sum, Matrix.mul_smul, ← pow_succ', map_sum, map_smul]
          rfl
        rw [this]; rfl
      have hWY : Commute Y W := by
        refine Commute.sum_right _ _ _ fun k _ =>
          (Commute.pow_right (Commute.refl Y) _).smul_right _
      refine ⟨?_, fun _ => ?_⟩
      · rw [hx']
        refine Matrix.det_one_add_of_isNilpotent ⟨N, ?_⟩
        rw [hWY.mul_pow, hu, Matrix.zero_mul]
      · rw [hcY, hx', Matrix.add_mul, Matrix.mul_add, one_mul, mul_one, Matrix.mul_assoc,
          ← hWY.eq, ← Matrix.mul_assoc]
    have h1 := vdim_mono hsub
    rw [vdim_affineSubspace A' hA'ne, AffineSubspace.direction_mk', finrank_span_eq_card hliP,
      Fintype.card_fin] at h1
    exact h1

end CentReg

/-! ### `V = {1 + t E_ij}` -/

section Line

open G2Aux

variable {n : Type} [Fintype n] [DecidableEq n] {K : Type} [Field K]

variable (n K) in
/-- **`V = {x(t) = 1 + t E_ij : t ∈ K}`** (`j = N`). -/
def lineVar (i j : n) : Set (n × n → K) := {x | ∃ t : K, toMat x = 1 + single i j t}

/-- `V` as an affine subspace: `1 + K · E_ij`. -/
def lineAff (i j : n) : AffineSubspace K (n × n → K) :=
  AffineSubspace.mk' (matPt (1 : Matrix n n K)) (K ∙ matPt (single i j (1 : K)))

theorem lineVar_eq (i j : n) : lineVar n K i j = (lineAff (K := K) i j : Set (n × n → K)) := by
  ext x
  simp only [lineVar, lineAff, Set.mem_ofPred_eq, SetLike.mem_coe, AffineSubspace.mem_mk',
    vsub_eq_sub, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [← matPt_toMat x, ht]
    funext p
    simp [matPt, Matrix.single_apply]
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have : x = matPt 1 + t • matPt (single i j (1 : K)) := by rw [ht]; abel
    rw [this]
    ext a b
    simp [toMat, matPt, Matrix.single_apply]

theorem lineVar_subset_SLvar {i j : n} (hij : i ≠ j) : lineVar n K i j ⊆ SLvar n K := by
  rintro x ⟨t, ht⟩
  rw [mem_SLvar_iff, ht, ← xEl_coe hij t]
  exact (xEl hij t).2

theorem isZariskiClosed_lineVar (i j : n) : IsZariskiClosed (lineVar n K i j) := by
  rw [lineVar_eq]; exact isZariskiClosed_affineSubspace _

theorem lineVar_nonempty (i j : n) : (lineAff (K := K) i j : Set (n × n → K)).Nonempty :=
  ⟨_, AffineSubspace.self_mem_mk' _ _⟩

variable [IsAlgClosed K]

/-- **G2, `V`: dimension.** `dim V = 1`. -/
theorem vdim_lineVar (i j : n) : vdim (lineVar n K i j) = 1 := by
  rw [lineVar_eq, vdim_affineSubspace _ (lineVar_nonempty i j), lineAff,
    AffineSubspace.direction_mk', finrank_span_singleton]
  · rfl
  · intro h
    have := congrFun h (i, j)
    simp [matPt] at this

/-- **G2, `V`: degree.** `deg V = 1`. -/
theorem varietyDegree_lineVar (i j : n) : varietyDegree (lineVar n K i j) = 1 := by
  rw [lineVar_eq]; exact varietyDegree_affineSubspace _ (lineVar_nonempty i j)

theorem isIrreducibleVariety_lineVar (i j : n) : IsIrreducibleVariety (lineVar n K i j) := by
  rw [lineVar_eq]; exact isIrreducibleVariety_affineSubspace _ (lineVar_nonempty i j)

end Line

/-! ### `Ω^c = {τ = 0}`, `τ(g) = g_ji (g⁻¹)_ji` -/

section OmegaC

open G2Aux

variable {n : Type} [Fintype n] [DecidableEq n] {K : Type} [Field K]

variable (n K) in
/-- **`Ω^c = {g ∈ SL_N : τ(g) = g_ji (g⁻¹)_ji = 0}`** (`tau i j` of `SL2Sub`; on `SL_N`,
`g⁻¹ = adj g`). -/
def omegaCVar (i j : n) : Set (n × n → K) :=
  {x | (toMat x).det = 1 ∧ toMat x j i * (toMat x).adjugate j i = 0}

theorem matPt_mem_omegaCVar_iff (i j : n) (g : Matrix.SpecialLinearGroup n K) :
    matPt (g : Matrix n n K) ∈ omegaCVar n K i j ↔ tau i j g = 0 := by
  simp only [omegaCVar, Set.mem_ofPred_eq, toMat_matPt, g.2, true_and, tau,
    Matrix.SpecialLinearGroup.coe_inv]

theorem omegaCVar_subset_SLvar (i j : n) : omegaCVar n K i j ⊆ SLvar n K := fun _ hx => hx.1

/-- `τ` as a polynomial on `𝔸^(N²)`. -/
noncomputable def tauPoly (i j : n) : MvPolynomial (n × n) K :=
  X (j, i) * (Xmat : Matrix n n (MvPolynomial (n × n) K)).adjugate j i

theorem omegaCVar_eq (i j : n) : omegaCVar n K i j = SLvar n K ∩ zeroSet (tauPoly i j) := by
  ext x
  simp only [omegaCVar, tauPoly, Set.mem_ofPred_eq, Set.mem_inter_iff, zeroSet, map_mul, eval_X,
    mem_SLvar_iff, eval_entry]
  rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply, Xmat_map]
  rfl

theorem isZariskiClosed_omegaCVar (i j : n) : IsZariskiClosed (omegaCVar n K i j) := by
  rw [omegaCVar_eq]; exact isZariskiClosed_inter isZariskiClosed_SLvar (isZariskiClosed_zeroSet _)

theorem totalDegree_tauPoly_le (i j : n) : (tauPoly (K := K) i j).totalDegree ≤ Fintype.card n := by
  have hn : 1 ≤ Fintype.card n := Fintype.card_pos_iff.2 ⟨i⟩
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X]
  have := ClosedImageAux.totalDegree_adjugate_le (k := K) (n := n) j i
  omega

variable [IsAlgClosed K]

/-- **G2, `Ω^c`: degree.** `deg Ω^c ≤ N²`. -/
theorem varietyDegree_omegaCVar_le (i j : n) :
    varietyDegree (omegaCVar n K i j) ≤ Fintype.card n * Fintype.card n := by
  have hn : 1 ≤ Fintype.card n := Fintype.card_pos_iff.2 ⟨i⟩
  rw [omegaCVar_eq]
  refine (hypThm K (n × n) _ _ isZariskiClosed_SLvar).trans ?_
  have h1 := BDH21.TorusBoundAux.varietyDegree_SLvar_le (L := K) hn
  have h2 : (max 1 (tauPoly (K := K) i j).totalDegree : ℕ) ≤ Fintype.card n :=
    max_le hn (totalDegree_tauPoly_le i j)
  calc varietyDegree (SLvar n K) * ((max 1 (tauPoly (K := K) i j).totalDegree : ℕ) : ℕ∞)
      ≤ (Fintype.card n : ℕ∞) * (Fintype.card n : ℕ∞) := by gcongr
    _ = _ := by norm_cast

theorem varietyDegree_omegaCVar_le_Dstar (i j : n) :
    varietyDegree (omegaCVar n K i j) ≤ Dstar (Fintype.card n) := by
  have hn : 1 ≤ Fintype.card n := Fintype.card_pos_iff.2 ⟨i⟩
  refine (varietyDegree_omegaCVar_le i j).trans ?_
  have := le_Dstar_of_le hn le_rfl
  have h2 : Fintype.card n * Fintype.card n ≤
      Fintype.card n * (max 1 (Fintype.card n)) ^ (Fintype.card n * Fintype.card n) := by
    gcongr
    rw [max_eq_right hn]
    exact Nat.le_self_pow (by positivity) _
  exact_mod_cast h2.trans this

/-- **G2, `Ω^c`: dimension.** For `i ≠ j`, `dim Ω^c ≤ δ - 1`. -/
theorem vdim_omegaCVar_le {i j : n} (hij : i ≠ j) :
    vdim (omegaCVar n K i j) ≤ ((slDim n - 1 : ℕ) : WithBot ℕ∞) := by
  obtain ⟨hirr, hdim⟩ := sLIrredDimThm K n
  have hji : j ≠ i := hij.symm
  set g := xEl hji (1 : K)
  have hg : g⁻¹ = xEl hji (-1 : K) := by
    refine inv_eq_of_mul_eq_one_right (Subtype.ext ?_)
    rw [Matrix.SpecialLinearGroup.coe_mul, xEl_coe, xEl_coe, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add]
    have h0 : single j i (1 : K) * single j i (-1) = 0 :=
      Matrix.single_mul_single_of_ne 1 j i j hij (-1)
    rw [h0]
    simp only [mul_one, one_mul, add_zero]
    rw [add_assoc, ← Matrix.single_add, neg_add_cancel, Matrix.single_zero, add_zero]
    rfl
  have htau : tau i j g ≠ 0 := by
    simp only [tau, hg, xEl_coe, g]
    simp [hji]
  have hne : omegaCVar n K i j ≠ SLvar n K := by
    intro h
    have : matPt (g : Matrix n n K) ∈ omegaCVar n K i j := by rw [h]; exact g.2
    exact htau ((matPt_mem_omegaCVar_iff i j g).1 this)
  have hlt := vdim_lt_of_ssubset hirr (isZariskiClosed_omegaCVar i j)
    (omegaCVar_subset_SLvar i j) hne
  exact vdim_le_pred_of_lt hlt hdim.le

end OmegaC

/-! ### Orbit closures `O(x⃗) = closure {(g x_i g⁻¹)_i : g ∈ SL_N} ⊆ SL_N^k` -/

section Orbit

open G2Aux

variable {n : Type} [Fintype n] [DecidableEq n] {K : Type} [Field K] {k : ℕ}

/-- `g x adj(g)` as a matrix of polynomials. -/
noncomputable def omMat (x : Matrix n n K) : Matrix n n (MvPolynomial (n × n) K) :=
  (Xmat : Matrix n n (MvPolynomial (n × n) K)) * Cmat x * Xmat.adjugate

/-- `ω(g) = (g x_i adj(g))_i`; on `SL_N` this is `(g x_i g⁻¹)_i`. -/
noncomputable def orbitPM (xs : Fin k → Matrix n n K) : PolyMap K (n × n) (Fin k × (n × n)) :=
  fun q => omMat (xs q.1) q.2.1 q.2.2

variable (n K) in
/-- **The orbit closure** `O(x⃗) = closure ω(SL_N)`, a subset of `SL_N^k` (coordinates
`Fin k × (n × n)`, as in `powSet`). -/
def orbitVar (xs : Fin k → Matrix n n K) : Set (Fin k × (n × n) → K) :=
  zcl ((orbitPM xs).eval '' SLvar n K)

theorem orbitPM_eval (xs : Fin k → Matrix n n K) (x : n × n → K) (q : Fin k × (n × n)) :
    (orbitPM xs).eval x q = (toMat x * xs q.1 * (toMat x).adjugate) q.2.1 q.2.2 := by
  change eval x (omMat (xs q.1) q.2.1 q.2.2) = _
  rw [eval_entry, omMat, Matrix.map_mul, Matrix.map_mul, Xmat_map, Cmat_map,
    ← RingHom.mapMatrix_apply (eval x) Xmat.adjugate, RingHom.map_adjugate,
    RingHom.mapMatrix_apply, Xmat_map]

theorem adjugate_eq_inv_of_mem {x : n × n → K} (hx : x ∈ SLvar n K) :
    (toMat x).adjugate = (toMat x)⁻¹ := by
  rw [Matrix.inv_def, (mem_SLvar_iff x).1 hx, Ring.inverse_one, one_smul]

theorem orbitPM_eval_of_mem (xs : Fin k → Matrix n n K) {x : n × n → K} (hx : x ∈ SLvar n K)
    (q : Fin k × (n × n)) :
    (orbitPM xs).eval x q = (toMat x * xs q.1 * (toMat x)⁻¹) q.2.1 q.2.2 := by
  rw [orbitPM_eval, adjugate_eq_inv_of_mem hx]

theorem isZariskiClosed_orbitVar (xs : Fin k → Matrix n n K) : IsZariskiClosed (orbitVar n K xs) :=
  isZariskiClosed_zcl _

/-- `O(x⃗) ⊆ SL_N^k` when all `x_i ∈ SL_N`. -/
theorem orbitVar_subset_powSet (xs : Fin k → Matrix n n K) (hxs : ∀ i, (xs i).det = 1) :
    orbitVar n K xs ⊆ powSet k (SLvar n K) := by
  refine zcl_subset_of_subset (isZariskiClosed_powSet isZariskiClosed_SLvar k) ?_
  rintro _ ⟨x, hx, rfl⟩ i
  rw [mem_SLvar_iff]
  have : toMat (fun j => (orbitPM xs).eval x (i, j)) = toMat x * xs i * (toMat x)⁻¹ := by
    ext a b; exact orbitPM_eval_of_mem xs hx (i, (a, b))
  rw [this, det_mul, det_mul, hxs i, mul_one, ← det_mul, mul_nonsing_inv _ (by
    rw [(mem_SLvar_iff x).1 hx]; exact isUnit_one), det_one]

theorem mdeg_orbitPM_le (xs : Fin k → Matrix n n K) : (orbitPM xs).mdeg ≤ Fintype.card n := by
  refine Finset.sup_le fun q _ => ?_
  have hadj : DegLe (Xmat : Matrix n n (MvPolynomial (n × n) K)).adjugate (Fintype.card n - 1) :=
    fun a b => ClosedImageAux.totalDegree_adjugate_le a b
  have hdeg := ((degLe_Xmat.mul (degLe_Cmat (xs q.1) 0)).mul hadj) q.2.1 q.2.2
  change (omMat (xs q.1) q.2.1 q.2.2).totalDegree ≤ _
  have hn : 1 ≤ Fintype.card n := Fintype.card_pos_iff.2 ⟨q.2.1⟩
  exact hdeg.trans (by omega)

variable [IsAlgClosed K]

theorem vdim_orbitVar_le (xs : Fin k → Matrix n n K) :
    vdim (orbitVar n K xs) ≤ (slDim n : WithBot ℕ∞) :=
  (vdim_zcl_image_le' isZariskiClosed_SLvar _).trans (sLIrredDimThm K n).2.le

/-- **G2, orbit closures: degree.** `deg O(x⃗) ≤ N^(δ+1)` (`DegreeImageThm`, `mdeg ω ≤ N`). -/
theorem varietyDegree_orbitVar_le (hn : 1 ≤ Fintype.card n) (xs : Fin k → Matrix n n K) :
    varietyDegree (orbitVar n K xs) ≤ Fintype.card n ^ (slDim n + 1) := by
  have hImg : DegreeImageThm := degreeImageThm_of_hyp hypThm
  refine (hImg K _ _ (SLvar n K) (orbitPM xs) isZariskiClosed_SLvar (slDim n)
    (vdim_orbitVar_le xs)).trans ?_
  have h1 := BDH21.TorusBoundAux.varietyDegree_SLvar_le (L := K) hn
  have h2 : (max 1 (orbitPM xs).mdeg : ℕ) ≤ Fintype.card n := max_le hn (mdeg_orbitPM_le xs)
  calc varietyDegree (SLvar n K) * ((max 1 (orbitPM xs).mdeg : ℕ) : ℕ∞) ^ slDim n
      ≤ (Fintype.card n : ℕ∞) * (Fintype.card n : ℕ∞) ^ slDim n := by gcongr
    _ = _ := by norm_cast; ring

/-- **G2, orbit closures: dimension.** `dim C(x⃗) + dim O(x⃗) = δ` (generic fibre theorem; the
fibres of `ω` are the cosets `g C(x⃗)`). -/
theorem vdim_centVar_add_vdim_orbitVar (xs : Fin k → Matrix n n K) :
    vdim (centVar n K xs) + vdim (orbitVar n K xs) = (slDim n : WithBot ℕ∞) := by
  obtain ⟨hirr, hdim⟩ := sLIrredDimThm K n
  obtain ⟨Z', -, hZ', hgen⟩ := genericFibreThm K (n × n) (Fin k × (n × n)) (SLvar n K)
    (orbitPM xs) hirr
  obtain ⟨y, hy, hyZ⟩ := Set.not_subset.1 hZ'
  obtain ⟨⟨g₀, hg₀⟩, hC⟩ := hgen y hy hyZ
  rw [hdim] at hC
  set F := fib (SLvar n K) (orbitPM xs) y
  have hg₀S : g₀ ∈ SLvar n K := hg₀.1
  have hg₀y : (orbitPM xs).eval g₀ = y := hg₀.2
  have hu₀ : IsUnit (toMat g₀) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (by rw [(mem_SLvar_iff g₀).1 hg₀S]; exact isUnit_one)
  -- `F = g₀ · C(x⃗)`
  have hF1 : F ⊆ (conjPM (toMat g₀) 1).eval '' centVar n K xs := by
    intro z hz
    have hzS : z ∈ SLvar n K := hz.1
    have huz : IsUnit (toMat z) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (by rw [(mem_SLvar_iff z).1 hzS]; exact isUnit_one)
    have heq : ∀ i, toMat z * xs i * (toMat z)⁻¹ = toMat g₀ * xs i * (toMat g₀)⁻¹ := by
      intro i; ext a b
      have := congrFun (hz.2.trans hg₀y.symm) (i, (a, b))
      rwa [orbitPM_eval_of_mem xs hzS, orbitPM_eval_of_mem xs hg₀S] at this
    refine ⟨matPt ((toMat g₀)⁻¹ * toMat z), ⟨?_, fun i => ?_⟩, ?_⟩
    · rw [toMat_matPt, det_mul, det_nonsing_inv, (mem_SLvar_iff z).1 hzS,
        (mem_SLvar_iff g₀).1 hg₀S, Ring.inverse_one, mul_one]
    · rw [toMat_matPt]
      have h := heq i
      have h2 : toMat z * xs i = toMat g₀ * xs i * (toMat g₀)⁻¹ * toMat z := by
        rw [← h, Matrix.mul_assoc _ (toMat z)⁻¹, nonsing_inv_mul _
          ((Matrix.isUnit_iff_isUnit_det _).1 huz), mul_one]
      calc (toMat g₀)⁻¹ * toMat z * xs i = (toMat g₀)⁻¹ * (toMat z * xs i) := Matrix.mul_assoc _ _ _
        _ = (toMat g₀)⁻¹ * (toMat g₀ * xs i * (toMat g₀)⁻¹ * toMat z) := by rw [h2]
        _ = ((toMat g₀)⁻¹ * toMat g₀) * xs i * ((toMat g₀)⁻¹ * toMat z) := by
          simp only [Matrix.mul_assoc]
        _ = _ := by rw [nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hu₀), one_mul]
    · rw [conjPM_eval, toMat_matPt, mul_one, mul_nonsing_inv_cancel_left _ _
        ((Matrix.isUnit_iff_isUnit_det _).1 hu₀), matPt_toMat]
  have hF2 : centVar n K xs ⊆ (conjPM (toMat g₀)⁻¹ 1).eval '' F := by
    intro c hc
    have huc : IsUnit (toMat c) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (by rw [hc.1]; exact isUnit_one)
    refine ⟨matPt (toMat g₀ * toMat c), ⟨?_, ?_⟩, ?_⟩
    · rw [mem_SLvar_iff, toMat_matPt, det_mul, hc.1, (mem_SLvar_iff g₀).1 hg₀S, mul_one]
    · have hS : matPt (toMat g₀ * toMat c) ∈ SLvar n K := by
        rw [mem_SLvar_iff, toMat_matPt, det_mul, hc.1, (mem_SLvar_iff g₀).1 hg₀S, mul_one]
      rw [← hg₀y]
      funext q
      rw [orbitPM_eval_of_mem xs hS, orbitPM_eval_of_mem xs hg₀S, toMat_matPt]
      have hcx : toMat c * xs q.1 * (toMat c)⁻¹ = xs q.1 := by
        rw [hc.2 q.1, Matrix.mul_assoc, mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 huc),
          mul_one]
      have key : toMat g₀ * toMat c * xs q.1 * (toMat g₀ * toMat c)⁻¹ =
          toMat g₀ * xs q.1 * (toMat g₀)⁻¹ := by
        rw [Matrix.mul_inv_rev]
        calc toMat g₀ * toMat c * xs q.1 * ((toMat c)⁻¹ * (toMat g₀)⁻¹)
            = toMat g₀ * (toMat c * xs q.1 * (toMat c)⁻¹) * (toMat g₀)⁻¹ := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hcx]
      rw [key]
    · rw [conjPM_eval, toMat_matPt, mul_one, nonsing_inv_mul_cancel_left _ _
        ((Matrix.isUnit_iff_isUnit_det _).1 hu₀), matPt_toMat]
  have hFc : IsZariskiClosed F := isZariskiClosed_fib hirr.1 _ y
  have hdF : vdim F = vdim (centVar n K xs) := le_antisymm
    (vdim_le_of_subset_image (isZariskiClosed_centVar xs) _ hF1)
    (vdim_le_of_subset_image hFc _ hF2)
  rw [← hdF]
  -- all components of `F` have dimension `δ - dim O`
  obtain ⟨C₀, hC₀, hg₀C⟩ := (eq_sUnion_isIrredComponent hFc).subset hg₀
  have h0 := hC C₀ hC₀
  obtain ⟨o, -, ho⟩ := exists_vdim_eq_nat (K := K) ⟨y, hy⟩
  have hFC : vdim F = vdim C₀ := by
    refine le_antisymm ((vdim_le_iff_components hFc _).2 fun C hC' => ?_) (vdim_mono hC₀.2.1)
    have h1 := hC C hC'
    obtain ⟨c, -, hc⟩ := exists_vdim_eq_nat (IsIrreducibleVariety.nonempty hC'.1)
    obtain ⟨c₀, -, hc₀⟩ := exists_vdim_eq_nat (IsIrreducibleVariety.nonempty hC₀.1)
    rw [hc, ho] at h1
    rw [hc₀, ho] at h0
    rw [hc, hc₀]
    have e1 : c + o = slDim n := by exact_mod_cast h1
    have e0 : c₀ + o = slDim n := by exact_mod_cast h0
    exact_mod_cast (by omega : c ≤ c₀)
  rw [hFC]
  exact h0


theorem pow_succ_slDim_le_Dstar (hn : 1 ≤ Fintype.card n) :
    Fintype.card n ^ (slDim n + 1) ≤ Dstar (Fintype.card n) := by
  unfold Dstar slDim
  set N := Fintype.card n
  have h1 : N ^ 2 - 1 + 1 ≤ 2 * N ^ 4 := by
    have h2 : N ^ 2 ≤ N ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
    have h3 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ hn
    omega
  calc N ^ (N ^ 2 - 1 + 1) ≤ (2 * N) ^ (N ^ 2 - 1 + 1) := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := Nat.pow_le_pow_right (by omega) h1

/-- `dim O(x⃗) ≤ δ - e` whenever `dim C(x⃗) ≥ e` (the form used in D3). -/
theorem vdim_orbitVar_le_of (xs : Fin k → Matrix n n K) {e : ℕ}
    (he : (e : WithBot ℕ∞) ≤ vdim (centVar n K xs)) :
    vdim (orbitVar n K xs) ≤ ((slDim n - e : ℕ) : WithBot ℕ∞) := by
  have h := vdim_centVar_add_vdim_orbitVar xs
  have hne : (centVar n K xs).Nonempty := by
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty] at h0
    rw [h0, vdim_eq_bot_iff.2 rfl] at he
    exact absurd he (by simp)
  obtain ⟨c, -, hc⟩ := exists_vdim_eq_nat hne
  have hO : (orbitVar n K xs).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨_, subset_zcl _ ⟨x, hx.1, rfl⟩⟩
  obtain ⟨o, -, ho⟩ := exists_vdim_eq_nat hO
  rw [hc, ho] at h
  rw [hc] at he
  rw [ho]
  have h' : c + o = slDim n := by exact_mod_cast h
  have he' : e ≤ c := by exact_mod_cast he
  exact_mod_cast (by omega : o ≤ slDim n - e)

/-- **G2, the orbit closure of a regular unipotent `u`:** `dim O(u) ≤ δ - (N - 1)`. -/
theorem vdim_orbitVar_regUnip_le (hn : 1 ≤ Fintype.card n) {u : Matrix n n K}
    (hu : (u - 1) ^ Fintype.card n = 0) (hreg : (u - 1) ^ (Fintype.card n - 1) ≠ 0) :
    vdim (orbitVar n K (fun _ : Fin 1 => u)) ≤
      ((slDim n - (Fintype.card n - 1) : ℕ) : WithBot ℕ∞) := by
  refine vdim_orbitVar_le_of _ ?_
  have h := vdim_centVar_regUnip hn hu hreg
  have he : centVar n K (fun _ : Fin 1 => u) = centVar n K (fun _ : Unit => u) := by
    ext x; simp [centVar]
  rw [he, h]

end Orbit

/-! ### `G_Λ ∖ rss = G_Λ ∩ {disc(charpoly) = 0}` -/

section NonRSS

open G2Aux

variable {n β : Type} [Fintype n] [DecidableEq n] [DecidableEq β] {K : Type} [Field K]
  (blk : n → β)

/-- **`G_Λ ∖ rss`**: the elements of the block group `G_Λ = blockGroup blk c` that are not regular
semisimple (`IsRegSS g`: `charpoly g` separable). -/
def blockNonRSSVar (c : Matrix n n K) : Set (n × n → K) :=
  {x | x ∈ blockGroup blk c ∧ ¬ IsRegSS (toMat x)}

theorem blockNonRSSVar_eq (c : Matrix n n K) :
    blockNonRSSVar blk c = blockGroup blk c ∩ zeroSet (discPoly n K) := by
  ext x
  simp only [blockNonRSSVar, Set.mem_ofPred_eq, Set.mem_inter_iff, zeroSet]
  rw [← eval_discPoly_ne_zero_iff (toMat x), not_not]
  rfl

theorem blockNonRSSVar_subset_SLvar (c : Matrix n n K) : blockNonRSSVar blk c ⊆ SLvar n K :=
  fun _ hx => hx.1.1

theorem isZariskiClosed_blockNonRSSVar (c : Matrix n n K) :
    IsZariskiClosed (blockNonRSSVar blk c) := by
  rw [blockNonRSSVar_eq]
  exact isZariskiClosed_inter (isZariskiClosed_blockGroup blk c) (isZariskiClosed_zeroSet _)

variable [IsAlgClosed K]

/-- **G2, `G_Λ ∖ rss`: degree.** `≤ N · N(2N - 1)`. -/
theorem varietyDegree_blockNonRSSVar_le (hn : 1 ≤ Fintype.card n) (c : Matrix n n K) :
    varietyDegree (blockNonRSSVar blk c) ≤
      Fintype.card n * (Fintype.card n * (2 * Fintype.card n - 1)) := by
  rw [blockNonRSSVar_eq]
  refine (hypThm K (n × n) _ _ (isZariskiClosed_blockGroup blk c)).trans ?_
  have h1 := varietyDegree_blockGroup_le blk hn c
  have h2 : (max 1 (discPoly n K).totalDegree : ℕ) ≤ Fintype.card n * (2 * Fintype.card n - 1) :=
    max_le (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))
      totalDegree_discPoly_le
  calc varietyDegree (blockGroup blk c) * ((max 1 (discPoly n K).totalDegree : ℕ) : ℕ∞)
      ≤ (Fintype.card n : ℕ∞) * ((Fintype.card n * (2 * Fintype.card n - 1) : ℕ) : ℕ∞) := by
        gcongr
    _ = _ := by norm_cast

theorem varietyDegree_blockNonRSSVar_le_Dstar (hn : 1 ≤ Fintype.card n) (c : Matrix n n K) :
    varietyDegree (blockNonRSSVar blk c) ≤ Dstar (Fintype.card n) := by
  refine (varietyDegree_blockNonRSSVar_le blk hn c).trans ?_
  set N := Fintype.card n
  have h : N * (N * (2 * N - 1)) ≤ Dstar N := by
    unfold Dstar
    rcases Nat.lt_or_ge N 2 with h1 | h2
    · have h1' : N = 1 := by omega
      rw [h1']; norm_num
    · calc N * (N * (2 * N - 1)) ≤ (2 * N) ^ 3 := by
            have : 2 * N - 1 ≤ 2 * N := Nat.sub_le _ _
            calc N * (N * (2 * N - 1)) ≤ (2 * N) * ((2 * N) * (2 * N)) := by gcongr <;> omega
              _ = _ := by ring
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by nlinarith [Nat.pow_le_pow_left h2 4])
  exact_mod_cast h

/-- **G2, `G_Λ ∖ rss`: dimension.** If `G_Λ` contains a regular semisimple element, then
`dim (G_Λ ∖ rss) ≤ dim G_Λ - 1 = ∑ n_b² - 2`. -/
theorem vdim_blockNonRSSVar_le [Nonempty n] {c : Matrix n n K} (hc : IsUnit c.det)
    (hrss : ∃ x ∈ blockGroup blk c, IsRegSS (toMat x)) :
    vdim (blockNonRSSVar blk c) ≤ ((Fintype.card (BlkPos blk) - 1 - 1 : ℕ) : WithBot ℕ∞) := by
  obtain ⟨x, hx, hxr⟩ := hrss
  have hne : blockNonRSSVar blk c ≠ blockGroup blk c := fun h => by
    rw [← h] at hx; exact hx.2 hxr
  have hlt := vdim_lt_of_ssubset (isIrreducibleVariety_blockGroup blk hc)
    (isZariskiClosed_blockNonRSSVar blk c) (fun _ hy => hy.1) hne
  exact vdim_le_pred_of_lt hlt (vdim_blockGroup blk hc).le


/-- `G_Λ` contains a regular semisimple element: `c diag(λ) c⁻¹` with distinct `λ_i`. -/
theorem exists_isRegSS_mem_blockGroup [Nonempty n] {c : Matrix n n K} (hc : IsUnit c.det) :
    ∃ x ∈ blockGroup blk c, IsRegSS (toMat x) := by
  obtain ⟨l, hl, hl1⟩ := exists_injective_prod_eq_one (n := n) (K := K)
  have hcu : IsUnit c := (Matrix.isUnit_iff_isUnit_det c).2 hc
  set D := diagonal l
  refine ⟨matPt (c * D * c⁻¹), ⟨?_, fun i j hij => ?_⟩, ?_⟩
  · rw [mem_SLvar_iff, toMat_matPt, det_mul, det_mul, mul_comm, ← mul_assoc,
      ← det_mul, nonsing_inv_mul _ hc, det_one, one_mul, det_diagonal, hl1]
  · have hne : i ≠ j := fun h => hij (h ▸ rfl)
    rw [toMat_matPt, show c⁻¹ * (c * D * c⁻¹) * c = D by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ hc, Matrix.one_mul,
        Matrix.mul_assoc, nonsing_inv_mul _ hc, Matrix.mul_one]]
    exact diagonal_apply_ne _ hne
  · rw [toMat_matPt, IsRegSS]
    have := charpoly_units_conj hcu.unit D
    rw [IsUnit.unit_spec] at this
    rw [this, charpoly_diagonal]
    exact Polynomial.separable_prod_X_sub_C_iff.2 hl

/-- **G2, `G_Λ ∖ rss`: dimension**, unconditionally: `dim (G_Λ ∖ rss) ≤ ∑ n_b² - 2`. -/
theorem vdim_blockNonRSSVar_le' [Nonempty n] {c : Matrix n n K} (hc : IsUnit c.det) :
    vdim (blockNonRSSVar blk c) ≤ ((Fintype.card (BlkPos blk) - 1 - 1 : ℕ) : WithBot ℕ∞) :=
  vdim_blockNonRSSVar_le blk hc (exists_isRegSS_mem_blockGroup blk hc)

end NonRSS

/-! ### `T ∩ ker χ = {t ∈ T : t_ii = t_jj}` -/

section TorusKer

open G2Aux

variable {n : Type} [Fintype n] [DecidableEq n] {K : Type} [Field K]

variable (n K) in
/-- **`T ∩ ker χ`**, `χ(t) = t_ii / t_jj` (`j = N`). -/
def torusKerVar (i j : n) : Set (n × n → K) := {x | x ∈ diagTorus n K ∧ x (i, i) = x (j, j)}

/-- The hyperplane `{x_ii = x_jj}`. -/
def diagEqLin (i j : n) : Submodule K (n × n → K) :=
  LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ : n × n => K) (i, i) -
    LinearMap.proj (R := K) (φ := fun _ : n × n => K) (j, j))

theorem torusKerVar_eq (i j : n) : torusKerVar n K i j = diagTorus n K ∩
    ((AffineSubspace.mk' (0 : n × n → K) (diagEqLin i j) : AffineSubspace K _) : Set _) := by
  ext x
  simp only [torusKerVar, diagEqLin, Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe,
    AffineSubspace.mem_mk', vsub_eq_sub, sub_zero, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.proj_apply, sub_eq_zero]

theorem torusKerVar_subset_SLvar (i j : n) : torusKerVar n K i j ⊆ SLvar n K := fun _ hx => hx.1.1

theorem isZariskiClosed_torusKerVar (i j : n) : IsZariskiClosed (torusKerVar n K i j) := by
  rw [torusKerVar_eq]
  exact isZariskiClosed_inter (isZariskiClosed_blockGroup _ _) (isZariskiClosed_affineSubspace _)

variable [IsAlgClosed K]

/-- **G2, `T ∩ ker χ`: degree.** `≤ N`. -/
theorem varietyDegree_torusKerVar_le (hn : 1 ≤ Fintype.card n) (i j : n) :
    varietyDegree (torusKerVar n K i j) ≤ Fintype.card n := by
  rw [torusKerVar_eq]
  exact (varietyDegree_inter_affineSubspace_le (isZariskiClosed_blockGroup _ _) _).trans
    (varietyDegree_torusVar_le hn 1)

/-- **G2, `T ∩ ker χ`: dimension.** For `i ≠ j`, `dim (T ∩ ker χ) ≤ N - 2`. -/
theorem vdim_torusKerVar_le {i j : n} (hij : i ≠ j) :
    vdim (torusKerVar n K i j) ≤ ((Fintype.card n - 1 - 1 : ℕ) : WithBot ℕ∞) := by
  classical
  have : Nonempty n := ⟨i⟩
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  obtain ⟨ha0, ha1, ha2⟩ := ha
  let d : Matrix n n K := diagonal fun k => (if k = i then a else 1) * (if k = j then a⁻¹ else 1)
  have hd : matPt d ∈ diagTorus n K := by
    refine ⟨?_, fun k l hkl => ?_⟩
    · rw [mem_SLvar_iff, toMat_matPt, det_diagonal, Finset.prod_mul_distrib,
        Finset.prod_ite_eq', Finset.prod_ite_eq']
      simp [ha0]
    · rw [inv_one, Matrix.one_mul, Matrix.mul_one, toMat_matPt]
      exact diagonal_apply_ne _ hkl
  have hne : torusKerVar n K i j ≠ diagTorus n K := by
    intro h
    rw [← h] at hd
    have h2 := hd.2
    simp only [matPt, d, diagonal_apply_eq, ite_true, hij, hij.symm, ite_false, mul_one,
      one_mul] at h2
    have : a * a = 1 := by
      calc a * a = a * a⁻¹ := by rw [← h2]
        _ = 1 := mul_inv_cancel₀ ha0
    have : (a - 1) * (a + 1) = 0 := by linear_combination this
    rcases mul_eq_zero.1 this with h | h
    · exact ha1 (sub_eq_zero.1 h)
    · exact ha2 (eq_neg_of_add_eq_zero_left h)
  have h1 : IsUnit (det (1 : Matrix n n K)) := by rw [det_one]; exact isUnit_one
  have hlt := vdim_lt_of_ssubset (isIrreducibleVariety_torusVar (K := K) (n := n) h1)
    (isZariskiClosed_torusKerVar i j) (fun _ hx => hx.1) hne
  exact vdim_le_pred_of_lt hlt (vdim_torusVar (K := K) (n := n) h1).le

end TorusKer

end Cited.BajpaiDona
