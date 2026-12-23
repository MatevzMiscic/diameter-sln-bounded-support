import DiameterSLn.External.BoundedRank.DimEst.VarDeg
import DiameterSLn.External.BoundedRank.Growth.Defs
import DiameterSLn.External.BoundedRank.Textbook
import DiameterSLn.Paper.Escape

/-!
# Bajpai–Dona–Helfgott [BDH21] for `SL_N`: shared encodings

Notation: `N = Fintype.card n`, `ℓ = N + 1` (BDH's `dim G / r` for `SL_N`), `L` a field
(algebraically closed where geometry is used), points of `Mat_N(L)` are points of `n × n → L`
(`BDH.matPt`, `BDH.toMat`). `SL_N` is in its usual embedding throughout. Inverses of elements of
`SL_N` are adjugates when a polynomial expression is needed.
-/

open scoped Pointwise

namespace BDH21

open BDH MvPolynomial Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {L : Type} [Field L]

/-- The generic matrix of slot `i` of `𝔸^{κ × (n × n)}`: its `(a, b)` entry is the variable
`X (i, a, b)`. -/
noncomputable def slotMat {κ : Type} (i : κ) : Matrix n n (MvPolynomial (κ × (n × n)) L) :=
  Matrix.of fun a b => X (i, a, b)

/-- BDH (3.2): `∑_{d'=0}^{d} D^{d-d'+1}`, the bound for `m` and `k` in Proposition 3.2. -/
def escM (d D : ℕ) : ℕ := ∑ d' ∈ Finset.range (d + 1), D ^ (d - d' + 1)

/-- A linear action of a group `G` on `𝔸^ι` over `L` (BDH §3: `φ : G → GL_N(K)`). -/
abbrev LinAct (G ι L : Type) [Monoid G] [Field L] := Representation L G (ι → L)

/-- The translate `a · V` (BDH §3). -/
def translate {G ι : Type} [Monoid G] (ρ : LinAct G ι L) (a : G) (V : Set (ι → L)) :
    Set (ι → L) :=
  ρ a '' V

/-- The slotwise action of `G^s` on `𝔸^{s × ι}` (BDH's `G^s · z⃗`, Cor 3.5). -/
def slotAct {G ι : Type} [Monoid G] {s : ℕ} (ρ : LinAct G ι L) (a : Fin s → G)
    (z : Fin s × ι → L) : Fin s × ι → L :=
  fun p => ρ (a p.1) (fun j => z (p.1, j)) p.2

/-- The slice of `V ⊆ 𝔸^{s × ι}` in slot `j` through `z`: `{v : (z₁, …, v, …, z_s) ∈ V}` (BDH's
`V_j`, proof of Cor 3.5). -/
def slotSlice {s : ℕ} {ι : Type} (V : Set (Fin s × ι → L)) (j : Fin s) (z : Fin s × ι → L) :
    Set (ι → L) :=
  {v | (fun p => if p.1 = j then v p.2 else z p) ∈ V}

omit [Fintype n] [DecidableEq n] [Field L] in
theorem toMat_matPt (M : Matrix n n L) : toMat (matPt M) = M := by
  ext i j; rfl

omit [Fintype n] [DecidableEq n] [Field L] in
theorem matPt_toMat (x : n × n → L) : matPt (toMat x) = x := by
  ext p; rfl

/-- The conjugation action of `SL_N(F)` on `Mat_N(L) = 𝔸^{n × n}` for a field extension `L / F`:
`a · x = a x a⁻¹`. -/
noncomputable def conjAct (F : Type) [Field F] [Algebra F L] :
    LinAct (SpecialLinearGroup n F) (n × n) L where
  toFun a :=
    { toFun := fun x => matPt ((slMap n F L a : Matrix n n L) * toMat x *
        (slMap n F L a⁻¹ : Matrix n n L))
      map_add' := fun x y => by
        have : toMat (x + y) = toMat x + toMat y := by ext i j; rfl
        rw [this, Matrix.mul_add, Matrix.add_mul]
        ext p; rfl
      map_smul' := fun c x => by
        have : toMat (c • x) = c • toMat x := by ext i j; rfl
        rw [this, Matrix.mul_smul, Matrix.smul_mul]
        ext p; rfl }
  map_one' := by
    refine LinearMap.ext fun x => ?_
    simp [matPt_toMat]
  map_mul' a b := by
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply, toMat_matPt,
      _root_.mul_inv_rev, map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]

/-- `Cl(g)` over `L`: the conjugacy class of `g` under `SL_N(L)`, as a set of points (BDH). -/
def clVar (g : Matrix n n L) : Set (n × n → L) :=
  {x | ∃ y : SpecialLinearGroup n L,
    x = matPt ((y : Matrix n n L) * g * ((y⁻¹ : SpecialLinearGroup n L) : Matrix n n L))}

variable (n L) in
/-- BDH (4.1): `f(v₁, …, v_ℓ) = (v₁⁻¹v₂, …, v_{ℓ-1}⁻¹v_ℓ)` with `ℓ = N + 1`, the inverse written
as the adjugate (equal on `SL_N`). -/
noncomputable def clMap :
    PolyMap L (Fin (Fintype.card n + 1) × (n × n)) (Fin (Fintype.card n) × (n × n)) :=
  fun p => ((slotMat (n := n) (L := L) (Fin.castSucc p.1)).adjugate *
    slotMat (n := n) (L := L) p.1.succ) p.2.1 p.2.2

/-- The derivative of `f` at `x` on `X` is *non-singular* (BDH): the differential of `f` is
injective on the Zariski tangent space `T_x X`. -/
def IsNonsingAt {ι κ : Type} [Fintype ι] (X : Set (ι → L)) (f : PolyMap L ι κ) (x : ι → L) :
    Prop :=
  ∀ v ∈ tangentSpace X x, (∀ j, differential (f j) x v = 0) → v = 0

/-- The subtorus `T'_{ac} = {s ∈ C : s_a = s_c}` of the torus `C = b · diag · b⁻¹ ∩ SL_N` (BDH Def
2.7, and the proof of Cor 5.6). -/
def subtorus (b : Matrix n n L) (a c : n) : Set (n × n → L) :=
  {x ∈ SLvar n L | (∀ i j, i ≠ j → (b⁻¹ * toMat x * b) i j = 0) ∧
    (b⁻¹ * toMat x * b) a a = (b⁻¹ * toMat x * b) c c}

/-- The Lie algebra `𝔱'_{ac} = b · {diag σ : ∑ σ = 0, σ_a = σ_c} · b⁻¹` of `subtorus b a c`
(as a set of matrices). -/
def subtorusLie (b : Matrix n n L) (a c : n) : Set (Matrix n n L) :=
  {M | ∃ σ : n → L, ∑ i, σ i = 0 ∧ σ a = σ c ∧ M = b * diagonal σ * b⁻¹}

/-- `Σ_{j ≠ r} E_{rj}`: the off-diagonal part of row `r` filled with ones. -/
def rowNil (r : n) : Matrix n n L := Matrix.of fun i j => if i = r ∧ j ≠ r then 1 else 0

/-- `Σ_{i ≠ j} E_{ij}`: the off-diagonal part of column `j` filled with ones. -/
def colNil (j : n) : Matrix n n L := Matrix.of fun i k => if k = j ∧ i ≠ j then 1 else 0

/-- The factor `g_k t_k g_k⁻¹` of `φ_{g⃗}` as a polynomial matrix in the `t`-slots (`g_k` constant;
slot `k.succ` holds `t_k`, slot `0` holds `t₀`). -/
noncomputable def conjFactor (gs : Fin (Fintype.card n + 1) → Matrix n n L)
    (k : Fin (Fintype.card n + 1)) :
    Matrix n n (MvPolynomial (Fin (Fintype.card n + 2) × (n × n)) L) :=
  (gs k).map C * slotMat (n := n) (L := L) k.succ * (gs k)⁻¹.map C

/-- BDH §5: `φ_{g⃗}(t⃗) = t₀ · g₁t₁g₁⁻¹ ⋯ g_ℓ t_ℓ g_ℓ⁻¹` (`ℓ = N + 1`; the `g_k` are constants,
`gs k` is BDH's `g_{k+1}`). -/
noncomputable def phiMap (gs : Fin (Fintype.card n + 1) → Matrix n n L) :
    PolyMap L (Fin (Fintype.card n + 2) × (n × n)) (n × n) :=
  fun p => (slotMat (n := n) (L := L) 0 * (List.ofFn fun k => conjFactor gs k).prod :
    Matrix n n (MvPolynomial (Fin (Fintype.card n + 2) × (n × n)) L)) p.1 p.2

/-- The transport of BDH §5: `ψ(g⃗, t⃗)_k = t₀ c₁ ⋯ c_{k-1} g_k` with `c_j = g_j t_j g_j⁻¹` (BDH
uses a right normalisation instead). -/
noncomputable def psiTuple (gs : Fin (Fintype.card n + 1) → Matrix n n L)
    (ts : Fin (Fintype.card n + 2) → Matrix n n L) : Fin (Fintype.card n + 1) → Matrix n n L :=
  fun k => ts 0 * ((List.ofFn fun j : Fin (Fintype.card n + 1) =>
    gs j * ts j.succ * (gs j)⁻¹).take k).prod * gs k

/-- `psiTuple gs` as a tuple of polynomial matrices in the `t`-slots. -/
noncomputable def psiPoly (gs : Fin (Fintype.card n + 1) → Matrix n n L) :
    Fin (Fintype.card n + 1) →
      Matrix n n (MvPolynomial (Fin (Fintype.card n + 2) × (n × n)) L) :=
  fun k => slotMat (n := n) (L := L) 0 *
    ((List.ofFn fun j => conjFactor gs j).take k).prod * (gs k).map C

end BDH21
