import DiameterSLn.External.BajpaiDona.TupleEst
import DiameterSLn.External.BajpaiDona.Varieties

/-!
# Bajpai–Dona, type A: lower bound for centralisers (LP Thm 6.2, lower half)

Let `k` be algebraically closed, `N = |n| ≥ 2`, `δ = N² - 1`, `Γ ≤ SL_N(k)` finite with `AdIrred Γ`,
`q = |Γ|^(1/δ)` (`qOf`). For a tuple `x⃗ ∈ Γ^r`, `1 ≤ r ≤ N - 1`, and `d ≤ dim C(x⃗)`:

    q^d ≤ C_tup · |Γ ∩ C(x⃗)|.

*Proof.* Orbit–stabiliser for `Γ` acting on `SL_N^r` by simultaneous conjugation:
`|Γ| = |Γ ∩ C(x⃗)| · |Γ·x⃗|`. The orbit `Γ·x⃗` lies in `O(x⃗) ∩ Γ^r`, where `O(x⃗)` is the
orbit closure (G2: closed, `⊆ SL_N^r`, `dim O(x⃗) ≤ δ - d`, `deg O(x⃗) ≤ N^(δ+1)`). D2 gives
`|Γ·x⃗| ≤ C_tup q^(δ-d)`, and `|Γ| = q^δ`.

**Main results.**
* `card_centralizer_ge` (**D3**, tuples).
* `card_centralizer_single_ge`: the case `r = 1` (one element `x`, `C(x) = centVar` of
  `fun _ : Unit => x`, the form of `vdim_centVar_regUnip`).
* `card_centralizer_set_ge`: the form for a set `Λ` with `C(x⃗) = C(Λ)`.
-/

open BDH

namespace Cited.BajpaiDona

section D3

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k]

/-- Simultaneous conjugation of `r`-tuples in `SL_N(k)` by a subgroup `Γ` (not an instance: it
would clash with the pointwise left multiplication). -/
@[instance_reducible]
def conjTupAction (Γ : Subgroup (Matrix.SpecialLinearGroup n k)) (r : ℕ) :
    MulAction Γ (Fin r → Matrix.SpecialLinearGroup n k) where
  smul γ x := fun i => (γ : Matrix.SpecialLinearGroup n k) * x i *
    (γ : Matrix.SpecialLinearGroup n k)⁻¹
  one_smul x := by funext i; change (1 : Matrix.SpecialLinearGroup n k) * x i * 1⁻¹ = x i; simp
  mul_smul a b x := by
    funext i
    change ((a * b : Γ) : Matrix.SpecialLinearGroup n k) * x i * ((a * b : Γ) : _)⁻¹ =
      (a : Matrix.SpecialLinearGroup n k) * ((b : _) * x i * (b : _)⁻¹) * (a : _)⁻¹
    simp only [Subgroup.coe_mul, mul_inv_rev, mul_assoc]

/-- Orbit–stabiliser for simultaneous conjugation:
`|Γ ∩ C(x⃗)| · |Γ·x⃗| = |Γ|`, with the orbit `Γ·x⃗ = {(γ x_i γ⁻¹)_i : γ ∈ Γ}`. -/
lemma card_inf_centralizer_mul_ncard_orbit (Γ : Subgroup (Matrix.SpecialLinearGroup n k))
    {r : ℕ} (xs : Fin r → Matrix.SpecialLinearGroup n k) :
    Nat.card ↥(Γ ⊓ Subgroup.centralizer (Set.range xs)) *
        (Set.range fun γ : Γ => fun i => (γ : Matrix.SpecialLinearGroup n k) * xs i *
          (γ : Matrix.SpecialLinearGroup n k)⁻¹).ncard =
      Nat.card Γ := by
  let A := conjTupAction Γ r
  have horb : @MulAction.orbit Γ _ A.toSMul xs =
      Set.range fun γ : Γ => fun i => (γ : Matrix.SpecialLinearGroup n k) * xs i *
        (γ : Matrix.SpecialLinearGroup n k)⁻¹ := by
    ext y; rfl
  have hmem : ∀ γ : Γ, γ ∈ @MulAction.stabilizer Γ _ _ A xs ↔
      (γ : Matrix.SpecialLinearGroup n k) ∈ Subgroup.centralizer (Set.range xs) := by
    intro γ
    rw [@MulAction.mem_stabilizer_iff _ _ _ A, Subgroup.mem_centralizer_iff]
    change (fun i => (γ : Matrix.SpecialLinearGroup n k) * xs i *
      (γ : Matrix.SpecialLinearGroup n k)⁻¹) = xs ↔ _
    constructor
    · rintro h _ ⟨i, rfl⟩
      have := congrFun h i
      rw [mul_inv_eq_iff_eq_mul] at this
      exact this.symm
    · intro h
      funext i
      rw [mul_inv_eq_iff_eq_mul]
      exact (h _ ⟨i, rfl⟩).symm
  have hstab : Nat.card (@MulAction.stabilizer Γ _ _ A xs) =
      Nat.card ↥(Γ ⊓ Subgroup.centralizer (Set.range xs)) :=
    Nat.card_congr
      { toFun := fun s => ⟨s.1.1, s.1.2, (hmem s.1).1 s.2⟩
        invFun := fun s => ⟨⟨s.1, s.2.1⟩, (hmem ⟨s.1, s.2.1⟩).2 s.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [← hstab, ← horb, ← @MulAction.index_stabilizer Γ _ _ A xs, Subgroup.card_mul_index]

variable [IsAlgClosed k]

/-- **Lower bound for centralisers** (lower half). `k` algebraically closed, `N = |n| ≥ 2`, `Γ ≤
SL_N(k)` finite with `AdIrred Γ`, `q = |Γ|^(1/δ)`. For `x⃗ ∈ Γ^r`, `1 ≤ r ≤ N - 1`, and `d ≤ dim
C(x⃗)`: `q^d ≤ C_tup · |Γ ∩ C(x⃗)|`. -/
theorem card_centralizer_ge (hn : 2 ≤ Fintype.card n)
    (Γ : Subgroup (Matrix.SpecialLinearGroup n k)) [Finite Γ]
    (hΓ : AdIrred (Γ : Set (Matrix.SpecialLinearGroup n k)))
    {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ Fintype.card n - 1)
    (xs : Fin r → Matrix.SpecialLinearGroup n k) (hxs : ∀ i, xs i ∈ Γ)
    (d : ℕ) (hd : (d : WithBot ℕ∞) ≤
      vdim (centVar n k (fun i => ((xs i : Matrix.SpecialLinearGroup n k) : Matrix n n k)))) :
    qOf n Γ ^ d ≤ (CtupN (Fintype.card n) : ℝ) *
      Nat.card ↥(Γ ⊓ Subgroup.centralizer (Set.range xs)) := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  set M : Fin (r + 1) → Matrix n n k := fun i => ((xs i : Matrix.SpecialLinearGroup n k) :
    Matrix n n k) with hM
  set W := orbitVar n k M with hW
  have hq1 : 1 ≤ qOf n Γ := one_le_qOf Γ
  have hq0 : 0 < qOf n Γ := by linarith
  -- `d ≤ δ`
  have hdδ : d ≤ slDim n := by
    have h1 : vdim (centVar n k M) ≤ (slDim n : WithBot ℕ∞) :=
      (vdim_mono (centVar_subset_SLvar M)).trans (sLIrredDimThm k n).2.le
    exact_mod_cast hd.trans h1
  have hN2 : 4 ≤ Fintype.card n ^ 2 := by nlinarith
  have hexp : Fintype.card n ^ (slDim n + 1) = Fintype.card n ^ Fintype.card n ^ 2 := by
    unfold slDim; congr 1; omega
  -- D2 on the orbit closure
  have hD2 := ncard_inter_tupSet_le_CtupN hn Γ hΓ (r := r) (e := slDim n - d)
    (D := Fintype.card n ^ (slDim n + 1)) hr (Nat.sub_le _ _)
    (le_of_eq hexp)
    (isZariskiClosed_orbitVar M) (orbitVar_subset_powSet M fun i => (xs i).2)
    (vdim_orbitVar_le_of M hd) (varietyDegree_orbitVar_le (by omega) M)
  rw [← ncard_tuples_eq] at hD2
  -- the orbit lies in `O(x⃗) ∩ Γ^r`
  set T := {g : Fin (r + 1) → Matrix.SpecialLinearGroup n k | (∀ i, g i ∈ (Γ : Set _)) ∧
    (fun p : Fin (r + 1) × (n × n) => (g p.1 : Matrix n n k) p.2.1 p.2.2) ∈ W} with hT
  have hTfin : T.Finite :=
    (Set.Finite.pi (t := fun _ : Fin (r + 1) => (Γ : Set (Matrix.SpecialLinearGroup n k)))
      fun _ => Set.toFinite _).subset fun g hg i _ => hg.1 i
  have hsub : (Set.range fun γ : Γ => fun i => (γ : Matrix.SpecialLinearGroup n k) * xs i *
      (γ : Matrix.SpecialLinearGroup n k)⁻¹) ⊆ T := by
    rintro _ ⟨γ, rfl⟩
    refine ⟨fun i => Γ.mul_mem (Γ.mul_mem γ.2 (hxs i)) (Γ.inv_mem γ.2), ?_⟩
    have hγ : matPt ((γ : Matrix.SpecialLinearGroup n k) : Matrix n n k) ∈ SLvar n k := by
      change (toMat (matPt _)).det = 1
      rw [toMat_matPt]; exact (γ : Matrix.SpecialLinearGroup n k).2
    refine subset_zcl _ ⟨_, hγ, ?_⟩
    funext p
    rw [orbitPM_eval, toMat_matPt]
    simp [hM, Matrix.SpecialLinearGroup.coe_inv]
  have horb := Set.ncard_le_ncard hsub hTfin
  have hcard := card_inf_centralizer_mul_ncard_orbit Γ xs
  -- arithmetic
  have hΓq : (Nat.card Γ : ℝ) = qOf n Γ ^ slDim n := by
    have hδ : (1 : ℝ) ≤ (slDim n : ℝ) := by
      unfold slDim; exact_mod_cast (by omega : 1 ≤ Fintype.card n ^ 2 - 1)
    rw [qOf_pow, div_self (by linarith), Real.rpow_one]
  have hpow : qOf n Γ ^ d * qOf n Γ ^ (slDim n - d) = qOf n Γ ^ slDim n := by
    rw [← pow_add, Nat.add_sub_cancel' hdδ]
  set S := Nat.card ↥(Γ ⊓ Subgroup.centralizer (Set.range xs))
  have hO : ((Set.range fun γ : Γ => fun i => (γ : Matrix.SpecialLinearGroup n k) * xs i *
      (γ : Matrix.SpecialLinearGroup n k)⁻¹).ncard : ℝ) ≤
        (CtupN (Fintype.card n) : ℝ) * qOf n Γ ^ (slDim n - d) :=
    (Nat.cast_le.2 horb).trans hD2
  have hmain : qOf n Γ ^ d * qOf n Γ ^ (slDim n - d) ≤
      ((CtupN (Fintype.card n) : ℝ) * S) * qOf n Γ ^ (slDim n - d) := by
    rw [hpow, ← hΓq, ← hcard]
    push_cast
    calc (S : ℝ) * _ ≤ S * ((CtupN (Fintype.card n) : ℝ) * qOf n Γ ^ (slDim n - d)) :=
          mul_le_mul_of_nonneg_left hO (Nat.cast_nonneg _)
      _ = _ := by ring
  exact le_of_mul_le_mul_right hmain (pow_pos hq0 _)

/-- **D3 for a single element** (`r = 1`): `x ∈ Γ`, `d ≤ dim C(x)` give
`q^d ≤ C_tup · |Γ ∩ C(x)|`. `C(x)` is written `centVar n k (fun _ : Unit => x)`, as in
`vdim_centVar_regUnip`. (BD use `C_*` here; `C_tup ≥ C_*`.) -/
theorem card_centralizer_single_ge (hn : 2 ≤ Fintype.card n)
    (Γ : Subgroup (Matrix.SpecialLinearGroup n k)) [Finite Γ]
    (hΓ : AdIrred (Γ : Set (Matrix.SpecialLinearGroup n k)))
    (x : Matrix.SpecialLinearGroup n k) (hx : x ∈ Γ)
    (d : ℕ) (hd : (d : WithBot ℕ∞) ≤
      vdim (centVar n k (fun _ : Unit => ((x : Matrix.SpecialLinearGroup n k) : Matrix n n k)))) :
    qOf n Γ ^ d ≤ (CtupN (Fintype.card n) : ℝ) *
      Nat.card ↥(Γ ⊓ Subgroup.centralizer ({x} : Set (Matrix.SpecialLinearGroup n k))) := by
  have hC : centVar n k (fun _ : Unit => ((x : Matrix.SpecialLinearGroup n k) : Matrix n n k)) =
      centVar n k (fun i : Fin 1 =>
        (((fun _ : Fin 1 => x) i : Matrix.SpecialLinearGroup n k) : Matrix n n k)) := by
    ext y
    simp only [centVar, Set.mem_ofPred_eq, forall_const]
  rw [hC] at hd
  have h := card_centralizer_ge hn Γ hΓ le_rfl (by omega) (fun _ : Fin 1 => x) (fun _ => hx) d hd
  rwa [Set.range_const] at h

/-- **D3 for a set**: `Λ ⊆ Γ` and `x⃗ ∈ Λ^r`, `1 ≤ r ≤ N - 1`, with `C(x⃗) = C(Λ)`; then `d ≤ dim
C(x⃗)` gives `q^d ≤ C_tup · |Γ ∩ C(Λ)|`. -/
theorem card_centralizer_set_ge (hn : 2 ≤ Fintype.card n)
    (Γ : Subgroup (Matrix.SpecialLinearGroup n k)) [Finite Γ]
    (hΓ : AdIrred (Γ : Set (Matrix.SpecialLinearGroup n k)))
    (Λ : Set (Matrix.SpecialLinearGroup n k)) (hΛ : Λ ⊆ Γ)
    {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ Fintype.card n - 1)
    (xs : Fin r → Matrix.SpecialLinearGroup n k) (hxs : ∀ i, xs i ∈ Λ)
    (hC : Subgroup.centralizer (Set.range xs) = Subgroup.centralizer Λ)
    (d : ℕ) (hd : (d : WithBot ℕ∞) ≤
      vdim (centVar n k (fun i => ((xs i : Matrix.SpecialLinearGroup n k) : Matrix n n k)))) :
    qOf n Γ ^ d ≤ (CtupN (Fintype.card n) : ℝ) * Nat.card ↥(Γ ⊓ Subgroup.centralizer Λ) := by
  rw [← hC]
  exact card_centralizer_ge hn Γ hΓ hr1 hr xs (fun i => hΛ (hxs i)) d hd

end D3

end Cited.BajpaiDona
