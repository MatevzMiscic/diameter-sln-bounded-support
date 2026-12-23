import DiameterSLn.External.BoundedRank.Growth.Growth
import DiameterSLn.External.BoundedRank.Growth.Iteration

/-!
# The diameter bound for `SL_n(F_q)` (BDH, Theorem 5.7), relative to the dimensional estimate

The steps of the proof:

* small `q` (`q ≤ Q₀(N)`): `diam ≤ |SL_N(F_q)| ≤ q ^ (N²)` (Lemma N);
* large `q`: replace `S` by `B = S ^ J` with `J = (6 κ ⌈C₁⌉ ⌈C₁'⌉) ^ (16 N²)`, so that either
  `B` is the whole group or `|B| > J`; then iterate the growth theorem
  (`cayleyDiam_le_of_growth`, Lemma M) with `θ = 1 / (8 N²)`.

The constants are bounded in `ℕ` by numbers `2 ^ 2 ^ (t L)` with `L = N² ⌊log₂ N⌋` (`dexpNat`),
and converted to the real bound `boundedRankBound` at the end (`cast_le_boundedRankBound`).
-/

open scoped Pointwise

namespace BDH

open Matrix

/-! ### Doubly exponential bookkeeping in `ℕ` -/

/-- `2 ^ 2 ^ (t L)`. -/
def dexpNat (L t : ℕ) : ℕ := 2 ^ 2 ^ (t * L)

theorem dexpNat_mono {L t t' : ℕ} (h : t ≤ t') : dexpNat L t ≤ dexpNat L t' :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right L h))

theorem le_dexpNat {L t x : ℕ} (h : x ≤ 2 ^ (t * L)) : x ≤ dexpNat L t :=
  h.trans (Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le)

theorem two_le_two_pow {k : ℕ} (hk : 1 ≤ k) : 2 ≤ 2 ^ k :=
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ k := Nat.pow_le_pow_right two_pos hk

theorem dexpNat_mul {L t t' : ℕ} (hL : 1 ≤ L) (ht : 1 ≤ t) (ht' : 1 ≤ t') :
    dexpNat L t * dexpNat L t' ≤ dexpNat L (t + t') := by
  unfold dexpNat
  rw [← pow_add, add_mul, pow_add (2 : ℕ) (t * L)]
  apply Nat.pow_le_pow_right two_pos
  have hu := two_le_two_pow (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)) :
    1 ≤ t * L)
  have hv := two_le_two_pow (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)) :
    1 ≤ t' * L)
  nlinarith

theorem mul_le_dexpNat {L t t' x y : ℕ} (hL : 1 ≤ L) (ht : 1 ≤ t) (ht' : 1 ≤ t')
    (hx : x ≤ dexpNat L t) (hy : y ≤ dexpNat L t') : x * y ≤ dexpNat L (t + t') :=
  (Nat.mul_le_mul hx hy).trans (dexpNat_mul hL ht ht')

theorem pow_le_dexpNat {L t t' x e : ℕ} (hx : x ≤ dexpNat L t) (he : e ≤ 2 ^ (t' * L)) :
    x ^ e ≤ dexpNat L (t + t') := by
  unfold dexpNat at *
  calc x ^ e ≤ (2 ^ 2 ^ (t * L)) ^ e := Nat.pow_le_pow_left hx e
    _ = 2 ^ (2 ^ (t * L) * e) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (2 ^ (t * L) * 2 ^ (t' * L)) :=
        Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ he)
    _ = 2 ^ 2 ^ ((t + t') * L) := by rw [← pow_add, add_mul]

/-! ### Elementary facts about `N` -/

theorem log_facts {N : ℕ} (hN : 2 ≤ N) :
    1 ≤ Nat.log 2 N ∧ N ≤ 2 ^ (2 * Nat.log 2 N) ∧ 4 ≤ N ^ 2 ∧
      N ^ 2 ≤ 2 ^ (4 * Nat.log 2 N) := by
  have hl : 1 ≤ Nat.log 2 N := Nat.log_pos one_lt_two hN
  have hN' : N ≤ 2 ^ (2 * Nat.log 2 N) :=
    (Nat.lt_pow_succ_log_self one_lt_two N).le.trans (Nat.pow_le_pow_right two_pos (by omega))
  refine ⟨hl, hN', by nlinarith, ?_⟩
  calc N ^ 2 ≤ (2 ^ (2 * Nat.log 2 N)) ^ 2 := Nat.pow_le_pow_left hN' 2
    _ = 2 ^ (4 * Nat.log 2 N) := by rw [← pow_mul]; ring_nf

/-- `|SL_n(F_q)| ≤ q ^ (n²)`. -/
theorem card_SL_le_pow_sq {n : Type} [Fintype n] [DecidableEq n] {F : Type} [Field F] [Finite F] :
    Nat.card (SpecialLinearGroup n F) ≤ Nat.card F ^ (Fintype.card n ^ 2) := by
  calc Nat.card (SpecialLinearGroup n F) ≤ Nat.card (n → n → F) :=
        Nat.card_le_card_of_injective (fun g => (g.val : n → n → F)) Subtype.val_injective
    _ = Nat.card F ^ (Fintype.card n ^ 2) := by
        rw [Nat.card_fun, Nat.card_fun, ← pow_mul, Nat.card_eq_fintype_card (α := n), sq]

/-! ### The numerical bound -/

theorem one_le_dexpNat (L t : ℕ) : 1 ≤ dexpNat L t := Nat.one_le_two_pow

theorem L_facts {N : ℕ} (hN : 2 ≤ N) :
    1 ≤ Nat.log 2 N ∧ 4 * Nat.log 2 N ≤ N ^ 2 * Nat.log 2 N ∧ 4 ≤ N ^ 2 * Nat.log 2 N ∧
      N ≤ 2 ^ (2 * Nat.log 2 N) ∧ N ^ 2 ≤ 2 ^ (N ^ 2 * Nat.log 2 N) := by
  obtain ⟨hl, hNl, hN4, hN2⟩ := log_facts hN
  have h4l : 4 * Nat.log 2 N ≤ N ^ 2 * Nat.log 2 N := Nat.mul_le_mul_right _ hN4
  exact ⟨hl, h4l, by omega, hNl, hN2.trans (Nat.pow_le_pow_right two_pos h4l)⟩

theorem sixteen_le_two_pow {L : ℕ} (hL : 4 ≤ L) : 16 ≤ 2 ^ L :=
  le_trans (by norm_num) (Nat.pow_le_pow_right two_pos hL)

/-- `κ = 2 ^ (N - 1) N ^ (N + 1) ≤ 2 ^ 2 ^ (2 L)`. -/
theorem toriConst_le {N : ℕ} (hN : 2 ≤ N) :
    toriConst N ≤ dexpNat (N ^ 2 * Nat.log 2 N) 2 := by
  obtain ⟨-, -, -, hNl, -⟩ := L_facts hN
  apply le_dexpNat
  calc toriConst N = 2 ^ (N - 1) * N ^ (N + 1) := rfl
    _ ≤ N ^ (N - 1) * N ^ (N + 1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hN _)
    _ = N ^ (2 * N) := by rw [← pow_add]; congr 1; omega
    _ ≤ (2 ^ (2 * Nat.log 2 N)) ^ (2 * N) := Nat.pow_le_pow_left hNl _
    _ = 2 ^ (2 * Nat.log 2 N * (2 * N)) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (2 * (N ^ 2 * Nat.log 2 N)) :=
        Nat.pow_le_pow_right two_pos (by nlinarith [Nat.mul_le_mul_right (Nat.log 2 N * N) hN])

/-- `k + 2 ≤ 2 ^ 2 ^ (11 L)` for `k = escSteps N`. -/
theorem escSteps_add_two_le {N : ℕ} (hN : 2 ≤ N) :
    escSteps N + 2 ≤ dexpNat (N ^ 2 * Nat.log 2 N) 11 := by
  obtain ⟨hl, -, hL4, -, -⟩ := L_facts hN
  obtain ⟨-, -, -, hN2⟩ := log_facts hN
  set l := Nat.log 2 N
  set L := N ^ 2 * l with hLdef
  apply le_dexpNat
  have h1 : N ^ 2 + 1 ≤ 2 ^ (4 * l + 1) := by
    rw [pow_succ (2 : ℕ) (4 * l)]
    have := Nat.one_le_two_pow (n := 4 * l)
    omega
  have h2 : N * (2 * N - 1) ≤ 2 * N ^ 2 := by
    calc N * (2 * N - 1) ≤ N * (2 * N) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = 2 * N ^ 2 := by ring
  have h3 : escSteps N ≤ 2 ^ (10 * L) := by
    calc escSteps N = (N ^ 2 + 1) ^ (N * (2 * N - 1)) := rfl
      _ ≤ (2 ^ (4 * l + 1)) ^ (N * (2 * N - 1)) := Nat.pow_le_pow_left h1 _
      _ ≤ (2 ^ (4 * l + 1)) ^ (2 * N ^ 2) := Nat.pow_le_pow_right (pow_pos two_pos _) h2
      _ = 2 ^ ((4 * l + 1) * (2 * N ^ 2)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (10 * L) :=
          Nat.pow_le_pow_right two_pos (by rw [hLdef]; nlinarith [Nat.mul_le_mul_left (N ^ 2) hl])
  have h16 := sixteen_le_two_pow hL4
  have h10 := Nat.one_le_two_pow (n := 10 * L)
  calc escSteps N + 2 ≤ 2 ^ (10 * L) * 16 := by omega
    _ ≤ 2 ^ (10 * L) * 2 ^ L := Nat.mul_le_mul_left _ h16
    _ = 2 ^ (11 * L) := by rw [← pow_add]; congr 1; ring

/-- Every `κ ≤ 2 ^ (N + 2) N ^ (N + 1)` (this covers `toriConst N = 2 ^ (N - 1) N ^ (N + 1)` and
the constant `6 N ^ (N + 1)` of `SU`) is at most `2 ^ 2 ^ (2 L)`. -/
theorem kappa_le_dexpNat {N κ : ℕ} (hN : 2 ≤ N) (hκ : κ ≤ 2 ^ (N + 2) * N ^ (N + 1)) :
    κ ≤ dexpNat (N ^ 2 * Nat.log 2 N) 2 := by
  obtain ⟨hl, -, -, hNl, -⟩ := L_facts hN
  set l := Nat.log 2 N
  apply le_dexpNat
  refine hκ.trans ?_
  rcases Nat.eq_or_lt_of_le hN with h2 | h3
  · subst h2
    calc 2 ^ (2 + 2) * 2 ^ (2 + 1) = 2 ^ 7 := by norm_num
      _ ≤ 2 ^ (2 * (2 ^ 2 * l)) := Nat.pow_le_pow_right two_pos (by omega)
  · calc 2 ^ (N + 2) * N ^ (N + 1) ≤ 2 ^ (N + 2) * (2 ^ (2 * l)) ^ (N + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hNl _)
      _ = 2 ^ (N + 2 + 2 * l * (N + 1)) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ (2 * (N ^ 2 * l)) := by
          apply Nat.pow_le_pow_right two_pos
          have h1 : N + 2 ≤ (2 * N ^ 2 - 2 * N - 2) * l := by
            have : N + 2 ≤ 2 * N ^ 2 - 2 * N - 2 := by
              have : 3 * N ≤ N * N := Nat.mul_le_mul_right N h3
              rw [sq]; omega
            exact this.trans (Nat.le_mul_of_pos_right _ hl)
          have h2 : (2 * N ^ 2 - 2 * N - 2) * l + 2 * l * (N + 1) = 2 * (N ^ 2 * l) := by
            have : 2 * N + 2 ≤ 2 * N ^ 2 := by
              have : 3 * N ≤ N * N := Nat.mul_le_mul_right N h3
              rw [sq]; omega
            rw [show 2 * l * (N + 1) = (2 * N + 2) * l by ring, ← add_mul,
              Nat.sub_sub, Nat.sub_add_cancel this]
            ring
          omega

/-- `6 N ^ (N + 1) ≤ 2 ^ 2 ^ (2 L)` (the constant `κ` of `SU`). -/
theorem six_mul_pow_le_dexpNat {N : ℕ} (hN : 2 ≤ N) :
    6 * N ^ (N + 1) ≤ dexpNat (N ^ 2 * Nat.log 2 N) 2 := by
  refine kappa_le_dexpNat hN (Nat.mul_le_mul_right _ ?_)
  calc 6 ≤ 2 ^ (2 + 2) := by norm_num
    _ ≤ 2 ^ (N + 2) := Nat.pow_le_pow_right two_pos (by omega)

/-- `toriConst N ≤ 2 ^ (N + 2) N ^ (N + 1)`. -/
theorem toriConst_le_kappaBound (N : ℕ) : toriConst N ≤ 2 ^ (N + 2) * N ^ (N + 1) :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (by omega))

/-- The factor `J = (6 κ c₁ c₁') ^ (16 N²)`, for any `κ ≤ 2 ^ 2 ^ (2 L)`. -/
theorem J_leG {N C c1 c1' κ : ℕ} (hN : 2 ≤ N)
    (hκ : κ ≤ dexpNat (N ^ 2 * Nat.log 2 N) 2)
    (hc1 : c1 ≤ dexpNat (N ^ 2 * Nat.log 2 N) (2 * C))
    (hc1' : c1' ≤ dexpNat (N ^ 2 * Nat.log 2 N) (2 * C)) :
    ((6 * κ * c1 * c1') ^ 2) ^ (8 * N ^ 2) ≤
      dexpNat (N ^ 2 * Nat.log 2 N) (14 + 8 * C) := by
  obtain ⟨-, -, hL4, -, hNL⟩ := L_facts hN
  set L := N ^ 2 * Nat.log 2 N
  have hL1 : 1 ≤ L := by omega
  have h16 := sixteen_le_two_pow hL4
  have h6 : 6 ≤ dexpNat L 1 := le_dexpNat (by rw [one_mul]; omega)
  have hc : c1 ≤ dexpNat L (2 * C + 2) := hc1.trans (dexpNat_mono (by omega))
  have hc' : c1' ≤ dexpNat L (2 * C + 2) := hc1'.trans (dexpNat_mono (by omega))
  have hX1 : 6 * κ * c1 * c1' ≤ dexpNat L (1 + 2 + (2 * C + 2) + (2 * C + 2)) :=
    mul_le_dexpNat hL1 (by omega) (by omega)
      (mul_le_dexpNat hL1 (by omega) (by omega)
        (mul_le_dexpNat hL1 le_rfl (by omega) h6 hκ) hc) hc'
  have hX2 := pow_le_dexpNat (t' := 1) (e := 2) hX1 (by rw [one_mul]; omega)
  have h8 : 8 * N ^ 2 ≤ 2 ^ (2 * L) :=
    calc 8 * N ^ 2 ≤ 8 * 2 ^ L := Nat.mul_le_mul_left _ hNL
      _ ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ (2 * L) := by rw [← pow_add]; congr 1; ring
  exact (pow_le_dexpNat hX2 h8).trans (dexpNat_mono (by omega))

/-- The factor `J = (6 κ c₁ c₁') ^ (16 N²)`. -/
theorem J_le {N C c1 c1' : ℕ} (hN : 2 ≤ N)
    (hc1 : c1 ≤ dexpNat (N ^ 2 * Nat.log 2 N) (2 * C))
    (hc1' : c1' ≤ dexpNat (N ^ 2 * Nat.log 2 N) (2 * C)) :
    ((6 * toriConst N * c1 * c1') ^ 2) ^ (8 * N ^ 2) ≤
      dexpNat (N ^ 2 * Nat.log 2 N) (14 + 8 * C) :=
  J_leG hN (toriConst_le hN) hc1 hc1'

/-- The factor `6 (1 + ℓ₀)`, `ℓ₀ = a (k + 2) + b`. -/
theorem ell0_le {N C a b : ℕ} (hN : 2 ≤ N) (ha1 : 1 ≤ a) (ha : a ≤ N ^ C)
    (hb : b ≤ dexpNat (N ^ 2 * Nat.log 2 N) (2 * C)) :
    6 * (1 + (a * (escSteps N + 2) + b)) ≤ dexpNat (N ^ 2 * Nat.log 2 N) (17 + 4 * C) := by
  obtain ⟨-, h4l, hL4, hNl, -⟩ := L_facts hN
  set l := Nat.log 2 N
  set L := N ^ 2 * l with hLdef
  have hL1 : 1 ≤ L := by omega
  have h16 := sixteen_le_two_pow hL4
  have h12 : 12 ≤ dexpNat L 1 := le_dexpNat (by rw [one_mul]; omega)
  have haE : a ≤ dexpNat L (2 * C + 2) := by
    apply le_dexpNat
    calc a ≤ N ^ C := ha
      _ ≤ (2 ^ (2 * l)) ^ C := Nat.pow_le_pow_left hNl _
      _ = 2 ^ (2 * l * C) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ ((2 * C + 2) * L) :=
          Nat.pow_le_pow_right two_pos (by nlinarith [Nat.mul_le_mul_left C h4l])
  have hbE : b + 1 ≤ dexpNat L (1 + (2 * C + 2)) := by
    have hb' : b ≤ dexpNat L (2 * C + 2) := hb.trans (dexpNat_mono (by omega))
    have h1 := one_le_dexpNat L (2 * C + 2)
    calc b + 1 ≤ 2 * dexpNat L (2 * C + 2) := by omega
      _ ≤ dexpNat L 1 * dexpNat L (2 * C + 2) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := dexpNat_mul hL1 le_rfl (by omega)
  have hA : 1 ≤ a * (escSteps N + 2) :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  calc 6 * (1 + (a * (escSteps N + 2) + b)) ≤ 12 * a * (escSteps N + 2) * (b + 1) := by
        have : 12 * a * (escSteps N + 2) * (b + 1) = 12 * (a * (escSteps N + 2)) * (b + 1) := by
          ring
        rw [this]
        nlinarith
    _ ≤ dexpNat L (1 + (2 * C + 2) + 11 + (1 + (2 * C + 2))) :=
        mul_le_dexpNat hL1 (by omega) (by omega)
          (mul_le_dexpNat hL1 (by omega) (by omega)
            (mul_le_dexpNat hL1 le_rfl (by omega) h12 haE) (escSteps_add_two_le hN)) hbE
    _ ≤ _ := dexpNat_mono (by omega)

/-- The factor `ℓ₁ ^ K`, `ℓ₁ = 4 a`, `K = 8 N² j`. -/
theorem ell1_pow_le {N C a r : ℕ} (hN : 2 ≤ N) (hr : 1 ≤ r) (ha : a ≤ N ^ C) :
    (4 * a) ^ (8 * N ^ 2 * (Nat.log 2 (2 * r * N ^ 2) + 1)) ≤
      dexpNat (N ^ 2 * Nat.log 2 N) (18 + 16 * C) *
        r ^ ((16 + 16 * C) * (N ^ 2 * Nat.log 2 N)) := by
  obtain ⟨hl, h4l, hL4, hNl, hNL⟩ := L_facts hN
  set l := Nat.log 2 N
  set L := N ^ 2 * l with hLdef
  set j := Nat.log 2 (2 * r * N ^ 2) + 1
  set e := 8 * N ^ 2 * (2 + 2 * l * C) with hedef
  have h16 := sixteen_le_two_pow hL4
  have h4a : 4 * a ≤ 2 ^ (2 + 2 * l * C) := by
    calc 4 * a ≤ 4 * N ^ C := Nat.mul_le_mul_left _ ha
      _ ≤ 4 * (2 ^ (2 * l)) ^ C := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hNl _)
      _ = 2 ^ (2 + 2 * l * C) := by rw [← pow_mul, pow_add]; norm_num
  have hj : 2 ^ j ≤ 4 * r * N ^ 2 := by
    have := Nat.pow_log_le_self 2
      (Nat.mul_ne_zero (Nat.mul_ne_zero (by norm_num) (by omega)) (pow_ne_zero _ (by omega)) :
        2 * r * N ^ 2 ≠ 0)
    calc 2 ^ j = 2 * 2 ^ Nat.log 2 (2 * r * N ^ 2) := by simp only [j]; rw [pow_succ]; ring
      _ ≤ 2 * (2 * r * N ^ 2) := Nat.mul_le_mul_left _ this
      _ = 4 * r * N ^ 2 := by ring
  have hℓ : (4 * a) ^ (8 * N ^ 2 * j) ≤ (4 * N ^ 2) ^ e * r ^ e := by
    calc (4 * a) ^ (8 * N ^ 2 * j) ≤ (2 ^ (2 + 2 * l * C)) ^ (8 * N ^ 2 * j) :=
          Nat.pow_le_pow_left h4a _
      _ = (2 ^ j) ^ e := by rw [← pow_mul, ← pow_mul, hedef]; congr 1; ring
      _ ≤ (4 * r * N ^ 2) ^ e := Nat.pow_le_pow_left hj _
      _ = (4 * N ^ 2) ^ e * r ^ e := by rw [← mul_pow]; congr 1; ring
  have he : e ≤ (16 + 16 * C) * L := by
    rw [hedef, hLdef]
    nlinarith [Nat.mul_le_mul_left (N ^ 2) hl]
  have h4N : (4 * N ^ 2) ^ e ≤ dexpNat L (2 + (16 + 16 * C)) := by
    apply pow_le_dexpNat
    · apply le_dexpNat
      calc 4 * N ^ 2 ≤ 4 * 2 ^ L := Nat.mul_le_mul_left _ hNL
        _ ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ (2 * L) := by rw [← pow_add]; congr 1; ring
    · exact he.trans Nat.lt_two_pow_self.le
  calc (4 * a) ^ (8 * N ^ 2 * j) ≤ (4 * N ^ 2) ^ e * r ^ e := hℓ
    _ ≤ dexpNat L (18 + 16 * C) * r ^ ((16 + 16 * C) * L) :=
        Nat.mul_le_mul (h4N.trans (dexpNat_mono (by omega))) (Nat.pow_le_pow_right hr he)

/-- All constants of the large-`q` case, for any `κ ≤ 2 ^ 2 ^ (2 L)`, bounded by
`2 ^ 2 ^ (t L) r ^ (u L)` in `ℕ`. -/
theorem large_bound_natG {N C a b c1 c1' r κ : ℕ} (hN : 2 ≤ N)
    (hκ : κ ≤ dexpNat (N ^ 2 * Nat.log 2 N) 2) (hr : 1 ≤ r) (ha1 : 1 ≤ a)
    (ha : a ≤ N ^ C) (hb : b ≤ dexpNat (N ^ 2 * Nat.log 2 N) (2 * C))
    (hc1 : c1 ≤ dexpNat (N ^ 2 * Nat.log 2 N) (2 * C))
    (hc1' : c1' ≤ dexpNat (N ^ 2 * Nat.log 2 N) (2 * C)) :
    ((6 * κ * c1 * c1') ^ 2) ^ (8 * N ^ 2) *
        (6 * ((1 + (a * (escSteps N + 2) + b)) *
          (4 * a) ^ (8 * N ^ 2 * (Nat.log 2 (2 * r * N ^ 2) + 1)))) ≤
      dexpNat (N ^ 2 * Nat.log 2 N) (49 + 28 * C) *
        r ^ ((16 + 16 * C) * (N ^ 2 * Nat.log 2 N)) := by
  obtain ⟨-, -, hL4, -, -⟩ := L_facts hN
  set L := N ^ 2 * Nat.log 2 N
  have hL1 : 1 ≤ L := by omega
  have hD := mul_le_dexpNat hL1 (by omega) (by omega)
    (dexpNat_mul (t := 14 + 8 * C) (t' := 17 + 4 * C) hL1 (by omega) (by omega))
    (le_refl (dexpNat L (18 + 16 * C)))
  calc ((6 * κ * c1 * c1') ^ 2) ^ (8 * N ^ 2) *
        (6 * ((1 + (a * (escSteps N + 2) + b)) *
          (4 * a) ^ (8 * N ^ 2 * (Nat.log 2 (2 * r * N ^ 2) + 1))))
      = ((6 * κ * c1 * c1') ^ 2) ^ (8 * N ^ 2) *
          (6 * (1 + (a * (escSteps N + 2) + b))) *
          (4 * a) ^ (8 * N ^ 2 * (Nat.log 2 (2 * r * N ^ 2) + 1)) := by ring
    _ ≤ dexpNat L (14 + 8 * C) * dexpNat L (17 + 4 * C) *
          (dexpNat L (18 + 16 * C) * r ^ ((16 + 16 * C) * L)) :=
        Nat.mul_le_mul (Nat.mul_le_mul (J_leG hN hκ hc1 hc1') (ell0_le hN ha1 ha hb))
          (ell1_pow_le hN hr ha)
    _ = dexpNat L (14 + 8 * C) * dexpNat L (17 + 4 * C) * dexpNat L (18 + 16 * C) *
          r ^ ((16 + 16 * C) * L) := by ring
    _ ≤ dexpNat L (49 + 28 * C) * r ^ ((16 + 16 * C) * L) :=
        Nat.mul_le_mul_right _ (hD.trans (dexpNat_mono (by omega)))

/-- All constants of the large-`q` case, bounded by `2 ^ 2 ^ (t L) r ^ (u L)` in `ℕ`. -/
theorem large_bound_nat {N C a b c1 c1' r : ℕ} (hN : 2 ≤ N) (hr : 1 ≤ r) (ha1 : 1 ≤ a)
    (ha : a ≤ N ^ C) (hb : b ≤ dexpNat (N ^ 2 * Nat.log 2 N) (2 * C))
    (hc1 : c1 ≤ dexpNat (N ^ 2 * Nat.log 2 N) (2 * C))
    (hc1' : c1' ≤ dexpNat (N ^ 2 * Nat.log 2 N) (2 * C)) :
    ((6 * toriConst N * c1 * c1') ^ 2) ^ (8 * N ^ 2) *
        (6 * ((1 + (a * (escSteps N + 2) + b)) *
          (4 * a) ^ (8 * N ^ 2 * (Nat.log 2 (2 * r * N ^ 2) + 1)))) ≤
      dexpNat (N ^ 2 * Nat.log 2 N) (49 + 28 * C) *
        r ^ ((16 + 16 * C) * (N ^ 2 * Nat.log 2 N)) :=
  large_bound_natG hN (toriConst_le hN) hr ha1 ha hb hc1 hc1'

/-! ### From `ℕ` to `boundedRankBound` -/

theorem two_rpow_two_rpow_le {y z : ℝ} (h : y ≤ z) :
    (2 : ℝ) ^ ((2 : ℝ) ^ y) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ z) :=
  Real.rpow_le_rpow_of_exponent_le one_le_two (Real.rpow_le_rpow_of_exponent_le one_le_two h)

theorem cast_dexpNat (L t : ℕ) :
    (dexpNat L t : ℝ) = (2 : ℝ) ^ ((2 : ℝ) ^ ((t * L : ℕ) : ℝ)) := by
  rw [Real.rpow_natCast, show (2 : ℝ) ^ (t * L) = ((2 ^ (t * L) : ℕ) : ℝ) by push_cast; rfl,
    Real.rpow_natCast, dexpNat]
  push_cast
  rfl

theorem cast_le_boundedRankBound {N q D t u c : ℕ} (hN : 2 ≤ N) (hq : 2 ≤ q)
    (hD : D ≤ dexpNat (N ^ 2 * Nat.log 2 N) t *
      Nat.log 2 q ^ (u * (N ^ 2 * Nat.log 2 N)))
    (ht : t ≤ c) (hu : u ≤ c) : (D : ℝ) ≤ boundedRankBound c N q := by
  set L := N ^ 2 * Nat.log 2 N
  set Lr : ℝ := (N : ℝ) ^ 2 * Real.logb 2 N
  have hLr : (L : ℝ) ≤ Lr := by
    simp only [L, Lr]
    push_cast
    exact mul_le_mul_of_nonneg_left (Real.natLog_le_logb N 2) (by positivity)
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hr1 : 1 ≤ Nat.log 2 q := Nat.log_pos one_lt_two hq
  have hrq : (Nat.log 2 q : ℝ) ≤ Real.logb 2 q := Real.natLog_le_logb q 2
  have hlq : (1 : ℝ) ≤ Real.logb 2 q := le_trans (by exact_mod_cast hr1) hrq
  have hexp : ∀ s : ℕ, s ≤ c → ((s * L : ℕ) : ℝ) ≤ (c : ℝ) * Lr := by
    intro s hs
    push_cast
    calc (s : ℝ) * L ≤ c * L := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hL0
      _ ≤ c * Lr := mul_le_mul_of_nonneg_left hLr (Nat.cast_nonneg _)
  unfold boundedRankBound
  calc (D : ℝ) ≤ (dexpNat L t : ℝ) * (Nat.log 2 q : ℝ) ^ (u * L) := by exact_mod_cast hD
    _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ ((c : ℝ) * Lr)) * Real.logb 2 q ^ ((c : ℝ) * Lr) := by
      apply mul_le_mul
      · rw [cast_dexpNat]
        exact two_rpow_two_rpow_le (hexp t ht)
      · calc (Nat.log 2 q : ℝ) ^ (u * L) ≤ Real.logb 2 q ^ (u * L) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hrq _
          _ = Real.logb 2 q ^ ((u * L : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
          _ ≤ Real.logb 2 q ^ ((c : ℝ) * Lr) :=
              Real.rpow_le_rpow_of_exponent_le hlq (hexp u hu)
      · positivity
      · positivity

/-- `dexp c₀ N ≤ 2 ^ 2 ^ (2 ⌈|c₀|⌉ L)`. -/
theorem dexp_le_dexpNat {c₀ : ℝ} {N : ℕ} (hN : 2 ≤ N) :
    dexp c₀ N ≤ dexpNat (N ^ 2 * Nat.log 2 N) (2 * ⌈|c₀|⌉₊) := by
  obtain ⟨hl, -, -, -⟩ := log_facts hN
  rw [cast_dexpNat, dexp]
  apply two_rpow_two_rpow_le
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : Real.logb 2 N < Nat.log 2 N + 1 := by
    rw [Real.logb_lt_iff_lt_rpow one_lt_two hNpos]
    have := Nat.lt_pow_succ_log_self one_lt_two N
    rw [show ((Nat.log 2 N : ℝ) + 1) = ((Nat.log 2 N + 1 : ℕ) : ℝ) by push_cast; rfl,
      Real.rpow_natCast]
    exact_mod_cast this
  have hlog0 : 0 ≤ Real.logb 2 N :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (show 1 ≤ N by omega))
  have hl' : (1 : ℝ) ≤ Nat.log 2 N := by exact_mod_cast hl
  have hC : c₀ ≤ (⌈|c₀|⌉₊ : ℝ) := (le_abs_self c₀).trans (Nat.le_ceil _)
  have hC0 : (0 : ℝ) ≤ ⌈|c₀|⌉₊ := Nat.cast_nonneg _
  have hX0 : (0 : ℝ) ≤ (N : ℝ) ^ 2 * Real.logb 2 N := by positivity
  push_cast
  calc c₀ * ((N : ℝ) ^ 2 * Real.logb 2 N) ≤ ⌈|c₀|⌉₊ * ((N : ℝ) ^ 2 * Real.logb 2 N) :=
        mul_le_mul_of_nonneg_right hC hX0
    _ ≤ ⌈|c₀|⌉₊ * ((N : ℝ) ^ 2 * (2 * Nat.log 2 N)) := by
        apply mul_le_mul_of_nonneg_left _ hC0
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ = 2 * ⌈|c₀|⌉₊ * ((N : ℝ) ^ 2 * Nat.log 2 N) := by ring

/-! ### The large-`q` case -/

/-- **Lemma M** for `SL_n(F_q)`: the diameter bound from the growth theorem, with explicit
constants. -/
theorem cayleyDiam_le_large {n : Type} [Fintype n] [DecidableEq n] (hn : 2 ≤ Fintype.card n)
    {F : Type} [Field F] [Finite F] {S : Set (SpecialLinearGroup n F)} (hS : IsSymmGen S)
    {C₁ C₁' : ℝ} {a b : ℕ} (hC₁ : 1 ≤ C₁) (hC₁' : 1 ≤ C₁') (ha : 1 ≤ a)
    (hDE : ∀ A : Set (SpecialLinearGroup n F), IsSymmGen A → ∀ m : ℕ, 1 ≤ m →
      (∀ χ : Polynomial F, χ.Separable →
        ((A ^ m ∩ charpolyFibre χ).ncard : ℝ) ≤ C₁ *
          ((A ^ (a * m + b)).ncard : ℝ) ^ ((Fintype.card n : ℝ) / (Fintype.card n + 1))) ∧
      (∀ g : SpecialLinearGroup n F, IsRegSS g.val →
        ((A ^ m ∩ torusNonRegSS g).ncard : ℝ) ≤ C₁' *
          ((A ^ (a * m + b)).ncard : ℝ) ^
            (((Fintype.card n : ℝ) - 2) / ((Fintype.card n : ℝ) ^ 2 - 1))))
    {c1 c1' : ℕ} (hc1 : C₁ ≤ c1) (hc1' : C₁' ≤ c1') :
    cayleyDiam (SpecialLinearGroup n F) S ≤
      ((6 * toriConst (Fintype.card n) * c1 * c1') ^ 2) ^ (8 * Fintype.card n ^ 2) *
        (6 * ((1 + (a * (escSteps (Fintype.card n) + 2) + b)) *
          (4 * a) ^ (8 * Fintype.card n ^ 2 *
            (Nat.log 2 (2 * Nat.log 2 (Nat.card F) * Fintype.card n ^ 2) + 1)))) := by
  classical
  have := Fintype.ofFinite F
  have hκ : 1 ≤ toriConst (Fintype.card n) :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) (pow_ne_zero _ (by omega)))
  exact cayleyDiam_le_largeG hn (MonoidHom.id _) Function.injective_id Finite.one_lt_card hκ
    card_SL_le_pow_sq exists_isRegSS (fun g hg => card_conjTori_ge hn hg)
    (fun B hB => pow_three_eq_univ_of_card_ge hn B hB) hS hC₁ hC₁' ha hDE hc1 hc1'

/-! ### The theorem -/

/-- **Theorem 5.7** (BDH, `th:diam`) for `SL_d(F_q)`, i.e. Theorem 6.10 (`thm:boundedrankq`) of
Jezernik–Miščič for `SL`, relative to the dimensional estimate `DimEstimateSL`. -/
theorem boundedRankSLThm_of_dimEstimateSL (h : DimEstimateSL) : BoundedRankSLThm := by
  obtain ⟨c₀, C₁, C₁', a, b, Q₀, hsize, hDE⟩ := h
  refine ⟨((49 + 28 * ⌈|c₀|⌉₊ : ℕ) : ℝ), ?_⟩
  intro n _ _ hn F _ _ S hS
  set C := ⌈|c₀|⌉₊
  set N := Fintype.card n with hNdef
  obtain ⟨hC1, hC1u, hC1', hC1'u, ha1, hau, hbu, hQu⟩ := hsize N hn
  set L := N ^ 2 * Nat.log 2 N
  have hdexp : dexp c₀ N ≤ (dexpNat L (2 * C) : ℝ) := dexp_le_dexpNat hn
  have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
  have hr1 : 1 ≤ Nat.log 2 (Nat.card F) := Nat.log_pos one_lt_two hq2
  apply cast_le_boundedRankBound (t := 49 + 28 * C) (u := 16 + 16 * C) hn hq2 _ (by omega)
    (by omega)
  by_cases hq : Q₀ N < Nat.card F
  · refine (cayleyDiam_le_large hn hS hC1 hC1' ha1 (hDE n hn F hq) (Nat.le_ceil _)
      (Nat.le_ceil _)).trans (large_bound_nat hn hr1 ha1 ?_ ?_ ?_ ?_)
    · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      have : (a N : ℝ) ≤ ((N ^ C : ℕ) : ℝ) := by
        calc (a N : ℝ) ≤ (N : ℝ) ^ c₀ := hau
          _ ≤ (N : ℝ) ^ (C : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1
              ((le_abs_self c₀).trans (Nat.le_ceil _))
          _ = ((N ^ C : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
      exact_mod_cast this
    · exact_mod_cast hbu.trans hdexp
    · exact Nat.ceil_le.2 (hC1u.trans hdexp)
    · exact Nat.ceil_le.2 (hC1'u.trans hdexp)
  · have hqQ : (Nat.card F : ℝ) ≤ dexpNat L (2 * C) := by
      have : (Nat.card F : ℝ) ≤ Q₀ N := by exact_mod_cast not_lt.1 hq
      linarith
    have hqQ' : Nat.card F ≤ dexpNat L (2 * C) := by exact_mod_cast hqQ
    obtain ⟨hl, -, hN4, hN2⟩ := log_facts hn
    have hNL : N ^ 2 ≤ 2 ^ (1 * L) := by
      rw [one_mul]
      exact hN2.trans (Nat.pow_le_pow_right two_pos (by simp only [L]; nlinarith))
    calc cayleyDiam _ S ≤ Nat.card (SpecialLinearGroup n F) := hS.cayleyDiam_le_card
      _ ≤ Nat.card F ^ (N ^ 2) := card_SL_le_pow_sq
      _ ≤ dexpNat L (2 * C) ^ (N ^ 2) := Nat.pow_le_pow_left hqQ' _
      _ ≤ dexpNat L (2 * C + 1) := pow_le_dexpNat le_rfl hNL
      _ ≤ dexpNat L (49 + 28 * C) := dexpNat_mono (by omega)
      _ ≤ dexpNat L (49 + 28 * C) * Nat.log 2 (Nat.card F) ^ ((16 + 16 * C) * L) :=
          Nat.le_mul_of_pos_right _ (pow_pos hr1 _)

end BDH
