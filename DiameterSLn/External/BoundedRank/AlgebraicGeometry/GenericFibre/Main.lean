import DiameterSLn.External.BoundedRank.AlgebraicGeometry.GenericFibre.Localize
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.FibreLower

/-!
# Generic fibres

Proof of the textbook fact `GenericFibreThm` (I2) of `External/BoundedRank/Textbook.lean` from
Mathlib (Mumford, Red Book, I.8; Stacks 07NA).

Let `X` be irreducible, `f` a polynomial map, `Y = closure f(X)`, `A = K[Y] ⊆ B = K[X]`.

* `BDH.GenericFibre.relNoether_variety`: relative Noether normalisation
  (`BDH.RelNoether.exists_relNoether`): `G : A[t₁, …, t_s] ↪ B` extending `A ↪ B` and `a ≠ 0` in
  `A` such that `B[1/a]` is integral over `A[1/a][t]`.
* `BDH.GenericFibre.vdim_le_of_subset_fib`: for `y ∈ Y` with `a(y) ≠ 0`, the coordinate ring of
  every closed subset of the fibre over `y` is integral over `K[t₁, …, t_s]`, so its dimension is
  at most `s`.
* `BDH.GenericFibre.fib_nonempty`: for such `y` the fibre is nonempty (lying over, then the
  Nullstellensatz).
* `BDH.GenericFibre.vdim_add_le`: `dim Y + s ≤ dim X` (heights of maximal ideals, going-up in the
  localisation).
* `BDH.genericFibreThm`: with `Z' = {a = 0}`, combined with the lower bound `fibreDimLowerThm`.
-/

open MvPolynomial

namespace BDH

namespace GenericFibre

variable {K : Type} [Field K] {ι κ : Type}

private theorem mem_vI_gf {σ : Type} {S : Set (σ → K)} {p : MvPolynomial σ K} :
    p ∈ vanishingIdeal K S ↔ ∀ x ∈ S, eval x p = 0 := by
  simp [mem_vanishingIdeal_iff, aeval_eq_eval]

private theorem eval_bind₁_gf (φ : PolyMap K ι κ) (x : ι → K) (p : MvPolynomial κ K) :
    eval x (bind₁ φ p) = eval (φ.eval x) p := by
  induction p using MvPolynomial.induction_on <;> simp_all [PolyMap.eval]

/-- The comorphism `K[Y] → K[X]` of `f : X → Y`. -/
noncomputable def comor (X : Set (ι → K)) (Y : Set (κ → K)) (f : PolyMap K ι κ)
    (hXY : ∀ x ∈ X, f.eval x ∈ Y) :
    MvPolynomial κ K ⧸ vanishingIdeal K Y →+* MvPolynomial ι K ⧸ vanishingIdeal K X :=
  Ideal.Quotient.lift _
    ((Ideal.Quotient.mk _).comp (bind₁ f : MvPolynomial κ K →ₐ[K] MvPolynomial ι K).toRingHom)
    (by
      intro p hp
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, mem_vI_gf]
      intro x hx
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, eval_bind₁_gf]
      exact mem_vI_gf.1 hp _ (hXY x hx))

theorem comor_mk (X : Set (ι → K)) (Y : Set (κ → K)) (f : PolyMap K ι κ)
    (hXY : ∀ x ∈ X, f.eval x ∈ Y) (p : MvPolynomial κ K) :
    comor X Y f hXY (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (bind₁ f p) := rfl

/-- Evaluation `K[Y] → K` at a point `y ∈ Y`. -/
noncomputable def evY {Y : Set (κ → K)} (y : κ → K) (hy : y ∈ Y) :
    MvPolynomial κ K ⧸ vanishingIdeal K Y →+* K :=
  Ideal.Quotient.lift _ (MvPolynomial.eval y) (fun _ hp => mem_vI_gf.1 hp y hy)

theorem evY_mk {Y : Set (κ → K)} (y : κ → K) (hy : y ∈ Y) (p : MvPolynomial κ K) :
    evY y hy (Ideal.Quotient.mk _ p) = eval y p := rfl

/-- **Relative Noether normalisation for `f : X → Y`.** -/
theorem relNoether_variety [Finite ι] (X : Set (ι → K)) (Y : Set (κ → K)) (f : PolyMap K ι κ)
    (hXY : ∀ x ∈ X, f.eval x ∈ Y)
    (hmin : ∀ p, (∀ x ∈ X, eval (f.eval x) p = 0) → p ∈ vanishingIdeal K Y)
    [(vanishingIdeal K Y).IsPrime] :
    ∃ (s : ℕ) (a : MvPolynomial κ K ⧸ vanishingIdeal K Y)
      (G : MvPolynomial (Fin s) (MvPolynomial κ K ⧸ vanishingIdeal K Y) →+*
        MvPolynomial ι K ⧸ vanishingIdeal K X),
      a ≠ 0 ∧ Function.Injective G ∧ G.comp MvPolynomial.C = comor X Y f hXY ∧
        ∀ b, RelNoether.IntAfter G (G (MvPolynomial.C a)) b := by
  have hinj : Function.Injective (comor X Y f hXY) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [comor_mk, Ideal.Quotient.eq_zero_iff_mem, mem_vI_gf] at hc
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact hmin p fun x hx => by rw [← eval_bind₁_gf]; exact hc x hx
  have := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let xs : Fin (Fintype.card ι) → MvPolynomial ι K ⧸ vanishingIdeal K X :=
    fun k => Ideal.Quotient.mk _ (MvPolynomial.X (e.symm k))
  have hsurj : Function.Surjective (MvPolynomial.eval₂Hom (comor X Y f hXY) xs) := by
    intro b
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective b
    induction P using MvPolynomial.induction_on with
    | C c =>
      refine ⟨MvPolynomial.C (Ideal.Quotient.mk _ (MvPolynomial.C c)), ?_⟩
      rw [eval₂Hom_C, comor_mk]
      simp
    | add p q hp hq =>
      obtain ⟨p', hp'⟩ := hp
      obtain ⟨q', hq'⟩ := hq
      exact ⟨p' + q', by rw [map_add, hp', hq', map_add]⟩
    | mul_X p i hp =>
      obtain ⟨p', hp'⟩ := hp
      refine ⟨p' * MvPolynomial.X (e i), ?_⟩
      rw [map_mul, hp', map_mul, eval₂Hom_X']
      simp [xs]
  obtain ⟨s, a, G, ha, hG, hGC, hint⟩ := RelNoether.exists_relNoether _ hinj xs hsurj
  refine ⟨s, a, G, ha, hG, hGC, ?_⟩
  have : G (MvPolynomial.C a) = comor X Y f hXY a := by rw [← RingHom.comp_apply, hGC]
  rw [this]
  exact hint

section Fibre

variable {X : Set (ι → K)} {Y : Set (κ → K)} {f : PolyMap K ι κ} {hXY : ∀ x ∈ X, f.eval x ∈ Y}
  {s : ℕ} {a : MvPolynomial κ K ⧸ vanishingIdeal K Y}
  {G : MvPolynomial (Fin s) (MvPolynomial κ K ⧸ vanishingIdeal K Y) →+*
    MvPolynomial ι K ⧸ vanishingIdeal K X}

/-- Over a point `y` with `a(y) ≠ 0`, every closed subset of the fibre has dimension `≤ s`. -/
theorem vdim_le_of_subset_fib (hGC : G.comp MvPolynomial.C = comor X Y f hXY)
    (hint : ∀ b, RelNoether.IntAfter G (G (MvPolynomial.C a)) b) {y : κ → K} (hy : y ∈ Y)
    (hay : evY y hy a ≠ 0) {Cc : Set (ι → K)} (hC : Cc ⊆ fib X f y) :
    vdim Cc ≤ (s : WithBot ℕ∞) := by
  let F := MvPolynomial ι K ⧸ vanishingIdeal K Cc
  have hXC : vanishingIdeal K X ≤ vanishingIdeal K Cc :=
    vanishingIdeal_anti_mono fun x hx => (hC hx).1
  let ρ : (MvPolynomial ι K ⧸ vanishingIdeal K X) →+* F := Ideal.Quotient.factor hXC
  let ψ : MvPolynomial (Fin s) K →+* F :=
    MvPolynomial.eval₂Hom (algebraMap K F) (fun k => ρ (G (MvPolynomial.X k)))
  have hρ : ∀ p, ρ (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ p := fun p => rfl
  have hcomm : ρ.comp G = ψ.comp (MvPolynomial.map (evY y hy)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
      have hG' : G (MvPolynomial.C (Ideal.Quotient.mk _ p)) =
          Ideal.Quotient.mk _ (bind₁ f p) := by
        rw [← RingHom.comp_apply, hGC]
        rfl
      rw [RingHom.comp_apply, RingHom.comp_apply, hG', hρ, MvPolynomial.map_C, eval₂Hom_C,
        evY_mk]
      change Ideal.Quotient.mk _ (bind₁ f p) = Ideal.Quotient.mk _ (MvPolynomial.C (eval y p))
      rw [Ideal.Quotient.eq, mem_vI_gf]
      intro x hx
      obtain ⟨-, hfx⟩ := hC hx
      simp [eval_bind₁_gf, hfx]
    · intro k
      simp [ψ]
  have hψC : ∀ c : K, ψ (MvPolynomial.C c) = algebraMap K F c := fun c => eval₂Hom_C _ _ _
  have hψalg : ∀ c : K, ψ.IsIntegralElem (algebraMap K F c) := fun c => by
    rw [← hψC]
    exact ψ.isIntegralElem_map
  have hρa : ρ (G (MvPolynomial.C a)) = algebraMap K F (evY y hy a) := by
    rw [← RingHom.comp_apply, hcomm, RingHom.comp_apply, MvPolynomial.map_C, hψC]
  have hgen : ∀ i,
      ψ.IsIntegralElem (Ideal.Quotient.mk (vanishingIdeal K Cc) (MvPolynomial.X i)) := by
    intro i
    obtain ⟨N, hN⟩ := hint (Ideal.Quotient.mk _ (MvPolynomial.X i))
    have h1 := hN.map ρ
    rw [hcomm] at h1
    have h2 := h1.of_comp
    rw [map_mul, map_pow, hρa, hρ] at h2
    have h3 := (hψalg ((evY y hy a)⁻¹ ^ N)).mul ψ h2
    have : algebraMap K F ((evY y hy a)⁻¹ ^ N) *
        (algebraMap K F (evY y hy a) ^ N * Ideal.Quotient.mk _ (MvPolynomial.X i)) =
        Ideal.Quotient.mk (vanishingIdeal K Cc) (MvPolynomial.X i) := by
      rw [← mul_assoc, ← map_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ hay, one_pow, map_one,
        one_mul]
    rwa [this] at h3
  have hall : ψ.IsIntegral := by
    intro q
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective q
    induction P using MvPolynomial.induction_on with
    | C c => exact hψalg c
    | add p q hp hq => rw [map_add]; exact hp.add ψ hq
    | mul_X p i hp => rw [map_mul]; exact hp.mul ψ (hgen i)
  have h := ringKrullDim_le_of_isIntegral ψ hall
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  exact h

/-- Evaluation at `y` and `t = 0`. -/
private noncomputable def chi {Y : Set (κ → K)} (s : ℕ) (y : κ → K) (hy : y ∈ Y) :
    MvPolynomial (Fin s) (MvPolynomial κ K ⧸ vanishingIdeal K Y) →+* K :=
  MvPolynomial.eval₂Hom (evY y hy) (fun _ => 0)

private theorem chi_C {Y : Set (κ → K)} (s : ℕ) (y : κ → K) (hy : y ∈ Y)
    (c : MvPolynomial κ K ⧸ vanishingIdeal K Y) : chi s y hy (MvPolynomial.C c) = evY y hy c :=
  eval₂Hom_C _ _ _

private theorem chi_surjective {Y : Set (κ → K)} (s : ℕ) (y : κ → K) (hy : y ∈ Y) :
    Function.Surjective (chi s y hy) := fun c =>
  ⟨MvPolynomial.C (Ideal.Quotient.mk _ (MvPolynomial.C c)), by rw [chi_C, evY_mk, eval_C]⟩

/-- Over a point `y` with `a(y) ≠ 0`, the fibre is nonempty. -/
theorem fib_nonempty [IsAlgClosed K] [Finite ι] (hX : IsZariskiClosed X)
    (hG : Function.Injective G) (hGC : G.comp MvPolynomial.C = comor X Y f hXY)
    (hint : ∀ b, RelNoether.IntAfter G (G (MvPolynomial.C a)) b) {y : κ → K} (hy : y ∈ Y)
    (hay : evY y hy a ≠ 0) : (fib X f y).Nonempty := by
  let P := RingHom.ker (chi s y hy)
  have : P.IsPrime := RingHom.ker_isPrime _
  have haP : MvPolynomial.C a ∉ P := by
    rw [RingHom.mem_ker, chi_C]
    exact hay
  obtain ⟨Q, hQ, hPQ⟩ := RelNoether.exists_isPrime_map_le G hG (MvPolynomial.C a) hint P haP
  let J := Q.comap (Ideal.Quotient.mk (vanishingIdeal K X))
  have hJ : J.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨M, hM, hJM⟩ := J.exists_le_maximal hJ.ne_top
  obtain ⟨x, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.1 hM
  have hmem : ∀ p ∈ J, eval x p = 0 := fun p hp => mem_vI_gf.1 (hJM hp) x rfl
  refine ⟨x, ?_, ?_⟩
  · rw [← hX, mem_zeroLocus_iff]
    intro p hp
    rw [aeval_eq_eval]
    apply hmem
    change Ideal.Quotient.mk _ p ∈ Q
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hp]
    exact Q.zero_mem
  · funext j
    have hj : f j - MvPolynomial.C (y j) ∈ J := by
      change Ideal.Quotient.mk _ (f j - MvPolynomial.C (y j)) ∈ Q
      apply hPQ
      have : Ideal.Quotient.mk (vanishingIdeal K X) (f j - MvPolynomial.C (y j)) =
          G (MvPolynomial.C (Ideal.Quotient.mk _ (MvPolynomial.X j - MvPolynomial.C (y j)))) := by
        rw [← RingHom.comp_apply, hGC, comor_mk]
        simp
      rw [this]
      apply Ideal.mem_map_of_mem
      rw [RingHom.mem_ker, chi_C, evY_mk]
      simp
    have := hmem _ hj
    simpa [sub_eq_zero, PolyMap.eval] using this

/-- `dim Y + s ≤ dim X`. -/
theorem vdim_add_le [Finite κ] (hG : Function.Injective G)
    (hint : ∀ b, RelNoether.IntAfter G (G (MvPolynomial.C a)) b) {y : κ → K} (hy : y ∈ Y)
    (hay : evY y hy a ≠ 0) [(vanishingIdeal K Y).IsPrime] :
    vdim Y + (s : WithBot ℕ∞) ≤ vdim X := by
  let P := RingHom.ker (chi s y hy)
  have : P.IsMaximal := RingHom.ker_isMaximal_of_surjective _ (chi_surjective s y hy)
  have haP : MvPolynomial.C a ∉ P := by
    rw [RingHom.mem_ker, chi_C]
    exact hay
  have hPB := RelNoether.height_le_ringKrullDim G hG (MvPolynomial.C a) hint P haP
  have hH := RelNoether.height_comap_C_add_le s P
  let m := RingHom.ker (evY y hy)
  have hm : m.IsMaximal := RingHom.ker_isMaximal_of_surjective _ (fun c =>
    ⟨Ideal.Quotient.mk _ (MvPolynomial.C c), by rw [evY_mk, eval_C]⟩)
  have hmP : P.comap (MvPolynomial.C) = m := by
    ext c
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker, chi_C]
  have hA := ringKrullDim_le_height_of_isMaximal (K := K) m
  rw [← hmP] at hA
  calc vdim Y + (s : WithBot ℕ∞) ≤ ((P.comap MvPolynomial.C).height : WithBot ℕ∞) + s :=
        add_le_add_left hA _
    _ = (((P.comap MvPolynomial.C).height + s : ℕ∞) : WithBot ℕ∞) := by push_cast; rfl
    _ ≤ (P.height : WithBot ℕ∞) := by exact_mod_cast hH
    _ ≤ vdim X := hPB

end Fibre

end GenericFibre

open GenericFibre in
/-- **(I2) Generic fibres.** -/
theorem genericFibreThm : GenericFibreThm := by
  intro K _ _ ι κ _ _ X f hX
  set Y := zcl (f.eval '' X) with hYdef
  have hY := isIrreducibleVariety_zcl_image hX f
  have hXY : ∀ x ∈ X, f.eval x ∈ Y := fun x hx => subset_zcl _ ⟨x, hx, rfl⟩
  have hmin : ∀ p, (∀ x ∈ X, eval (f.eval x) p = 0) → p ∈ vanishingIdeal K Y := by
    intro p hp
    rw [mem_vI_gf]
    intro y hy
    have h1 : p ∈ vanishingIdeal K (f.eval '' X) := by
      rw [mem_vI_gf]
      rintro _ ⟨x, hx, rfl⟩
      exact hp x hx
    have := mem_zeroLocus_iff.1 hy p h1
    rwa [aeval_eq_eval] at this
  have := hX.2
  have := hY.2
  obtain ⟨s, a, G, ha, hG, hGC, hint⟩ := relNoether_variety X Y f hXY hmin
  obtain ⟨aT, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨zeroSet aT, isZariskiClosed_zeroSet aT, ?_, ?_⟩
  · intro hsub
    apply ha
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_vI_gf]
    intro y hy
    exact hsub hy
  · intro y hy hyZ
    have hay : evY y hy (Ideal.Quotient.mk _ aT) ≠ 0 := hyZ
    have hne := fib_nonempty hX.1 hG hGC hint hy hay
    refine ⟨hne, fun C hC => ?_⟩
    obtain ⟨x, hxX, hfx⟩ := hne
    have h1 := fibreDimLowerThm K ι κ X f hX x hxX C (by rw [hfx]; exact hC)
    have h2 := vdim_le_of_subset_fib hGC hint hy hay hC.2.1
    have h3 := vdim_add_le hG hint hy hay
    refine le_antisymm ?_ h1
    calc vdim C + vdim Y ≤ (s : WithBot ℕ∞) + vdim Y := add_le_add_left h2 _
      _ = vdim Y + s := add_comm _ _
      _ ≤ vdim X := h3

end BDH
