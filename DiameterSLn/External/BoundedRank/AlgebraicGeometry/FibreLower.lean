import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Hyperplane

/-!
# Fibre dimension, lower bound

Proof of the textbook fact `FibreDimLowerThm` (I1) of `External/BoundedRank/Textbook.lean` from
Mathlib (Mumford, Red Book, I.8 Thm 2).

* `vdim_le_vdim_add_of_isIrredComponent_zeros`: if `X` is irreducible and `C` is a component of
  the common zeros in `X` of `s` polynomials, then `dim X ≤ dim C + s` (induction on `s`, using
  `vdim_le_vdim_add_one_of_isIrredComponent_inter_zeroSet`).
* `exists_finite_fibres`: Noether normalisation `K[t₁, …, t_s] ↪ K[Y]` gives polynomials
  `z₁, …, z_s` with `s ≤ dim Y` whose common level sets in `Y` are finite (each coordinate is a
  root of a monic polynomial over `K[z]`).
* `fibreDimLowerThm`: with `Y = closure f(X)` and `gᵢ = zᵢ ∘ f - zᵢ(f x)`, a component of the
  fibre `X ∩ f⁻¹(f x)` is a component of `X ∩ {g₁ = ⋯ = g_s = 0}`, which is a finite union of
  fibres of `f`.
-/

open MvPolynomial

namespace BDH

section FibreLower

variable {K : Type} [Field K]

private theorem mem_vI_fl {ι : Type} {S : Set (ι → K)} {f : MvPolynomial ι K} :
    f ∈ vanishingIdeal K S ↔ ∀ x ∈ S, eval x f = 0 := by
  simp [mem_vanishingIdeal_iff, aeval_eq_eval]

private theorem eval_bind₁_fl {ι κ : Type} (φ : PolyMap K ι κ) (x : ι → K)
    (p : MvPolynomial κ K) : eval x (bind₁ φ p) = eval (φ.eval x) p := by
  induction p using MvPolynomial.induction_on <;> simp_all [PolyMap.eval]

/-- If an irreducible set `V` is mapped by `f` into a finite set and one point of `V` is mapped to
`y₀`, then all of `V` is mapped to `y₀`. -/
private theorem eval_eq_of_finite {ι κ : Type} {V : Set (ι → K)}
    (hV : (vanishingIdeal K V).IsPrime) (f : PolyMap K ι κ) {F : Set (κ → K)} (hF : F.Finite)
    {y₀ : κ → K} (himg : ∀ c ∈ V, f.eval c ∈ F) {c₀ : ι → K} (hc₀ : c₀ ∈ V)
    (h₀ : f.eval c₀ = y₀) : ∀ c ∈ V, f.eval c = y₀ := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact fun c _ => Subsingleton.elim _ _
  have hj : ∀ y : κ → K, y ≠ y₀ → ∃ j, y j ≠ y₀ j := fun y hy => Function.ne_iff.1 hy
  choose! j hj using hj
  let T := hF.toFinset.filter (· ≠ y₀)
  let H : MvPolynomial ι K := ∏ y ∈ T, (f (j y) - C (y (j y)))
  have hH : ∀ c, eval c H = ∏ y ∈ T, (f.eval c (j y) - y (j y)) := by
    intro c
    simp [H, PolyMap.eval, map_prod]
  have hHV : H ∉ vanishingIdeal K V := by
    intro h
    have := mem_vI_fl.1 h c₀ hc₀
    rw [hH, Finset.prod_eq_zero_iff] at this
    obtain ⟨y, hy, hy0⟩ := this
    rw [Finset.mem_filter] at hy
    rw [h₀, sub_eq_zero] at hy0
    exact hj y hy.2 hy0.symm
  intro c hc
  funext k
  have hmem : H * (f k - C (y₀ k)) ∈ vanishingIdeal K V := by
    rw [mem_vI_fl]
    intro c' hc'
    rw [map_mul, mul_eq_zero]
    by_cases hc'y : f.eval c' = y₀
    · right
      simp [← hc'y, PolyMap.eval]
    · left
      rw [hH, Finset.prod_eq_zero_iff]
      exact ⟨f.eval c', Finset.mem_filter.2 ⟨hF.mem_toFinset.2 (himg c' hc'), hc'y⟩, sub_self _⟩
  have h1 := (hV.mem_or_mem hmem).resolve_left hHV
  have h2 := mem_vI_fl.1 h1 c hc
  simpa [PolyMap.eval, sub_eq_zero] using h2

variable [IsAlgClosed K]

/-- **Iterated hypersurface sections.** If `X` is irreducible and `C` is an irreducible component
of the common zeros in `X` of `s` polynomials, then `dim X ≤ dim C + s`. -/
private theorem vdim_le_vdim_add_of_isIrredComponent_zeros {ι : Type} [Finite ι] :
    ∀ (s : ℕ) (X C : Set (ι → K)) (g : Fin s → MvPolynomial ι K), IsIrreducibleVariety X →
      IsIrredComponent C {x ∈ X | ∀ i, eval x (g i) = 0} → vdim X ≤ vdim C + s := by
  intro s
  induction s with
  | zero =>
    intro X C g hX hC
    have : X = C := hC.2.2 X hX (fun x hx => (hC.2.1 hx).1)
      (fun x hx => ⟨hx, fun i => i.elim0⟩)
    subst this
    simp
  | succ s ih =>
    intro X C g hX hC
    have hC1 : C ⊆ X ∩ zeroSet (g 0) := fun x hx => ⟨(hC.2.1 hx).1, (hC.2.1 hx).2 0⟩
    obtain ⟨X₁, hX₁, hCX₁⟩ := exists_isIrredComponent_superset hC.1 hC1
    have hC' : IsIrredComponent C {x ∈ X₁ | ∀ i : Fin s, eval x (g i.succ) = 0} := by
      refine ⟨hC.1, fun x hx => ⟨hCX₁ hx, fun i => (hC.2.1 hx).2 i.succ⟩,
        fun C' hC' h1 h2 => hC.2.2 C' hC' h1 fun x hx => ?_⟩
      obtain ⟨hx1, hx2⟩ := h2 hx
      refine ⟨(hX₁.2.1 hx1).1, fun i => ?_⟩
      exact Fin.cases (hX₁.2.1 hx1).2 (fun i => hx2 i) i
    have h1 := ih X₁ C (fun i => g i.succ) hX₁.1 hC'
    have h2 := vdim_le_vdim_add_one_of_isIrredComponent_inter_zeroSet hX (g 0) hX₁
    calc vdim X ≤ vdim X₁ + 1 := h2
      _ ≤ vdim C + s + 1 := add_le_add_left h1 1
      _ = vdim C + ((s + 1 : ℕ) : WithBot ℕ∞) := by push_cast; rw [add_assoc]

/-- **Finite fibres from Noether normalisation.** For an irreducible `Y`, there are `s ≤ dim Y`
polynomials `z₁, …, z_s` whose common level sets in `Y` are finite. -/
private theorem exists_finite_fibres {κ : Type} [Finite κ] (Y : Set (κ → K))
    (hY : IsIrreducibleVariety Y) :
    ∃ (s : ℕ) (z : Fin s → MvPolynomial κ K), (s : WithBot ℕ∞) ≤ vdim Y ∧
      ∀ y₀ : κ → K, {y ∈ Y | ∀ i, eval y (z i) = eval y₀ (z i)}.Finite := by
  classical
  have := hY.2
  let A := MvPolynomial κ K ⧸ vanishingIdeal K Y
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg K A
  let z : Fin s → MvPolynomial κ K := fun i =>
    Function.surjInv (Ideal.Quotient.mk_surjective (I := vanishingIdeal K Y)) (g (X i))
  have hz : ∀ i, Ideal.Quotient.mk (vanishingIdeal K Y) (z i) = g (X i) := fun i =>
    Function.surjInv_eq (Ideal.Quotient.mk_surjective (I := vanishingIdeal K Y)) _
  refine ⟨s, z, ?_, fun y₀ => ?_⟩
  · have h := ringKrullDim_le_of_isIntegral_of_injective g.toRingHom hint hinj
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_eq_fintype_card, Fintype.card_fin] at h
    exact h
  · let ψ : MvPolynomial (Fin s) K →+* K := MvPolynomial.eval (fun i => eval y₀ (z i))
    have hroot : ∀ j : κ, ∃ S : Finset K, ∀ y ∈ Y,
        (∀ i, eval y (z i) = eval y₀ (z i)) → y j ∈ S := by
      intro j
      obtain ⟨P, hPm, hP⟩ := hint (Ideal.Quotient.mk (vanishingIdeal K Y) (X j))
      refine ⟨(P.map ψ).roots.toFinset, fun y hy hyz => ?_⟩
      let ev : A →+* K := Ideal.Quotient.lift _ (MvPolynomial.eval y)
        (fun p hp => mem_vI_fl.1 hp y hy)
      have hevg : ev.comp g.toRingHom = ψ := by
        apply MvPolynomial.ringHom_ext
        · intro c
          have : g (C c) = Ideal.Quotient.mk (vanishingIdeal K Y) (C c) := by
            rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
            rfl
          rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, this]
          change eval y (C c) = ψ (C c)
          simp [ψ]
        · intro i
          rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← hz i]
          change eval y (z i) = ψ (X i)
          simp [ψ, hyz i]
      have h1 := congrArg ev hP
      rw [Polynomial.hom_eval₂, map_zero, hevg] at h1
      have h2 : ev (Ideal.Quotient.mk (vanishingIdeal K Y) (X j)) = y j :=
        eval_X (f := y) (n := j)
      rw [h2] at h1
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (hPm.map ψ).ne_zero, Polynomial.IsRoot,
        Polynomial.eval_map]
      exact h1
    choose S hS using hroot
    refine (Set.Finite.pi (t := fun j => (S j : Set K)) fun j => (S j).finite_toSet).subset ?_
    intro y hy
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Finset.mem_coe]
    exact fun j => hS j y hy.1 hy.2

/-- **(I1) Fibre dimension, lower bound.** If `X` is irreducible, `f` a polynomial map, `x ∈ X`
and `C` an irreducible component of the fibre `X ∩ f⁻¹(f x)`, then
`dim X ≤ dim C + dim (closure f(X))`. -/
theorem fibreDimLowerThm : FibreDimLowerThm := by
  intro K _ _ ι κ _ _ X f hX x hx C hC
  set Y := zcl (f.eval '' X)
  have hY := isIrreducibleVariety_zcl_image hX f
  obtain ⟨s, z, hs, hfin⟩ := exists_finite_fibres Y hY
  set y₀ := f.eval x
  let g : Fin s → MvPolynomial ι K := fun i => bind₁ f (z i) - MvPolynomial.C (eval y₀ (z i))
  have hg : ∀ x' i, eval x' (g i) = 0 ↔ eval (f.eval x') (z i) = eval y₀ (z i) := by
    intro x' i
    simp [g, eval_bind₁_fl, sub_eq_zero]
  have hCW : IsIrredComponent C {x' ∈ X | ∀ i, eval x' (g i) = 0} := by
    refine ⟨hC.1, fun c hc => ?_, fun C' hC' h1 h2 => hC.2.2 C' hC' h1 ?_⟩
    · obtain ⟨hcX, hcf⟩ := hC.2.1 hc
      exact ⟨hcX, fun i => (hg c i).2 (by rw [hcf])⟩
    · obtain ⟨c₀, hc₀⟩ := IsIrreducibleVariety.nonempty hC.1
      have himg : ∀ c ∈ C', f.eval c ∈ {y ∈ Y | ∀ i, eval y (z i) = eval y₀ (z i)} := by
        intro c hc
        obtain ⟨hcX, hcg⟩ := h2 hc
        exact ⟨subset_zcl _ ⟨c, hcX, rfl⟩, fun i => (hg c i).1 (hcg i)⟩
      have key := eval_eq_of_finite hC'.2 f (hfin y₀) himg (h1 hc₀) (hC.2.1 hc₀).2
      exact fun c hc => ⟨(h2 hc).1, key c hc⟩
  have h := vdim_le_vdim_add_of_isIrredComponent_zeros s X C g hX hCW
  calc vdim X ≤ vdim C + s := h
    _ ≤ vdim C + vdim Y := add_le_add_right hs _

end FibreLower

end BDH
