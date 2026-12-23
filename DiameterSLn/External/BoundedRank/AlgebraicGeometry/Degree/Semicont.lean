import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.Semicont.Points
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.Semicont.Abstract

/-!
# Semicontinuity of the number of points of finite fibres (SG′)

* `BDH.exists_ne_zero_le_ncard_fib`: let `X ⊆ 𝔸^σ` be irreducible of dimension `|τ|` and
  `Φ : 𝔸^σ → 𝔸^τ` a polynomial map with a finite nonempty fibre over `y₀`. Then outside the zeros
  of some `h ≠ 0` in `K[τ]` the fibres are finite and have at least as many points as the fibre
  over `y₀`.

Proof, with `R = K[τ]`, `A = K[X]`; steps 2–4 are the algebraic statement
`exists_ne_zero_card_le_of_finite_fibre`
(`External/BoundedRank/AlgebraicGeometry/Degree/Semicont/Abstract.lean`), phrased with `K`-points `A
→ₐ[K] K` (`External/BoundedRank/AlgebraicGeometry/Degree/Semicont/Points.lean` translates between
these and points of `X`).
1. `R → A` is injective (`fibComor_injective`, from `fibreDimLowerThm`).
2. The primes of `A` over `y₀` are the ideals of the points of the fibre (`exists_eq_ker_ptEv`,
   Nullstellensatz), so `A` is quasi-finite over `R` at each of them and Zariski's main theorem
   gives `r_x` with `r_x(x) ≠ 0`, `r_x` and all `r_x ^ m a` integral
   (`exists_zmp_of_finite_primesOver`).
3. `θ = ∑ c_x r_x ^ m_x δ_x` is integral and separates the points of the fibre (`δ_x` vanishes at
   the other points, `exists_separating`); a power `θ' = θ ^ (q ^ n)` has a minimal polynomial `g`
   over `R` that is separable over `Frac R` (`exists_pow_separable`) and still separates them, so
   `deg g ≥ #fib X Φ y₀`.
4. LIFT (`exists_lift`, `exists_finset_card_eq_natDegree`): generically every root of `g(y, ·)`
   is the value of `θ'` at a point over `y`, and `g(y, ·)` has `deg g` roots; finiteness
   (`finite_values`): generically `r_x` does not vanish on the fibre, so each coordinate takes
   finitely many values.

The resultant is replaced by a Bézout identity `U g + V g' = d` with denominators cleared
(`exists_ne_zero_of_separable_map`). The lift of a root goes through one maximal ideal `Q` of the
integral closure `B` and the isomorphism `B[1/r] = A[1/r]` (`exists_ringHom_extend`).
-/

open MvPolynomial

namespace BDH

section Semicont

variable {K : Type} [Field K] [IsAlgClosed K]

/-- **SG′: semicontinuity of the number of points of finite fibres.** Let `X ⊆ 𝔸^σ` be an
irreducible variety of dimension `|τ|` and `Φ : 𝔸^σ → 𝔸^τ` a polynomial map whose fibre over `y₀`
is finite and nonempty. Then there is `h ≠ 0` in `K[τ]` such that for every `y` with `h(y) ≠ 0`
the fibre over `y` is finite with at least as many points as the fibre over `y₀`. -/
theorem exists_ne_zero_le_ncard_fib {σ τ : Type} [Fintype σ] [Fintype τ]
    {X : Set (σ → K)} (hX : IsIrreducibleVariety X) (hdim : vdim X = Fintype.card τ)
    (Φ : PolyMap K σ τ) {y₀ : τ → K} (hfin : (fib X Φ y₀).Finite)
    (hne : (fib X Φ y₀).Nonempty) :
    ∃ h : MvPolynomial τ K, h ≠ 0 ∧ ∀ y, eval y h ≠ 0 →
      (fib X Φ y).Finite ∧ (fib X Φ y₀).ncard ≤ (fib X Φ y).ncard := by
  classical
  have := hX.2
  have : Fintype (fib X Φ y₀) := hfin.fintype
  let P : Finset ((MvPolynomial σ K ⧸ vanishingIdeal K X) →ₐ[K] K) :=
    Finset.univ.image fun z : fib X Φ y₀ => ptEv z.1 z.2.1
  have hPcard : P.card = (fib X Φ y₀).ncard := by
    rw [Finset.card_image_of_injective _ (fun z w h => Subtype.ext (by
      simpa [ptOf_ptEv] using congrArg ptOf h)), Finset.card_univ,
      Set.ncard_eq_toFinset_card', Set.toFinset_card]
  obtain ⟨h, h0, hgen⟩ := exists_ne_zero_card_le_of_finite_fibre (K := K)
    (R := MvPolynomial τ K) (A := MvPolynomial σ K ⧸ vanishingIdeal K X)
    (algRA := (fibComor X Φ).toRingHom.toAlgebra)
    (fun k => (fibComor X Φ).commutes k) (fibComor_injective hX hdim Φ hfin hne)
    (aeval y₀) P
    (by
      intro ψ hψ s
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hψ
      change ptEv _ _ (fibComor X Φ s) = _
      rw [ptEv_fibComor, z.2.2, aeval_eq_eval])
    (Finset.univ_nonempty_iff.2 hne.to_subtype |>.image _)
    (fun Q hQ hQp => by
      obtain ⟨x, hx, rfl⟩ := exists_eq_ker_ptEv hX.1 Φ hfin Q (fun g hg => by
        have : g ∈ RingHom.ker (aeval y₀ : MvPolynomial τ K →ₐ[K] K) := by
          rw [RingHom.mem_ker, aeval_eq_eval]; exact hg
        rw [← hQp] at this
        exact this)
      exact ⟨ptEv x hx.1, Finset.mem_image.2 ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩, rfl⟩)
  refine ⟨h, h0, fun y hy => ?_⟩
  have hχ : aeval y h ≠ 0 := by rwa [aeval_eq_eval]
  obtain ⟨hvals, S, hScard, hS⟩ := hgen (aeval y) hχ
  have hfiny : (fib X Φ y).Finite := by
    refine (Set.Finite.pi fun i => hvals (Ideal.Quotient.mk _ (MvPolynomial.X i))).subset ?_
    intro x hx
    simp only [Set.mem_pi, Set.mem_univ, true_implies]
    intro i
    refine ⟨(ptEv x hx.1 : _ →+* K), RingHom.ext fun g' => ?_, by simp [ptEv_mk]⟩
    change ptEv x hx.1 (fibComor X Φ g') = aeval y g'
    rw [ptEv_fibComor, hx.2, aeval_eq_eval]
  refine ⟨hfiny, ?_⟩
  have hsub : ((S.image ptOf : Finset (σ → K)) : Set (σ → K)) ⊆ fib X Φ y := by
    intro x hx
    obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.1 hx
    refine ⟨ptOf_mem hX.1 ψ, polyMap_eval_ptOf Φ ψ fun g' => ?_⟩
    rw [← aeval_eq_eval]
    exact hS ψ hψ g'
  calc (fib X Φ y₀).ncard = P.card := hPcard.symm
    _ ≤ S.card := hScard
    _ = (S.image ptOf).card := (Finset.card_image_of_injective _ ptOf_injective).symm
    _ = ((S.image ptOf : Finset (σ → K)) : Set (σ → K)).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ (fib X Φ y).ncard := Set.ncard_le_ncard hsub hfiny

end Semicont

end BDH
