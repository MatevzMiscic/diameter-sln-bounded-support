import DiameterSLn.External.Steinberg.Flag
import DiameterSLn.External.Steinberg.AbstractAut
import DiameterSLn.External.Steinberg.Main

/-!
# `SteinbergThm` is proved (`thm:steinberg`)

Every automorphism of the abstract group `PGL_N(F̄_p)`, `N ≥ 3`, is `Int(h) ∘ f̃ ∘ γ^ε`
(Steinberg, *Lectures on Chevalley groups*, Thm 30, type A): `exists_inner_normalize` (Flag.lean)
makes it preserve `U`, `U⁻`, `T`, and `exists_decomp_of_preserves` (AbstractAut.lean) decomposes the
normalised automorphism. With `steinbergThm_of_classification` (Main.lean: Lang and twisted Lang)
this proves `SteinbergThm`.
-/

open Matrix

namespace Cited.Steinberg

theorem autClassification (p : ℕ) [Fact p.Prime] (n : Type) [Fintype n] [DecidableEq n] (o : n)
    (hn : 3 ≤ Fintype.card n) : AutClassification (AlgebraicClosure (ZMod p)) n o := by
  intro σ
  let _ := chosenLinearOrder n
  obtain ⟨h, hU, hU', hT⟩ := exists_inner_normalize p o σ
  obtain ⟨h', f, ε, hd⟩ := exists_decomp_of_preserves o hn _ hU hU' hT
  refine ⟨h⁻¹ * h', f, ε, fun A => ?_⟩
  have key : σ = (MulAut.conj (toPGL o h))⁻¹ * (MulAut.conj (toPGL o h) * σ) := by group
  have e2 : MulAut.conj (toPGL o h) * σ =
      MulAut.conj (toPGL o h') * pglMapEquiv o f * gammaPGL o ^ ε := MulEquiv.ext hd
  rw [key, e2, map_mul, map_inv, map_mul (MulAut.conj), map_inv]
  simp only [mul_assoc]

/-- **`SteinbergThm` holds.** -/
theorem steinbergThm : SteinbergThm :=
  steinbergThm_of_classification fun p _ n _ _ o hn => autClassification p n o (by omega)

end Cited.Steinberg
