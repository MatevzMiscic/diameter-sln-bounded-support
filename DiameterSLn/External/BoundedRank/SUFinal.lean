import DiameterSLn.External.BoundedRank.SU.Main
import DiameterSLn.External.BoundedRank.SLFinal
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Reduction
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.Prod
import DiameterSLn.Paper.TransvectionQ

/-!
# Theorem 6.10 for `SU`, unconditionally

`BoundedRankSUThm` (Jezernik–Miščič, Theorem 6.10 for `SU_d(q)`, `d ≥ 2`), proved from Mathlib
alone:

* `d ≥ 3`: `boundedRankSUThm_of_textbook` with the textbook facts and Heintz's theorem obtained as
  in `External/BoundedRank/SLFinal.lean` (constant `c = 189`);
* `d = 2`: `SU_2(q) ≅ SL_2(q)` and Theorem 6.10 for `SL_2` (`cayleyDiam_unitary_dim2_le` with
  `boundedRankSLThm`).

The constant is the maximum of the two (`boundedRankBound_mono_c`).
-/

namespace BDH

/-- **Theorem 6.10 for `SU_d(q)`**, `d ≥ 2`: the hypothesis `BoundedRankSUThm` of the main project
holds. -/
theorem boundedRankSUThm : BoundedRankSUThm := by
  have hHyp := degreeHypersurfaceThm_of_prod degreeProdThm
  obtain ⟨c3, h3⟩ := boundedRankSUThm_of_textbook
    (textbookFacts_of_degree hHyp (degreeImageThm_of_hyp hHyp) (degreeFibreThm_of_hyp hHyp)
      degreeProdThm)
    heintzThm
  obtain ⟨c2, h2⟩ := cayleyDiam_unitary_dim2_le boundedRankSLThm
  refine ⟨max c2 c3, fun n _ _ hn p _ e he S hS => ?_⟩
  have hq2 : 2 ≤ p ^ e :=
    (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (by omega) p)
  rcases (by omega : Fintype.card n = 2 ∨ 3 ≤ Fintype.card n) with h | h
  · exact (h2 n h p e he S hS).trans (boundedRankBound_mono_c (le_max_left _ _) hq2)
  · exact (h3 n h p e he S hS).trans (boundedRankBound_mono_c (le_max_right _ _) hq2)

end BDH
