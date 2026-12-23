import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Reduction
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.Prod

/-!
# [BDH21] for `SL_N`: the textbook facts, proved
-/

namespace BDH21

open BDH

/-- All textbook facts (`BDH.TextbookFacts`), proved in the repository. -/
theorem textbookFacts : TextbookFacts :=
  have hHyp := degreeHypersurfaceThm_of_prod degreeProdThm
  textbookFacts_of_degree hHyp (degreeImageThm_of_hyp hHyp) (degreeFibreThm_of_hyp hHyp)
    degreeProdThm

end BDH21
