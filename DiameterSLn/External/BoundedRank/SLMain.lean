import DiameterSLn.External.BoundedRank.Growth.Main
import DiameterSLn.External.BoundedRank.DimEst.Interface

/-!
# Theorem 6.10 for `SL`, relative to the textbook facts
-/

namespace BDH

/-- **Theorem 6.10** (`thm:boundedrankq`) of Jezernik–Miščič for `SL_d(F_q)`, relative to the
textbook facts on varieties and Heintz's theorem. -/
theorem boundedRankSLThm_of_textbook (h : TextbookFacts) (hH : HeintzThm) : BoundedRankSLThm :=
  boundedRankSLThm_of_dimEstimateSL (dimEstimateSL_of_textbook h hH)

end BDH
