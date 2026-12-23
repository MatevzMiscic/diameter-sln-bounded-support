import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Reduction
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.Prod

/-!
# Theorem 6.10 for `SL`, unconditionally

`BoundedRankSLThm` (Jezernik–Miščič, Theorem 6.10 for `SL_d(F_q)`; Bajpai–Dona–Helfgott, Theorem
5.7), proved from Mathlib alone.
-/

namespace BDH

/-- **Theorem 6.10 for `SL_d(F_q)`**: the hypothesis `BoundedRankSLThm` of the main project
holds. -/
theorem boundedRankSLThm : BoundedRankSLThm :=
  boundedRankSLThm_of_prod degreeProdThm

end BDH
