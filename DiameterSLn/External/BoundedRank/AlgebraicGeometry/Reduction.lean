import DiameterSLn.External.BoundedRank.SLMain
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Products
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.IdentityComponent
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Hyperplane
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.SLIrredDim
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.FibreLower
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.GenericFibre.Main
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Tangent.Group
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.Bezout
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.FibreImage
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.Heintz

/-!
# Reduction of the textbook facts

The eight dimension and group-theoretic textbook facts are proved; Theorem 6.10 for `SL` then
depends only on the four degree facts and Heintz's theorem.
-/

namespace BDH

/-- The textbook facts follow from the four degree facts (the other eight are proved). -/
theorem textbookFacts_of_degree (h1 : DegreeHypersurfaceThm) (h2 : DegreeImageThm)
    (h3 : DegreeFibreThm) (h4 : DegreeProdThm) : TextbookFacts :=
  ⟨fibreDimLowerThm, genericFibreThm, hyperplaneSectionThm, h1, h2, h3, h4, dimProdThm,
    irredProdThm, sLIrredDimThm, identityComponentThm, tangentDimThm⟩

/-- **Theorem 6.10 for `SL`**, relative to the four degree facts and Heintz's theorem. -/
theorem boundedRankSLThm_of_degree (h1 : DegreeHypersurfaceThm) (h2 : DegreeImageThm)
    (h3 : DegreeFibreThm) (h4 : DegreeProdThm) (hH : HeintzThm) : BoundedRankSLThm :=
  boundedRankSLThm_of_textbook (textbookFacts_of_degree h1 h2 h3 h4) hH

/-- **Theorem 6.10 for `SL`**, relative only to the degree of a product (`DegreeProdThm`); every
other textbook fact and Heintz's theorem are proved. -/
theorem boundedRankSLThm_of_prod (hProd : DegreeProdThm) : BoundedRankSLThm :=
  have hHyp := degreeHypersurfaceThm_of_prod hProd
  boundedRankSLThm_of_degree hHyp (degreeImageThm_of_hyp hHyp) (degreeFibreThm_of_hyp hHyp)
    hProd heintzThm

end BDH
