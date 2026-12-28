module

public import ThreeGlobal.ExchangePartitionMethods
public import ThreeGlobal.ExchangeStarRun
public import ThreeGlobal.ExchangeWindowAlgorithm
public import ThreeGlobal.ExchangeTightContrast
public import ThreeGlobal.ExchangeTightRealize

/-!
# Local computations of Grassmannian Schubert monodromy

* `ThreePlane.Compute.LocalTests.byWindow` recovers the entire
  permutation action. `withLimit` also returns its arity budget.
* `ThreePlane.Exchange.Wreath.Local.support_iff` identifies the exact
  information in the support of all ordinal distance tables on at most
  L points for L at least three. `determines_iff` handles all arities.
* `ThreePlane.Exchange.Wreath.Local.eight_contrast` gives a uniform
  lower bound for actual numerical distance tables at fixed height,
  even with the rectangle, degree and number of flags known.
* `ThreePlane.Compute.LocalTests.byCliques` and
  `ThreePlane.Compute.Star.byStars` are independent decoding strategies.
-/
