module

public import ThreeGlobal.ExchangeAlgorithmDepth
public import ThreeGlobal.ExchangeCompactRanks
public import ThreeGlobal.ExchangeOpenTest

/-!
# Executable computation of Grassmannian Schubert monodromy

The raw classifier is `ThreePlane.Compute.classify`. Its correctness theorems are
`classify_failure`, `classify_empty`, `classify_one`, `classify_positive`,
`classify_parameters` and `classify_unique`. The independent computation
`ThreePlane.Exchange.Algorithm.byPackets` has the same result on all inputs
by `byPackets_eq`. See the separate explicit flag consumer in checks.
-/
