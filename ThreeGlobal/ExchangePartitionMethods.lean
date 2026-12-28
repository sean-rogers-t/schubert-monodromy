module

public import ThreeGlobal.ExchangeAlgorithmDepth
public import ThreeGlobal.ExchangeCompactRanks
public import ThreeGlobal.ExchangeOpenTest
public import ThreeGlobal.ExchangeAccelerated
public import ThreeGlobal.ExchangeAlgorithmWrapNormalize
public import ThreeGlobal.ExchangeOpposite
public import ThreeGlobal.ExchangeJacobianCodeClassify

/-!
# Executable computation of Grassmannian Schubert monodromy

The raw classifier is `ThreePlane.Compute.classify`. Its correctness theorems are
`classify_failure`, `classify_empty`, `classify_one`, `classify_positive`,
`classify_parameters` and `classify_unique`. The independent computation
`ThreePlane.Exchange.Algorithm.byPackets` has the same result on all inputs
by `byPackets_eq`. `ThreePlane.Compute.Row.fromDegree_eq` shows that ordinary degree
certificates suffice, without any supplied pair data. Use `ThreePlane.Compute.accelerated`
for opposite flags and nested extensions, and `ThreePlane.Compute.statistics`
for ordered counts and the group order. See the separate explicit
flag consumer in checks.
-/
