import ThreeGlobal.ExchangeComplexityExactDet

/-!
# Rectangle tensor control

The independent oracle fills skew tableaux in reading order. Each grade-compatible
triple contributes a single decimal digit. An off-grade nonzero or a coefficient
above nine leaves a visible error marker. The guards cover every ordered triple
in each listed rectangle. Reproduce with
`python -B checks/verify_complexity_tensor.py --fixture`.
-/

namespace ComplexityTensor

open ThreePlane.Compute.LR.Product

private def check (k m count visits bandVisits : ℕ) (expected : List String) : Bool :=
  let I := index k m
  let T := Atlas.build I
  let U := Atlas.Exact.build I
  let V := Atlas.Det.build I
  let cell := fun x y z : Part k m =>
    let v := Atlas.coeff T.1 x y z
    if v != Atlas.coeff U.1 x y z || v != Atlas.Det.coeff V.1 x y z then "!"
    else if size x + size y = size z then
      if v < 10 then toString v else "!"
    else if v = 0 then "" else "!"
  I.items.length == count && T.2 == visits && T.2 ≤ Atlas.multiplier k * count^3 &&
    U.2 == bandVisits && U.2 ≤ Atlas.Exact.multiplier k * count^2 * Hybrid.width k m &&
    (k+1) * Hybrid.width k m ^ 3 ≤ 2 * V.2 &&
    V.2 ≤ (2*k+1) * Hybrid.width k m ^ 3 &&
    String.join (I.items.flatMap fun x =>
      I.items.flatMap fun y => I.items.map (cell x y)) == String.join expected

-- Begin fixture from checks/verify_complexity_tensor.py
#guard check 0 0 1 1 1
  [ "1" ]
#guard check 0 5 1 1 1
  [ "1" ]
#guard check 4 0 1 31 6
  [ "1" ]
#guard check 1 5 6 864 93
  [ "111111111111111111111" ]
#guard check 2 3 10 10000 1577
  [ "11101001011001111111110011111110111111011010101100010110001101011110111011001101111" ]
#guard check 3 2 10 19000 3277
  [ "11100110100101111111011111011110101001110001110111101110111110101100101010101101111" ]
#guard check 3 3 20 152000 22407
  [ "1110100010101000101001000010010100010101000101111111101000111111101011101000101101001111",
    "1011110110110100101111110011111010010100111001001001001000100101001110000000000101110101",
    "0011111010110100001011011110110101111110101111211111100101111101001101101001011111000000",
    "1010101101110111001011010011011110110001001011000001001010000001010001000001010101001011",
    "01000011110100110101001010001101000010110101110011010111011010110001010010101101111" ]
-- End generated fixture

/-- Check actual transition ordering, including immediate and filtered cases. -/
private def supports (k m : ℕ) : Bool :=
  let I := index k m
  let first := Atlas.prep (Thunk.mk fun _ => I)
  let second := Atlas.Exact.prep (Thunk.mk fun _ => I)
  I.items.all fun x => I.items.all fun y =>
    let want := transitionAt I x y
    first.query x y == want && second.query x y == want &&
      Atlas.tests x y ≤ Hybrid.width k m

#guard supports 2 3

#print axioms Atlas.tensor
#print axioms Atlas.Exact.tensor
#print axioms Atlas.Exact.step_eq
#print axioms Atlas.step_eq
#print axioms Atlas.tests_le

end ComplexityTensor
