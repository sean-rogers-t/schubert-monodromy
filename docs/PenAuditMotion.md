# Independent review of one-input monodromy

Reviewed on 21 December 2026. The argument in [PenSymmetric](../Schubert/PenSymmetric.lean) proves full monodromy on a nonempty open of geometric flags for **each** chosen moving index. I found no missing hypothesis at a maximal condition and no step assuming that a restriction of a full action stays full.

## Where the vertical permutations come from

1. [PenNormal](../Schubert/PenNormal.lean) uses the full-support left relation in `FrameMap.Survives.local_data`. At the specified input `i`, take a nonzero entry `y (i,r)`. A unit velocity in lower first-column slot `.inl (i,r)` pairs with this entry, while all velocities in the image of the marked differential pair to zero. This gives a rational normal direction even if the tail is empty. The transverse-line argument in [FrameArcPolynomial](../Schubert/FrameArcPolynomial.lean) uses the height-one prime. A tangent velocity would extend to a derivation and hence belong to the differential image.
2. [PenShift](../Schubert/PenShift.lean) chooses a rational direction and offset **after** the nonzero family polynomial has been specified. The perturbation in `choose_dir` keeps some specialization nonzero and escapes the tangent image. Transcendental specialization then gives independent frame coordinates. The infinitely many rational offsets allow one with nonzero evaluation. The polynomial and the chosen direction and offset are rational, so `every_independent` works simultaneously on the entire independent-frame base. [PenPresent](../Schubert/PenPresent.lean) evaluates each shifted pencil at the negative offset to recover precisely the original frame.
3. [PenNear](../Schubert/PenNear.lean) supplies swaps over arbitrarily small neighborhoods of that fold. In [PenArc](../Schubert/PenArc.lean) the distinguished lift has distinct endpoints while the other `d−2` sections give distinct fixed points. This forces a transposition, also when `d=2`. The fold itself only has to determine a point of the open coefficient space. The nearby loops are the points required to lie in the covering base.
4. [PenTransfer](../Schubert/PenTransfer.lean) compares the endpoints of lifted loops under the given continuous map and fiber bijection. The covering of independent frames thereby gives arbitrary permutations on the **total family**, with the nearby swap at the same base point. [PenVertical](../Schubert/PenVertical.lean) uses the neighborhood from `PenTopo.local_vertical` to replace that swap loop by a vertical loop without changing its action.
5. [PenMotion](../Schubert/PenMotion.lean) obtains, for each path with transport `e` and vertical action `τ`, a vertical action `τ′` at the other end satisfying `e τ = τ′ e`. For loops in the total family, `e` may be any permutation, so all conjugates of the vertical swap are vertical. The ordered-pair argument and induction on products of swaps yield the full group on one line. Transport along paths supplied by `PenFamily.joined` gives fullness on every line of that family. The order of products agrees with `act_trans`, which applies the second path's action after the first.
6. [PenRestrict](../Schubert/PenRestrict.lean) factors the loops through the genuine restricted domain and identifies its fibers with the original fibers over those points. [PenActual](../Schubert/PenActual.lean) then moves the base point within that restricted domain. [PenMember](../Schubert/PenMember.lean) connects all transverse members including infinity whenever transverse. [PenMemberBasic](../Schubert/PenMemberBasic.lean) checks the exact geometric membership criterion and bijectivity. The solution permutation is transported by the explicit fiber equivalence `OneInput.identify`.

## Scope and boundary cases

The degree-one branch follows from positivity in `Divisorial.degree_classification`, the equality of rational and complex sheet counts, and the actual fiber cardinality. It uses constant loops on singleton fibers. Maximal moving conditions have zero-dimensional lower flag member and two-dimensional upper member. Both the normal direction and the two augmented columns remain available.

The rational family open is used for the motion argument. Extension of coefficients to ℂ in `OneInput.symmetric_open` takes place afterwards. [PenFlagOpen](../Schubert/PenFlagOpen.lean) tests polynomial openness on **all** adapted representatives and proves that nonempty opens meet. The conclusion is generic in the flag and the other input planes, and applies at every transverse member of each such pencil. Simple ramification of every bad member requires the separate branch argument.

## Lean checks

A separate local import checked 64 library declarations with `#print axioms`, including `OneInput.symmetric_open` and `OneInput.symmetric`. Their combined dependencies were exactly `propext`, `Classical.choice` and `Quot.sound`. Two additional scratch theorems compiled with the same dependencies.

| Case | Checked conclusion |
|---|---|
| (k=3, m=2), weights `[2,1,1,1,1]`, first index moving | The moving input is maximal, the domain satisfies the theorem, and the sheet count is greater than one by `degree_classification`. |
| (k=m=2), weights `[2,2]` | Either maximal input can move and `Symmetric P 1` holds on a nonempty flag open. |

This is a source and dependency review. Integrated compilation and whole-project kernel replay are separate verification steps.
