# Audit of the fixed inputs and the one-plane action

Reviewed 21 December 2026. **I found no gap in the action or the order of generality.** For each chosen index $i$, [`Special.pencil_ordered`](../Schubert/PenOrder.lean) first permits a general tuple $F$ of all other inputs. For every such $F$ the transverse slice has full monodromy. For general bounds $A \subset M$ chosen after $F$, the whole pencil theorem holds with those exact stationary inputs. The open of bounds may depend on $F$.

## Which permutations are realized

[PenSlice](../Schubert/PenSlice.lean) restricts [the unmarked incidence projection](../Schubert/AnalyticProblem.lean) to all transverse tuples whose stationary subspaces equal $F$. The function `sliceSheets` removes the membership proofs and takes the underlying solution subspace. I checked this last equality by definitional reduction.

The input to `enlarge` is a pencil with full action. The inclusions of its transverse base and total space into the larger slice commute with projection. [`fiberEquiv`](../Schubert/PenRestrict.lean) identifies both fibers over a common input with the same unrestricted incidence fiber. Consequently [`full_transfer`](../Schubert/MonodromyTransfer.lean) sends each realizing loop and its lifts into the slice with the same endpoint permutation. This direction of transfer needs a bijection on the chosen fiber. It requires no surjectivity statement about the induced map of fundamental groups.

The transverse pencil supplies a base point. [`slice_joined`](../Schubert/PenSlicePath.lean) chooses identical frames at every fixed index, interpolates the moving frame and avoids a finite set of parameters. The polynomial certifies transversality at the start. At the other endpoint transversality follows directly from the given tuple, even if that polynomial vanishes there. Transport along these paths conjugates the action to every transverse base point of the slice.

Two independent Lean tests unpacked the topology and the action.

* Given a base tuple $b$ in the slice, evaluation at $i$ is an open embedding with image exactly the planes $L$ for which replacing $b_i$ by $L$ gives a transverse tuple. The inverse on that image reinserts the fixed coordinates.
* For any permutation $\pi$ of the actual solutions, a single loop $\gamma$ at $b$ fixes every other input at every time. For each solution $H$, there is a path in the restricted incidence above $\gamma$ from the sheet for $H$ to the sheet for $\pi(H)$. The proof takes a representative of the fundamental-group element and checks the endpoints of the covering lifts.

## Stationary tuples and bounds

[PenFixed](../Schubert/PenFixed.lean) uses subspaces of dimension $1+m-a_j$ for $j\ne i$. `FixedOpen` tests a polynomial neighborhood at every full-rank representative, in every finite linear coordinate system. The tests are substantive. Finite-dimensionality supplies coordinates, and once one pair of bounds is available every stationary tuple has representing matrices. The latter follows by replacing the stationary coordinates of an existing flag and applying `flagOf_surjective`.

The projection `stationary` preserves openness in both operations used here. Pullback of a stationary open uses a linear projection on frames. For the image of a flag open, `stationary_open` starts at any representative of a tuple in the image and retains the two bounds of a witnessing flag. Inserting these fixed bounds is affine linear. Pullback of the witnessing polynomial is nonzero at the given representative and guarantees membership in the image. Every nonempty stationary open has nonempty inverse image as soon as one flag exists. Hence the projected open meets every nonempty stationary open.

For $F$ in that image, [`in_order`](../Schubert/PenOrder.lean) starts with the joint good open $U$ and takes
$$
V_F=\{P\mid \operatorname{withStationary}(F,P)\in U\}.
$$
The map keeps both bounds and replaces all stationary planes by $F$. [`freeze_open`](../Schubert/PenFixed.lean) proves openness with the complementary affine substitution on matrices. A flag witnessing $F\in\operatorname{stationary}(U)$ lies in $V_F$. Nonempty matrix opens meet by [the flag comparison](../Schubert/PenZariski.lean) and [`opens_meet`](../Schubert/PenFlagOpen.lean). Membership in $V_F$ depends only on the two bounds. This last condition lets one replace the auxiliary stationary coordinates of any witness by $F$ while preserving membership. I checked in Lean that every nonempty matrix open depending only on the bounds meets the resulting good set **at a flag whose stationary tuple equals $F$**.

The proof of `FullMonodromy.symmetric` uses the homeomorphisms `exchange` and `exchangeTotal` to interchange the two membership tests. They preserve all plane coordinates. This lets the same joint good open supply both the slice action and the simple pencil theorem. The simple-branch conclusion concerns general pencils. No claim of simple branching on the entire Grassmannian slice is needed.

## Scheme and numerical statements

[PenConclusion](../Schubert/PenConclusion.lean) obtains `General.scheme_open` by converting matrix openness to adapted-frame openness and applying [`PenScheme.scheme_open`](../Schubert/PenScheme.lean). The equality is an exact inverse image on complex flags. `Special.pencil_scheme` includes a flag whose point belongs to the ambient scheme open, so the restriction is nonempty. The ambient product also parametrizes nonnested pairs of bounds. The theorem quantifies over flags lying in the open. Density is proved for the matrix tests on flags.

The standalone `Special.one_plane` states stationary generality with `FixedOpen`. I also checked that a stationary open is cut out by an ambient scheme open after inserting any fixed pair of valid bounds. This follows by applying the scheme comparison to its pullback under `stationary`. The argument needs no separate construction of a flag scheme.

The numerical versions use [`Special.count`](../Schubert/SpecialDegree.lean) and [`Presentation.degree_formula`](../Schubert/PresentationNumber.lean). The integral in the Schubert presentation equals the integer cast of the natural sheet count, so `Int.toNat_natCast` recovers the count exactly. The positivity and degree-one test are available in [`Special.pencil`](../Schubert/PenMain.lean). None of the one-input exports requires $a_i<m$.

## Verification scope

A fresh import of `Schubert.PenOrder` checked 37 library declarations and ten auxiliary results through Lean's standard input. The combined axiom set was `propext`, `Classical.choice` and `Quot.sound`. The auxiliary checks included the two action and topology tests above, identification of the solution plane, existence of stationary frames, equivalence with the matrix test after pullback, the fixed-bounds scheme comparison, simultaneous pencil and slice conclusions on one ambient open, the ordered witness test and two boundary cases.

| Boundary case | Checked conclusion |
| --- | --- |
| $k=m=1$, a single weight $1$ | The unique empty stationary tuple has the full one-sheet action. |
| $k=3$, $m=2$, weights $(2,1,1,1,1)$, first input moving | A stationary tuple with full action exists and the degree is greater than one, even though the moving condition is maximal. |

The auxiliary proofs were run in memory. After the review I exported the Grassmannian embedding and range statements in [PenSliceRange](../Schubert/PenSliceRange.lean). The open embedding also holds for an empty slice. A separate import checked the exact signatures and axioms of `slice_range`, `slice_open` and `slice_ambient`, with the same three axioms. Whole-project replay is a separate check.
