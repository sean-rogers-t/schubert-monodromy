# How many triple ranks test membership in monodromy?

Once a candidate permutation passes every pair comparison, **one triple test per balanced parent is necessary and sufficient** in the worst case to decide membership in the monodromy group. One row of pair dimensions gives both the minimum test count and the number of compatible subgroups.

[`ThreePlane.Place.schubert_rank_queries`](../ThreeGlobal.lean) applies to a nonempty geometric generic fiber of an ordinary Grassmannian Schubert problem with independent complete flags over algebraically closed constants of characteristic zero. It covers both the labeled solution planes and the field-valued points of the generic incidence fiber, using each point's underlying plane. The auxiliary declarations below are in `ThreePlane.Exchange.Wreath` unless qualified otherwise.

## Reading the counts

Let $G$ be the permutation image on $\Omega$, with solution planes $V_x$. Write $C$ for the permutations preserving every $p(x,y)=\dim(V_x\cap V_y)$. This is the 2-closure of $G$. For each ordered pair, a genuine group element can agree with the permutation on that pair. The witness may depend on the pair.

Choose any solution. Count other solutions by decreasing pair dimension, omitting empty bins. As in [the recovery theorem](RecoveryLean.md), `decodeCounts` recovers the full tower of subset actions from this list, innermost first. Call a layer $(N,j)$ balanced here when $N=2j$ and $j\ge2$. Its number of parents is the product of $\binom{N'}{j'}$ over all later layers. Let $r$ be the sum of the parent counts over balanced layers and $\ell$ the number of balanced layers. In Lean these are `mirrorCount` and `mirrorLayers`.

| Ordered counts | Decoded layers | Minimum tests $r$ | Index $[C:G]$ | Compatible subgroups |
|---|---|---:|---:|---:|
| $[4,1]$ | $(4,2)$ | 1 | 2 | 1 |
| $[4,1,6]$ | $(4,2),(2,1)$ | 2 | 4 | 2 |
| $[1,8,2]$ | $(2,1),(4,2)$ | 1 | 2 | 1 |

The one-point action has an empty list and needs no tests. The layer $(2,1)$ contributes nothing because complementation is already a permutation of letters.

## Which subgroups fit the pair table?

A [compatible subgroup](../ThreeGlobal/ExchangeCanonicalCompatible.lean) is a full tower action on the fixed labels whose consecutive pair-orbit numbers have the same strict order as $k-p(x,y)$. These numbers start at zero, count exchanges inside a parent, and add $j$ to the parent number across parents. Every number occurs in every row. Thus the strict order fixes the numbering, and the ordered counts fix the tower.

[`OrderedNumbers.compatible_eq`](../ThreeGlobal/ExchangeCanonicalCompatible.lean) identifies the compatible subgroups exactly as $uGu^{-1}$ for $u\in C$. With $\mathcal N$ the normalizer of $G$ in the entire symmetric group on $\Omega$, the formulas are

$$
   G\le\mathcal N\le C,\qquad [C:G]=2^r,\qquad [\mathcal N:G]=2^\ell,\qquad
   \#\{\text{compatible subgroups}\}=2^{r-\ell}.
$$

* In a single fiber every exchange isometry comes from letters, with the extra possibility of complementation at a balanced layer. Choices in distinct fibers are independent. This gives [`Tower.pair_index`](../ThreeGlobal/ExchangeClosureIndex.lean).
* Every permutation normalizing $G$ preserves the numbering. The least invariant partition admitting a nontrivial motion supported in one class identifies the parent fibers. The induced identifications inside them preserve exchange distance by [`ThreePlane.Exchange.Letters.Johnson.intrinsic`](../ThreeGlobal/ExchangeIntrinsic.lean). For $(4,2)$ the point stabilizer recognizes the complementary pair. Induction on the parent action gives [`Numbering.identify`](../ThreeGlobal/ExchangeCanonicalOrder.lean) and [`Tower.normalizer`](../ThreeGlobal/ExchangeCanonicalFull.lean).
* Conjugating a pure parent motion forces its source and target fibers to have equal orientations. Transitivity makes this choice uniform at each layer. Conversely a uniform complement commutes with letter permutations, allowing every genuine motion to be conjugated back into $G$. This leaves one bit per balanced layer in the normalizer. Orbit-stabilizer gives the subgroup count. See [`decoded_subgroups`](../ThreeGlobal/ExchangeCanonicalFlags.lean).

## The query and the sharp bound

Assume the candidate $u$ belongs to $C$. One query at a source triple $(x,y,z)$ returns

$$
   \dim(V_{ux}\cap V_{uy}\cap V_{uz}).
$$

[`SharpTests`](../ThreeGlobal/ExchangeBitsOptimal.lean) gives a fixed set of $r$ equilateral triples, where the three pair dimensions agree. The replies for $u,v\in C$ coincide on this set exactly when $vu^{-1}\in G$. Comparing with the identity therefore decides membership. This separates the $2^r$ right cosets $Gu$, even when several relabelings give the same subgroup. In general $G$ need not be normal in $C$.

The [orientation coordinates](../ThreeGlobal/ExchangeBitsCode.lean) index these cosets by independent bits at **source** parents. Each triple reply is constant or depends on just one bit. Within one parent only its local orientation matters. Across parents each fiber contains at most two marks. A letter permutation can match these by their pair data. The full product lifts the comparison on the three projected points, so the assertion follows by induction.

Flip one bit alone from the identity. By the [rank-table theorem](RankTableLean.md) some equilateral triple changes its reply. That test must distinguish the two values of this bit for every candidate. Selecting one witness per bit gives the upper bound. Missing any bit leaves a nongenuine candidate indistinguishable from the identity.

[`SharpTree`](../ThreeGlobal/ExchangeBitsOptimal.lean) gives the same worst-case bound for deterministic adaptive queries. The identity path must read every bit, even allowing arbitrary triples and repetitions. Otherwise the undetected single flip follows the same path. A decision to reject can occur earlier. The [explicit-coordinate check](../checks/ThreeGlobalRaw.lean), `ExplicitTestAudit.both`, also exhibits at least $2^{r-h}$ surviving cosets after $h\le r$ fixed comparisons with the identity.

The selection of witnesses is existential. The row counts give the minimum, with no algorithm here for choosing optimal triples from those counts alone. The lower bound concerns access to the candidate through individual triple replies. It does not cover direct inspection of the permutation, higher-order intersection queries, or numerical specializations of the flags.
