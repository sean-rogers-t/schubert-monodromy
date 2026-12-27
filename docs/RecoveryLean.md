# Recovering the action up to relabeling

**Lean result.** Work under the hypotheses of the [classification](ClassificationLean.md). Pick one solution $P$. Count **other** solutions $Q$ by $\dim(P\cap Q)$, in descending order, dropping empty bins. This one list determines the entire permutation action up to relabeling. No dimensions, spacings, equations for the field or generators for the group need accompany the list.

This is a deduction within this project, with [public Lean statements](../ThreeGlobal.lean) `schubert_tower` and `schubert_recovery`. The result applies to the generic geometric action. It gives no test for the arithmetic monodromy of a specialization. No claim of priority or independent external review is made.

## Precisely which data suffice?

Record layers as $(N,j)$ with $1\le j\le N/2$, **innermost first**, where $S_N$ acts on $j$-subsets. Each parent has its own independent copy. The empty list describes a point. Write $D_-$ and $D_+$ for the products of $\binom Nj$ over the layers strictly inside and strictly outside the specified layer, respectively.

| Input | Determination up to permutation equivalence |
|---|---|
| Ordered list of positive counts at any one solution | Unique, including the order of the layers |
| Equivalence of ordered pairs under simultaneous transport, with the full lattice of invariant partitions | Exactly $2^m$ possibilities, as below |
| The preceding data with a support indicator on each partition interval | Unique |
| The pair partition and the order of the permutation **image** | Unique |

In the second row each ordered pair is an element of $\Omega^2$. We know which ordered pairs belong to the same orbit, without an order on those orbits. This distinction matters even for six solutions. Relabel the six two-subsets of four letters by three pairs of complementary subsets. The two actions $S_4$ on those subsets and the full pair-preserving group $S_2\wr S_3$ have identical pair partitions. Their orders are $24$ and $48$. Their **ordered** geometric count lists are $[4,1]$ and $[1,4]$.

## Reading partitions and ordered-pair orbits

For invariant equivalence relations $S\le R$, record whether some group element acts nontrivially on $S$-classes with support inside one $R$-class. Starting with singletons, take the least invariant $R$ with this property. At a full layer such an $R$ is exactly equality of parent. Indeed a local letter permutation realizes the support. A group element moving parents moves points over distinct parents. A nontrivial letter permutation inside a parent cannot act only inside a single proper block of the subset action. In the middle case the possible complementary pairs have to be checked here. This is the content of `Exact.bottom` and its support lemmas.

There are $j+1$ ordered-pair orbits inside that relation, including the diagonal. The class size $\binom Nj$ then determines $N$. Pass to the action on classes and repeat. The proof transports the indicators to quotient actions. Merely recording support in the original set would lose the information at a later quotient. See [the reading](../ThreeGlobal/ExchangeRecoverRead.lean), [the indicator](../ThreeGlobal/ExchangeRecoverDecoration.lean) and `Full.same_iff_partitionData`. The latter gives an equivalence of **existence** of identifications. A particular bijection preserving the data need not conjugate the groups.

For bare pair data, expand each $(4,2)$ to consecutive layers $(2,1),(3,1)$. Two full towers have the same pair data after a bijection of points if and only if the expanded lists are equal. The invariant partitions alone add no further distinctions since they are equivalence relations that are unions of pair orbits. In the common expanded list, let $m$ count occurrences of the consecutive word $(2,1),(3,1)$. These occurrences are disjoint. Each can be packed back into $(4,2)$ or left as two layers, with every resulting list [realizable on ordinary Grassmannians](../ThreeGlobal/ExchangeRecoverAlternatives.lean). This gives the exact $2^m$ count. See `Tower.pairData_iff`, `Tower.pairPartitions_iff` and `Tower.alternative_count`.

The order of the group image is $\prod (N!)^{D_+}$. This uses faithfulness of the letter action and full independence over the parents. Expanding a $(4,2)$ multiplies the order by $2^{D_+}$. At the first difference between two packings the change of exponent exceeds the sum of all possible changes farther out. Consequently equal orders remove the entire ambiguity. See [order loss](../ThreeGlobal/ExchangeRecoverLoss.lean) and `Full.same_iff_pairs_order`.

## Why one geometric row works

A [numbering](../ThreeGlobal/ExchangeNumberBase.lean) gives paired points the label zero on the diagonal. For points over the same parent it gives the number $u$ of letters exchanged. For distinct parents it gives $j$ plus the label of the parents. The full group makes equality of labels equivalent to equality of ordered-pair orbits. To use the geometric data one still has to prove that these particular labels increase strictly with $\rho(P,Q)=k-\dim(P\cap Q)$. Knowing just the number of orbits would not establish their order.

We prove a slightly stronger assertion by induction on degree. For **each** pair of consecutive labels $u,u+1$ one inertia move $g$ supplies points $x,y$, both moved, with $x,y$ of label $u$ and $x,gy$ of label $u+1$ and strictly greater distance. Different comparisons may use different moves.

1. Within one parent a signed move on its subsets supplies strict comparisons in succession. Nearest exchanges and the sign comparison rule force the oriented slice used in `Exact.order_step`. The proof checks that an involution with multiple disjoint transpositions cannot be used as if it were a single transposition.
2. The smaller balanced problem has an aligned parent action and an inner $(N,j-1)$ layer when $j>1$. If $j=1$, there is just the parent action. Identifying a layer by its intrinsic least supported partition permits removing the first $j-1$ labels in the induction data without identifying different systems of subset coordinates.
3. For the boundary comparison, the smaller step moving a parent gives a whole fiber with constant sign. Use two disjoint $j$-subsets in this fiber, possible because $2j\le N$. Moving the second endpoint takes the pair out of its parent.
4. Beyond this boundary both parents must move, since an unmoved endpoint at the parent level would give equal parent labels by invariance. Lift each endpoint by an aligned mark. The mixed comparison with offset transfers the strict inequality to the lifts. The lifted points need not be chosen by an equivariant global section.

[Aligned problems](../ThreeGlobal/ExchangeStairs.lean), [consecutive steps](../ThreeGlobal/ExchangeNumberSteps.lean) and [the geometric induction](../ThreeGlobal/ExchangeNumberGeometric.lean) prove `Problem.numbering`. Invariance of $\rho$ now orders **every** pair by its label. The positive counts from a fixed point are the concatenation of the lists
$$
     D_- \binom ju \binom{N-j}u,\qquad u=1,\ldots,j .
$$
Choose the removed and inserted letters and then choose any descendant. The degree is one plus the sum of the counts. The number of positive bins is $\sum j$ and satisfies $2\sum j\le\min(k,n-k)$, strengthened to $3\sum j\le\min(k,n-k)$ for at most three flags.

## Executable inverse and its scope

For a nonempty remaining list with the inner degree removed, let $v$ be its first count, $w$ its second if present. For $j=1$ either $w$ is absent or $v+1$ divides $w$. For $j>1$,
$$
 v=j(N-j),\qquad 4w=v(j-1)(N-j-1).
$$
Here $0<(j-1)(N-j-1)<v+1$, so $v+1$ cannot divide $w$. This gives $N=v+1-4w/v$ in the second case. Use the smaller integral root for $j$, strip the level and divide out its degree. The [total decoder](../ThreeGlobal/ExchangeDecodeList.lean) verifies the re-encoding before accepting. The converse realization identifies its accepted lists with the possible generic count lists over the whole class of problems. Determining these counts directly from input partitions without access to the solutions is a [different calculation](Algorithm.md).

```lean
import ThreeGlobal
open ThreePlane.Exchange.Wreath
#eval decodeCounts [4, 1]     -- some [(4, 2)]
#eval decodeCounts [1, 4]     -- some [(2, 1), (3, 1)]
#eval decodeCounts []         -- some []
#eval decodeCounts [0]        -- none
```

## Dependency diagram and controls

```text
unrestricted Full ──> Tower ──> Reads, uniqueness, order
                        │            └─> partition intervals
                        ├─> pair partition ─> six-point expansion ─> alternatives
                        └─> subset valencies ─────────────────────────────┐
aligned transforms + signed inertia ─> Steps ─> geometric ordering ─────┤
generic flag planes ↔ packets ↔ incidence lifts ─────────────────────────┘
                      ↓
             one-row count formula + verified arithmetic inverse
                      ↓
        schubert_tower, schubert_recovery, flagCounts_classify
```

The [independent consumer](../checks/ThreeGlobalRaw.lean) constructs planes by coordinate rank inequalities in independent unitriangular matrices. `ExplicitDistanceAudit.raw_decode` counts them using a filter on the entire range of possible distances. It identifies the resulting tower simultaneously for the coefficientwise action and for lifts of the generic incidence map. `ExplicitRecoveryAudit.raw_alternatives` uses a second test comparing equality of intersection dimensions on arbitrary pairs, without assigning a geometric order to the dimensions. The [verification evidence](../three-global-evidence/verification.txt) includes the public signatures, type and proof dependency audits and project kernel replay.

The [unordered decoder](UnorderedLean.md) proves that even the multiset of counts at one point carries exactly the information in the unnamed pair partition. The [labeled theorem](RankTableLean.md) recovers the actual permutations using triples. The [field of a solution](SolutionFieldLean.md) gives the corresponding chain of intermediate extensions.
