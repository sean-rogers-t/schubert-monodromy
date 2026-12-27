# Full classification in Lean

## The mathematical statement

Let $K$ be an algebraically closed field of characteristic zero. Label finitely many partitions $\lambda^i$ in a $k\times m$ rectangle and assume $\sum_i|\lambda^i|=km$. Take one independent generic complete flag for each label, including separate flags for repeated partitions. In $\mathrm{Gr}(k,k+m)$ impose
$$
  \dim(P\cap F^i_{m+j-\lambda^i_j})\ \ge j \qquad(1\le j\le k).
$$
Suppose there is a positive number of geometric generic solutions. The Galois image on the solutions, up to simultaneous relabeling, is obtained by the following finite recursion.

1. Start with the one-point action.
2. Given the action $Q$ on $I$, choose $N,j$ with $1\le j$ and $2j\le N$. Replace $I$ by $I\times \binom{[N]}j$. The new image consists of **all** permutations
   $$
             (i,A)\longmapsto (\delta i,\sigma_i A),
             \qquad \delta\in Q,\qquad (\sigma_i)_{i\in I}\in S_N^I.
   $$
   The letter permutations are independent even when $2j=N$.

Conversely every such action occurs. A single list of nonempty partitions in a proper Grassmannian realizes it simultaneously over all allowed fields. The same conclusions hold for the action on field-valued lifts to the determinantal incidence scheme. Equivalence always means a bijection conjugating the permutation images in both directions. No faithfulness of an initially given acting group is required.

The formal convention is $n=k+m$ and a row of index $t$ in `Fin k` is row $j=t+1$. The degree used in Lean is the cardinality of the geometric solution set over the generic flag cell. Finiteness and the scheme comparison are proved separately. The statement uses algebraic monodromy. There is no comparison theorem with complex topological loops in this formalization. The [arithmetic extension](ArithmeticLean.md) gives the same classification over all characteristic-zero constant fields and proves regularity of the generic splitting field. Neither result covers special flags, other homogeneous spaces or higher universes than the declared Lean types.

## Public declarations

For a short entry point, read [the standalone statement](../checks/ClassificationStatement.lean). It needs only Mathlib and has no parameter for a synchronization relation. A [separate Lean consumer](../checks/ClassificationConsumer.lean) proves it and checks the result on all closed determinantal presentations. See the [audit guide](ClassificationChecks.md) for the precise scope of both checks.

The first four entries are in [ThreeGlobal.lean](../ThreeGlobal.lean) under `ThreePlane.Place`.

| Declaration | What the checker sees |
|---|---|
| `schubert_full` | Given `Shape a n m` and positive `genericDegree`, both actions satisfy `Full`. |
| `schubert_chain` | The admissible subsets of intersection dimensions are totally ordered by inclusion. |
| `schubert_occurs_iff` | Over a specified field, occurrence on either set by some positive-degree shape is equivalent to `Full`. |
| `schubert_classification` | For a given action, `Full` is equivalent to simultaneous occurrence on both sets for one proper shape over every allowed field. |
| [`Realize.realize_both`](../ThreeGlobal/UniformRealization.lean) | The uniform realization is proved independently of the forward theorem. |
| [`Exchange.rankConstruction`](../ThreeGlobal/ExchangeRankConstruction.lean) | The rank hypothesis of the earlier reduction is itself a theorem. |
| [`Exchange.Problem.full`](../ThreeGlobal/ExchangeRankConstruction.lean) | Positive balanced packet problems on these flag-arm dimensions have full actions. |

[`Full`](../ThreeGlobal/ExchangeWreath.lean) is `Iterated false`. In a layer the allowed equivalence relation is forced to be equality. The two fields of the exact action law express containment in the indicated wreath image and realizability of every listed permutation. [`SameAction`](../ThreeGlobal/ExchangeImages.lean) allows two different acting groups. These definitions retain the action even for middle subsets and the one-point case.

## What ruled out synchronization

The earlier recursive theorem could allow one local permutation to control several different fibers. The additional proof works at a complete minimum-distance component. [RankTests](RankTests.md) covers covariance, the weight, observations and the exterior rectangle. [MixedRanks](MixedRanks.md) describes the group argument. Here are the steps connecting them.

**One orientation.** Fix a nearest inertia swap. [`uniform_orientation`](../ThreeGlobal/ExchangeGaugeChoice.lean) selects one of two sides. For this side the equation after substituting a generic family is absolutely prime, and the field comparison holds for a free mark of the nearest size. Absolute primality concerns substitution of an independent block over any field extension. Regularity concerns a preserved free mark of the specified rank on an independent family over an algebraically closed extension. It checks relative algebraic closedness in the pointed charts. Both properties refer to that same side. There is no assertion that both marked fields are regular.

**One tested family.** Choose an algebraically closed extension $E/K$ of at least countable transcendence degree and a generic family $M$ on the chosen side. Each rank divisor can be moved *separately* to this same family. [`at_left` and `at_right`](../ThreeGlobal/ExchangeReservoirMove.lean) descend a finite tuple of arrow and witness entries to a small field, embed it in $E$ and match the prescribed generic coordinates. This avoids having to embed a possibly enormous original field in $E$. The opposite family, root and linear functional can vary with the test.

**Two graphs.** In common coordinates with graphs $U,V$, the intersection is represented by $\ker(U-V)$ and the image by $\operatorname{im}(U-V)$. The two representations on the restriction agree on the common intersection. Those on the quotient agree modulo the common image. Thus universal perturbation identities imply equality of ordinary colors. Their converse needs a separate proof.

For packets with graphs $U,V$ in that order, write $C=V-U$ for the crossing (inclusion of the second followed by projection modulo the first), $B$ for the extension block, $M,N$ for the two diagonal blocks at the first packet. At the other packet the diagonal blocks are $M+BC,N-CB$, with the appropriate arrow endpoints. At an ordinary pair the cut coordinates are free. At a critical pair the full parameter count allows one relation. [Exterior dependence](../ThreeGlobal/ExchangeExterior.lean) forces this loss already among the intersection and exterior coordinates. The resulting [freedom of the remaining directions](../ThreeGlobal/ExchangeGaugeConsumers.lean) is precisely what permits compensation. Individual genericity of the two charts would not suffice.

For a change of $M$ killing the intersection, change the appropriate extension corner to hold the partner restriction fixed to first order. For a change of $N$ landing in the image, compensate in the other corner to hold the partner quotient fixed. The [inner](../ThreeGlobal/ExchangeGaugeInner.lean) and [outer](../ThreeGlobal/ExchangeGaugeOuter.lean) calculations keep the crossing fixed. Differentiating the coefficient minors against a nonzero stationary partner gives zero projective derivative. Freeness on the first marked chart and [characteristic-zero polynomial continuation](MarkedPrime.md) give the finite identities over arbitrary extensions. The partner's nonvanishing is proved at the comparison point. The reference polynomial of a test is nonzero. Universal coefficient minors still allow a zero polynomial at a special substitution, including a perturbation of that reference.

**Passing from longer to shorter.** Consider two distinct swaps of the same arrow-inertia element $h$. If $X,Y$ lie in the respective swaps and have equal colors with $d(X,hY)<d(X,Y)$, start at the shorter pair $X,hY$. Switching the second endpoint back gives the longer pair $X,h^2Y$, which is $X,Y$. Specialize the minors for that longer comparison over the common local model. At the critical pair the preceding argument gives universal dependence at the shorter slot. Flatness identifies the entire displacement vector. Return to the ordinary pair, where both polynomials are nonzero. See the two [specialization proofs](../ThreeGlobal/ExchangeGaugeRules.lean).

**Keeping the quantifiers.** For a displacement $c$, the tested slot is $\dim H-c$ on restrictions or $c$ on quotients. [`test_inside` and `test_outside`](../ThreeGlobal/ExchangeRankTests.lean) deduce the weight-zero conclusion from the corresponding ordinary pair. The nearest comparison uses absolute primality for the chosen equation. The reverse comparison uses regularity only at the nearest **mark**, while the equation may have another displacement. The test in the reverse comparison uses exactly the original $E,M$ and orientation.

[`has_rank_inside` and `has_rank_outside`](../ThreeGlobal/ExchangeRankConstruction.lean) therefore supply `big`, `generic`, `rank`, `stable`, `equal`, `nearest`, `specialize` and `shorter`. The [joint obstruction](../ThreeGlobal/ExchangeRankColor.lean) rules out self-dependence and mutual dependence. The [signed comparison](../ThreeGlobal/ExchangeWreathColorStep.lean) then excludes synchronization. Ordinary comparisons provide actual marks. `Problem.gap` converts comparisons at equal numerical distances to comparisons at the same full displacement vector. The smaller problem in the [degree induction](../ThreeGlobal/ExchangeRankInduction.lean) is independent by induction. The rank construction itself never assumes independence on a smaller fiber.

At the current level, signed matching initially allows one simultaneous letter permutation on an entire class of linked fibers. If inertia moves a parent within its class, matched labels and shortening force the forbidden mutual rank descent. With such moves excluded, the signed comparison in the preceding full layer rules out the last possible proper links, between complementary subsets. Only then can each local permutation be chosen independently.

## Dependency diagram and audit

```text
mixed prime + exact-rank incidence ideal → frame law on both sides
                 ↓                                ↓
    generic marked charts             weight, observation, differential
          ↓              ↘                        ↓
    scalar comparison     critical rectangle → compensated changes
          ↓                        ↓               ↓
  nearest and reverse tests   specialization   ordinary equality
                ↘                 ↓                 ↙
                  one side and one generic family
                                 ↓
                RankIncidence → rankConstruction
                                 ↓
   joint obstruction + signed comparison + induction on degree
                                 ↓
         packet equivalence → schubert_full → schubert_chain
                                 ↓
        realize_both → schubert_occurs_iff / schubert_classification
```

[`ExplicitFlagAudit.unrestricted` and `exact_list`](../checks/ThreeGlobalRaw.lean) use independent lower-unitriangular coordinates and a tower predicate on **sets of permutations**. The input predicate in `exact_list` has no group axioms. Its equality with the image is part of the conclusion. The incidence consumer specifies a closed immersion by testing determinantal equations on all affine test rings. It also identifies each lift with the plane it represents and intertwines the same field automorphism.

For verification see the [printed statements and axioms](../three-global-evidence/statements.txt), [expanded audit](../three-global-evidence/explicit.txt), [replay](../three-global-evidence/verification.txt) and [source fingerprints](../three-global-evidence/sources.json). Internal independent readings examined the sign of the two extension corrections, the field quantifiers, the distinction between minors and equality of defined lines, the complete-step hypotheses, and both directions of the permutation conclusion. Lean checks the project deductions. The [literature comparison](ClassificationAudit.md) is separate and implies neither priority nor external review.

See [tower recovery](RecoveryLean.md) for the verified consequences for the invariant partitions, pair orbits, image order and geometric distance distributions. The [unordered decoder](UnorderedLean.md) recognizes possible rows of counts with the exponent of two in the image order. The [solution field theorem](SolutionFieldLean.md) classifies all intermediate fields of one solution.

## Clean verification of the classification milestone

The first unrestricted proof was [committed at 2e795fa](https://github.com/sean-rogers-t/schubert-monodromy/commit/2e795fa6c536b5e7c1ef0df4fb982ed7db0ef4e1). A second run using the same snapshot and no previously built project modules recompiled all 978 library modules with warnings as errors. The 987 source fingerprints, printed statements, explicit-coordinate report and block checks were byte-identical to the committed reports. The per-module counts matched for all 11,790 kernel replay entries. The SHA256 of that source manifest was `e7fb8784a3fe193865950edc29dfd26f9f3a6f6c3508227467105cebc42df7a5`. Later commits add consequences of this theorem. The current build records include those extensions.
