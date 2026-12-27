# What survives without primitivity?

For notation and the input hypotheses see the [primitive theorem](Exchange.md). The distinction that matters here is between the action of the stabilizer of one component and the permutations that can be made while **fixing all other components pointwise**. Determining every stabilizer image alone would leave open whether the permutations in two components must agree.

The stronger [full classification](ClassificationLean.md) rules out the synchronization allowed by the intermediate result below.

## The all-rank theorem

Work with independent generic flags, positive degree and algebraically closed constants of characteristic zero. The [public theorem](../ThreeGlobal.lean) `schubert_recursive` proves that the actual permutations, both on the solution planes and on the incidence fiber, admit the following construction. Start at one point. If the preceding group acts as $Q$ on $I$, choose a $Q$-invariant equivalence $\mathcal B$ on $I$, and a $j$-subset level $1\le j\le N/2$. Replace the points by pairs
$$
 (i,A)\in I\times\binom{[N]}{j},\qquad
 (i,A)\longmapsto(\pi i,\sigma_{[i]}A).
$$
Every $\pi\in Q$ and **every** choice of a letter permutation $\sigma_C\in S_N$ for each class $C$ occurs. Conversely every geometric permutation has this form. The [independent statement](../checks/ThreeGlobalRaw.lean) uses an inductive predicate on sets of permutations, arbitrary bijections of labels and explicit membership of letters. It starts at the matrices giving the flags.

The full case allows separate permutations for every $i$. By `schubert_full_iff` it occurs precisely when any two admissible subsets of the attainable pair dimensions are comparable by inclusion. See the [pair and triple test](Blocks.md). The new direction uses the recursive theorem. A nonsingleton synchronization class would give incomparable equivalences, by grouping copies along the original fibers and along corresponding subset labels.

The [small ranges](../ThreeGlobal.lean) in `schubert_full_small` are consequences of the bound on pair orbits and the chain test. They include all problems with $\min(k,n-k)\le5$, increasing to 8 with at most three flags, and all problems with at most three pair orbits including the diagonal. Full here means full at every wreath step. The stronger conclusion $G=S_d$ requires at most two pair orbits.

## The connected nearest graph

For a problem of degree $d>1$, join two solutions if their intersection has the largest attainable dimension for a distinct pair. If the resulting graph is connected, the action is $S_N$ on $j$-subsets. The [triple test](../ThreeGlobal/ExchangeConnected.lean) detects this hypothesis. The only admissible set of pair dimensions containing that nearest dimension must be the whole set of attainable dimensions. In particular the only imprimitive possibility here is the **middle layer** $N=2j$ with $j\ge2$. Its invariant partition pairs each set with its complement. There are $j+1$ orbits on ordered pairs and $d=\binom{2j}{j}$.

The Lean declarations `schubert_middle` and `schubert_uncut` cover both the geometric and the incidence actions.

## One level in either direction

[Problem.component](../ThreeGlobal/ExchangePartMap.lean) starts with a nonempty balanced problem on generic arrows and a connected component of the graph of least positive displacement. If this component is not complete, it identifies its vertices with $j$-subsets, $2\le j\le N/2$. Adjacency means changing one letter. The component stabilizer acts on these vertices by **all and only** the permutations induced by $S_N$. At $N=2j$ one cannot silently include the extra graph automorphism given by complementation.

Conversely, for any $1\le j\le N/2$, impose the same rectangle of $j$ rows of width $N-j$ at four independent flags in $\mathrm{Gr}(2j,2N)$. [Four.realize](../ThreeGlobal/ExchangeExample.lean) and [Four.family](../ThreeGlobal/ExchangeExampleFamily.lean) give the action and simultaneous letter identification in characteristic zero. The decomposition of a solution using two complementary $N$-planes and the two remaining graphs reduces the problem to invariant subspaces of a generic endomorphism. The formal proof checks the passage to full flags, the solution equations and the full permutation image. [Four.primitive_realization](../ThreeGlobal/ExchangeExample.lean) includes degree, pair rank and primitivity in its conclusion. Thus the primitive list has both necessity and realization. This is a formal verification of a geometric construction, with literature context in [the comparison](ClassificationAudit.md).

The [full realization theorem](RealizationLean.md) now covers arbitrary sequences of independent levels. The same list of partitions realizes the prescribed tower over every algebraically closed field of characteristic zero. This is an inverse construction. It does not exclude synchronization in a problem given in advance.

## Induction on the number of solutions

```text
balanced subobjects of rank r on generic arrows
  ├─ degree one → point
  └─ canonical reduction at nearest displacement b
       ├─ noncomplete → faces, smaller degree, same kernel
       │                  → transport consecutive subset levels
       └─ complete → collapse cliques, smaller degree
                          → vertical inertia at a fixed mark
                          → exact layer with possible synchronization
```

The rank after canonical reduction can differ from the initial Schubert rank. The smaller problems need only be balanced subobject problems on **the same** ambient arrows. The argument does not apply an induction hypothesis restricted to Schubert partitions.

* **Noncomplete.** Orient by taking smaller subsets. Lower or upper cuts give the adjacent level. [Incidences](../ThreeGlobal/ExchangeView.lean) identify the faces with $(j-1)$-subsets in each component. [Counting and kernel comparison](../ThreeGlobal/ExchangeSmaller.lean) give $d'(N-j+1)=dj$ and the same action kernel. In particular $0<d'<d$, even at the middle level. [Transport](../ThreeGlobal/ExchangeConsecutive.lean) keeps track of the correspondence of letters, including changes of component. Equality of kernel orders would not suffice to determine the permutation action.
* **Complete.** [Triangles and common cuts](../ThreeGlobal/ExchangeClique.lean) and [degree descent](../ThreeGlobal/ExchangeDecrease.lean) give a smaller balanced rank whose points are precisely the cliques. A [single transposition](../ThreeGlobal/ExchangeSimple.lean) of two nearest solutions, supported just there, suffices to restore this level with independent symmetric groups. Conjugation reaches every ordered nearest pair. A [signed involution](../ThreeGlobal/ExchangeWreathSigns.lean) over the identity on the cliques is weaker. It has one preferred end of each swapped pair, and those ends are closer to one another than to the opposite ends. A nonidentity such element suffices for the [recursive class allowing synchronized permutations](../ThreeGlobal/ExchangeRecursion.lean).

[Problem.full_of_isolated](../ThreeGlobal/ExchangeInduction.lean) is conditional on the isolated transposition hypothesis for all required clique problems. The unconditional result [schubert_obstruction](../ThreeGlobal.lean) applies to **both** Schubert actions. A failure would imply a [balanced counterexample](../ThreeGlobal/ExchangeObstruction.lean) of no larger degree, with complete nearest components and a strictly smaller, already classified quotient. For the full theorem it would have no such transposition. For the synchronized version every signed involution over that quotient would act trivially. The two conclusions concern the corresponding failures separately.

## Why the vertical inertia lemma is needed

Even generators with good signs can act between cliques. As a test take three pairs labeled by bits, with the group of even bit flips extended by permutations of the three indices. Give distinct points distance one in the same pair and two otherwise. Generators exchange two pairs by either matching of their bits and fix the third. Their products generate the even flips. For each generator take the two points of the first exchanged pair as preferred ends. Both swaps have distance two, and the two preferred ends are closer to one another than to their partners across the pairs. Every nonidentity vertical element flips two pairs and cannot satisfy this strict comparison for its two swaps. Thus signed, homogeneous generation alone cannot supply the missing vertical element. This abstract example makes no claim about occurrence as Schubert monodromy.

The [divisorial generator proof](BranchLean.md) supplies signed generation. [Motion at a fixed mark](MixedLabels.md) rules out the horizontal obstruction. Together they imply [Problem.recursive](../ThreeGlobal/BranchExposed.lean) for all positive balanced ranks on the given star. Thus the failure for the synchronized version above is impossible. The [joint rank argument](MixedRanks.md) now proves full independence using the [geometric rank tests](RankTests.md) and the [specialization argument](ClassificationLean.md). See [Full](Full.md) for the written approach. See the [public declarations](../checks/ThreeGlobalGuide.lean), [expanded audit](../checks/ThreeGlobalRaw.lean) and [kernel replay](../three-global-evidence/verification.txt).
