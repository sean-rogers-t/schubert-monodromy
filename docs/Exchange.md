# From a Schubert problem to a symmetric group on subsets

For imprimitive actions see the [full classification in Lean](ClassificationLean.md).

## Result

Fix an algebraically closed field of characteristic zero and independent complete flags. Let $d>1$ be the geometric generic degree of an ordinary Grassmannian problem of total codimension $k(n-k)$. All input flags are labeled. Write $\Omega$ for its solutions and $G$ for the image of the geometric Galois action.

**Theorem.** The action is primitive if and only if there are integers $1\le j$, $2j\le N$, with $2j<N$ when $j>1$, and a bijection
$$
          \Omega \simeq \binom{[N]}{j}
$$
under which the permutations in $G$ are **exactly** those induced by all permutations of $[N]$. The pair $(j,N)$ is unique in this range. If $T$ is the set of attainable central intersection dimensions, then
$$
                    j=|T|-1,\qquad \binom{N}{j}=d.
$$
These are theorems about the action, stronger than an identification of its abstract group. Primitivity means that every invariant equivalence relation is equality or the universal relation.

The entry points are `ThreePlane.Place.schubert_primitive`, `primitive_parameters` and `schubert_primitive_iff` in [ThreeGlobal.lean](../ThreeGlobal.lean). They cover both the solution planes and the field lifts of the actual incidence morphism. The [raw consumer](../checks/ThreeGlobalRaw.lean) restates the implication directly for subspaces satisfying the flag conditions and tests a candidate permutation in both directions. The [block test](Blocks.md) decides the primitivity hypothesis. The result concerns the algebraic generic action. None of its hypotheses posits a Johnson graph, a splitting field of prescribed group or independent actions on neighbors.

For instance, if a primitive problem of degree ten has three pair orbits, the two equations force $j=2$ and $N=5$. A permutation of ten solutions is allowed precisely when it comes from permuting those five letters. Degree six and three pair orbits would force $j=2$, $N=4$. This middle case contradicts primitivity since each pair and its complement form an invariant block. The case $(j,N)=(1,2)$ is allowed.

## Proof dependencies

```text
independent flag incidence ── packet bridge ── generic subobjects on a star
                   │                                  │
        complete pair graph                  single and pair charts
                   │                                  │
    earlier ramification proof               mixed Euler inequalities
                   │                                  │
                   │                    canonical cuts, change of ranks
                   │                                  │
                   │                   contraction or isotropic bijection
                   │                                  │
                   │         independent local fields + interval labels
                   │                                  │
                   │                   rectangle and exchange of letters
                   │                                  │
                   │                   primitive connected subset action
                   │                                  │
                   └───────────── full symmetric letter action
                                            │
                     incidence comparison, converse and unique parameters
```

The [written proof](Primitive.md) gives the geometric motivation. Below are the parts where the formal route matters.

### 1. The objects being transformed

At each vertex of the star there is a vector space, with dimensions $v$ fixed by the ambient flag problem. A packet $H$ chooses a subspace at each vertex. Every arrow must carry its source subspace into its target subspace. Write $h$ for the dimension vector of $H$. A balanced problem has independent arrow entries and
$$
   \langle h,v-h\rangle=0,\qquad
   \langle p,q\rangle=\sum_i p_i q_i-\sum_{e:i\to l}p_iq_l .
$$
The [bridge](../ThreeGlobal/ExchangeBridge.lean) identifies the actual solution action with this model, including extension and restriction of field automorphisms. [Single charts](../ThreeGlobal/ExchangeOrbit.lean) prove finiteness and transitivity for a realized balanced rank. The [pair argument](../ThreeGlobal/ExchangePair.lean) identifies the orbit from the intersection profile. The arrow model is used again after the rank changes. Those ranks need not be presented as new partitions.

### 2. Canonical transformation for any attained displacement

Take solutions $H,P$ and let $A=H\cap P$, $S=H+P$, $a=\dim A$, $c=v-\dim S$, $b=h-a$. All lattice operations and dimensions here are vertexwise. Fix $a,c$ and form

* the largest subobject $U\subseteq H$ with $\langle \dim U,c\rangle=0$,
* the smallest subobject $R\supseteq H$ with $\langle a+\dim U,v-\dim R\rangle=0$.

Existence, extremality and $A\subseteq U\subseteq H\subseteq R\subseteq S$ come from the [mixed inequalities](../ThreeGlobal/ExchangeGeneric.lean) and [cut argument](../ThreeGlobal/ExchangeCuts.lean). The inequalities are obtained from simultaneous linearized arrow equations. They hold for actual subobjects even where a dimension count alone would give no existence statement.

Write $\alpha=\dim U$, $x=h-\alpha$, $y=\dim R-h$. The construction takes
$$
                 T_H=U+(P\cap R).
$$
This packet satisfies $H\cap T_H=U$, $H+T_H=R$ and has dimension $t=\alpha+y$. The [pairing table](../ThreeGlobal/ExchangeTable.lean) and [uniqueness proof](../ThreeGlobal/ExchangeIsotropic.lean) give balance and show that the packet with these two cuts is unique. In particular, choosing a different neighbor of the same profile changes nothing. The uniqueness step uses vanishing of morphisms between the relevant intervals. It does not choose a preferred complement.

Thus the [reduction](../ThreeGlobal/ExchangeReduction.lean) is equivariant and onto the entire target problem. It transports each pair of displacement $b$ to displacement $\beta=b-(\dim R-\dim U)$ with
$$
   \langle\beta,\beta\rangle=\langle t-\beta,\beta\rangle
   =\langle\beta,v-t-\beta\rangle=0.
$$
For **every** other pair the old displacement is at most the new displacement plus $b-\beta$. This inequality and the [central minimum argument](../ThreeGlobal/ExchangeMinimum.lean) give the [dichotomy](../ThreeGlobal/ExchangeDichotomy.lean) for nearest distinct solutions. Either equal images are exactly equality or adjacency, or the map is a bijection preserving and reflecting the nearest graph with isotropic new displacement. In the first case each component is a clique. For a primitive action the nearest graph is connected, so contraction would force the entire graph to be complete.

### 3. From local geometry to the exact group

For the noncomplete primitive case work on the new problem. Intersections and sums of adjacent packets give lower and upper cuts. The [local charts](../ThreeGlobal/ExchangeLocal.lean) put restriction and quotient parameters in disjoint parts of one independent coordinate family. The [field argument](../ThreeGlobal/ExchangeIndependent.lean) proves that the induced permutations can be separated. It checks injectivity of the actual embeddings of the tensor product into the common overfield, including twists, before extending an automorphism. This is where algebraic closure of the constants matters. The [mixing lemma](../ThreeGlobal/ExchangeIndependence.lean) then realizes every combination of a lower and an upper cut at the vertex.

The [labels](../ThreeGlobal/ExchangeLabel.lean) record vanishing of morphisms to and from test intervals. An identity morphism distinguishes a nonzero interval from one orthogonal to it. This approach avoids choosing representatives of isomorphism classes. The [rectangle](../ThreeGlobal/ExchangeRectangle.lean) exchanges exactly one letter on each edge. The union of the two label sets is constant along paths, every exchange occurs and primitivity rules out nontrivial fibers of the resulting subset map.

After interchanging the two sides if necessary, the chosen subsets have size at most half the alphabet. The [permutation argument](../ThreeGlobal/ExchangePerm.lean) uses independently supported motions at **one** vertex. Commutators on two supports meeting in one letter produce three-cycles. A product of three-cycles gives a double transposition with a swap on each side of a cut. Local independence separates them, giving all transpositions. The argument never assumes independence between different components. If the original graph is complete one instead invokes the [earlier full-symmetry theorem](Profiles.md). Abstract double transitivity alone would not justify this step.

[The converse](../ThreeGlobal/ExchangeConverse.lean) treats the middle obstruction and primitivity of the allowed actions. [Counting](../ThreeGlobal/ExchangeCount.lean) uses the possible intersection sizes of two subsets and strict increase of $\binom Nj$ at fixed positive $j$.

## Verification and scope

The reduction was checked separately against the cut definitions. A second internal review challenged the field-separation argument, stabilizer support and recovery of the abstract action on actual solutions. These checks used different reviewers for the steps each had implemented. Neither is external peer review. See the [build and kernel replay](../three-global-evidence/verification.txt), [source fingerprints](../three-global-evidence/sources.json), [expanded audit](../three-global-evidence/explicit.txt) and [prior literature comparison](ClassificationAudit.md).

This result does not determine correlations between actions in distinct nearest components of an imprimitive problem. The [recursive argument](Recursive.md) and [exclusion of synchronization](Full.md) address that additional question. The combinatorial calculators and the general moving-flag pencil theorem have separate verification requirements.
