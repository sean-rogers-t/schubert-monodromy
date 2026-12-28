# How many solutions must one observe?

[The partition algorithm](PartitionAlgorithmLean.md) starts with the partitions
and returns an exact permutation action. This note asks a different question
about that calculation. Suppose one can ask which configurations of at most
$L$ solutions occur. Can those answers recover the action without counting
all solutions first?

Import `ThreeGlobal.ExchangeLocalMonodromy`. The main public functions are
`ThreePlane.Compute.LocalTests.byWindow`, `withLimit` and `byCliques`, and
`ThreePlane.Compute.Star.byStars`. The underlying incidence tests use only the
raw partitions. The supporting theorems about towers are in
`ThreePlane.Exchange.Wreath.Local`.

## A sharp information bound

Let $X$ be a nonempty generic solution set. Give an ordered pair of solutions
the distance $k-\dim(P\cap Q)$. Replace each attained distance by its index in
the increasing list of **all** attained distances, starting at zero. These
global ordinals keep the order and discard gaps. Do this before restricting
to a tuple. For each $t\le L$, keep the set of all $t$ by $t$ distance matrices
that occur. Positions may coincide. The data say whether a matrix occurs
without recording how often it occurs.

Write the canonical tower from the finest blocks out as
$X_*=[(N_i,j_i)]$, with $1\le j_i$ and $2j_i\le N_i$. For $L\ge3$ the entire
information in this data is exactly
$$
    [(\min(N_i,Lj_i),j_i)].
$$
Two supports are equal if and only if these ordered lists agree. For
$L=2$ the information is just $\sum_i j_i$. For $L\le1$ all nonempty
towers agree. See `support_iff`, `support_two_iff` and `tiny_support`.

Consequently the least arity distinguishing this action from every
other nonempty Schubert action by these observations is
$$
 \max\left(2,\max_i\left(1+\lfloor N_i/j_i\rfloor\right)\right).
$$
The empty maximum is zero. The sharp lower bound is geometric.
`geometric_alternative_iff` supplies an actual second Schubert problem
below this bound, simultaneously for solution planes and incidence
lifts. Its dimension and degree may be different. The full-action and
realization theorems are essential here. A metric alone cannot force
an arbitrary permutation group to be the full tower.

This is an arity bound in a specified observation model. It is neither
a running-time bound nor a lower bound on arbitrary algorithms given
the partitions. Knowing the degree, multiplicities or the original
rank values can give strictly more information.

## Proof and algorithm

1. **Find the levels.** A level of width $j$ after $s$ finer symbols
   contributes ordinals $s+1,\ldots,s+j$. The strict relation
   $\Delta<s+1$ is equality after projecting off the finer levels.
   At any interior ordinal $s+r$ choose two $j$-sets differing in
   $r$ letters. Exchanging one letter toward the second gives a third
   vertex with both distances strictly smaller. Lift along the finer
   projections. The strict relation therefore fails transitivity exactly
   at the interior symbols. Triples detect the starts and the **number**
   of attained symbols until the next start gives the width.
2. **Read the alphabet.** Use $t+2$ vertices with every pair at
   $s+j$ except a distinguished pair at $s+r$, $1\le r\le j$.
   In the projected fiber the distinguished pair uses $j+r$ letters
   and the other $t$ sets use $tj$ disjoint additional letters.
   Hence feasibility is equivalent to $(t+1)j+r\le N$. Conversely
   choose those sets on disjoint supports except for the indicated
   overlap, and lift. Varying the parameters with $t+2\le L$ tests
   every cutoff through $Lj$. The lower bound $2j\le N$ is free.
3. **Prove sufficiency.** A tuple of size at most $L$ mentions at
   most $Lj$ letters per parent. An injection on just those letters
   preserves each intersection. Match the projected parent tuple
   inductively and repeat in each occupied parent, in both directions.
   This is where equality of the truncated lists is enough.
4. **Stop exactly.** `survey_eq` identifies each pass with truncation.
   Increase $L$ from three until every reported size is strictly below
   its cap. Equality with the cap is inconclusive. `withLimit_eq`
   proves agreement with the reference classifier and the stated
   budget. Invalid input requires no geometric query, an empty fiber
   needs only a unary test, and a singleton has no positive distance.
5. **Check by other routes.** At a level start the maximum equidistant
   family size is $N-j+1$. Fix a member. Two one-letter moves stay
   adjacent precisely if they have the same deletion or insertion.
   A pairwise adjacent family of moves has at most $\max(j,N-j)=N-j$
   members, attained by fixing a deletion. This gives `byCliques`.
   Alternatively, count distinct neighbors at each distance by doubling.
   Transitivity makes these counts independent of the chosen vertex.
   `byStars` decodes these ordered counts.

## Same degree, same rectangle, different answers

For $u,v\ge1$, on the rectangle $4\times2(u+v)$ take the eight partitions
$$
  (2u+v),(2u+v),(v,v,v),(v,v,v),(u),(u),(u),(u).
$$
Two successive extensions in `eight_built` give
$[(u+1,1),(v+1,1)]$ and degree $(u+1)(v+1)$ by `eight_answer`.
Take $u=n-1,v=n$ with $n\ge2$ and interchange them in the second
problem. Both are on $\operatorname{Gr}(4,4n+2)$ with $n(n+1)$
solutions. The gap bound forces at least two dimensions per positive
ordinal, so both have distances $0,2,4$.
The first action has order $(n!)^{n+1}(n+1)!$ and the second
$((n+1)!)^n n!$. The first is strictly smaller.
For **numerical** distance matrices the two supports agree through $L$
exactly when $L\le n$. This holds on both geometric actions in
`eight_contrast`. For $n=3$ the two orders are 31,104 and 82,944.
Four positions separate these two actions while five are needed to
separate either one from all towers of unrestricted degree by ordinals.

The supports lose multiplicity. A fixed solution has $n-1$ neighbors
at distance two in the first problem and $n$ in the second. The input
partitions also distinguish the problems.

## Dependency diagram and verification boundary

```text
exact action + ordered orbit ranks
    -> transitive cuts + Johnson exchanges -> level widths
    -> disjoint-letter tests + guarded search -> truncated sizes
    -> injections on used letters -> equality of supports
    -> first strict pass + geometric realization -> sharp arity
generic frame equations -> simultaneous rank feasibility
    -> cuts and size tests -> withLimit -> byWindow
two successive extensions + height bound + support theorem
    -> eight_contrast for numeric ranks on both actions
```

These are project deductions formalized in Lean. They use the earlier
unconditional classification, realization, separation of ranks and
frame tests. No priority claim is intended.
See `checks/PartitionWindow.lean` for correctness against the
independent coordinate specification and raw examples, and
`checks/PartitionExecutable.lean` for executable-code diagnostics.

[The fixed-degree refinement](DegreeMonodromyLean.md) proves the
exact criterion in terms of factor pairs of the degree. The witnesses
even preserve joint supports of the prescribed-row ranks of all
nonempty subtuple intersections.
