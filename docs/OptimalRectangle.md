# Exactly how small can the smaller side be?

For an ordinary Schubert problem on $\operatorname{Gr}(k,k+m)$
write $r=\min(k,m)$. Consider a prescribed inner-first list
$X=[(N_1,j_1),\ldots,(N_t,j_t)]$, where $1\le j_i$ and
$2j_i\le N_i$. Write
$$
    h(X)=2\sum_i j_i,\qquad w(X)=2\sum_i (N_i-j_i).
$$

[OptimalRectangle.lean](../checks/OptimalRectangle.lean) is a standalone
Lean deduction from the partition algorithm, the profile bound and
the four-rectangle construction. Its statements use the same list of
levels as the verified permutation action. The number of input flags
is allowed to vary.

## Theorems

* The possible values of $r$ for this action are **all the integers
  $r\ge h(X)$**. In particular the minimum is exactly $h(X)$.
* On a specified rectangle, $k\ge h(X)$ and $m\ge w(X)$ suffice.
  This construction needs only $4t+1$ labels, allowing an empty
  base label. For nonempty $X$, every realization with $r=h(X)$
  needs at least four labels.
* When every level is balanced, $N_i=2j_i$, the condition
  $\min(k,m)\ge h(X)$ is necessary and sufficient on the specified
  rectangle.
* On **each** rectangle the set of possible numbers of levels of
  a positive-degree action is exactly
  $\{0,\ldots,\lfloor\min(k,m)/2\rfloor\}$. Level count refers
  to the canonical subset tower. A complementation block can give
  an additional invariant partition within a balanced level.
* Each constructive witness also gives an
  [irreducible polynomial over the generic flag field](SchubertEquationLean.md)
  of degree $\prod_i\binom{N_i}{j_i}$ with this permutation action
  on its roots, uniformly in characteristic-zero constants.

The empty tower is one point. The smaller side may be zero in that
case. A zero-solution problem has no tower in these statements.

## Proof and actual input construction

The [existing profile estimate](../ThreeGlobal/ExchangeRecoverSchubert.lean)
shows that the number of off-diagonal ordered-pair orbits is
$\sum_i j_i$. Distinct attainable intersection dimensions are
separated by at least two. Hence $h(X)\le\min(k,m)$, and for at
most three labels one has $3\sum_i j_i\le\min(k,m)$. This proves
both necessary inequalities, using the positive-output equivalence
to read the tower from the actual geometric action.

For the upper bound choose $a,b\ge0$. Start on the $a\times b$
rectangle with a single full partition $(b^a)$. This defines one point.
For each level $(N,j)$ in order set $u=N-j$. At current dimensions
$k,m$ adjoin two copies of each of
$$
        ((m+u)^j),\qquad (u^{k+j}).
$$
Here the exponent denotes repetition of equal row lengths.
Retain all old partitions, enlarging the rectangle to
$(k+2j)\times(m+2u)$. By
[the four-rectangle theorem](../ThreeGlobal/ExchangeAlgorithmWrapFour.lean)
this appends exactly $(N,j)$ to the action. The inequality $2j\le N$
ensures $j\le u$, so the recorded width of the subset agrees with
the requested one. This uses the full permutation theorem. Matching
only the product of the binomial coefficients would be insufficient.

The executable `OptimalRectangle.fill a b X` finishes with
dimensions $(a+h(X),b+w(X))$. For any desired $r\ge h(X)$ take
$a=b=r-h(X)$. Since $w(X)\ge h(X)$ the smaller side is exactly $r$.
For a prescribed rectangle in the sufficient range one can instead
take $a=k-h(X)$ and $b=m-w(X)$. In the balanced case $h=w$, which
closes the gap for that whole class. A list of $t$ copies of $(2,1)$
is balanced and has $h=2t$. This attains every asserted length.
Conversely $t\le\sum_i j_i$ proves the upper bound.

## More rectangles by changing orientations

At any subset of positions one may use the pair $(N_i,N_i-j_i)$
in the construction. In general a raw input $(N,q)$ needs only
$0<q<N$. It contributes $(2q,2(N-q))$ to the dimensions and
appends $(N,\min(q,N-q))$ to the output list. This is
`oriented_spec`. The degree is unchanged by complementing a
subset. For instance two $(5,1)$ levels have degree 25. The
two uniform orientations require $4\times16$ and $16\times4$.
Feeding $(5,1),(5,4)$ to the construction gives a $10\times10$
realization with nine labels.

The minimum ambient dimension for a balanced tower is $2h(X)$.
If only the number $t$ of levels is prescribed, the possible ambient
dimensions are exactly $n\ge4t$. Both statements allow zero sides.
For general $X$ we next give an algorithm computing the optimum.

## One finite answer for all Grassmannians

Let $R_X(k,m)$ mean there exists a valid problem on this rectangle
with positive degree and canonical action $X$. Put $H=h(X)$ and
$W=w(X)$. The [inverse theorem](../checks/RectangleInverse.lean)
gives a computable subset $D_X\subseteq\{0,\ldots,W\}^2$ with

$$
  R_X(k,m)\quad\Longleftrightarrow\quad
  (\min(k,W),\min(m,W))\in D_X.
$$

The set of feasible pairs is upward closed in each coordinate and
symmetric in $k,m$. Thus the boundary of this finite table also
determines the entire region. If $\max(k,m)\ge W$, the test is simply
validity of $X$ and $\min(k,m)\ge H$. The same necessary lower bound
rejects any smaller side less than $H$. Only the square with
$H\le k,m<W$ can require enumeration for a valid tower.

**Forgetting an empty label.** A zero-area partition imposes
tautological incidence conditions by the dimension inequality. Its flag
still enlarges the base field. [ForgetEmpty](../checks/ForgetEmpty.lean)
places the retained flag matrices in a subarray of one independent
array. The [subarray action theorem](../ThreeGlobal/ExchangeSimplifyArray.lean)
lifts each retained motion while fixing **every** entry of the large
array. Descend to the larger problem and then argue in the opposite
direction with full-array lifting and subarray descent. This gives
both inclusions of permutation images under a single bijection. The
classifier comparison works also in degree zero. Validation must
come before removing a condition.

**Finite search with an actual witness.** A shortest realizing list
can have no zero-area entry, since it could be moved to the front
and deleted. Hence it has length at most $km$. This includes zero
area, where the empty list is possible. [RectangleSearch](../checks/RectangleSearch.lean)
enumerates rows in weakly decreasing order and visits lists up to
that bound, pruning area overflow. No prefix of a valid witness is
lost. Every accepted list passes the forward classifier for the
prescribed *ordered* tower. The search is complete even among
problems with arbitrarily many empty conditions. A returned witness
need not itself be shortest.

**Enlargement.** To increase $k$ by one, retain all old partitions
and add $(m)$ at a new flag. The marked first row on this flag and
the last rows on the others force a common line. The
[proved reduction](../ThreeGlobal/ExchangeSimplifyCommonAction.lean)
deletes just these rows after quotienting, including the comparison
of the independent flags. What remains is the old problem with
one empty label. Duality gives the width step.
[RectangleGrow](../checks/RectangleGrow.lean) proves both steps,
including the degenerate inputs.

**Truncation.** If the larger side reaches $W$, the constructive
quadrant or its transpose proves sufficiency, and the profile
inequality proves necessity. For allowed lists $H\le W$. Replacing
any larger coordinate by $W$ therefore preserves the answer.
This proves the table assertion, including its negative direction.

**Minima.** Minimize the sum of the two sides over $D_X$.
Every attaining cell supplies a problem. Conversely truncating any
realization gives a feasible cell of no larger sum. Thus this computes
the true minimum $n=k+m$. Every larger ambient dimension is attained
by enlargement. The result is absent exactly for invalid towers.

For the number of labels, evaluate the search at budgets from zero
through $km$ on the **original** rectangle. The smallest successful
budget must be achieved exactly, since a shorter witness would
already have been found. It is absent precisely when the tower cannot
occur. All larger label counts occur by adjoining empty partitions.
For instance the empty tower needs zero labels on either axis and
one label at positive area. Truncation preserves occurrence but
can change this minimum.

~~~text
classifier + subarray action → empty labels removable → finite flag bound
classifier + enumeration + flag bound → exact search → minimum labels
empty labels + common line + duality → upward closure
profile bound + construction → exterior criterion → truncation
exact search + truncation → finite table → minimum ambient dimension
~~~

## Executable interface

The additional files are consumers of the verified classifier. After
compiling them in import order, use

~~~lean
import checks.RectangleInverse
open RectangleSearch
#guard fits [(5,1)] 8 2
#guard leastAmbient [(4,2),(2,1)] == some 12
#guard leastLabels [(2,1)] 2 2 == some 4
#guard search 1 1 [(2,1)] == none
~~~

The [supplemental verifier](../checks/verify_partition_examples.py)
runs these tests in a temporary build and checks the proofs.
`fits X k m` decides occurrence with the exterior and lower-bound
shortcuts. `search k m X` produces an actual list by enumeration.
`grid X` returns the finite table. The inverse routines are Lean
interfaces. They are separate from the forward JSON calculator.

## How many lists have to be tested?

The [canonical witness lemma](../checks/RectangleSearch.lean) applies
to **each** flag budget, including budgets below $km$. Take a shortest
witness for a fixed degree and ordered tower. Remove trailing zeros
after validation. This preserves the number of labels. Any zero-area
label now contradicts minimality by the empty-label argument. Sort the
labels in weak lexicographic order and apply the relabeling theorem.
Repeats remain independent. In particular four single boxes are still
admissible. The original order of the tower is kept throughout.

Every prefix still has these three properties. The executable search
checks them before descending to a child. The completeness induction
uses the properties on the entire candidate list and then restricts
them to each extended prefix. This also preserves minimum flag counts.
Only the proof chooses a shortest witness. The search uses no
minimality oracle.

For the full budget $B=km$, let $P$ be the set of positive trimmed
partitions in the rectangle. The number of visited lists of area $a$
in an exhaustive miss is the coefficient of $z^a$ in

$$
             \prod_{p\in P}(1-z^{|p|})^{-1}.
$$

Each multiplicity has a unique sorted spelling. Positivity ensures
length at most $B$ through degree $B$. For comparison the earlier
search used $\sum_{i=0}^B C(z)^i$, where $C$ counts all spellings
of a single label, with empty partitions and optional trailing zeros.

| Rectangle | Earlier full-area lists | Current full-area lists | Current recursive visits |
| --- | ---: | ---: | ---: |
| 2 by 2 | 1,458 | 8 | 17 |
| 2 by 3 | 194,703 | 27 | 62 |
| 4 by 4 | 238,454,066,434,925,493,766 | 12,800 | 31,985 |

These are [independent combinatorial counts](../checks/rectangle_counts.py),
separate from the Lean proofs. They count a single unsuccessful full
search. Early success changes the count. Extensions rejected before
recursion still cost work. Minimum-label computation visits multiple
budgets. At 6 by 6, even the new search can see 641,278,588 full-area
lists. There is no claim of practicality at arbitrary rank.

## Limits

The inverse theorem proves decidability and gives exact optima by
finite search. It leaves open a structural formula for the interior
of the square for arbitrary unbalanced towers. For example six
single boxes on the $2\times3$ rectangle give the natural action
$(5,1)$, whereas the direct construction for this list uses
$2\times8$. The independent classical one-box Pieri calculation
counts paths to $(3,3)$ by $\binom63-\binom62=5$. The profile
bound leaves only the natural action. This particular numerical
degree is a written check. The existing Lean window example starts
with five supplied.

See also the separate [size argument](Size.md), which has its
own hypotheses. No claim of external validation or priority is made.
