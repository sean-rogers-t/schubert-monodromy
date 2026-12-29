# A finite test for every nonnegative price

[Main results](LRComplexity.md) · [Independent implementation](../checks/check_price_sweep.py)

**Status.** This is a written proof and arithmetic algorithm extending equation (2) of the main note. Lean already proves soundness of every supplied list of integer pairs. The [Lean cutoff theorem](../checks/PriceLimit.lean) also proves when one can drop high prices, including the whole-list equivalence `Saving.prune_iff`. The choice of a complete list and the fast sweep below are written deductions. It concerns this particular family of necessary tests for an intersection. Passing all of them need not produce a pair.

## Finite completion

Use zero-based rows. Let $d$ count the flags and let $p_{ij}$ be the width of row $j$ on flag $i$. For every $0\le a\le k$ write
$$
\delta=k-a,\qquad B_a=\sum_{r=0}^{a-1}(\delta+r).
$$
The number $B_a$ is the largest possible sum of $a$ distinct row indices. For $t\ge0$ let $s_{ij}(t)=p_{ij}+j+tj$ and write $P_{ia}(t)$ for the sum of the largest $a$ such values on flag $i$, with $P_{i0}=0$. Use the signed margin
$$
F_a(t)=\sum_i P_{ia}(t)-d(1+t)B_a+t\,a\delta-a(m-\delta).
$$
Admissibility is $F_a(t)\ge0$. At the selected rows $r_0<\cdots<r_{a-1}$, the unpriced saving is $\sum_j p_{i,r_j}-L_i$, where $L_i=B_a-\sum_j r_j\ge0$ is the left cost. The two Euler conditions give total saving $a(m-\delta)$ and $\sum_i L_i\le a\delta$. Replacing each saving by saving minus $tL_i$, then maximizing independently on the flags, gives exactly this inequality.

For integers $u>0,v\ge0$, the code adds $j$ through Saving.weight after Saving.weighted. Its resulting weight is $up_{ij}+(u+v)j=u s_{ij}(v/u)$. Saving.cap_eq sorts these weights, so the right side minus the left side of Saving.admissible is exactly $u F_a(v/u)$. Keep the subtraction in the integers. At $t=0$ the top sum on each flag is at least $B_a$ by using the last $a$ rows. Thus the natural subtraction in Saving.discount causes no loss there. If $m<\delta$, both zero-price tests automatically pass.

**One common list works for every center.** Start with $(1,0)$. For each flag separately take all pairs $j<\ell$. Set
$$
 u=\ell-j,\qquad v=(p_{ij}+j)-(p_{i\ell}+\ell).
$$
Include $(u,v)$ when $v\ge0$. One may skip $v=0$ because the initial entry already covers price zero. Check the sign before natural subtraction. Duplicates are harmless. Do not divide the natural numbers or round the price. There is no need for any comparison of rows belonging to different flags.

Indeed the only nonnegative crossing of a particular pair occurs at $v/u$, if $v\ge0$. Take two consecutive distinct prices $x<y$ represented by this list. In $(x,y)$ the order on every flag is fixed. A sorting permutation there is also weakly sorted at both endpoints because every score difference is affine. Even for simultaneous ties the same prefixes therefore attain the top sums on the whole closed interval. For each center we have
$$
 (y-x) F_a(t)=(y-t) F_a(x)+(t-x) F_a(y)\qquad (x\le t\le y).
$$
Thus endpoint checks suffice. Convexity alone would give the wrong implication for lower bounds on the margin. The common ordering is essential.

Let $x$ be the last listed price, possibly zero. At every $t>x$, each larger row index has strictly larger score, since it has larger slope and there is no later crossing. The same order is weakly valid at $x$. Hence
$$
 F_a(t)=\sum_i\sum_{j=k-a}^{k-1}p_{ij} + t\,a(k-a)-a(m-k+a)
       =F_a(x)+(t-x)a(k-a).
$$
The slope is nonnegative. Consequently testing this finite list is equivalent, center by center, to testing every real nonnegative finite price. It also gives the minimum margin at one of the listed prices. A strict rejection has a rational witness with $1\le u\le k-1,\ 0<v\le m-u$, or the witness $(1,0)$. No such witness is needed when all tests pass.

**Boundary cases.** At $u=0,v>0$, the weight is $vj$, hence each cap is $v B_a$ and every signed rebate is zero. The condition reduces to $0\le va(k-a)$. The direction at infinity never rejects. At $(0,0)$, natural truncation in weighted makes the final weight $j$, so the raw cap is $B_a$ and the margin is $dB_a$. This pair is excluded by candidates and the hypothesis of paid. It conveys no information, and the homogeneous identity must not be invoked for it. For $a=0$ the margin is identically zero. For $a=k$ it is the total area minus $km$, zero for a shape. Empty flag sets, zero height, zero width and tied intercepts require no additional prices.

**Further exact pruning.** Selecting the final $a$ rows gives a lower bound on $F_a(t)$ at every price, even before the last crossing. If $L_a=\sum_i\sum_{j=k-a}^{k-1} p_{ij}$, the bound is $L_a+a((1+t)(k-a)-m)$. For the centers with $a+g\le k$ and $g>0$, all prices satisfying $g(u+v)\ge mu$ therefore pass automatically. The integer pruning comparison is valid for every eligible center at once. Thus the common list may omit every such positive crossing. For the whole range of centers take $g=1$ and handle $a=k$ separately. In the 4 by 4 box this proves analytically that price three, the sole possible crossing missing from the six sample rates, cannot improve them. With the actual gap at least two, zero, $1/3$ and $1/2$ already suffice there. In 4 by 5 with gap two, the only possibly useful missing price is $2/3$. This pruning applies directly to the simple list. In the fast sweep one may stop the sorted event stream at the uniform threshold instead of discarding internal swaps.

The consequences concern exactly the price family. Remaining centers can still fail an LR condition or a geometric condition. With fixed cuts and other filters this list gives the smallest survivor set obtainable from nonnegative prices. Every cover of a larger survivor set covers this one, so greedy_min gives the smallest resulting window count among such choices.

## Explicit arithmetic counts

Count comparisons of numeric keys or margins, signed additions including subtractions, and integer multiplications. Use indexed arrays, stable mergesort and exact fractions. These counts omit data moves, addressing, loop control, Boolean conjunctions, the other filters, and all coefficient work. They are for evaluating the price family. The operation count applies to the sweep described here. The Lean solver uses a supplied list and repeated calls to `cap`.

Write $D=dk,\ C=k+1,\ N=d\binom{k}{2}$, $E$ for the number of positive crossing records counting multiplicities, $Q=1+E$, and $L(r)=\lceil\log_2\max(1,r)\rceil$. Here $D$ denotes the number of rows inspected across the flags. We have $E\le N$. Compute $w_{ij}=p_{ij}+j$ and compare each pair once. For a positive crossing form $u,v$ by two subtractions. This uses $N$ comparisons and $D+2E$ additions. One may skip comparison when $\ell-j>p_{ij}$. Iterating only up to $\min(k-1-j,p_{ij})$ replaces $N$ by $M=\sum_{ij}\min(k-1-j,p_{ij})$, plus at most $D$ comparisons and $4D$ additions to form loop limits. For a balanced input $E\le M\le\min(N,km)$ by area.

### Simple evaluation by batches

For each listed pair sort all rows on each flag once using $uw_{ij}+vj$. A running prefix then serves every center. Initialize the margin array with
$$
 Z_a=a\big(v\delta-u(m-\delta)\big)-((u+v)d)B_a
$$
and add each flag's running prefix to the corresponding entry. Test all signs after the last flag. Compute $B_0=0,\ B_a=B_{a-1}+k-a$ once. With full pair enumeration, upper bounds including list generation are

| Operation | Bound |
| --- | --- |
| Comparisons | $N+Q(DL(k)+C)$ |
| Additions | $D+2E+2C+Q(1+4C+3D)$ |
| Products | $Q(1+4C+2D)$ |

The per-row additions are one for the score and two for the prefix and its accumulation. Each sorted list of length $r$ takes at most $rL(r)$ comparisons. This method needs no sorting or deduplication of the prices.

### Faster computation of the conjunction for all centers
It suffices to handle the price events in increasing order. This gives a near-linear comparison bound in the number of row pairs.
1. Maintain $F_a(t)=X_a+tY_a$ on the current piece. Initialize $X_a=-dB_a-a(m-\delta)$ and $Y_a=-dB_a+a\delta$. For each flag sort by decreasing $w_{ij}$, breaking ties by decreasing index. This is the order immediately to the right of zero. Accumulate running sums of $w_{ij}$ into $X$ and of $j$ into $Y$. Record one-based positions of the rows. Test $X_a\ge0$ for every center and keep a cumulative Boolean for each.
2. Generate the positive events in flag order and lexicographic $(j,\ell)$ order within each flag. Stable-sort these records by $v/u$, comparing fractions by cross products. Each record swaps exactly one adjacent pair, $j$ before $\ell$ on the left of the crossing. If the current position of $j$ is $a$, test $uX_a+vY_a\ge0$ before the swap, then replace $X_a$ by $X_a-v$ and $Y_a$ by $Y_a+u$. Exchange the stored positions. No other prefix changes.
3. For simultaneous crossings, group conceptually by flag and tied score value. Each group occupies consecutive positions. Within a group the indices just to the left are increasing, since smaller slopes have larger values there. Just to the right the indices are decreasing. Every pair in the group contributes a record at this price. Lexicographic pair order swaps the smallest index successively with its neighbors through the entire block, and repeats on the remaining indices. Thus all swaps are adjacent even for ties. Records from disjoint blocks commute. Each update leaves the evaluated margin unchanged at the event itself, since $-uv+vu=0$.
4. For a given center, test only its own swaps and zero. Between those events the prefix memberships are unchanged and its margin is affine. After its last swap the slope is $a(k-a)$. These tests therefore give exactly the all-price conjunction even if unrelated events are skipped for that center.

With full pair enumeration the following bounds include initialization, zero, all swaps and all signs.

| Operation | Bound |
| --- | --- |
| Comparisons | $N+DL(k)+EL(E)+C+E$ |
| Additions | $5D+6C+5E$ |
| Products | $3C+2EL(E)+2E$ |

For the six additions per center use $k-a$, the next baseline, $m-\delta$, the sum and negation in $X_a$, and the subtraction in $Y_a$. The three products are $dB_a,a(m-\delta),a\delta$. For each row count one intercept and four prefix additions. Each positive event costs two generation subtractions, a sign-test addition, two updates and two products beyond sorting. Position swaps take assignments. Storage is $O(D+C+E)$ numbers. For balanced input the shorter loops above yield $O((D+C+M)\log(2+D+C+M))$ arithmetic operations.

These integer products can also be charged in additions and comparisons. Every product used above has a nonnegative factor bounded by $(k+m+d+2)^2$. With the input integers in binary, a signed doubling-and-add scan of at most $2\lceil\log_2(k+m+d+2)\rceil+1$ bits implements one product using at most twice that many additions and at most that many bit tests. The numeric magnitudes stay polynomial. For $n_0=1+k+m$, a bound $16(d+1)n_0^3$ suffices for score, prefix, coefficient, cross product and evaluated margin magnitudes. In particular a tied block cannot create a large intermediate coefficient, since every intermediate prefix still selects distinct rows.

## A genuine improvement over the six sample rates

Take the 4 by 6 problem with factors $(5),(5),(4,4)$ and six single boxes. It has degree 60. Starting from $(4,4)$, one horizontal strip of length five gives $(5,4,4,0)$ and $(6,4,3,0)$. After the second strip, all continuations are in the table. The final column counts paths adding the six single boxes, obtained by successive single-cell extensions.

| Shape after both strips | Multiplicity | Completions per copy |
| --- | ---: | ---: |
| (5,5,4,4) | 1 | 9 |
| (6,4,4,4) | 1 | 5 |
| (6,5,4,3) | 2 | 16 |
| (6,6,3,3) | 1 | 5 |
| (6,6,4,2) | 1 | 9 |

There are nine labels and the orbit gap is two. Centers 0, 1 and 2 meet the spacing condition. The largest marked floor is zero. Indeed a positive floor would require $C\le3$ and $V-C>2$ in markFloor. Under this budget at most one selected mark has positive width, and its width minus its cost is at most two. Choosing a width-five mark alone attains floor zero.

Writing $x_+=\max(x,0)$, the two nontrivial margins from the sorted rows are
$$
 F_1(t)=2(2-3t)_++(2-2t)_++3t-3,
 \quad
 F_2(t)=2(3-2t)_++\max(4-4t,3-t,0)+4t-8.
$$
Both pass all integer prices. Here are the exact signed integer margins, so pairs differing in scale give different numerical margins but identical signs.

| Pair $(u,v)$ | $uF_1(v/u)$ | $uF_2(v/u)$ |
| --- | ---: | ---: |
| (1,0) | 3 | 2 |
| (1,1) | 0 | 0 |
| (1,2) | 3 | 1 |
| (2,1) | 1 | 1 |
| (3,1) | 4 | 2 |
| (1,4) | 9 | 8 |
| (3,2) | −1 | 1 |
| (2,3) | 3 | −1 |

The first six pairs are the sample in checks/ComplexityWindows.lean. Their survivor set is $\{0,1,2\}$ and quick returns two. The last two pairs are crossings on a width-five row, with row zero crossing rows three and two respectively. Including them leaves $\{0\}$, so quick returns one and the strengthened solver can certify the single symmetric level. Already $(2,3)$ alone added to the sample removes center two, which suffices for a one-interval cover. The [Lean executable test](../checks/PriceExample.lean) checks the surviving sets, both interval counts and the resulting full symmetric answer of degree 60. It concerns the optional guard and leaves the solver's mathematical answer unchanged.


## Checks and formalization boundary

The [test program](../checks/check_price_sweep.py) compares simultaneous swaps with direct optimization over distinct subsets at all crossings, intermediate sample points and a point on the final ray. It checks the final slope and adjacency of every swap. It also verifies the shorter price list together with marked cuts on all 12,800 balanced unordered multisets of nonempty diagrams in the four-by-four box, plus 497 separate comparisons including tied crossings. [Run record](../complexity-evidence/prices.txt).

For a Lean proof of finite completeness, choose the rational midpoint of two neighboring rates, sort indices there and prove the same weak order holds on both endpoints. A reversal would give an intermediate crossing by cross multiplication. Use the maximizing prefix from this one sort at both endpoints. The affine witness between them then needs no choice of a real maximum. The fast sweep and its operation count would still require a second proof.
