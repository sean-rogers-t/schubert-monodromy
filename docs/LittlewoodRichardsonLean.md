# Computing Grassmannian monodromy by Littlewood–Richardson products

Given the partitions alone, which permutations of the solutions occur as the flags move? Even knowing the exact number of solutions leaves several possibilities. This note describes a Lean algorithm that distinguishes them.

* [Arbitrary rank, row tests and structural complexity bounds](LRComplexity.md)
* [Two rows, two columns and the running-time question](LRTwoRows.md)
* [How the multiplier uses batched horizontal strips](LRMultiplication.md)
* [How much information is in the degree?](LRCounting.md)
* [Reproduction and independent checks](LittlewoodRichardsonChecks.md)
* [Earlier classification](ClassificationLean.md) and [earlier partition algorithm](PartitionAlgorithmLean.md)

## The result

Let $K$ be algebraically closed of characteristic zero. Write $n=k+m$, and give each position $i$ in a finite list its own generic complete flag $F^i_\bullet$ in dimension $n$. Let $\lambda^i$ have weakly decreasing nonnegative parts, at most $k$ rows and width at most $m$. Complete missing rows by zero. Require $\sum_i|\lambda^i|=km$. Over an algebraic closure of the generic flag field, form the set

$$
X=\{H\in \operatorname{Gr}(k,n):
       \dim(H\cap F^i_{m+j-\lambda^i_j})\ge j\quad(1\le j\le k,\ \text{all }i)\}.
$$

The algorithm computes the degree $D=|X|$ and, for $D>0$, the unique normalized list of pairs

$$
[(N_1,j_1),\ldots,(N_s,j_s)],\qquad
1\le j_a\le N_a/2,\qquad D=\prod_a\binom{N_a}{j_a}.
$$

Read the list from **inside to outside**. A pair acts as $S_N$ on all $j$-subsets of $N$ letters. The tail acts on the parents. Each parent has its own independent copy of the first action on its children. After a single relabeling of the geometric solutions, the image consists of **all and only** the permutations obtained this way. Degree one has the empty list. Degree zero has no associated list. Repeated input partitions keep separate flags.

The Lean statement permits arbitrary characteristic-zero $K$ in the stated universe. It uses independent variables in the lower unitriangular charts of the flag base. The permutations come from a single field automorphism over the generic flag field acting simultaneously on every plane. Taking algebraically closed constants gives the geometric assertion. The companion theorem constructs an incidence presentation by minors and identifies the permutation image on the geometric generic lifts for every such presentation. No choice of a numerical specialization, monodromy loops or ordering of complex roots is an input.

| Checked assertion | Entry point |
|---|---|
| Optimized front end used by the calculator | [`LR.Pivot.algorithm`, `positive`, `algorithm_eq`](../ThreeGlobal/ExchangeLRPivotPublic.lean), [`LRExtremal.all_inputs`](../checks/LRExtremal.lean) |
| Computational function and agreement on every raw input | [`LR.algorithm` and `algorithm_eq`](../ThreeGlobal/ExchangeLRDispatch.lean) |
| Invalid input, empty and singleton cases, both actions, uniqueness, degree and normalization | [`LR.algorithm_*`](../ThreeGlobal/ExchangeLRAnswer.lean) |
| Independent specification using actual planes, permutations and incidence lifts | [`LRFull.all_inputs`, `positive_iff`, `incidence`, `incidence_unique`](../checks/LRMonodromy.lean) |
| Geometry of top intersections and support | [`Slice.factor`](../ThreeGlobal/ExchangeLRFactor.lean), [`Product.coefficient_correct`](../ThreeGlobal/ExchangeLRProductComplete.lean), [`Positive.nonempty_iff`](../ThreeGlobal/ExchangeLRPositive.lean) |
| Reduction to two support tests | [`Profiles.criterion`](../ThreeGlobal/ExchangeLRProfilesCriterion.lean) |
| Public import, charged shorter-side solver and bound | [`ThreeGlobal.ExchangeLRAlgorithm`](../ThreeGlobal/ExchangeLRAlgorithm.lean) |

Here `LR` abbreviates `ThreePlane.Compute.LR` and `LRFull` abbreviates `OrdinarySchubert.Partitions.LRFull`. The proofs of correctness use the earlier classification. The executable routes calculate LR coefficients and test their supports. They require no elimination or point search on the generic flag field.

## Read four outputs

In the table, exponents on partitions mean repeated labels.

| Rectangle | Labeled conditions | $D$ | Levels | Group order |
|---|---|---:|---|---:|
| $2\times 10$ | $(5)^4$ | 6 | $[(6,1)]$ | 720 |
| $4\times 4$ | $(2,2)^4$ | 6 | $[(4,2)]$ | 24 |
| $4\times 6$ | $(2,2,2)^2,(4)^2,(1)^4$ | 6 | $[(2,1),(3,1)]$ | 48 |
| $4\times 6$ | $(1,1,1)^2,(5)^2,(2)^4$ | 6 | $[(3,1),(2,1)]$ | 72 |

The third group independently interchanges the two elements in each of three pairs. The fourth one permutes the elements of each of two triples. Each group also has the full permutation action on its blocks. See [the Lean regressions](../checks/LRExamples.lean) for these and both orders of two different levels in degree twelve.

## Try it

After [verifying the project](LittlewoodRichardsonChecks.md#reproduce), start with [eight examples](../checks/lr_examples.json), including the four actions above. The [launcher](../checks/lr_calc.py) checks the local build receipts and supplies the project search path. Supply the same `--work-dir` if the verification used a custom build location.

```sh
lake env python -B checks/lr_calc.py --file checks/lr_examples.json
lake env python -B checks/lr_calc.py --orbits --file checks/lr_examples.json
```

With that project build and the pinned external packages already on `LEAN_PATH`, the underlying JSON adapter also runs directly from the repository root.

```sh
lean --run checks/run_lr.lean '{"k":4,"m":4,"partitions":[[2,2],[2,2],[2,2],[2,2]]}'
```

```json
{"degree":"6","inner_first":[["4","2"]],"outcome":"positive"}
```

Here `m` is the rectangle width, so this is $\operatorname{Gr}(4,8)$. The adapter accepts a JSON object or array of objects by argument, by `--file problems.json` or from standard input. Supply nonnegative integers as decimal digits. Output integers are decimal strings to preserve exact values above the JavaScript safe range. A row that exceeds the supplied height counts as an input error even when it is zero. Within the height limit, zero padding is harmless. The adapter reports zero-based label and row positions. The JSON layer is tested separately from the Lean theorem.

```lean
import ThreeGlobal.ExchangeLRAlgorithm
open ThreePlane.Compute
#guard LR.Pivot.algorithm 4 4 (List.replicate 4 [2,2]) == .positive 6 [(4,2)]
#guard LR.algorithm 2 4 [[4],[2,2]] == .zero
#guard LR.algorithm 2 3 [[3],[3]] == .positive 1 []
#check LR.Pivot.positive
#check LR.Pivot.sharp
#check LR.Orbit.symmetric
#check LR.Trace.combined
#check LR.algorithm_positive
#check LR.Plan.simultaneous
#check LR.Margins.metric
```


## If only full symmetry matters

Use `lean --run checks/run_lr.lean --orbits --file problems.json` with the verified build on `LEAN_PATH`, or use the launcher above. This mode is useful for the dimensions themselves. For some structured inputs the full solver is [much faster](LittlewoodRichardsonChecks.md#measured-costs-and-a-counterexample-to-a-tempting-shortcut). The [ordered-pair report](../ThreeGlobal/ExchangeLROrbit.lean) gives the sorted intersection dimensions $\dim(H\cap H')$, including $k$ whenever there is a solution. For the four copies of $(2,2)$ above, the reply is

```json
{"full_symmetric":false,"intersection_dimensions":["0","2","4"],"ordered_pair_orbits":"3","outcome":"positive"}
```

A list of length zero means no solutions. The adapter omits `full_symmetric` then. Length one means a single solution. Length two means multiple solutions and full symmetric monodromy. Every larger length implies a proper subgroup. In particular, three of the four degree-six examples above have exactly the same orbital report, despite having three different permutation actions.
Why does the test suffice? The classification identifies the rank, meaning the number of ordered-pair orbits, with $1+\sum j_i$ on positive inputs. Actual intersection dimensions distinguish the orbits. Rank two therefore leaves exactly one level with $j=1$. The implication uses the classification of this family. In general double transitivity alone does not force full symmetry. [`Orbit.symmetric`, `rank` and `levels`](../ThreeGlobal/ExchangeLROrbit.lean) give the conclusions, with the surjectivity equivalence for both actions. For the empty set Lean uses its unique permutation.

In two rows or two columns the [closed test](../ThreeGlobal/ExchangeLRSlack.lean) works directly from the total $2w$, maximum $A$ (zero for no entries) and number $p$ of positive gaps. If $A>w$, return the empty list. If $A<w$ and $p\ge4$, return $[k-2,k]$. Otherwise return $[k]$. The two-column case reports dimensions in the original space. The code is proved equal to a separate threshold-one scan.
In general, first [test positivity](../ThreeGlobal/ExchangeLRInhabited.lean) by holding out one factor and asking if its rectangular complement occurs in the product of the rest. For no labels, test the empty product at the rectangle. If positive, insert $k$ and check [meeting feasibility](../ThreeGlobal/ExchangeLRHit.lean) for each center from $\max(0,k-m)$ through $k-2$, or through $k-3$ with at most three labels. These algorithms retain support between products. Individual binary transitions can evaluate exact coefficients internally, even the whole degree when there are three labels. No multiplicities are propagated to subsequent products.

## Why the LR calculation suffices

### 1. Construct the geometric product

Let $T(L)$ be the generic top intersection number of a list $L$ in the rectangle, extended by zero outside total degree $km$. This last convention records a grade. A positive-dimensional intersection need not be empty when $T$ vanishes. For $\nu$ in the rectangle put $\nu^\vee_i=m-\nu_{k+1-i}$ and $C_L(\nu)=T(\nu^\vee,L)$. The diagonal identity is

$$
T(L,R)=\sum_{\nu\subseteq(m^k)} C_L(\nu)\,T(\nu,R).
$$

The Lean proof specializes one group of flags by diagonal scalings with successive powers of a parameter. At a limit the two planes lie in opposite echelon slices with matched pivot sets. Equality of the *sum* of pivot indices would leave ambiguity. The proof retains cross-multiplied identities for minors. A competing pivot of the same weight would have to survive, and the componentwise pivot inequalities then force equality of the sets. Choosing a maximal minor gives bounded representatives. Closedness of the cuts and compactness exclude additional branches. On the matched slices, infinitesimal rigidity and a local inverse give a unique nearby solution for each limit pair. This proves equality including multiplicities in the generic count. The argument also covers an empty limiting set.

Opposite flags give the single horizontal-strip rule. In the contributing case the remaining special condition cuts out a line in a sum of coordinate blocks, with nonzero components determining the plane. Factorization now reduces multiplication to Pieri. If the last nonzero row of $y$ has size $b$, delete it to obtain $p$. Write $\nu/\mu\in H_b$ when the skew shape is a horizontal strip of size $b$. Then

$$
 C_{(y,L)}(z)
 + \sum_{\substack{w/p\in H_b\\w\ne y}} C_{(w,L)}(z)
 = \sum_{z/v\in H_b} C_{(p,L)}(v).
$$

Deleting the last row lowers the induction parameter. Every other way of adding the strip moves boxes upward and also lowers it. The code proves this additive identity **before** subtracting in the natural numbers. It indexes by total area and reuses intermediate tables. The coefficients are characterized by complementary geometric intersections, hence compute ordinary Schubert structure constants. A direct tableau-chain identification is additionally proved in two rows. This note makes no separate claim of a formal arbitrary-rank bijection to classical LR tableaux.

### 2. Detect existence below top degree

For a list $L$ in any grade, denote by $\operatorname{Supp}(L)$ the partitions $\nu$ with $C_L(\nu)>0$. For jointly generic complex frames, nonemptiness of the original cuts is equivalent to this support being nonempty. One direction forgets the complementary condition. For the converse, choose an occupied pivot cell of maximal codimension. Its lower boundary is unoccupied, so the corresponding slice is compact. At a maximum of the norm of its free entries, retain the actual pivots of the moving cuts. Surjectivity and local recovery give coordinates on the solution set near the maximum. The complex maximum principle rules out a positive-dimensional kernel in those coordinates. This supplies a complementary top cut. Weakening any strengthened input conditions by Pieri preserves nonvanishing, though the surviving output partition may change.

Genericity matters. Two conditions imposed with coincident flags can have a common point even if their Schubert product is zero.

### 3. Test a proposed pair using two products

Use an inward star with one arm per flag. Give the center dimension $n$ and the vertices along an arm dimensions $1,\ldots,n-1$, with arrows towards the center. Call the dimension vector $v$. The balanced rank vector $h$ of one solution has central entry $k$ and arm entries counting the marks $m+j-\lambda^i_j$ reached so far. Write $q=v-h$. For dimension vectors use
$$
\langle u,w\rangle=\sum_x u_xw_x-\sum_{x\to y}u_xw_y.
$$

Write $u\hookrightarrow w$ if a general arrow system of dimensions $w$ has a preserved family of subspaces of dimensions $u$. When the ambient ranks increase weakly along an arm, this is an ordinary Schubert nonvanishing question. Check the rank bounds and weak increase of $u$. With $z=u_0$, $b=w_0-z$ and the center appended to each arm, use the partition
$$
\mu_i=\max\bigl(\{0\}\cup\{b+u_\ell-w_\ell:u_\ell\ge i\}\bigr),\quad 1\le i\le z .
$$
Indeed, if the $\ell$-th subspace has dimension $w_\ell$ and the desired intersection has dimension at least $u_\ell$, then pivot $i\le u_\ell$ is at most $w_\ell-u_\ell+i$. Conversely these pivot bounds allow the requested subspaces to be chosen successively. Repeated dimensions and omitted steps are allowed. The product has to survive in *some* output shape.

For an **inhabited balanced** problem, a full candidate vector $a$ occurs as the intersection of two solutions precisely when the dimensional bounds and the following three tests hold.
$$
  \langle a,q-h+a\rangle=0,\qquad
  a\hookrightarrow h,\qquad h-a\hookrightarrow q .
$$
Here $2h-a$ is the rank of the sum, so the third test asks for this sum above a solution. Both products must use the **same** $a$. These tests include the diagonal. For distinct solutions the earlier separation result gives $a_0\le h_0-2$.

The converse is the delicate step. At a solution $H$, transport compatible lower and upper witnesses by transitivity, obtaining $A\subseteq H\subseteq B$. Choose vertexwise projections $p$ onto $H$. The second family $Y=B\cap p^{-1}(A)$ has intersection $A$ and sum $B$ with $H$. For each arrow $M$ use the modified map $M+Mp_{\rm source}-p_{\rm target}M$. This is a construction on special arrows. To reach general arrows the proof uses the symmetry interchanging the two families and a pencil avoiding finitely many failures of rigidity. Euler equality gives the necessary dimension for joint motion. A local implicit solution with a linear splitting and the density of free arrow coordinates then gives the generic pair. See [the criterion](../ThreeGlobal/ExchangeLRProfilesCriterion.lean) and [the rank requests](../ThreeGlobal/ExchangeLRDPRequests.lean).
The algorithm retains an extremal witness for each state indexed by the two surviving partitions and an additive integer score. It processes one labeled arm at a time. Two prefixes with the same state have the same available suffixes, and the score used for the extremum is additive. Therefore discarding the worse prefix preserves the desired optimum. It would generally lose counts of witnesses. This is an optimization for *existence and extrema*, separate from computing the degree with integer multiplicities.

### 4. Recover the whole action

If $D\le 1$, stop. A single off-diagonal profile gives $[(D,1)]$ by the earlier classification. In the general recursion take a feasible off-diagonal $a$ with largest central intersection. The nearest rank is intrinsic. Set $b=h-a$ and $c=q-b$. Compute the greatest permitted lower vector $\alpha$ and the least permitted upper increment $y$.
$$
\begin{aligned}
&a\le\alpha\le h,\quad\alpha\hookrightarrow h,\quad\langle\alpha,c\rangle=0,\\
&0\le y\le b,\quad y\hookrightarrow q,\quad
  \langle a,q-y\rangle=\langle\alpha,q-y\rangle=0.
\end{aligned}
$$
The pointwise extrema exist by the earlier geometric arguments. Maximizing or minimizing total size finds them. The upper test in the implementation uses the equivalent combined score justified by the two Euler signs. Put $t=\alpha+y$ and $\beta=\alpha-a-y$.

* If $\beta_0=0$, count the transformed problem at $t$ to get $e$. Recurse there and prepend $(D/e,1)$.
* Otherwise let $D_-$ and $D_+$ be the auxiliary degrees at $t-\beta$ and $t+\beta$. Compute
$$
r=\frac{D_-(D+D_+)}{D^2-D_-D_+},\qquad
s=\frac{D_+(D+D_-)}{D^2-D_-D_+},\qquad N=r+s,\qquad j=\min(r,s).
$$
  Use the minus problem for $r\le s$, otherwise the plus problem. Its degree is $Dj/(N-j+1)<D$. For $j=1$ prepend $(N,1)$. For $j>1$ replace the first reduced level $(N,j-1)$ by $(N,j)$. Keeping both would overcount.

The denominator is positive and the divisions are exact on the geometric inputs that reach this step. They come from the two incidence counts $Dr=D_-(s+1)$ and $Ds=D_+(r+1)$. The other auxiliary degree can equal $D$. Neither an unconditional decrease on both sides nor uniqueness of a group of degree $D$ is needed.

Balanced auxiliary ranks need not look like ordinary partitions. The saturation proof moves backwards along each full arm starting from the prescribed center and takes $w_j=\max(u_j,w_{j+1}-1)$. In a nonempty balanced problem the maximal pullback at the given center has this rank by the Euler inequalities. This identifies the solutions equivariantly. The reverse construction shrinks a valid normalized solution to the requested ranks. Bounds and grading are checked, so an inadmissible auxiliary rank cannot contribute a spurious positive count. The [cached implementation](../ThreeGlobal/ExchangeLRFastRun.lean) and [earlier rank recursion](Algorithm.md) agree at every reduction.

### Proof dependencies

```text
independent flag coordinates and local rigidity
  + two-row collision  -> strip paths -> live scan / signed sum / split sweep
  + opposing slices    -> diagonal identity + Pieri -> graded LR product
  + compact slices     -> support detects existence
  + joint motion       -> pair iff Euler equality and two support tests
                                          |
saturation + two-support optimization ----+
                                          v
earlier full action classification -> smaller problem and restoration
                                          |
raw validation + duality + simplification -> LR.algorithm
                                          |
                         generic plane and incidence consumers
```

The earlier classification supplies independence of the copies acting within blocks. Without that input, even exact degrees of the base and fibers would only suggest a possible wreath product.

## What the efficiency claim covers

In two rows or two columns the initial [pivot calculation](LRTwoRows.md#pivot-at-any-label) competes with a scan, a grouped signed sum and a split sweep. The two additional routes remove one largest gap and retain only the active numerator shifts. The grouped bound is polynomial in the number of labels for a fixed number of **distinct active gaps**. Bit bounds for intermediate sums depend on the full input. The theorem applies to the pivot front end. A general problem that simplifies internally to two rows may still use the earlier three-route plan.

In arbitrary rank, let $a=\min(k,m)$, $N=k+m$, $f$ be the number of labels, and set
$$
 H=a\,2^{\max(0,\lfloor a/2\rfloor-2)}.
$$
The formal [combined theorem](../ThreeGlobal/ExchangeLRVolume.lean) gives the exact answer on every raw input and bounds the following sum by $C(a)(f+1)^2(N+1)^{2H}$.

1. The relevant two-row recurrence charges and the attempted pairs of a retained state and a local arm choice in a general search.
2. The LR arithmetic budgets for support transitions at these attempts and for the initial and auxiliary degree calculations.
3. Nodes in the local arm generators.
4. Candidate states before compression, **including** repeated keys.

The trace retains smaller jobs even when their answers cause a fallback to the original problem. [At most $\min(\lfloor a/2\rfloor,\lfloor f/4\rfloor)+1$ terminal jobs are recorded.](../ThreeGlobal/ExchangeLRTraceLimit.lean) Some jobs have zero cost in this model. The diagnostic may count work on centers skipped by an early exit. Computing the bound or evaluating the diagnostic is unnecessary to run the solver.

### Why the exponent is finite

The rank may grow along a reduction. The [height bound](../ThreeGlobal/ExchangeLRCostTotal.lean) allows support heights through $H$ and auxiliary degrees through $2H$. For one support transition at fixed height $u$ the [batched strip algorithm](LRMultiplication.md) gives a budget of order $(N+1)^u$ with a height-dependent multiplier. A search also retains pairs of partitions and a score. Simply multiplying the number of shapes by the entire score interval loses a power of $N$.

The [shifted bound](../ThreeGlobal/ExchangeLRShiftTrials.lean) saves that power in two ways. In an upper trial, write the arm assignment as $r+y$ over the fixed original arm $r$. The Euler contribution of the full complementary arm is fixed for that label. Subtract it. Only $y$ varies, with entries bounded by the increment of the center, at most $H$. Each label has a remaining interval of width at most $2H^2$. At a fixed suffix the **sum** of the subtracted offsets is the same for every surviving state. In a meeting or lower trial, marking one element in the small subset absorbs the ambient factor by
$$
iN\binom Ai\binom Bj
 =AN\binom{A-1}{i-1}\binom Bj
 \le A(i+j)\binom N{i+j}
$$
for $i>0$, $A+B\le N$ and $A,i+j\le H$. The term with $i=0$ already vanishes.

This yields a bound of order $(f+1)^2(N+1)^H$ on attempted pairs at fixed $a$. With two binary transitions per attempt the ambient exponent becomes $2H$. The output shapes in each transition have a fixed grade, so one row follows from the others. The two heights together are at most $H$. [Before compression](../ThreeGlobal/ExchangeLRShiftCandidates.lean), a pair can emit at most $(N+1)^{\max(0,H-1)}$ candidate states. For $H>0$ this gives exponent $2H-1$ for emissions alone.

The explicit multiplier is [`Trace.sideFactor a`](../ThreeGlobal/ExchangeLRShiftPublic.lean) plus [`Trace.candidateFactor a`](../ThreeGlobal/ExchangeLRVolume.lean). Both depend only on $a$. Even for moderate $a$ these bounds can be enormous. The shifted estimate on a local job is at most the previous estimate. The uniform envelope replaces some minima by upper bounds and can be larger in small ambient dimension.
These counters exclude validation, simplification, recognition, sorting, index construction, support filtering, comparison, hashing, memory allocation, reconstruction and integer bit costs. They do not cover the separate `Orbit.report` route. This is a fixed-short-side estimate in the **numeric** dimensions. It gives neither a practical guarantee in high rank nor a polynomial-time algorithm in the binary input length. See [the distinct-label counting reduction](LRCounting.md) for the obstacle even in two rows.

## Context

The Grassmannian clause of Sottile and Yahl's classification conjecture concerns exactly this family of permutation actions. Their type A flag manifold clause is broader and lies outside this calculation. [Sottile–Yahl, arXiv v2, Conjecture 18](https://arxiv.org/pdf/2108.07905v2#page=25). The four-rectangle example and its subset action occur in [Vakil, §3.13](https://annals.math.princeton.edu/wp-content/uploads/annals-v164-n2-p03.pdf#page=19). The framework of [Derksen–Schofield–Weyman, Theorem 1](https://arxiv.org/pdf/math/0507393#page=2) connects general subrepresentation counts in Euler degree zero to semi-invariants.

Classical inputs include the Pieri rule, the diagonal decomposition and the interpretation of top products. The local Lean proofs derive the count and support identities from the project's geometric definitions. The contribution of this layer is the proved passage to an executable LR calculation of the **whole action**, including the two simultaneous support tests, the normalization and the estimates above. It relies on the project's prior action theorem. None of these checks constitutes a priority determination or independent publication review.
