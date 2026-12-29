# From the rows of a Schubert problem to bounds on its monodromy calculation

[Starting theorem](LittlewoodRichardsonLean.md) · [Lean entry points](../ThreeGlobal/ExchangeComplexity.lean) · [Independent checks](LRComplexityChecks.md) · [All prices](LRPriceSweep.md) · [Lower bounds and an open problem](LRComplexityLower.md)

## What the computation determines

Let $d$ ordinary partitions $\lambda^i$ fit the $k\times m$ rectangle with total area $km$. There is a separate independent generic complete flag for each position, even for repeated partitions. Put $N=k+m$. In characteristic zero, over algebraically closed constants, the solutions are the $k$-planes $P$ with
$$
\dim(P\cap F^i_{m+j-\lambda^i_j})\ge j\qquad(1\le j\le k).
$$
Write $D$ for their number. For $D>0$ we compute the permutation action of geometric monodromy. The repository's classification encodes it by the inner-first list of the symmetric subset actions in a full imprimitive wreath tower. In particular $[(D,1)]$ means the full symmetric action on $D>1$ letters. Degree one has the empty list. Zero is a separate answer. Validation detects malformed inputs.

The **new complexity result** is a simultaneous pair of bounds for a Lean solver on raw partition lists. There is also an input-specific theorem. It uses the possible dimensions of $P\cap Q$ for distinct solutions to control the number of recursive searches and every rank they can visit. In favorable cases one LR degree calculation suffices. Additional prices and marked rows give an optional stronger test.

The distinction between orbit information and group information is important. A single off-diagonal orbit implies double transitivity. The passage to the full symmetric group uses the repository's earlier classification for this geometric problem. It would fail for arbitrary permutation groups.

### Running the new code

```lean
import ThreeGlobal.ExchangeComplexity
open ThreePlane.Compute.LR

#eval Complexity.Screen.solve 4 4 (List.replicate 4 [2,2])
-- positive 6 [(4,2)]

#eval Separation.strengthened 4 4 (List.replicate 8 [1] ++ [[4],[4]]) [(1,1),(2,1)]
-- positive 14 [(14,1)]
```

| Entry in `ThreePlane.Compute.LR` | Scope |
|---|---|
| `Complexity.Joint.solve` | Exact adaptive solver with two possible product strategies |
| `Complexity.Screen.solve` | Adds the inexpensive sorted-row test before dispatch, using the shorter orientation when both sides have at least three rows |
| `Separation.strengthened` | Optional solver with all marked lower bounds and an arbitrary list of integer price pairs, used in the supplied orientation when $3\le k\le m$ |
| `Separation.assisted` | Variant accepting proposed row vectors as well as prices |
| `Complexity.Screen.positive` | Exact specification for both geometric solutions and the scheme-theoretic incidence action |
| `Separation.strengthened_eq` and `assisted_eq` | The same classification on all input lists, including malformed data |
| `Complexity.Joint.charge_windows` | Per-job certificate on either general-rank route, with all later reductions included |
| `Complexity.combined` | Improved simultaneous charge and emission bound on the earlier `Pivot.algorithm` itself |

These are additional entry points. The earlier pinned LR implementation and its command-line interface retain their previous behavior.

## The uniform structural bound

Use natural-number subtraction, truncated at zero. Define
$$
\begin{aligned}
a&=\min(k,m), & u&=\lfloor a/2\rfloor-2, & q&=\lfloor a/2\rfloor-1,\\
E&=2^u(a-2u+2)-2, & H&=\min(N,E),&
J&=1+\min(\lfloor a/2\rfloor,\lfloor d/4\rfloor).
\end{aligned}
$$

**Lean theorem.** For every raw list, `Screen.spent` is bounded above by
$$
da^2+\min\left\{
J\left[2(d+1)+q\{30d+6(2H+1)\}\right]8^N,\quad
(d+1)C(a)(N+1)^{2E-1}\right\}.
$$

Here $C(a)$ is the explicit integer [`Joint.fixedFactor`](../ThreeGlobal/ExchangeComplexityPower.lean). The same two bounds without $da^2$ hold for `Joint.spent`. See [the theorem](../ThreeGlobal/ExchangeComplexity.lean) and [a consumer that expands the exponents, factors and flag conditions](../checks/ComplexityConsumer.lean). For fixed short side the dependence on the number of flags in the second bound is linear. For growing rank the first bound caps the exponential dependence at $8^N$ times a polynomial.

The older joint estimate for `Pivot.total + Trace.candidates` had a factor $(d+1)^2$ and exponent $2a2^u$. At $a=12$ the exponent in that bound was $384$. The new fixed-side exponent is $187$ since $E=94$. These bounds use different implementations and charges. This is a comparison of sufficient estimates. The [separation theorem](LRComplexityLower.md) gives a direct comparison on the same inputs.

**What is counted.** Degree-product additions, arm-generation nodes, attempted pairs of compressed states and tickets, the structural work of both support queries, and emissions before the next compression have explicit allowances. The table route includes the once-per-trial setup. Some optional or skipped work is reserved in full. The default test reserves $da^2$ prefix entries, including skipped centers. The model omits validation, simplification and other preprocessing overhead, sort and map costs, generic list traversal, memory and operand bit lengths. The optional extra tests have a separate cost. The bounds are neither machine timings nor bit-complexity claims. Polynomial dependence on the numerical width can be exponential in its encoding length. See [the two-row counting result](LRCounting.md).

If the default guard succeeds in the selected orientation with $3\le k\le m$, the sharper bound is
$$
dk^2+(d-2)\,\mathrm{scale}(k)(N+1)^{k-1}.
$$
Here `scale` is [`Joint.scale`](../ThreeGlobal/ExchangeComplexityPower.lean), and `Screen.clear_bound` is in [the charge proof](../ThreeGlobal/ExchangeComplexityScreenCost.lean). Success does not imply the problem has a solution. The LR coefficient still distinguishes degrees zero, one and larger.

## Geometry of the row certificates

For the rest of this section index rows by $j=0,\ldots,k-1$. Let $c=\dim(P\cap Q)$ for distinct solutions and put $g=3$ if $d\le3$, $g=2$ otherwise. The following deductions use the project's generic pair and tower theorems.

### A selected-row equality

The jumps of the intersection along flag $i$ select indices $j_{i,0}<\cdots<j_{i,c-1}$. The number of later unselected rows is
$$
b_{i,s}=k-c+s-j_{i,s}.
$$
At these jumps the pair Euler equality and the nonnegative Euler form on the left subproblem give
$$
\sum_{i,s}(\lambda^i_{j_{i,s}}-b_{i,s})=c(m-k+c),
\qquad
\sum_{i,s}b_{i,s}\le c(k-c).
\tag{1}
$$

The first identity is the selected-row form of the incidence dimension condition in Sottile and White, [Lemma 13, equation (3.3)](https://arxiv.org/pdf/1312.5987#page=14). Here the selected set is completed using the padded rows. The Lean argument uses the quiver Euler form. It proves that every jump occurs at a prescribed mark, expands the Euler form along each arm, and uses the nonnegative excess in [`Joint.Fast.meet_euler`](../ThreeGlobal/ExchangeLRJointFastTests.lean). Neither numerical condition by itself guarantees realizability.

### Optimizing distinct rows

Let $T_c$ sum the $c$ largest entries of a list, with multiplicity. Define
$$
B(k,c)=\sum_{j=k-c}^{k-1}j,\qquad
A_i(c)=T_c(\lambda^i_j+j)-B(k,c).
$$
Every actual intersection satisfies $c(m-k+c)\le\sum_i A_i(c)$. The top $c$ scores maximize the left contribution of one label over **distinct** rows. Merely maximizing each of the $c$ terms separately could reuse a row. Tied scores cause no problem. The equality of the sum of the largest entries with the threshold minimum
$$
T_c(w)=\min_{t\in\{0,w_j\}}\left(ct+\sum_j(w_j-t)_+\right)
$$
is proved in [`Saving.cap_eq`](../ThreeGlobal/ExchangeComplexitySavingOrder.lean). The basic guard prepares each sorted list once and reads its prefixes.
Different off-diagonal orbits have different $c$, spaced by at least $g$, and $c+g\le k$. Indeed the gap follows by applying the star quadratic form to the difference of two shift vectors. A center difference of one is impossible, as is two with at most three arms. The [rank proof](../ThreeGlobal/ExchangeComplexityRadius.lean) includes the comparison with the diagonal. Thus if the strict inequality
$$
\sum_i A_i(c)<c(m-k+c)
$$
holds for every $g\le c\le k-g$, there is at most one off-diagonal orbit. For $D>1$ this gives full symmetry for both permutation actions. See [`Separation.level`](../ThreeGlobal/ExchangeComplexityClear.lean). Equality must be retained. Four copies of $(2,2)$ on $\operatorname{Gr}(4,8)$ have equality at $c=2$ and yield $S_4$ on the six two-subsets. Four copies of $(3,1)$ also have equality there and yield the full $S_9$.

### Prices for the common area budget

Relaxing the second condition of (1) separately at each flag loses information. For any nonnegative integers $u,v$ with $u+v>0$, every actual intersection satisfies
$$
u c(m-k+c)\ \le\ v c(k-c)+
\sum_i\left[T_c\big(u\lambda^i_j+(u+v)j\big)-(u+v) B(k,c)\right].
\tag{2}
$$
Multiply the equality in (1) by $u$ and add the slack $v(c(k-c)-\sum b_{i,s})$. Maximize only then. In the Euler convention this is the meeting form times $u$ minus the left form times $v$. The [proof](../ThreeGlobal/ExchangeComplexityPrice.lean) handles arbitrary prices, including rational $v/u$ when $u>0$. Pair $(1,0)$ recovers the basic test. The implementation accepts any finite list and ignores $(0,0)$. No price has to be trusted.

### A lower bound in the opposite direction

Choose one row $j_i$ of each label, allowing padded zeros. Put
$$
C=\sum_i(k-1-j_i),\qquad V=\sum_i\lambda^i_{j_i}.
$$
Then every intersection satisfies
$$
c\ \ge\ \min\{2k-2C,\ k-m+V-C\}.
\tag{3}
$$
Let $T$ be the intersection of the chosen flag spaces and put $h=\dim T$. Each solution has at least $k-C$ dimensions in $T$. Adding these two subspaces inside $T$ gives $2k\le c+h+2C$. If $h=0$ we obtain the first bound. Otherwise $h+C+V\le N$ gives the second.

The upper estimate for $h$ deserves justification. Form a subrepresentation with center $T$, zero spaces up to each chosen mark, and the inverse images of $T$ from that mark onward. Each composite is injective, and its range at the mark contains $T$. Thus the rank on the latter segment is exactly $h$. Its Euler form against its quotient is $h(N-h-C-V)$, nonnegative for a generic representation. This argument retains the boundary $T=0$ without dividing by zero. See [`common_ranks`](../ThreeGlobal/ExchangeComplexityMarkCut.lean), [`mark_top`](../ThreeGlobal/ExchangeComplexityMarkSum.lean), [`pair_common`](../ThreeGlobal/ExchangeComplexityMarkLow.lean) and [`marks_force`](../ThreeGlobal/ExchangeComplexityMarkForce.lean).

Only $0\le C<k$ can improve the trivial lower bound. For fixed $C$, maximizing $V$ suffices. The existing marked-row dynamic program computes these maxima for all budgets. [`cuts_complete` and `cuts_length`](../ThreeGlobal/ExchangeComplexityMarkDP.lean) prove that at most $k$ vectors give the same test as all vectors. The executable reads the cached costs and values directly. `floors_eq` and `quick_eq` prove agreement with reconstructing the vectors.

### Minimum interval covers

Let $S$ be the integers $0\le c<k$, $c+g\le k$ surviving the chosen inequalities. The **smallest** number $w$ of integer intervals $[b,b+g)$ covering $S$ is computed by starting an interval at the first remaining integer until none remain. The starts are themselves a $g$-separated subset, so every competing cover needs at least as many intervals. Equivalently $w$ is the largest possible size of a $g$-separated subset of $S$. This is an optimal bound using only membership and spacing. Geometric constraints can still reduce it.

Each interval contains at most one actual off-diagonal orbit. [`orbit_cover`](../ThreeGlobal/ExchangeComplexityCover.lean) sends the diagonal to a separate symbol and each other orbit to a covering interval. If two images agree, spacing forces identical centers and the pair theorem forces identical orbits. This works even for overlapping covers. For $w\le1$ the [optional solver](../ThreeGlobal/ExchangeComplexityWindows.lean) again needs only the degree. For $w>1$ we still get the rank and charge bounds below.

## From intersection profiles to the recursion cost

Write $\ell$ for the number of off-diagonal orbits. For a positive problem the tower theorem gives
$$
\ell=\sum_i j_i,\qquad D=\prod_i\binom{N_i}{j_i}\ge2^\ell.
$$
This degree inequality uses the entire tower. It does not require a ratio of two successive computed degrees to exceed two. After saturation, the nearest pair has intersection at least $g(\ell-1)$, by spacing. The next central rank is at most the rank of its join. Each genuine reduction removes an orbit. In particular the rank need **not** decrease. Solving the resulting inequality gives the bound at step $i$, starting with $i=0$,
$$
r_i\le 2^i(k-gi+g)-g.
$$
To see the reserve, if step $i$ is visited then step $j<i$ had at least $i-j+1$ orbits left. Hence $r_{j+1}\le2r_j-g(i-j)$. Iteration gives the display. [`Radius.path`](../ThreeGlobal/ExchangeComplexityRadius.lean) proves it on the actual rank recurrence, including saturation.

In a **single ordinary job** with the current dimensions $k,m$, $d$ labels and $N=k+m$, define
$$
t=\min\left\{\left(\left\lfloor\min(k,m)/g\right\rfloor-1\right)_+,
\lfloor\log_2D\rfloor,w\right\},
\quad i=(t-1)_+,\quad H_*=\min\{N,2^i(k-gi+g)-g\}.
$$
Use $\log_2 0=0$ as a counting convention. At degree zero or one the trace is empty. [`trace_windows`](../ThreeGlobal/ExchangeComplexityCoverPath.lean) bounds the number of charged recursive stages by $t$ and every rank therein by $H_*$. [`trace_degree`](../ThreeGlobal/ExchangeComplexityRadiusDegree.lean) also gives $r_i\le\lfloor D/2\rfloor k$ along the trace. The outer dispatch budget $J$ in the uniform bound counts a different recursion, namely the number of jobs resulting from recognizing extensions. Never substitute the original cover for that of a changed label list.

For a route $R$, abbreviate the implementation's `stageFee`, `setupFee`, `unitFee` and `menusAt` by $F_R,A_R,U,M$, evaluated at $(N,H_*)$ unless a height argument is shown. The [job estimate](../ThreeGlobal/ExchangeComplexityCoverCost.lean) is
$$
t(dF_R+A_R)+dU(N,k)+2tdU(N,2H_*)+td(N+2)M.
$$
The terms cover the searches and setup, original degree, two auxiliary degree calls at each stage, and generation of local choices. It bounds either core on the same job for **every** certified choice of prices and marks. It does not include the cost of computing those optional certificates.

## Why the arithmetic bound improves

1. **Compress before and after multiplication.** Each search combines the two LR supports of an arm choice with the two accumulated shapes. The [Euler lower bound](../ThreeGlobal/ExchangeComplexityScoreTask.lean) applies to every completed path for all three searches. Two partial paths with identical shapes have the same continuations. Keep the smaller accumulated score, then the greater signed objective on a tie. If the discarded path could complete at the target score, a strictly cheaper completion would violate the lower bound. This justifies the same rule on the [local factors](../ThreeGlobal/ExchangeComplexityTicket.lean) before forming the product. Failed attempts and emitted states are counted before the next compression. The local generators still have their own charge.
2. **Use the output grade.** For rank at most $h$ in ambient dimension at most $N$, put $S=\binom{N}{\min(h,\lfloor N/2\rfloor)}$ and let $L$ use $N-1,h-1$ instead. A fixed area determines the missing row once the other rows are known. The corresponding layer bound uses $L$. At most $\min\{M,2S+2^{\min(N,h)}\}$ compressed arm choices participate in a stage per flag after summing trial ranges in the estimate. `stageFee` multiplies that bound by $S(1+2B+L)$, where $B$ charges a support query. See [the menu proof](../ThreeGlobal/ExchangeComplexityTicketMenus.lean) and [route definitions](../ThreeGlobal/ExchangeComplexityJoint.lean).

3. **Recover a missing coordinate by subtraction.** For same-area sources, an upper-box query first checks total area. With sufficient target area and positive height, not every coordinate inequality can fail. For pivot $i$, omit coordinate $i$, require earlier inequalities to fail and later ones to hold, then subtract the contribution for which $i$ also fails. This determines the answers backwards. Encoding a strict failure by reversing the row with a unit offset produces ordinary prefix queries. Each table now has $h-1$ free coordinates. [The graded construction](../ThreeGlobal/ExchangeComplexityStripGradeCost.lean) and the [combined bound](../ThreeGlobal/ExchangeComplexityStripEnvelope.lean) give $U(N,h)\le\mathrm{scale}(h)(N+1)^{h-1}$. The direct route has $B=U+L$. The shared route has $B=L$ after setup.

4. **Share a rectangle of structure constants.** Write $p\prec w$ for adding a horizontal strip of any size. Associativity and Pieri give
$$
\sum_{v\prec z}c_{p x}^{v}=\sum_{p\prec w}c_{w x}^{z}.
$$
A bottom-up [sweep](../ThreeGlobal/ExchangeComplexitySweep.lean) computes all left sides in $(k+1)P$ visits for one row of coefficients, $P=\binom{k+m}{k}$. To recover $c_{y x}^{z}$, take $p$ to be $y$ with its last positive row erased and require $|z|=|y|+|x|$. Successive differences against the neighbor obtained by increasing a row of $p$ freeze that row of $w$. Process the earlier rows in reverse order. Interlacing with the next already frozen row, and the grade bound at the last free row, make the subtraction exact where it is used. The [difference proof](../ThreeGlobal/ExchangeComplexityDifference.lean) handles missing neighbors. At the end the grade forces the last entry. The [inductive tensor proof](../ThreeGlobal/ExchangeComplexityTensor.lean) only relies on entries inside the justified range.

5. **Remove determinant twists twice.** For height $k>0$ subtract the last row from every row of each multiplicand $x,y$, and subtract the sum of those two shifts from every row of $z$. If the output is too short the coefficient is zero. Otherwise this preserves the coefficient. The number of normalized shapes is $W=\binom{k-1+m}{k-1}$, with $W=1$ in height zero. The full sweep is needed only up through the preceding band, of size $U_0=\binom{k-2+m}{k-2}$ for $k\ge2$. The binomial inequalities $PU_0\le W^2\le 2PU_0$ yield the [two-sided tensor charge](../ThreeGlobal/ExchangeComplexityExactDet.lean)
$$
(k+1)W^3\le 2\,\mathrm{visits},\qquad
\mathrm{visits}\le(2k+1)W^3.
$$
This is for the implemented compressed table build. Querying all $P^3$ triples explicitly would incur additional work. In a $3\times3$ box there are 8,000 triples. Dense, height-banded and determinant-normalized builds reserve 152,000, 22,407 and 3,997 visits respectively.

6. **Combine the routes.** A prepared reader holds a delayed table shared across all requests for that rectangle in one trial. [An independent compiler check](../checks/run_complexity_tensor.lean) tests this sharing. [The setup bound](../ThreeGlobal/ExchangeComplexitySetup.lean) sums over centers once per stage. The solver selects the smaller of the two raw forecasts only when the general solver is reached. The [exponential proof](../ThreeGlobal/ExchangeComplexityExponential.lean) uses the shared forecast and the [fixed-rank proof](../ThreeGlobal/ExchangeComplexityPower.lean) uses the direct forecast. Minimizing the forecasts gives both conclusions simultaneously. The proof includes invalid input, thin rectangles, dualization, and the outer recursion.

## Dependency diagram

```text
earlier pair geometry + tower classification + LR product rule
    ├── pair Euler and spacing ────► rank recurrence ──────────┐
    │     ├── sorted rows ─────────► default symmetry test    │
    │     ├── weighted row prices ┐                          │
    │     └── common marked space ┴► interval cover ───────────┤
    │                               ├► optional symmetry test│
    │                               └► per-job trace bound ───┤
    └── support and degree identities                        │
          ├── score and ticket compression                   │
          ├── fixed-grade box queries ──► direct route        │
          └── Pieri sweeps + differences + shifts ► shared   │
                                        └► charge bounds ◄───┘
                                            ├► per-job certificate
                                            └► global bounds for default solver
```

All claims labeled as Lean theorems are project deductions relative to the imported development. The published pair-incidence condition and the classical LR and Pieri identities supply mathematical context. No external review or priority claim is implied. The [verification record](LRComplexityChecks.md) separates proofs, compiler checks and finite comparisons.
