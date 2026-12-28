# The two-row theorem and adaptive evaluation

[Back to the monodromy algorithm](LittlewoodRichardsonLean.md) · [Binary counting barrier](LRCounting.md)

Let $\lambda^i=(A_i,B_i)$ fit into a $2\times m$ rectangle, with total area $2m$. Define the row gaps $a_i=A_i-B_i$. Drop zero gaps **after validating the partitions**, and let $p$ be the remaining length, $S=\sum a_i=2w$, with $w=m-\sum B_i$.

The public solver computes
$$
D=[z^w](1-z)\prod_i(1+z+\cdots+z^{a_i}).
$$
The answer is empty for $D=0$, trivial on one point for $D=1$ and the full symmetric group on $D$ points for $D>1$. For width two, use the number of parts equal to one in each partition. This is the gap of the transposed partition. When both sides equal two, the program takes the row branch. For $[(2),(2)]$ the two row gaps cost five units. Both column gaps vanish, so their charge would be zero. The answers coincide. There is no restriction on the number of labels. The theorem is for independent generic flags in characteristic zero.

Here is a useful way to think about the algorithm. A long row with a large second part may make a tiny contribution to the cost. A huge weight may also force nearly every intermediate choice. In the opposite direction even a list of distinct one-part partitions can encode arbitrary subset counts. Three different measurements help predict which computation to perform.

The [pivot formula below](#pivot-at-any-label) tightens all three methods by using the distance from a largest weight to the half-sum. It also gives a sharp upper bound with an equality criterion.

## The three-route bound

Write $m_a$ for the multiplicity of each positive gap and set
$$
 W=\prod_{a:m_a>0}(m_a+1),\qquad K=\max(\{1\}\cup\{m_a+1:m_a>0\}).
$$
Let $U,V$ be the two loads constructed below, and $T=U+V$. The plan chooses a route with charge $C$ satisfying all of
$$
\begin{aligned}
 C&\le(2p+1)\min(D,\lfloor S/4\rfloor+1),\\
 C&\le pW,\qquad C\le pT,\\
 T^2&\le 4KW,\qquad C^2\le 4KWp^2 .
\end{aligned}
$$

The charged work for each route is defined below. These are explicit recurrence counts with preprocessing separate. Since $W\le2^p$, the split bound saves an exponential factor over the full subset expansion. For distinct gaps, $T^2\le8\cdot 2^p$. If only $b$ distinct gaps occur then $W\le(p+1)^b$. Array width and the degree are numerical parameters. The distinction matters when row lengths are written in binary.

[`Plan.solve_eq`, `charge_eq`, `simultaneous` and `square`](../ThreeGlobal/ExchangeLRPlan.lean) give the combined result. The plan filters zero gaps, computes the scan estimate and two integer loads, then evaluates only the selected route. The comparison uses counts of different elementary operations. It does not predict which route will run fastest on every machine. The empty product has degree one, and a zero arithmetic charge permits constant work and planning.

## Where the count comes from

Start with equal rows. On adding a strip of size $a$ at row gap $r$, put $i$ boxes in the lower row. The horizontal-strip condition is exactly $0\le i\le\min(a,r)$. The next gap is $r+a-2i$. Equivalently the two gaps $r,s$ satisfy
$$
|r-a|\le s\le r+a,\qquad s\equiv r+a\pmod 2.
$$
This relation is symmetric in $r,s$. Define the continuation counts
$$
F_\varnothing(r)=[r=0],\quad
F_{a::L}(r)=\sum_{i=0}^{\min(a,r)}F_L(r+a-2i),\quad D=F_L(0).
$$
For a two-part condition the $B_i$ full columns shift both rows equally. The Lean proof identifies the count with a chain of fillings with the **original** two-part contents. It also proves order independence by an involution on the two consecutive strip choices.

There are two bridges to the geometry. First, the specialized [two-row proof](../ThreeGlobal/ExchangeLRJump.lean) collides the first vectors of two rank tests. In the rank-two quotient, if the shared vector survives, both image lines agree. Gaps $a+1,b+1$ fuse to $a+b+2$. If it vanishes one obtains an additional common kernel vector. The labels become $(a+1,1)$ and $(b,0)$, with gaps $a,b$. Both alternatives keep the original ambient space. This step is used only when its shape hypotheses hold. Infinitesimal rigidity, chart inverses, disjointness, compactness and density of independent test data turn the set decomposition into an equality of generic degrees. Counting the limiting solutions without the rigidity and exhaustiveness steps would leave a gap.

Second, the general Pieri and diagonal proof computes top intersections in all ranks. Its two-row output agrees with the same count. The passage from degree to the full symmetric action uses the previously proved rank gap and monodromy classification. The recurrence itself only counts solutions.

[Brooks, Martín del Campo and Sottile, §2.1](https://arxiv.org/pdf/1207.4280v3#page=8) discuss Schubert's degeneration of conditions on lines. Their general Galois group result is the at-least-alternating theorem. The signed coefficient expression appears in [Hering and Howard, Proposition 3.2](https://arxiv.org/pdf/1211.3941v2#page=6). These classical identities have direct local proofs in Lean using the project's definitions.

## Route 1. Keep only gaps on complete paths

For each cut of the list write $P,Q$ for the two sums and $b,c$ for the two largest gaps, with maximum zero on an empty side. The possible gaps at this cut are exactly the integers $r$ of parity $P$ in
$$
\max(P\bmod 2,\ 2b-P,\ 2c-Q)\le r\le\min(P,Q)
$$
when the parities agree. Otherwise the set is empty. This follows from the one-sided positivity criterion applied on both sides and reversibility of the edge. Each retained gap has a completion, and different gaps at one cut give disjoint families of complete paths. Thus each array has length at most $D$. Its sum of continuation counts is at most $D$ as well. The parity step and the upper endpoint also bound the length by $\lfloor S/4\rfloor+1$.

The first window in a nonempty row scans the old row. Moving the requested gap by two changes only the endpoints. The recurrence charges initialization, each new entry and every old entry visited to seed the first window. The plan computes these lengths from totals and maxima without building the arrays. [`Live.measured_eq`](../ThreeGlobal/ExchangeLRLiveCost.lean) checks the predicted visits against the actual row sizes.

Two other interfaces answer different questions.

| Input to [`Live`](../ThreeGlobal/ExchangeLRLive.lean) | Meaning |
|---|---|
| `limited K gaps` | Refuses in advance if a row would exceed $K$ entries. Otherwise it returns the exact answer, which may exceed $K$. |
| `threshold K gaps` | Returns the exact answer if $D\le K$ and refuses exactly if $D>K$. |
| `capped K gaps` | Returns $\min(D,K)$. |

For six ones the maximum row length is two and $D=5$. Therefore `limited 2` succeeds and `threshold 2` declines. The threshold scan rejects oversize rows before allocation and stops when the row sum exceeds $K$. [`Live.trial_bounds`](../ThreeGlobal/ExchangeLRLiveThreshold.lean) gives at most $(2p+1)K$ visits, maximum width $K$ and maximum row sum $K^2$ for a list of length $p$. Independently truncating running sums before a subtraction would invalidate the sliding window.

## Route 2. Group equal gaps

For $p\ge2$ let $d=p-2$ and let $B_d(x)$ vanish for $x<0$ and equal $\binom{x+d}{d}$ otherwise. Use the factorization
$$
 (1-z)\prod_i(1+z+\cdots+z^{a_i})=
 \frac{\prod_i(1-z^{a_i+1})}{(1-z)^{p-1}} .
$$
Every factor $1-z^{a+1}$ acts on $B_d$ by $f(x)\mapsto f(x)-f(x-a-1)$. Apply them at $x=w$. Group the $m_a$ identical factors to obtain choices $0\le j\le m_a$, shift $j(a+1)$ and signed coefficient $(-1)^j\binom{m_a}{j}$. There are exactly $W$ leaves. The charge allows $p$ per leaf for the binomial calculation. Pascal rows for repeated factors use exact divisions. The [signed proof](../ThreeGlobal/ExchangeLRSignedValue.lean) works by the same collision recursion and handles zero, singleton and odd-sum lists explicitly. No negative term is silently clamped during summation.

## Route 3. Meet in the middle with a sweep
Put each multiplicity group on the currently lighter side, multiplying that side's load by $m_a+1$. Starting at $(1,1)$ preserves $UV=W$ at termination and $\max(U,V)\le K\min(U,V)$. This proves $(U+V)^2\le4KW$. [`halves`, `ratio` and `traffic_sq`](../ThreeGlobal/ExchangeLRHalf.lean) supply these facts.
Each side generates its signed shifts once. For a shift $s$ on the first side make a query at $x=w-s$ carrying its coefficient. A negative argument contributes zero. For a shift $q$ on the other side with coefficient $c_q$, insert it once, before the first query with $x\ge q$, **including ties**. Maintain the signed moments
$$
 M_i=\sum_{q\le x} c_q(-1)^i\binom qi,\qquad 0\le i\le d.
$$
The answer to the query, before multiplication by its own coefficient, is
$$
 \sum_{i=0}^d M_i\binom{x+d-i}{d-i}.
$$
Indeed, for $q\le x$, extract the coefficient of $z^d$ in $(1-z)^q(1-z)^{-x-1}$. This gives
$$
 \sum_{i=0}^d(-1)^i\binom qi\binom{x+d-i}{d-i}=\binom{x-q+d}{d}.
$$
The [Lean argument](../ThreeGlobal/ExchangeLRVander.lean) proves the identity by Pascal induction. The [sweep proof](../ThreeGlobal/ExchangeLRMoments.lean) permits arbitrary signed coefficients, repeated keys and either list empty. At key equality the contribution is one times the coefficient, so a strict comparison would give a wrong answer. Each of at most $T$ events uses a [stream of at most $p$ binomials](../ThreeGlobal/ExchangeLRBinomialRow.lean). The two lists are sorted once each. No loop over all $UV$ pairs occurs.

For $B=\sum_i(1+\lfloor\log_2 a_i\rfloor)$ on positive gaps, the final result has at most $B+1$ magnitude bits. The [grouped sum](../ThreeGlobal/ExchangeLRSignedBound.lean) has a $(B+1)^2$ bound on signed partial sums. The [sweep prefix theorem](../ThreeGlobal/ExchangeLRSweepSize.lean) bounds the running total by $7(B+1)^2+1$ magnitude bits and controls every stored moment. Its invariant permits arbitrary interleavings of inserts and queries subject to consuming the two lists in order. This controls cancellation without assuming small intermediate integers.

## Interpretation

The recurrence estimates exclude sorting, exponent bookkeeping, preprocessing, allocation and bit costs. The route predictor computes both split loads by one fold after grouping. Constructing the actual halves can recompute products of load factors, using $O(b^2)$ arithmetic for $b$ groups. Generating the events also takes work. Every nonempty group branches at least twice, so all intermediate event lists together have $O(T)$ entries. The binomial coefficients of a multiplicity and those at a grouped leaf have lower index at most $p$, even for very large binary gaps. Ordinary comparison sorting of the event lists takes $O(T\log(T+1))$ comparisons. Here $\log_2 T=O(p+1)$. The individual streamed rows can be produced with $O(p)$ arithmetic operations per event. For fixed distinct-gap count, the arithmetic and integer-size estimates support polynomial binary work using ordinary exact arithmetic. This last conclusion is an algorithm analysis, separate from a formal cost semantics of the Lean runtime. For unrestricted binary inputs the [counting reduction](LRCounting.md) explains why a general bit-polynomial exact solver would have major complexity consequences.

## Pivot at any label

The front end [`LR.Pivot.algorithm`](../ThreeGlobal/ExchangeLRPivotPublic.lean) has two additional choices in two rows and two columns. The following result explains when they help.

Select one gap $A$. Write $b_1,\ldots,b_r$ for the others, $r\ge2$. Assume
$$
\sum_{i=1}^r b_i=A+2h,\qquad h\ge0.
$$
Then $h=w-A$. **The degree has the sharp bound**
$$
 D\ \le\ \binom{h+r-2}{r-2},\qquad
 D=\binom{h+r-2}{r-2}\quad\Longleftrightarrow\quad
 \min_i b_i\ge h .
$$
The pivot need not be largest. The theorem permits repeated and zero gaps. The explicit flag statements [`LRExtremal.rows` and `columns`](../checks/LRExtremal.lean) use all the input labels. One can also remove zero gaps before applying the formula, provided at least three labels remain, since `count_filter_pos` preserves the degree. The numerical upper bound depends on which convention is used. In the algorithm $p$ always counts *positive* gaps and $r=p-1$ when applying this optimization.

### Exact evaluation

Put $J=\{i:b_i<h\}$ and $B_d(x)=[x\ge0]\binom{x+d}{d}$ with the negative case interpreted as zero. Then
$$
 D=\sum_{U\subseteq J}(-1)^{|U|}
 B_{r-2}\left(h-\sum_{i\in U}(b_i+1)\right).
$$
This follows by taking the coefficient of $z^h$ in $(1-z)\prod_i(1+\cdots+z^{b_i})$. To see the shift, let $P$ be the product without $1-z$. In the central expression for the original list, multiplication by $1-z$ cancels the denominator for $A$, giving $[z^w]P-[z^{h-1}]P$. The polynomial $P$ is reciprocal of degree $A+2h$, so $[z^w]P=[z^h]P$. In the remaining numerator, a gap $b_i\ge h$ has shift $b_i+1>h$. Dropping that shift keeps the **original denominator exponent** $r-1$. The Lean proof [`Pivot.weight` and `count_active`](../ThreeGlobal/ExchangeLRPivot.lean) uses fusion induction at arbitrary signed $h$ and vanishing at negative arguments.

For instance, take $(7,2,3,3,5)$ in width ten. Pivot at 7, giving $h=3$. The two 3s do not contribute shifts. Only 2 does. Thus the answer is $\binom52-\binom22=9$ and the action is $S_9$. For $(51,17,10,10,12,14)$ in width 57, $h=6$ and there are no active shifts, giving $\binom93=84$.

### Why the bound is sharp

In [the Lean proof](../ThreeGlobal/ExchangeLRPivotSharp.lean), increase $A$ and one $b_i<h$ simultaneously by one. The slack stays fixed. The fusion identity says that the new degree is the old one plus the count with $A,b_i$ replaced by a single gap $A+b_i+2$. The extra count is positive whenever the old one is positive. All unchanged weights fit within the old half-sum, and $A+b_i+2\le A+h+1$ is within the new half-sum. Repeat until the sum of all deficits $(h-b_i)_+$ vanishes. The resulting degree is the single binomial term. If the initial count was zero, strictness follows from positivity of the binomial.

An independent path proof puts $A$ last. The first of the other $r$ labels places no box in the lower row. To reach gap $A$ the remaining $r-1$ steps must place exactly $h$ lower-row boxes. The counts inject into the weak compositions of $h$ into $r-1$ parts. When every $b_i\ge h$, the gap after step one covers the remaining budget. If the incoming gap covers budget $q$, a choice $i\le q$ leaves gap at least $q+b_i-2i\ge q-i$, so every composition works. A short label rules out a composition concentrating all $h$ at that step. For a short first label, concentrate the budget at step two. This proves the same equivalence.

### What gets smaller

For a feasible list with $p\ge3$, the solver removes one maximum gap. This minimizes $h$. The live scan has width at most $h+1$ by [`Live.width_le_slack`](../ThreeGlobal/ExchangeLRSlack.lean). At a cut the largest weight raises the lower endpoint on its side while the opposite side's sum bounds the upper endpoint. Independently, group or split **only** the remaining gaps strictly below $h$. Write $W_J$ and $T_J$ for the corresponding leaf and event counts. The [new charge](../ThreeGlobal/ExchangeLRPivotPlan.lean) is at most
$$
\min\{C,(2p+1)(h+1),(p-1)W_J,(p-1)T_J\}.
$$
Here $C$ is the earlier three-route charge. The estimated split and grouped costs use $p-1$ because the binomial degree still sees every nonpivot label. Infeasible lists of length at least three return zero immediately. Shorter lists retain the earlier algorithm. All comparisons use recurrence counts. Planning and integer costs remain separate.

A [36-label test](../checks/LRPivot.lean) uses 32 gaps $10^{160}+j$ for $1\le j\le32$, three gaps $2,7,40$ and a pivot equal to the sum of these 35 gaps minus 82. Only the three small gaps survive. Its split charge is $35(2+4)=210$, and the computed answer is $945145643202931377570$. This is a concrete test of the formulas. The upper bound and criterion are uniform.

### Limits of pruning

The active list controls the number of leaves and events. It cannot alone bound the bit sizes. For $(h+6,h,h,h,1,2,3)$ and $h\ge20$ take the first entry as pivot. The active list is always $(1,2,3)$, but the degree is $24(h-2)$. Indeed, up through degree $h$ the required generating function is $(1+z)(1+z+z^2)(1+z+z^2+z^3)/(1-z)^2$. The numerator has total coefficient mass 24 and mean index 3. [`Pivot.grouped_bits` and `split_bits`](../ThreeGlobal/ExchangeLRPivotBits.lean) bound intermediate signed sums and moments using the bit size of **all** the gaps. In particular, the proof does not need the false inequality $h\le\sum_{i\in J}b_i$.

A largest pivot need not minimize the charge. For $(2,5,5,5,5)$ the degree is 15. Pivoting at 5 leaves multiplicities $1,3$ and split charge $4(2+4)=24$. Pivoting at 2 leaves four equal gaps and grouped charge $4\cdot5=20$. Both use the same signed identity. The solver compares the largest-pivot plan with the earlier plan. It makes no claim of optimality over pivots.

### How good is the largest pivot for grouping?

This paragraph is a **written deduction** about leaf counts. The solver's Lean theorem compares the implemented routes. Here we compare with a larger family of possible choices.

Let $A$ be a largest positive gap, $A\le w$, where the total of the positive list is $2w$. For a choice of pivot $B$ define $W(B)$ to be the product of one plus each active multiplicity, after removing one occurrence of $B$. Let $m_x$ denote multiplicities in the original positive list of length $p$.

* If $2A\ge w$, pivoting at a maximum minimizes $W$. In fact the active list at $A$ contains exactly the entries below $w-A$. A pivot $B\ge w-A$ leaves all these entries active. If $B<w-A$, the threshold $w-B$ exceeds $A$. Removing one $B$ costs a factor $m_B/(m_B+1)$, but now all copies of $A$ are active. Their factor $m_A+1$ compensates, with equality possible. This argument includes $2A=w$.
* If $2A<w$, all nonpivot gaps are active for every choice. Then $W(B)=W\,m_B/(m_B+1)$, where $W=\prod_x(m_x+1)$. A least frequent value is optimal. The ratio $W(A)/\min_B W(B)$ is at most $2(p-1)/p$. For a single distinct value the ratio is one. Otherwise $m_A\le p-1$ and the optimal multiplier is at least $1/2$. For $p\ge5$, take $p-1$ copies of 4 and one 2. This gives equality and shows that a universal factor below two is impossible.

These comparisons apply to grouping. The split sweep also depends on the balance of its two loads, and the live scan depends on the order of the labels.
