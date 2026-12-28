# Fast horizontal strips in a rectangle

[The monodromy algorithm](LittlewoodRichardsonLean.md) · [Two rows](LRTwoRows.md) · [Checks](LittlewoodRichardsonChecks.md)

The same operation occurs in the top degree, in testing a pair of solutions and in counting fibers of a smaller problem. Given the coefficients of a product of Schubert conditions, multiply by **one more partition** in the $k\times m$ rectangle. The output must support queries about many different shapes. Here is a way to reuse additions across those queries.

Fix a list $L$ of total area $b$ and write $C_L(x)$ for its coefficient at $x$, computed by intersecting with the rotated complement of $x$. A coefficient off grade $b$ is zero. For an empty list the coefficient at the empty shape is one. We count work in the recurrence, with one interlacing test, signed summand, prefix update, lookup for a difference, or subtraction charged as one unit in its respective method. We treat sorting labels, enumerating shapes and masks, constructing keys and doing arithmetic on their bits separately.

## The bound

Let
$$
P=\binom{k+m}{k},\qquad
W=\binom{(k-1)_++m}{(k-1)_+},\qquad
B_0=B_1=1,\quad B_{h+1}=2^h(B_h+2)\quad(h\ge1).
$$
Here $u_+=\max(u,0)$. There are $P$ shapes, and at most $W$ of any given area. For positive height we can reconstruct the top row from the remaining rows and the area. Write
$$
R=\min\{W^2,\; W+kP+2^{\min(k,m+1)}W\}.
$$

For each multiplication by $y$ the [adaptive evaluator](../ThreeGlobal/ExchangeLRHybrid.lean) chooses according to the **smaller upper bound** in
$$
\boxed{\min\{B_{h(y)}R,\; 2PW^2\}.}
$$
Here $h(y)$ counts the positive rows, with height one also allowed for the empty partition when $k>0$. A binary support query can skip the multiplication altogether. It can also reverse the two labels before applying this rule. See [the bound per multiplication](../ThreeGlobal/ExchangeLRHybridCost.lean), [orientation and support](../ThreeGlobal/ExchangeLRHybridSupport.lean) and [paired value and charge programs](../ThreeGlobal/ExchangeLRHybridRun.lean).

In particular a degree computation on $f$ labeled partitions costs at most
$$
(f-2)_+ B_k(1+k+2^k)(k+m+1)^k.
$$
This is `Product.Hybrid.degree_batched`. We hold out one partition, seed the product with another and read the final coefficient at the complement of the held-out partition. We handle lists of length at most two directly. The exponent in numeric width at fixed $k$ is at most $k$ and the first term of $R$ retains the $2(k-1)_+$ estimate when that is better. For individual coefficients with no held-out label one can need $f-1$ multiplications. This bound does not include the subsequent orbit calculations.

A comparison of bounds need not choose the cheapest actual computation. In $2\times3$, taking $x=y=(1,1)$ costs 20 signed units and 14 indexed units under the two counters. The comparison selects the signed method. The dedicated two-row solver bypasses both on raw two-row inputs.

## 1. Replace a product by a signed sum of strips

Write $t=(y_2,\dots,y_k,0)$ for the tail of $y$, using the empty shape at height zero. Choose $v$ by removing at most one box from each positive row of $t$, retaining a partition. In a run of equal rows the deletions form a suffix. With $e=|t|-|v|$ and $d=|y|-|v|$, we have
$$
 C_{(y,L)}(z)=
 \sum_v(-1)^e \sum_{z/u\in H_d} C_{(v,L)}(u),
$$
where $H_d$ means a horizontal strip of $d$ boxes. At positive height $d=y_1+e$.

This is the classical Bernstein creation formula in the rectangle. See [Berg, Bergeron, Saliola, Serrano and Zabrocki, Theorem 2.3](https://dmtcs.episciences.org/articles/12810/download#page=5). The [formal proof](../ThreeGlobal/ExchangeLRCreateRule.lean) needs only the geometric product identities established in this project.

**Cancellation.** Commute strip insertion past $L$ using the diagonal and Pieri identities. Any summand for which $d>m$ is zero, since an interlacing strip has at most one box per column. Consider a possible intermediate partition $w$ after adding the strip to $v$. Its area must equal $|y|$. Pad the row lists by zeros beyond $k$. The active choices satisfy
$$
v_i\in \{t_i-1,t_i\}\cap[w_{i+1},w_i].
$$
Each choice of entries from these sets is automatically a partition. For $w=y$ each entry is forced to equal $t_i$. Otherwise some $w_j<y_j$. If the set of active choices is nonempty, interlacing implies $w_j\le y_j$ for all $j>1$, so the first deficit has $j>1$. Now
$$
 w_{j-1}\ge y_{j-1}\ge y_j>w_j .
$$
Both options for $v_{j-1}$ are legal. Toggling that entry reverses the sign. This accounts for all off-diagonal terms, including tails with equal parts. See [the involution](../ThreeGlobal/ExchangeLRCreateCancel.lean) and [the exchange of sums](../ThreeGlobal/ExchangeLRCreatePieri.lean).

For example, in $4\times6$, the square of $(3,2,1)$ at $(5,4,2,1)$ gives signed contributions $10,-4,-3,1$, hence four. Dropping negative contributions would give eleven. The evaluator uses integers until the complete signed sum is known to be nonnegative. Each child of a node is computed once and shared by all requested outputs at that node. Equal subproblems in distinct branches can recur.

## 2. Batch the strip sums

For a source grade of size $s$ and an output grade of size $t$, direct scans cost $st$. To replace the scans, zero the input vector off the chosen grade. Denote the resulting nonnegative function by $F$. Given the two grades, the required strip length is already fixed. The problem for each output $z$ is now to sum $F(x)$ subject to
$$
 z_{i+1}\le x_i\le z_i\qquad(1\le i\le k).
$$
The restriction by area is essential. For $y=(1,1)$ and a unit base, omitting it would introduce a spurious $+1$ at $(2,1)$.

For each partition $u$ form the cumulative value
$$
 Z(u)=\sum_{x\subseteq u}F(x).
$$
Here containment is componentwise, without a condition on the sum of the rows. Define $Z_i(u)$ by also imposing $x_j=u_j$ for $j>i$. Then $Z_0=F$, $Z_k=Z$, and
$$
 Z_i(u)= Z_{i-1}(u)+
 \begin{cases}
 Z_i(u-\epsilon_i)& u_i>u_{i+1},\\
 0&u_i=u_{i+1}.
 \end{cases}
$$
The two terms distinguish equality in row $i$ from strict inequality. In the second case lowering that row in $u$ has to preserve the partition. The [predecessor proof](../ThreeGlobal/ExchangeLRPredecessor.lean) gives the disjoint decomposition. This is a zeta transform on a distributive lattice. Fast lattice transforms are known. See [Kaski, Kohonen and Westerbäck, §3, Theorem 2](https://arxiv.org/pdf/1603.03889#page=5).

The [enumeration lemma](../ThreeGlobal/ExchangeLRNaturalOrder.lean) proves that each such predecessor already occurs earlier in the list of partitions. That is enough for the [fold invariant](../ThreeGlobal/ExchangeLRZeta.lean). An attempted proof by assuming the list was sorted by area would fail, since $(3,0)$ precedes $(1,1)$ in the $2\times3$ list. There are $kP$ table visits with no auxiliary sorting or dense Cartesian grid.

Starting with upper bound $u=z$, impose each positive lower bound $x_i\ge a=z_{i+1}$ by subtracting the query with the additional cap $x_i\le a-1$. To keep the new upper key a partition, replace $u_j$ by $\min(u_j,a-1)$ for **every** $j\ge i$. This changes no eligible $x$, since $x_j\le x_i$ for $j\ge i$. Each subtracted sum is over a subset of the current box, which justifies subtraction in natural numbers. For repeated equal lower bounds only the last occurrence is necessary.

With $d$ distinct positive lower bounds, there are exactly $2^d$ reads and $2^d-1$ subtractions. Their sum is at most $2^{\min(k,m+1)}$, including the one read for height zero. See [the box query](../ThreeGlobal/ExchangeLRBoxQuery.lean) and [its cost](../ThreeGlobal/ExchangeLRBoxQueryCost.lean). The [batched operator](../ThreeGlobal/ExchangeLRRangeLift.lean) charges
$$
 \min\{st,\ s+kP+t\,2^{\min(k,m+1)}\}.
$$
This is the lesser of the scan count and a reservation for the table, including the initial masking and a worst-case allocation per query. It is not a count of executed CPU instructions.

In $4\times14$ take the three labels $(7,7,7,7),(7,7,7,6),(1)$. The first is self-complementary. The only needed box fills the missing corner of the second. The direct scan costs $123\cdot126=15498$, while the table costs at most $123+4\cdot3060+126\cdot16=14379$. The [executable control](../checks/LRRange.lean) checks both costs, the selected method and the resulting degree one.

**Why this matters asymptotically.** In the same family with $k\ge2$ fixed, take width $2r$ and labels $(r^k),(r^{k-1},r-1),(1)$, with $r\ge2$. The two grades have areas $kr-1$ and $kr$. For either grade $kr-e$, choose the first $k-1$ entries independently as $r+\delta_i$ with $|\delta_i|\le L=\lfloor(r-1)/(k-1)\rfloor$, and set the last to $r-e-\sum_i\delta_i$. All entries are valid. Sorting loses at most a factor $k!$, so each grade has at least $(2L+1)^{k-1}/k!$ shapes. Thus a complete pair scan really can require $\Omega_k(r^{2k-2})$ tests. The table has order $O_k(r^k)$ charged operations, strictly improving this exponent for $k\ge3$. This lower bound is a written argument for the particular scan. A solver that only needed one coefficient could exploit that fact even further.

## 3. Assemble and bound the algorithm

The [charged row recursion](../ThreeGlobal/ExchangeLRRangeCreate.lean) pairs each vector with its allocated work. At a non-row multiplier of height at most $h+1$ there are at most $2^h$ children. Each child recursively costs at most $B_h R$, its strip costs at most $R$, and its outer signed additions cost at most $W\le R$. This gives the stated recurrence for $B_h$. Adding four to the recurrence shows $B_h+4\le 5\cdot 2^{\binom h2}$. For large heights the [triangular method](../ThreeGlobal/ExchangeLRProductBudget.lean) remains available. It has at most $P$ scheduled shapes, each with at most $W$ outputs and two lists of at most $W$ summands per output.

The implementation bounds integer magnitudes throughout the three relevant calculations.

* [Triangular elimination](../ThreeGlobal/ExchangeLRProductMagnitude.lean) bounds the positive and correction sums separately.
* [Signed creation](../ThreeGlobal/ExchangeLRCreateSize.lean) bounds the magnitude of every signed submultiset, making the estimate independent of summation order.
* [Cumulative computation](../ThreeGlobal/ExchangeLRRangeSize.lean) bounds intermediate sums, including incomplete passes and query subtrees, by the total mass of the data restricted to the source grade.

For example, put $U=(k+m+1)^{(k-1)_+}$. If a correct base represents $f$ factors, a child scan is bounded by $U^{\max(1,k)f+1}$ and any signed partial sum by $2^{(k-1)_+}$ times this bound. The proof counts magnitude separately from the sign. A small final degree would give no such guarantee on its own.

The signed algorithm uses explicit mask enumeration. The table uses a hash map. The results bound the stated arithmetic quantities, without claiming a formal time bound on those implementation details or a storage bound of just $W$ entries. In particular the shape index itself retains $P$ partitions. At fixed rank, methods already exist for computing a single tensor product multiplicity in time polynomial in the **binary** input size. See [De Loera and McAllister, Theorem 1.1](https://arxiv.org/pdf/math/0501446#page=2). Our calculation handles variable numbers of factors and requests many different shapes. [The two-row reduction](LRCounting.md) explains why this change of input matters.
