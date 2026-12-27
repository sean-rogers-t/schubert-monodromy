# Composed Schubert problems and their two different fibrations

**Status.** Written mathematics for review. No Lean theorem about compositions is asserted. This note is independent of the recursive classification and rank-table proofs. It uses the published degree formula.

## Results and source

Write $G(a,b)=\operatorname{Gr}(a,a+b)$. Thus $b$ denotes the width of the rectangle, and a solution is an $a$-plane. Work over algebraically closed constants of characteristic zero with independent general flags. Use geometric generic Galois groups in their actions on solutions. By a nontrivial problem we mean one of degree greater than one.

The source is Sottile, Williams and Ying, [*Galois Groups of Composed Schubert Problems*](https://doi.org/10.1017/9781108877855.011), abbreviated SWY. Numbering and definitions below are those of the [author manuscript](https://arxiv.org/pdf/1910.06843v2). SWY define the composition, prove the product formula for its degree in [Theorem 2.9](https://arxiv.org/pdf/1910.06843v2#page=11), and prove a geometric fibration for their block column family in [Theorem 3.8](https://arxiv.org/pdf/1910.06843v2#page=18). We address [Conjectures 3.3 and 3.4](https://arxiv.org/pdf/1910.06843v2#page=17) separately.

**Theorem A.** Every composition of two positive problems $\lambda,\rho$ has a canonical map of generic solution sets, for the specified composition data, onto an auxiliary set of cardinality $\delta(\lambda)$. All fibers have cardinality $\delta(\rho)$, where $\delta$ denotes the Schubert number. The map commutes with Galois. Consequently every composition of two nontrivial problems is imprimitive, as in Conjecture 3.3.

**Counterexample B.** The ambient subspace of [Definition 3.1(1)](https://arxiv.org/pdf/1910.06843v2#page=16) need not exist, so Conjecture 3.4 with that definition fails. Section 5 gives a family with arbitrarily many solutions, starting with six. Section 6 gives an independent geometric check on a rectangular example.

The difference is that the residual vector space in our construction is a subquotient that can vary with the outer solution. An abstract decomposition of the solution set into blocks does not imply the existence of a single ambient subspace cutting out all the outer solutions. The [branch argument](Wreath.md) studies the actual actions on the blocks and the [transfer argument](OuterTransfer.md) identifies the outer action.

## 1. The input data

Let $\lambda=(\mu^1,\ldots,\mu^r,\nu^1,\ldots,\nu^s)$ be a problem on $G(a,b)$. Fix nonnegative integers $a_i,b_j$ with
$$
 \sum_i a_i=a,\qquad \sum_j b_j=b,\qquad
 \ell(\mu^i)\le a_i,\qquad \nu^j_1\le b_j .
$$
Take a problem $\rho=(\alpha^1,\ldots,\alpha^r,\beta^1,\ldots,\beta^s,\gamma^1,\ldots,\gamma^t)$ on $G(c,d)$. Empty partitions are allowed. With zeros padded where necessary, [SWY Definition 2.7](https://arxiv.org/pdf/1910.06843v2#page=10) gives the following list $\kappa$ on $G(a+c,b+d)$.

* At $i$ take the $a_i$ rows $d+\mu^i_l$, followed by the rows of $\alpha^i$.
* At $j$ take the $c$ rows $b_j+\beta^j_l$, followed by the rows of $\nu^j$.
* Retain each $\gamma$.

The transpose of the second kind consists of $b_j$ rows $c+(\nu^j)^{\mathsf t}_l$ followed by $(\beta^j)^{\mathsf t}$. This uses $\beta^j_1\le d$ and $\ell(\beta^j)\le c$. Thus both kinds admit the same construction after dualizing the second. A transpose means passing to the annihilator of the solution and to the reversed annihilator flag. This follows immediately by taking dimensions of annihilators of sums.

## 2. The outer data

Let $V$ have dimension $a+b+c+d$. For the first kind of flags $F^i$ record the initial flag through
$$
                       K_i=F^i_{a_i+b}\subset V .
$$
For the second kind take the dual flags $G^j$ through $L_j=G^j_{a+b_j}\subset V^*$. Temporarily discard the higher steps of these flags and all the $\gamma$ flags. The retained data are independent.

For each $i$ choose an $a_i$-plane $A_i\subset K_i$ satisfying $\mu^i$ in $K_i$, and for each $j$ choose a $b_j$-plane $B_j\subset L_j$ satisfying $(\nu^j)^{\mathsf t}$ there. Write $A=\sum A_i$, $B=\sum B_j$. Require
$$
 \dim A=a,\quad \dim B=b,\quad B(A)=0,\qquad
 K_i\cap B^\perp=A_i,\quad L_j\cap A^\perp=B_j.                \tag{1}
$$
Here the perpendicular symbol denotes annihilator in the opposite space. Require in addition that the local choices have the exact Schubert positions. Call such a tuple an *outer solution*.

These conditions give a generically finite problem, allowing at this stage an empty generic fiber. To see this, first choose $A,B$ mutually annihilating, then ordered direct sum decompositions of each. The dimension contributed is
$$
 a(b+c+d)+b(c+d)+a^2-\sum_i a_i^2+b^2-\sum_j b_j^2 .
$$
For fixed $A_i$ the codimension among its flag choices is $a_i(a+c+d-a_i)+|\mu^i|$. Indeed first require $A_i\subset K_i$, then impose its exact Schubert position. For $B_j$ the analogous codimension is $b_j(b+c+d-b_j)+|\nu^j|$. The two sums of codimensions equal the dimension just displayed because $\sum_i|\mu^i|+\sum_j|\nu^j|=ab$. All other restrictions in (1) are open after the containments. The incidence is irreducible when nonempty, by the homogeneous choices for the subspaces followed by independent flag cells and open conditions. The dimension count proves generic finiteness.

The same argument works replacing $c+d$ by any $z\ge0$. At $z=0$ the annihilation forces $B=A^\perp$ and the problem is exactly the ordinary $\lambda$ problem on generic solutions. To see the required direct sums there, for a fixed solution the $A_i$ are independent general subspaces inside that solution, and the $B_j$ are independent general subspaces in its annihilator. The usual single incidence is irreducible with independent flag choices in the prescribed cells, so these open conditions hold simultaneously at all generic solutions.

## 3. Recovering the outer solution from a composed solution

For a generic solution $H$ of $\kappa$ put
$$
                 A_i=H\cap K_i,\qquad B_j=H^\perp\cap L_j .
$$
Their dimensions are $a_i,b_j$. For example the first $a_i$ pivots are $b+l-\mu^i_l$ and the next is strictly larger than $a_i+b$. This also gives the required local positions. The dual calculation treats $B_j$. Certainly $B(A)=0$.

We justify the open assertions at **all** solutions. Work in the single incidence with $H$ fixed. With the exact jumps imposed, the flags vary independently. The $A_i$ are general inside $H$, and the $B_j$ are general inside $H^\perp$, by transitivity under the stabilizer of $H$. Their sums are direct. The $b$-plane image of $K_i$ in $V/H$ is general and independent of $B$, giving perfect pairing with $B$. This gives the first kernel equality in (1), and the other follows dually. The exact loci are dense since earlier jumps cost positive codimension. The incidence is irreducible and generically finite, so the exceptional closed loci above cannot dominate. This proves the assertion.

SWY's product theorem and positivity give existence, hence there are outer solutions over the generic retained flags. Their choices are finite before the remaining flag variables are introduced.

## 4. Lifting through any outer solution

Fix such a tuple and put
$$
                     R=B^\perp/A,\qquad R^*=A^\perp/B .
$$
They are dual vector spaces of dimension $c+d$. The intermediate spaces $A\subset H\subset B^\perp$ of dimension $a+c$ are in bijection with $c$-planes $H/A$ in $R$. The first $a_i$ jumps are already imposed, since $H\cap K_i=A_i$ by (1). Use the natural isomorphism
$$
                     R\xrightarrow{\ \sim\ } V/(A+K_i).
$$
The kernel is zero by (1), and dimensions agree. For $l=1,\ldots,c$ the next condition on $H$ reads
$$
 \dim(H\cap F^i_{a_i+b+d+l-\alpha^i_l})\ge a_i+l.
$$
Write $F$ for that flag space. Here $F\cap A=A_i$. Indeed the first $c+d$ steps modulo $K_i$ avoid $(A+K_i)/K_i$ by general position, simultaneously for every tuple by finiteness. The indicated steps are all in that range. The same assertion holds on the dual side. The image of $F$ in $V/(A+K_i)$ is $(F+A)/(A+K_i)$. The intersection of this image with that of $H$ is the image of $H\cap F$, with kernel $A_i$. Indeed $K_i\subseteq F$, $A\subset H$, and $H\cap(A+K_i)=A$. Thus the remaining requirements are exactly $\alpha^i$ on $R$ with respect to the flag obtained by projecting the higher steps modulo $A+K_i$. In the dual construction the analogous projection to $V^*/(B+L_j)$ gives $(\beta^j)^{\mathsf t}$ on $R^*$, hence $\beta^j$ on $R$.

For a remaining $\gamma$ flag $F$ use the flag on $R$ with steps
$$
                \big((F_{b+l}\cap B^\perp)+A\big)/A,\qquad 1\le l\le c+d .
$$
In general position these have dimensions $l$ and $F_{b+l}$ is disjoint from $A$. For $l=d+p-\gamma_p$, the inequality on $H$ at step $b+l$ is exactly the residual inequality at step $l$, since $H\subset B^\perp$ contains $A$. The trailing zero parts after the first $c$ impose automatic Grassmannian inequalities.

For each fixed tuple these induced flags are independent and general. Indeed the unused flags are independent, and projection of a general flag modulo a fixed kernel or restriction to a fixed subspace followed by projection is dominant. One can lift a prescribed flag by choosing a splitting and bases. The assertion holds for all outer tuples at once by finiteness. Independence here is within each tuple. Different tuples use the **same** original flags, an important issue for the Galois computation.

This proves the bijection of each fiber with the solution set of the indicated instance of $\rho$. The argument works in both directions and the map back to the tuple uses intersections alone. By SWY's product formula the number of tuples is $\delta(\lambda)$. They are permuted by Galois and their fibers give a nontrivial block system whenever both degrees exceed one. This proves Theorem A. It also proves the asserted count in §2 for $z\ge2$ by taking any $c,d>0$ with $c+d=z$ and an inner problem of degree one.

## 5. An infinite family with no common cutting space

Suppose $a>b$, $c=b$, $d=a$, and take all $\alpha,\beta$ empty. Put $k=a+b$, so the composed problem is on $\operatorname{Gr}(k,2k)$. Assume $\mu^i_l+l\le b$ for $1\le l\le a_i$ including padded zeros, and $(\nu^j)^{\mathsf t}_l+l\le a$ for $1\le l\le b_j$. Then all the composed partitions lie in the staircase $(k-1,\ldots,0)$. Check the first kind row by row and the second after transposing, since the staircase is self-transpose. The $\gamma$ conditions lie in a $b$-by-$a$ rectangle so satisfy the bound too.

For positive inputs, Theorem 2.9 of SWY gives positivity of the output. The [square theorem](Disjoint.md) now gives two disjoint solution planes. Any common space cutting every solution in dimension at least $a$ has dimension at least $2a>a+b$. This contradicts even the first requirement of SWY Definition 3.1. The disjoint pair persists on a dense open by constructibility and needs no arithmetically special flags.

For every $a\ge3$ take $b=2$, $a_i=b_j=1$, with $a$ first-kind flags and two second-kind flags.

* Take $a$ single boxes as $\mu$, and the two columns of heights $a-1,1$ as $\nu$. The transpose problem on $\operatorname{Gr}(2,a+2)$ is one row of length $a-1$ and $a+1$ single boxes. Its degree is $a$ by Pieri. From $(a-1,0)$ to $(a,a)$ the single addition to the first row can be in any of the first $a$ positions.
* Take $\rho$ given by rows of lengths $a-1,a-1,1,1$ on $\operatorname{Gr}(2,a+2)$, all in $\gamma$. Its degree is two. The two long rows multiply to the two shapes $(a,a-2),(a-1,a-1)$ inside this rectangle, each with a unique completion by two boxes.
* Thus the composition has degree $2a$. Its partitions are $a$ rows of length $a+1$, columns of heights $a+1,3$, and rows of lengths $a-1,a-1,1,1$. The above inequalities hold. Both factors are nontrivial. Empty entries are expressly allowed in [SWY Definition 2.7](https://arxiv.org/pdf/1910.06843v2#page=10).

For $a=3$ this yields six solutions on $\operatorname{Gr}(5,10)$. Lean proves [nonemptiness, disjointness and the absence of a cutting five-space](../ThreeGlobal/TileExample.lean) from the nine partitions alone. This instance does not use the SWY formula to establish nonemptiness. The identification as a composition, the degree counts and the interpretation of the conjecture are written arguments. The conclusion applies to the specified composition with its stated outer and inner problems. Another decomposition, or a more flexible notion of fibration, is a separate question.

### What duality gives

The transpose of this outer problem is a block column problem as in [SWY Definition 3.5](https://arxiv.org/pdf/1910.06843v2#page=17). Take the two first rectangles of height one and widths $a-1,1$, and fill both lists of remaining widths with ones. This matters for [Remark 3.10](https://arxiv.org/pdf/1910.06843v2#page=19). The assertion about block rows there fails if read as the fixed-subspace assertion of Definition 3.1 in the original space. Indeed dualizing $H^\perp\cap U$ with fixed $U\subset V^*$ yields the **image** of $H$ in the quotient $V/U^\perp$ as the annihilator in $U^*$. It gives a perfectly good construction using a quotient. It does not supply a common subspace meeting each $H$ in the required dimension. This has no bearing on the proof of Theorem 3.8 in its stated block column orientation or the predicted group inclusion.

### A family beyond either block orientation

There is also a family where the inner partitions may be placed arbitrarily. Take $a>b\ge3$, $2\le c<b$, $d=a-b+c$, so $k=a+c=b+d$. Write $a=\sum_{j=1}^b t_j$ with $t_j>0$. Take $a$ single boxes and $b$ columns of respective heights $a-t_j$, with unit composition parameters. Their total area is $ab$. Neither orientation can be block column, since there are $a+b$ nonempty conditions, exceeding both $2+a$ and $2+b$. These are the bounds from the sums of widths in the two orientations of Definition 3.5.

Transpose the outer problem to obtain $b$ rows of lengths $a-t_j$ and $a$ single boxes. Pieri includes the sorted row lengths as one of the shapes in the product of the rows, by adding a new bottom row at each step. Its rectangular complement has parts the sorted $t_j$. Since it has at least two rows and two columns it admits at least two standard tableaux. Thus the outer degree exceeds one.

For **any** nontrivial inner problem, the first kind of composed partition has initial row $d+1$ and at most $c$ more rows of lengths at most $d$. The second kind has $c$ initial rows of lengths at most $d+1$ followed by ones down to row $k-t_j$. All others lie in the $c$-by-$d$ rectangle. Since $c+d+1\le k$, every partition lies in the staircase. Again $2a>a+b$ rules out a common cut.

## 6. A rectangular example with an independent geometric proof

Take $a=4,b=2$ with four $a_i=1$ and two $b_j=1$. Use four one-box conditions $\mu^i=(1)$ and two columns $\nu^j=(1,1)$. The outer problem is on $\operatorname{Gr}(4,6)$. Its degree is six, for instance by transposing and applying Pieri to $\sigma_1^4\sigma_2^2$ on $\operatorname{Gr}(2,6)$. Take $c=2,d=6$ with all $\alpha,\beta$ empty and four one-row $\gamma$ conditions of lengths $5,5,1,1$. This problem on $\operatorname{Gr}(2,8)$ has degree two.

The resulting problem on $\operatorname{Gr}(6,14)$ has the following ten conditions.
| Number | Partition |
|---:|---|
| 4 | $(7)$ |
| 2 | $(1,1,1,1)$ |
| 2 | $(5)$ |
| 2 | $(1)$ |

Their sizes total $48$ and the degree is twelve. A $6$-space meeting all solution planes in dimension at least $4$ would make **every** pair of solution planes meet in dimension at least $2$. In fact disjoint solutions occur.

### A direct geometric check

The effective choices are four lines $A_i$ in four general two-spaces $K_i^0\subset V$ and two lines $B_j$ in two general three-spaces $L_j^0\subset V^*$. These are the marked steps for the nonempty outer conditions. The larger spaces $K_i,L_j$ used earlier impose only open requirements. The eight line pairings vanish. Their coefficient matrices are independent generic $3\times2$ blocks. Indeed the four two-spaces have direct sum and, in frames, the entries of the six covectors on this sum are unrestricted. Frame choices are harmless purely transcendental extensions.

Any two distinct outer tuples differ at **all six** lines. If they agree at $u$ of the four $A$-lines and $v$ of the two $B$-lines, the dimension of the two choices before pairing drops from $16$ to $16-u-2v$. There are $16-uv$ independent equations on the eight matrices, since a pair of rank-one functionals is dependent precisely when both lines are unchanged. The excess $-u-2v+uv$ is negative unless $(u,v)=(0,0)$ or $(4,2)$. Thus two different tuples have disjoint four-spaces $A,A'$ by the direct sum of the two-spaces.

The inner two solutions in $R$ are disjoint two-planes. Indeed the two size-five requirements force a solution to be spanned by a line in each of two disjoint two-spaces. Each remaining one-box condition is a general bilinear equation on the two projective lines, by restricting a general codimension-two quotient. Its zero locus is the graph of a projectivity, and two general such graphs meet at two points with different coordinates in both factors. In particular the span of these two solution planes has dimension four and is general in $R$, by change of basis.

In fact *all* solutions from different tuples are disjoint. The two sums $B,B'$ are disjoint by the same line calculation and the direct sum of the two three-spaces. For the two $(5)$ conditions take independent four-spaces $Z_i$ in $V$. Put $R_i=Z_i\cap B^\perp$ and $R'_i=Z_i\cap (B')^\perp$. For general choices these are independently general two-planes in the respective twelve-spaces. The rational inverse takes the direct sum of the two choices, since each plane avoids the opposite annihilator. The candidates over the two tuples are now
$$
      A+\ell_1+\ell_2,\qquad A'+\ell'_1+\ell'_2
      \qquad(\ell_i\subset R_i,\ \ell'_i\subset R'_i\text{ lines}).
$$
The locus of intersecting candidates has dimension at most three in this product of four projective lines. Indeed it is closed and proper. In the six-space $V/(A+A')$ the two annihilators both have images of dimension at least four. Four successive general lines, two in each image, are independent, and such general choices lift by first choosing the two-planes and then the lines in them.

Each remaining one-box condition chooses an eight-space. For two fixed candidates, meeting each of them gives two distinct irreducible Schubert divisors on $\operatorname{Gr}(8,14)$. The candidates cannot coincide since together they contain $A+A'$. An eight-space complementary to one can be chosen through a line of the other. Thus each eight-space choice costs two conditions. Their total codimension four exceeds the three available dimensions on the bad locus. A general pair of eight-spaces avoids it, simultaneously for all distinct tuples. This proves the asserted disjointness. In particular there are six unordered pairs with intersection dimension four and sixty with dimension zero.

### A disjoint-pair witness from the profile theorem

In the [two smaller Grassmannians test](Profiles.md), take central intersection rank zero, with common ranks zero at every mark. The intersection representation is zero, so the Euler condition and the first incidence test hold. The second test asks for a six-plane in an eight-space with intersection dimension at least $j$ at step $8-\kappa^i_j$ of each induced flag. For the four $(7)$ conditions it must contain four prescribed lines, which is possible. Every other inequality follows from the dimension bound for two subspaces. For example the column asks for at least four dimensions in a seven-space, where at least five are automatic. Thus disjoint generic solutions occur, proving Counterexample B already at the first requirement of Definition 3.1.

The [calculator](../checks/schubert_profiles.py) gives exactly the off-diagonal ranks $0,4$. The following check uses one argument per partition.

```sh
python -B checks/schubert_profiles.py 6 8 7 7 7 7 1,1,1,1 1,1,1,1 5 5 1 1
```

The formal profile criterion and the independent geometric contradiction above have different roles. No numerical specialization is needed for the counterexample. The failure concerns the stated fixed-subspace definition and leaves the block-column theorem of SWY intact.
