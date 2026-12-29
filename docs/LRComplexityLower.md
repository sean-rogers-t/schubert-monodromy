# What the LR search must pay, and what it can avoid

[Complexity estimates](LRComplexity.md) · [Check records](LRComplexityChecks.md)

The first result below is an end-to-end Lean theorem. Sections 2–4 give further **written deductions**. They apply earlier Lean results but the complete passage from the new lists to the logged trials is still open in Lean.

## 1. A certified separation on the same partition input

Let $k\ge5$, $s\ge1$, and put
$$
R=k-2,\quad t=R^2s,\quad B=2t,\quad m=k+2B.
$$
Use $km-2B(k-3)$ single boxes followed by $B$ copies of the partition $(2^{k-3})$. Here the exponent means repeated parts. Each label has its own flag. The order makes these $B$ equal factors the first ones processed by the right fold.

**Lean theorem.** On these lists the original `Joint` route and the row-screened route give precisely the same answer. The former makes at least $s^{2k-5}$ instrumented right grade tests at intersection dimension two alone. The latter uses at most $C_k s^k$ charged work. Explicitly,
$$
s^{k-5}\,\mathrm{Screen.spent}\le C_k\,\mathrm{atTwo}.
$$
Hence the saving certified on this family grows without bound for $k\ge6$. At $k=5$ these powers give no growing separation. See [`Screen.speed`](../ThreeGlobal/ExchangeComplexitySpeed.lean).

### Why these are genuine requests

* The [entrance proof](../ThreeGlobal/ExchangeComplexityEntrance.lean) and [dispatch proof](../ThreeGlobal/ExchangeComplexityEntranceRoutes.lean) show that trimming, marked rows in either orientation, opposite rows, small sides and recognizable extensions do not remove this job. The rectangular leading term survives. After growing to a shape with three available corners one can add the next three boxes in six orders, repeatedly. [`exponential_degree`](../ThreeGlobal/ExchangeComplexityThreshold.lean) gives $D\ge6^{m-2}>65536$. Thus even the bounded certificate does not end the search.
* A singleton contributes zero to the sorted-row bound for proper centers. Each width-two label contributes at most $2c$. For $c>0$ their sum is less than $c(m-k+c)$. All positive centers fail. The unguarded descending search reaches two and eventually succeeds at zero. [`Separation.actual`](../ThreeGlobal/ExchangeComplexitySeparationActual.lean) records the visited centers, including failed trials.
* In the center-two trial a choice for every suffix arm has empty left factor and right factor a column of height $R-1$. After $\ell$ factors, take partitions $\mu$ of $\ell$ with at most $R$ parts. The rotated complements of $\mu$ in $R\times\ell$ arise from repeated vertical strips. The retained states include these shapes even after merging local choices and partial states. A staircase with independently movable rows gives at least $(1+\lfloor\ell/R^2\rfloor)^{R-1}$ of them. The old and new grades each have that many available shapes. Extending by one column passes the immediate tests, and the left support is nonempty. The right support therefore scans at least that many entries for each retained state.
* For $t\le\ell<2t$ this gives at least
$$
t\left(1+\left\lfloor t/R^2\right\rfloor\right)^{2(R-1)}
\tag{4}
$$
  requests. [The instrumentation](../ThreeGlobal/ExchangeComplexitySeparationRun.lean) distinguishes real guard-passing requests from a reservation for all branches. Its answer projection is proved equal to the selected solver. This is a count in the specified implementation model. It is independent of which of the two support strategies is chosen.
* The sorted test accepts and needs only the initial degree. The [fixed-side bill](../ThreeGlobal/ExchangeComplexityScreenCost.lean) gives the stated upper power.

For the generous unary measure
$$
V=1+k+m+d+\sum_i\operatorname{length}(\lambda^i)+\sum_i|\lambda^i|,
$$
this family has $V=O_k(s)$. [`no_uniform_exponent`](../ThreeGlobal/ExchangeComplexitySeparationPower.lean) rules out a bound $f(k)V^p$ with constant $p$ independent of $k$ for those logged requests of the unscreened algorithm. It gives no such lower bound on the intrinsic problem. In fact this family exhibits a way to avoid that computation.

## 2. A large family missed by the default test

The following argument was developed and separately challenged in the internal review. It is written mathematics. It also explains why the new lower and priced tests belong together.

Take $k\ge5$, $B\ge2$, and $r_1,r_2\ge1$ with $r_1+r_2=k-3$. Set
$$
w=k(2B+k),\quad h_i=k-r_i,\quad m=2w+1,\quad u=w+1-2B.
$$
Take two tall rectangles $(w^{h_i})$, followed by $3+(k-3)u$ singletons and the same $B$ suffix rectangles as in Section 1. The area is $km$. The two tall marks at their final positive rows cost $k-3$ and score $2w$. With both marks positive the remaining two units cannot pay for a positive suffix row. With only one, the total is at most $w+2(k-1)<m$. In the transpose each positive mark costs at least $m-w=w+1$. At most one fits, and it scores less than $k$. No opposite row or extension shortcut fires. The labels are trimmed.

The product of the tall factors contains $((2w)^3,w^{k-3})$. In the skew diagram over the first factor, give the successive nonempty rows successive letters, $w$ copies per letter. This is a ballot semistandard tableau. Use the suffix rectangles to increase the bottom $k-3$ rows by $2B$ in total. Complete the first $k-2$ rows by singletons and increase the penultimate row once. For $u-1$ rounds the bottom two rows can be increased once each in either order. Add the last box to the bottom row. Consequently $D\ge2^{u-1}>65536$.

At $c=2$ the unpriced test is exactly at equality. The default search is entered. The two tall marked spaces have a common four-space, and each solution meets it in dimension at least three. This forces $c\ge2$, also given directly by (3) in the [main note](LRComplexity.md). We can exclude every larger center with price $(1,B)$. Put $h=B+1$. For a tall label the ordered values of $\lambda_j+h j$ are spaced by at least $h$ because $w\ge kh$. Its priced discount is at most $c(w-h r_i)$. The suffix discount is $2(c-3)_+$, and each singleton discount is zero. For $c\ge3$ the required target minus the largest allowed value is at least
$$
c(m-k+c)-Bc(k-c)-c(2w-h(k-3))-2B(c-3)
=(c-2)\big(c+B(c-3)\big)>0.
$$
Thus only two remains. Since $D>1$, it occurs. The generic action is symmetric. The default solver pays (4) at its successful center-two trial. A successful trial still finishes its fold. The stronger solver sees the single remaining center directly. This argument explains why a lower bound on the default solver does not automatically transfer to the optional one.

## 3. A replacement family surviving every price and mark

Keep $k,B,w$ as above but now take $r_1+r_2=k-2$, $1\le r_1\le r_2$, $h_i=k-r_i$, and
$$
m=2w+2,\qquad M=(k-2)(w-2)-2B(k-3).
$$
Use the following **ordered** list,
$$
(w^{h_1}),\ (w^{h_2}),\quad
4\text{ copies of }(1^{k-1}),\quad
M\text{ singletons},\quad
B\text{ copies of }(2^{k-3}).
$$

The total area is $km$ and $M>0$. To score positively on both tall labels costs at least $k-2$, so at most one new column can also score under the budget $k-1$. The value is then at most $2w+1<m$. With one tall label it is at most $w+2(k-1)<m$. Each positive transposed mark costs at least $w+2$, so at most one fits. All labels are trimmed. Twice the largest width is less than $m$, and twice the width guessed by the extension recognizer exceeds $m$. Thus the ordinary fallback reaches the unreduced list.

**Degree.** The product of the two tall labels contains $((2w)^2,w^{k-2})$ by the same row-constant tableau argument. For the degree calculation only, reorder the remaining factors. Use the $B$ suffix rectangles to add $2B$ cells to each of rows $3,\ldots,k-1$ in one-based notation. Apply the four columns by successively omitting rows $2,1,2,1$. All intermediate partitions fit. The result is
$$
(m,m,(w+2B+4)^{k-3},w+4).
$$
Complete the first $k-2$ rows with singletons. Each of the following $w-2B-2$ pairs increments both bottom rows in either order. Their gap at the start of each round is $2B$. Finish the last row using $2B$ singletons. This proves $D\ge2^{w-2B-2}>65536$.

**Why the certificates cannot skip it.** Each tall mark contributes at most $w-r_i$ to $V-C$. Every other mark contributes at most zero. So $V-C\le m-k$ and no mark excludes zero. At two, choose the last two positive rows in each tall partition and the last two rows in every other label. This spends exactly $2(k-2)$ units of area. The tall score is $2(2w-k+2)$, the four columns contribute four, and the remaining rows contribute zero. The sum is $2(m-k+2)$. Thus both constraints in (1) are attained at equality. Every price is powerless at zero and at two, and these centers require two different intervals.

**Excluding earlier hits.** If at some $c>2$ either tall selection includes a zero row, the score is at most $(2c-1)w+2cB+4c$. Equality in (1) would require
$$
w\le c(2B+k+2-c)< k(2B+k).
$$
If both selections are entirely positive, each selected row in label $i$ costs at least $r_i$. Then $c(k-2)\le c(k-c)$, which forces $c\le2$. Hence every earlier center fails. This also follows directly at the level of the DP because a successful selection represents an actual pair at its stated center.

**Two actual pair profiles.** The following argument uses the repository's earlier equivalence between ordinary pair feasibility and the Euler equality with its two support tests. This last step matters. Meeting the new numerical relaxations would not suffice.

At zero select no rows. At two take the selection above. Write $R=k-c$, $b=m-R$ and $W_i=w-r_i$. At any jump position of ordinary rank $j$ in one-based notation the quotient dimension is at least $m-w>k$. Thus the local monotonicity and dimension tests hold. At two the left tall partitions are $(r_i,r_i)$, whose product fills the $2\times(k-2)$ box. All other left factors are empty. At zero the left side is trivial.

For the right partitions the tall factors are $(W_i^{R-r_i})$. Indeed the complementary positive jumps give the same bound $W_i$ after compression, and the remaining jumps impose no positive width. Examine the two centers separately.

* At zero, $W_1+W_2=b$ and the heights sum to $R+2$. All other factors are empty. The product contains $(b,b,W_1^{h_1-2},W_2^{h_2-2})$. The nonempty skew rows over the first factor all have length $W_2$. Fill them by successive row letters.
* At two, $W_1+W_2=b-2$ and the heights sum to $R$. The product contains $(W_1^{R-r_1},W_2^{R-r_2})$ by the same tableau argument. The four new columns give full columns of height $R$, the singleton factors are empty, and each final suffix gives a column of height $R-1$. Add the four full columns and then increment the top $R-1$ rows at every suffix step. The width fits since $W_1+4+B\le b$.

Both right products are positive and (1) holds. This proves existence of both proper centers. Spacing at least two excludes one. In particular a sound certificate that only skips full symmetric cases cannot eliminate the search on this family.

**Consequence for the specified algorithms.** The center-two trial is visited and successful. Its final $B$ labels have exactly the same local ranks as in the proved suffix lemma. The earlier labels are an arbitrary prefix for that lemma. As $B\le m-(k-2)$, setting $t=B/2=(k-2)^2s$ gives the same lower bound (4), before the search can return the successful result. The unary input measure is linear in $s$ for fixed $k$. This is a written application of the known suffix and search lemmas to the fallback reached by both new wrappers. The wrappers need not pay this cost if one replaces their fallback algorithm.

## 4. Detecting a hidden two-block problem

**Written theorem.** On the whole family of Section 3 the tower in inner-first order is $[(E,1),(2,1)]$ with $D=2E$. There is a direct arithmetic algorithm for this answer. The general tower classification and a coefficient recurrence are machine-verified. The geometric reduction and its operation count below are written deductions.

Put $R=k-2,\ p=r_2,\ q=r_1,\ u=w-2$ and $v=u-2B$. Then $p+q=R$ and $M=Rv+2B$. Let $G$ denote the $M$ singleton factors and $B$ copies of $(2^{R-1})$. Let $E$ be the ordinary LR degree of $(w^p),(w^q)$ and $G$ in the $R\times(m-4)$ rectangle.

### Geometry of the two fibers

In the ambient space $V$ of dimension $k+m$ the tall conditions use spaces $A_i$ of codimensions $w+r_i$. Then $T=A_1\cap A_2$ has dimension four. Every solution $W$ meets $T$ in dimension at least two because the two required heights sum to $k+2$. The four columns say $\dim(W\cap H_j)\ge k-1$ for four general codimension-two spaces $H_j$. The planes $L_j=H_j\cap T$ are independently general since linear forms on $T$ extend freely to $V$. Thus $U=W\cap T$ meets each $L_j$ in codimension at most one in $U$. The first two planes are complementary, forcing $\dim U=2$ and making $U$ a sum of lines in them. Write the other two as graphs of isomorphisms $f,g:L_1\to L_2$. The first line must be an eigenline of $g^{-1}f$, with second line its image under $f$. There are exactly two possibilities for $U$, complementary in $T$.

Fix either $U$. In $V/U$ the four column conditions say precisely that $Y=W/U$ lies in
$$
K=\bigcap_{j=1}^4(H_j+U)/U.
$$
These are four hyperplanes. Their restrictions to $T/U$ have common kernel zero already for $j=1,2$. Conditional on the $L_j$, their defining forms on a complement of $T/U$ are independently free, since each is a fixed nonzero combination of two freely extended forms. Hence $K$ has codimension four, and $A_i/U$ meets $K$ in codimension four inside $A_i/U$. The resulting spaces in $K$ are disjoint and have dimensions $m-4-w+p$ and $m-4-w+q$. This is the open orbit of a general pair of those dimensions. The required intersection dimensions with $Y$ are $p$ and $q$.

Each remaining marked space $F$ misses $U$ generically. Project $F$ into $V/U$ and intersect with $K$. The result is independently general conditional on the preceding data, by free lifting and general intersection. For a singleton it has dimension $m-4$, and for a suffix factor it has codimension three in $K$. The required intersection dimensions stay $1$ and $R-1$ because $W$ contains $U$. Conversely each $Y$ lifts uniquely to $W$ with $W\cap T=U$. These generic statements hold simultaneously for both choices. Each has exactly $E$ solutions.

### Distinct pairs and the tower

Here is a dimension check independent of the selected jumps. A pair $P,Q$ with intersection $C$ of dimension $a$ costs $a(m-k+a)$ dimensions in the product Grassmannian. For a rectangle of width $l$ and height $h=k-r$, let $A$ have codimension $l+r$ and put $t=\dim(A\cap C)$. The two incidence dimensions are exactly $h$ since higher rank would impose extra codimension on generic flags in this finite problem. For fixed $P,Q$ choose the common $t$-space in $C$ and extend it to $h$-spaces in $P,Q$ with this exact intersection. Requiring $A$ to contain their sum costs at least
$$
(2h-t)(l+r)-t(a-t)-2(h-t)r=2hl-t(l-r+a-t).
$$
Thus the savings $t(l-r+a-t)$ must sum to at least $a(m-k+a)$. Since $t\ge a-r$ each saving is at most $tl$. A singleton saves at most zero for $a<k$. If $a>0$ and either tall $t<a$, then
$$
a(m-k+a)\le (2a-1)w+4a+2aB.
$$
This forces $w\le a(2B+k+2-a)$, impossible for $1\le a<k$. Hence $C$ lies in $T$. Distinct solutions with the same $U$ intersect exactly in $U$, and those with different $U$ meet in zero.
Since $D=2E>2$ by the geometry and Section 3, both centers occur. By [the center criterion](../ThreeGlobal/ProfileCentral.lean) these are exactly two proper ordered-pair orbits. Equality of $U$ is invariant under monodromy and each class has size $D/2$. By [the size theorem](../ThreeGlobal/ExchangeSizes.lean) and [the half-degree criterion](../ThreeGlobal/ExchangeIntervalHalf.lean) the last layer is $(2,1)$. The sum of the second parameters is two, so the only remaining layer is $(E,1)$. This uses fullness of the existing tower. No independence between the two fibers was assumed.

### A separate LR proof and a faster family algorithm

Complement the second tall rectangle inside the original box. The target becomes $(m^p,(w+2)^{q+2})$. Starting with the first rectangle, add four vertical strips of length $k-1$. Rows $p+1,p+2$ can gain at most two cells each. All four omissions must therefore occur in these two rows, twice in each. The two ballot orders give multiplicity two at $((w+4)^p,(w+2)^2,4^q)$. The remaining skew diagram consists of disjoint rectangles $u^p$ and $u^q$ with no shared columns. Complementing $(w^q)$ in the smaller box and removing $(w^p)$ gives the same two components. By skew Schur factorization $D=2E$.

Equivalently $E$ is the coefficient of $s_{(u^p)}(X)s_{(u^q)}(Y)$ in $G(X+Y)$ for $p$ and $q$ variables. Write $z=(X,Y)$. The suffix Schur polynomial is $(\prod z_i)^2h_2(z^{-1})$. For $|\alpha|=2B$ put $c_\alpha=[z^\alpha]h_2(z)^B$. For each block of length $b$ set $x_i=v+\alpha_i+b-i$ in local one-based indices, using the corresponding entries of $\alpha$, and put $\Delta(x)=\prod_{i<j}(x_i-x_j)$. Then
$$
E=\sum_{|\alpha|=2B}c_\alpha M!\prod_{\text{blocks}}\frac{\Delta(x)}{\prod_i x_i!}.
$$
Indeed multiply by each block's Vandermonde and extract exponents $u+b-i$. The singleton multinomial gives the determinant of $1/(x_i-b+j)!$, equal to the displayed factor by falling factorials. Each whole summand is integral.

Process $\alpha$ by decreasing $\alpha_1$, beginning with $c_{(2B,0,\ldots)}=1$. Sum over degree-two monomials $\beta\ne2e_1$ and interpret negative subscripts as zero. The identity $h_2\partial_1(h_2^B)=B(\partial_1h_2)h_2^B$ gives
$$
(2B-\alpha_1)c_\alpha
=\sum_\beta(\alpha_1+2-(B+1)\beta_1)c_{\alpha+2e_1-\beta}.
$$
There are $\binom{2B+R-1}{R-1}$ indices with $O_k(1)$ predecessors each. Precompute factorials through $M+R$ and store coefficients in an array on the first $R-1$ indices with the last fixed by total degree. For fixed $k$ this takes $O_k(B^{k-3})$ arithmetic operations on $O_k(B\log B)$-bit integers. On the parameter sequence of Section 3 the fallback incurs $\Omega_k(B^{2k-5})$ bucket requests. These are different cost measures.

[Lean verifies the recurrence independently](../checks/BlockRecurrence.lean) by counting words with one distinguished letter, followed by a specialization to unordered pairs of variable indices, allowing repeats. The theorem `Quadratic.run_eq` handles signed targets including those outside the support. The reference evaluator recomputes repeated requests. The operation count above requires storing entries and is not asserted for that evaluator. The bit estimate follows by bounding the coefficient by the number of words, bounding the factorials individually, and observing that there are polynomially many summands for fixed rank. Divide only after forming each signed numerator and its entire denominator.

[Independent tests](../checks/check_block_degrees.py) matched the recurrence with direct powering in 45 cases and compared the original and smaller LR products with the formula in five cases.

**Open problem.** Recognize a common four-space and the induced two-block fibration before starting the general pair search. Find hypotheses on the remaining factors that force precisely two complementary planes, the same residual degree, and no further levels. The example above explains why this could improve the algorithm even when every linear price has been tried.
