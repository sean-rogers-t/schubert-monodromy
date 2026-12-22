# When is a general special Schubert curve rational?

This is a **paper proof** of the genus test in [Schubert.KP.classify](../Schubert/BKPClassify.lean). It uses adjunction and the lines marked by the incidence conditions. The Lean proof uses a separate comparison of Schubert numbers, described in [BranchBalance, §4](BranchBalance.md). Both give the same test without evaluating any degrees.

## Statement

Work over $\mathbb C$. Take $k,m\ge 1$ and a list $0\le b_i\le m$ with $\sum_i b_i=km-1$. For independently general subspaces $A_i\subset V=\mathbb C^{k+m}$ of dimension $m+1-b_i$, set
$$
X=\{W\in \operatorname{Gr}(k,V)\mid W\cap A_i\ne 0\text{ for every }i\}.
$$
Use the determinantal scheme structure. Let $r=k-\#\{i\mid b_i=m\}$ and $n=\#\{i\mid 0<b_i<m\}$.

**Theorem.** The curve $X$ is smooth, projective and irreducible. Its geometric genus is positive exactly when
$$
\begin{aligned}
 &r\ge 3\quad\text{and}\quad n\ge r+2\\
 \text{or}\quad &r=2,\quad n\ge 5,\quad b_i\ne m-1\text{ for every }b_i>0.
\end{aligned}
$$
In every other case $X\simeq\mathbb P^1$. For a moving input in the [one-input theorem](../PENCIL.md), first lower that part by one to form $b$. The rational cases are exactly those attaining $2D-2$ distinct branch values for a degree-$D$ pencil, by [Schubert.Special.one_input_minimum](../Schubert/BKPMinimal.lean).

## Reduction and generality

A zero part imposes no condition because its space has dimension $m+1$. Each part $m$ requires $W$ to contain a specified line. The number $f$ of such parts is at most $k-1$ by the sum, and their general lines span an $f$-plane $F$. Containment of $F$ cuts out $\operatorname{Gr}(r,V/F)$ scheme-theoretically by the vanishing of $F\to V/W$. The other positive input spaces are disjoint from $F$ for general choices, and their images are independently general since arbitrary images lift through a splitting. The remaining maps $A_i\to V/W$ identify with the quotient problem's maps, preserving their minors.

Relabel the remaining inputs and the quotient space. Now $\dim V=r+m$, $1\le b_i<m$, and $\sum_i b_i=rm-1$. For $r=1$ the solution is the projectivization of a general intersection of total codimension $m-1$ in a vector space of dimension $m+1$, hence a projective line. This includes $m=1$, which forces $r=1$ and $n=0$. For $r\ge 2$, the inequality $rm-1>r(m-1)$ gives $n\ge r+1$.

Write $G=\operatorname{Gr}(r,V)$, $w_i=m+1-b_i$, and $T=\prod_i\operatorname{Gr}(w_i,V)$. The expected dimension is one. [Hernández and Sols, Theorem 1.1](https://link.springer.com/article/10.1007/BF02567610) gives a nonempty irreducible curve for general parameters. We work in characteristic zero throughout, as discussed in [Debarre, Remarks 8.5(2)](https://arxiv.org/pdf/alg-geom/9503020#page=22).

Consider the universal marked incidence $Z$ of $(W,(L_i),(A_i))$ with lines $L_i\subset W\cap A_i$. Over $G$, first choose arbitrary lines in $W$ and then choose each $A_i/L_i$ in $V/L_i$. This tower of projective and Grassmann bundles is smooth and irreducible. Its projection to $T$ is dominant, with
$$
\dim Z-\dim T
=rm+\sum_i\big((r-1)-(\dim V-w_i)\big)
=rm-\sum_i b_i=1.
$$
By [generic smoothness](https://www-personal.umich.edu/~mmustata/ag0523.pdf#page=140) its general fiber is smooth. Two dimension checks will be useful.

1. For fixed $W,L_i$, an extra line in $(A_i/L_i)\cap(W/L_i)$ costs at least $(\dim V-w_i)-(r-2)=b_i+1$ dimensions. Indeed, requiring containment of a fixed line costs $\dim V-w_i$, and the line varies in $\mathbb P(W/L_i)$ of dimension $r-2$. This cost is at least two. Such points miss the entire general fiber. Thus every $W\cap A_i$ on $X$ is a line. Forgetting the marks gives an isomorphism onto $X$. Locally an invertible $(w_i-1)$-minor of $A_i\to V/W$ allows elimination, and the maximal minors kill the remaining column below the pivots. Its kernel on $X$ is a line subbundle giving the inverse. In particular $X$ is smooth and integral.
2. At a general point of $X$, **every $r$ of the marked lines span $W$**. In $Z$ the failure locus is closed and proper. In a fixed $W$ one can take lines spanned by $(1,z_i,\ldots,z_i^{r-1})$ at distinct $z_i$ and then choose containing spaces. Thus the failure locus has dimension at most $\dim T$. Each of its finitely many components either misses the general fiber or meets it in dimension at most zero. The spanning assertion follows on a dense open of the curve. It need not hold at every point.

All generality conditions here and in each case below are imposed on a common nonempty open of the irreducible parameter space.

## A canonical section in the positive cases

Write $S,Q$ for the universal subbundle and quotient on $G$, $H=\det S^\vee$ for the Plücker line bundle, and $\xi_i=L_i^\vee$ for the hyperplane bundle of the $i$th marked line. Use additive notation for line bundles. On $G\times\prod_i\mathbb P(A_i)$ the curve with its marks is the zero scheme of the maps $L_i\to Q$, a section of $\mathcal E=\bigoplus_i L_i^\vee\otimes Q$. The ambient dimension is $rm+\sum_i(m-b_i)=nm+1$ and $\operatorname{rank}\mathcal E=nm$, so the section is regular. The Grassmannian tangent bundle is $S^\vee\otimes Q$ and $\det Q\simeq H$ after trivializing $\det V$. Taking determinants in the [conormal sequence](https://stacks.math.columbia.edu/tag/06BB) gives
$$
K_X=\left(-(r+m)H-\sum_i w_i\xi_i+nH+m\sum_i\xi_i\right)|_X
    =(n-r-m)H+\sum_i(b_i-1)\xi_i.
$$
The bundles $H,\xi_i$ on $X$ are globally generated. For every $r$-element subset $I$, the determinant of $\bigoplus_{i\in I}L_i\to S$ gives a nonzero section of
$$
\sum_{i\in I}\xi_i-H
$$
by the spanning assertion. Different determinants may have zeros, but their product is nonzero on the integral curve.

Put $t=n-r$ and $d=m-t$. In both positive cases $t\ge 2$. The coefficient of $H$ is $-d$. If $d\le 0$, all coefficients of $K_X$ are nonnegative, so it has a nonzero section. This includes the trivial bundle when all coefficients vanish.

For $d>0$, put $c_i=b_i-1$. It suffices to prove
$$
\sum_i\min(c_i,d)\ \ge\ rd. \tag{1}
$$
Indeed, reduce these nonnegative integer capacities to a total of $rd$. Form a list with each index repeated consecutively according to its reduced capacity. Distribute the entries in order cyclically into $d$ groups. Each group has $r$ entries, with no repeated index since each block has length at most $d$. Multiply the $d$ corresponding determinant sections. The remaining exponents give only nonnegative powers of the globally generated $\xi_i$, completing a nonzero section of $K_X$.

Before truncating, the surplus is
$$
\sum_i c_i-rd=rm-1-n-r(m-t)=(r-1)t-r-1.
$$
If at least $r$ entries satisfy $c_i\ge d$, (1) is immediate. Otherwise at most $r-1$ entries lose anything. For $r\ge 3$, each loses at most $(m-2)-d=t-2$, leaving surplus at least $r-3$. For $r=2$, we have $t\ge 3$ and $b_i\le m-2$. The single possible loss is at most $t-3$, exactly the initial surplus. This proves (1) in both cases. Hence $g(X)=h^0(X,K_X)>0$ by [duality for curves](https://stacks.math.columbia.edu/tag/0BY6).

## Rational parametrizations in the remaining cases

Rank one was settled above. For $r\ge 2$ we have $t\ge1$. The remaining possibilities are covered by the following three constructions. We use the [equivalence between birationality and isomorphism for smooth projective curves](https://stacks.math.columbia.edu/tag/0BXX).

**One more input than the rank.** For $t=1$ the dimensions $w_i$ sum to $\dim V+2$, and each $w_i\ge2$. Thus any $r$ of the general spaces form a direct sum and the full sum spans $V$. The addition map $\bigoplus_i A_i\to V$ has a two-dimensional kernel $R$. Every nonzero relation $(v_i)\in R$ has all components nonzero and any $r$ of them independent. Their span is an $r$-plane in $X$. Conversely, the $r+1$ marked lines on any solution admit a unique relation up to scale among their representatives, recovering a point of $\mathbb P(R)$. Intrinsically this point is the kernel of $\bigoplus_i L_i\to W$. Both constructions have constant rank, giving $X\simeq\mathbb P(R)$.

**Rank two with a part $m-1$.** Here $\dim A_i=2$. For a general line $L\subset A_i$, project the other $A_j$ into $V/L$. They miss $L$ and their images are general of codimensions $b_j$ in dimension $m+1$. Their codimensions sum to $2m-1-(m-1)=m$, so they intersect in exactly one line. Its inverse image in $V$ is the unique solution containing $L$. Indeed, fixing $A_i,L$, one can lift arbitrary other images through a splitting. The open condition thus obtained holds for general inputs and general $L$ in that fiber, since the projection forgetting $L$ is a projective bundle and hence open. Thus $W\mapsto W\cap A_i$ has a rational inverse on a dense open of $\mathbb P(A_i)$.

**Rank two with four inputs.** Take the ordered points $\infty,0,1,z$ of $\mathbb P^1$ over $\mathbb C(z)$, represented by lines $U_i$ in a two-dimensional space. A linear map $u$ from that space to $V_{\mathbb C(z)}$ satisfying $u(U_i)\subset A_i$ has $2m+4$ unknowns and at most $\sum_i(1+b_i)=2m+3$ homogeneous linear equations. Choose a nonzero solution over $\mathbb C(z)$. It has rank two. Otherwise its image line would lie in at least three $A_i$, since its kernel contains at most one of the four distinct lines. Every such triple has zero intersection, as its total codimension is $2m+2-b_j\ge m+3>\dim V$ for omitted index $j$.

The plane $\operatorname{im}(u)$ defines a rational map $\mathbb P^1\dashrightarrow X$. Its four marked points are exactly the images of the $U_i$ because the intersections are lines everywhere. Their ordered cross-ratio, normalized by sending the first three to $\infty,0,1$, recovers $z$. Thus the map is nonconstant, hence dominant, and the cross-ratio is its rational inverse. No choice of map at the three collision parameters is needed.

## Comparison with the formal statement

For the reduced list let $h=\deg_X H$ and $q_i=\deg_X\xi_i$. Pushing the regular zero class to $G$ gives
$$
h=\int_G\sigma_1\prod_j\sigma_{b_j},\qquad
q_i=\int_G\sigma_{b_i+1}\prod_{j\ne i}\sigma_{b_j}.
$$
Indeed $c_m(L_i^\vee\otimes Q)=\sum_{u=0}^m c_{m-u}(Q)\xi_i^u$ and only exponent $w_i-1$ integrates to one on $\mathbb P(A_i)$. For $q_i$ the extra factor $\xi_i$ lowers the selected exponent by one. These are the numbers used in [BranchGeometry](BranchGeometry.md). Thus
$$
2g(X)-2=(n-r-m)h+\sum_i(b_i-1)q_i
       =2\left(1+(n-r)h-\sum_i q_i\right)-2
$$
by [BGen.canonical_eq](../Schubert/BGenCount.lean), with an independent calculation in [BranchEuler](BranchEuler.md). The expression in parentheses is `BGen.g`. Inserting a zero leaves $h$ and the old $q_i$ unchanged and adds $q_{\rm new}=h$. Inserting a full part while raising the rank adds $q_{\rm new}=0$ and preserves the other degrees by the same quotient argument. This agrees with [KP.prune](../Schubert/BKPPrune.lean). The two alternatives in the theorem are exactly [KP.highGenus](../Schubert/BKPRational.lean). The geometric proof above does not use `KP.classify` as a premise.

As a finite check, I used the horizontal-strip routines in [checks/branch_order.py](../checks/branch_order.py) for all 2,704 partitions of $km-1$ with parts at most $m$ for $1\le k\le4$, $1\le m\le7$, including the empty partition. Inserting two zeros and removing full rows both preserved the computed genus. The sign test and adjunction identity agreed throughout. Among positive cases, 1,133 used the cyclic grouping, 292 had $d=0$, and 963 had $d<0$.

## Historical scope

* [W. G. Welchman, *Incidence scrolls* (1933), pp. 235–244](https://doi.org/10.1017/S0305004100011038) already singles out the two kinds of rational normal incidence scrolls, those of general type in the terminology of scrolls and those with a directrix line.
* [R. Cid-Muñoz and M. Pedreira, *Classification of incidence scrolls (I)* (2001), pp. 125–138](https://link.springer.com/article/10.1007/s002290170014) explicitly relate the scroll to its curve of generators. See [preprint, Definition 2.2 and Proposition 2.4](https://arxiv.org/pdf/math/0005272#page=5) and [Theorem 4.2 and Propositions 4.3, 4.5–4.6](https://arxiv.org/pdf/math/0005272#page=12). The theorem concerns embeddings by complete very ample systems. The proof here treats the parameter curve directly, with no linear normality assumption on its swept surface.
* [J. Levinson, §5, Corollary 5.13](https://arxiv.org/pdf/1504.06542#page=30) obtains a projective line for three osculating conditions $\alpha,(d),\gamma$ when $\gamma^c/\alpha$ is a horizontal strip of size $d+1$. [M. Gillespie and J. Levinson, §7.1, Proposition 7.2](https://arxiv.org/pdf/1602.02375#page=29) give integral osculating examples of high arithmetic genus using multirow partitions. The present test concerns independently general one-row conditions in arbitrary number.

Here is the precise rank-two overlap. In $\mathbb P^{m+1}$ the input spaces have projective dimensions $m-b_i$, so a part $m-1$ corresponds to a projective line. Sort $b_1\ge b_2\ge\cdots$. If $b_1+b_2>m$, every meeting line lies in the span of the first two disjoint spaces. Restricting to that span, as in [Cid-Muñoz and Pedreira, §2, property 2](https://arxiv.org/pdf/math/0005272#page=6), replaces
$$
(m, b_1,b_2)\quad\text{by}\quad
(2m-b_1-b_2, m-b_2,m-b_1).
$$
Here $m'=2m-b_1-b_2$. Other parts stay fixed because their spaces meet the span generally and in the expected dimension. Their sum is $m'-1$. Thus for $n\ge 5$ no unchanged part becomes $m'-1$, and among the first two the existence of a line input is preserved. Reorder and repeat until $b_1+b_2\le m$. At this stage a line input forces every other part to be one. With four inputs the largest pair sums to $m$ and the other pair to $m-1$, so the list is $(u,u,u,u-1)$ or $(u+1,u,u,u)$. These are exactly the two balanced bases in Proposition 4.5. Three inputs at this stage force $m=2$ and three ones.

The sources reviewed establish substantial rank-two antecedents. I did not locate the displayed all-rank equivalence in those sources. This limited search does not establish priority.
