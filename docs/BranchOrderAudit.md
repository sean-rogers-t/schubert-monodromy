# When the larger moving condition gives more branch values

This is a paper proof of the strict comparison. It uses the project's [geometric identification of the pencil](BranchGeometry.md) and [one-input theorem](../Schubert/BGenTheorem.lean) for each pencil separately. The comparison itself uses ordinary and $K$-theoretic Pieri and an irreducibility argument. It addresses the [comparison criterion](../Schubert/BKPTheorem.lean) independently of the combinatorial approach.

The [tableau proof](BranchGap.md) and [Lean theorem](../Gap.lean) establish the quantitative comparison independently of the geometry of the auxiliary curve.

## Statement

Work over $\mathbb C$ on $G=\operatorname{Gr}(k,V)$ with $\dim V=k+m$ and $k,m\ge1$. The special condition of codimension $r$ asks that the solution $k$-plane meet a fixed $(m+1-r)$-plane nontrivially. Write
$$
N(b)=\int_G\prod_\ell\sigma_{b_\ell}
$$
for lists of sum $km$, with $\sigma_0=1$ and $\sigma_{m+1}=0$. Fix a list $(x,y,c_1,\dots,c_s)$ of sum $km$, all entries in $[1,m]$, with $x>y$. Define
$$
d=N(x,y,c),\qquad d'=N(x+1,y-1,c),\qquad D=d-d'.
$$
For $z=x,y$ let $g_z,B_z$ be the genus and number of **distinct** branch values of the general pencil moving that slot. The stationary inputs are general and the pencil in the moving input is general for them. The two choices may be made independently.

**Theorem.** We have $D\ge0$ and
$$
B_x-B_y=2(g_x-g_y),\qquad
\begin{cases}
g_x=g_y &\text{if }D=0\text{ or }1,\\
g_x-g_y\ge D-1>0 &\text{if }D>1.
\end{cases}
$$
In particular, strictness is equivalent to $d'+1<d$. For $k\ge2$ the number $D$ is the Schubert number for **one two-row partition** $(x,y)$ and the remaining rows $c$.

Indeed the original two maps are simply branched of common degree $d$, with one ramification point of index two over each branch value. Thus $B_z=2d+2g_z-2$ by Riemann–Hurwitz. Projection to $G$ identifies the two source curves with the general intersections for $(x-1,y,c)$ and $(x,y-1,c)$, respectively. Their genera equal $1-\chi(\mathcal O)$, where $\chi$ is the coherent Euler characteristic. These are the only pencil facts used below. For $k=1$ both lowered intersections are lines and $d=d'=1$, since $x+y\le m$. We henceforth take $k\ge2$.

## The difference of Euler characteristics

Set $\lambda=(x-1,y)$ and $\mu=(x,y)$. For independent general flags define the auxiliary intersection
$$
C=\Omega_\lambda \cap \bigcap_j\Omega_{c_j}\subset G.
$$
The flag for $\Omega_\lambda$ involves $L\subset R$ of dimensions $m+2-x,m+2-y$. It requires $\dim(H\cap L)\ge1$ and $\dim(H\cap R)\ge2$. The intersection $C$ has expected dimension one and may be empty. Schubert varieties are normal, so their singular loci have codimension at least two in them. Kleiman transversality applied also to these loci shows that general intersections here of expected dimension at most one avoid them and are transverse on the smooth loci. Hence $C$ is empty or a smooth projective curve, with connectedness still to be proved. Products of the structure sheaf classes compute the scheme intersections. Locally at any common point the combined equations form a regular sequence, and away from the intersection the derived tensor product vanishes. See [Brion, Lemma 1.3.1, Theorem 2.1.1 and Lemmas 4.1.1–2](https://arxiv.org/pdf/math/0410240) for the general intersection facts.

Ordinary Pieri gives $\sigma_x\sigma_y-\sigma_{x+1}\sigma_{y-1}=\sigma_\mu$, including $x=m$. In the Grothendieck ring, write $O_\nu=[\mathcal O_{\Omega_\nu}]$. Translating the flag preserves this class. Indeed, join the translating matrices by an affine line of matrices, invertible away from finitely many parameters. On the closure of the resulting family in $G\times\mathbb P^1$ the two fibers in question are linearly equivalent Cartier divisors, so their structure sheaves have equal classes after pushforward to $G$. We claim
$$
O_{x-1}O_y-O_xO_{y-1}=O_\lambda-O_\mu.
$$
To check the sign, [Lenart's rule in Buch–Ravikumar, equation (6)](https://arxiv.org/pdf/1005.2605#page=9) gives a horizontal strip of size $q+e$ meeting $r$ rows the coefficient $(-1)^e\binom{r-1}{e}$ for multiplication by $O_q$. Starting from a single row $p\ge q$, there are at most two rows. The ordinary shapes are $(p+q-t,t)$ for $0\le t\le q$. The only corrections are $-O_{(p+q+1-t,t)}$ for $1\le t\le q$, when both rows grow. Discard shapes outside the rectangle in both products. Subtraction cancels every common term, leaving $t=y$ in each degree. For $y=1$ the second product simply uses $O_0=1$.

Multiply by $\prod_j O_{c_j}$ and take Euler characteristics. The $\mu$ term is the class of a reduced zero-dimensional intersection of length $D=\int_G\sigma_\mu\prod_j\sigma_{c_j}$. The left side has Euler characteristic $(1-g_x)-(1-g_y)$. Consequently
$$
\boxed{g_x-g_y=D-\chi(\mathcal O_C).} \tag{1}
$$

## Detecting the empty intersection

For a partition $\nu$ let $\nu^\vee$ be the rotated rectangle complement. For any list $u$ with $|u|+|\nu|=km$, duality and ordinary Pieri identify
$$
\int_G\sigma_\nu\prod_i\sigma_{u_i}=K_{\nu^\vee,u^\downarrow}.
$$
Here $u^\downarrow$ is the decreasing rearrangement and $K$ counts semistandard tableaux, weak along rows and strict down columns. The entries record successive horizontal strips. The number is positive exactly when every prefix sum of $u^\downarrow$ is at most the corresponding prefix sum of $\nu^\vee$, padding both by zeros. See [Debarre, §§3–4, especially Lemma 4.2](https://arxiv.org/pdf/alg-geom/9503020#page=10) and [Fayers, Theorem 1.1](https://webspace.maths.qmul.ac.uk/m.fayers/papers/kostka.pdf).

The complements are
$$
\lambda^\vee=(m^{k-2},m-y,m-x+1),\qquad
\mu^\vee=(m^{k-2},m-y,m-x).
$$
If $C$ is nonempty, its Plücker degree $\int_G\sigma_1\sigma_\lambda\prod_j\sigma_{c_j}$ is positive. Thus $(c,1)^\downarrow$ satisfies the prefix inequalities for $\lambda^\vee$. Removing the extra entry cannot increase a prefix sum, and the first $k-1$ bounds for $\mu^\vee$ are identical. All later bounds follow from the total. Thus $D>0$. Conversely, $\Omega_\mu\subset\Omega_\lambda$ for the same flag, so $D>0$ implies $C\ne\varnothing$. For $D=0$, equation (1) gives a tie.

## A degree-one map when $D=1$

A possible obstruction is a disconnected curve with components contracted by a chosen projection. To exclude this, take the generic fiber **over the function field of the parameters first**. Fix reference Schubert varieties and independently translate each by $\operatorname{GL}(V)$. Let $T=\operatorname{GL}(V)^{s+1}$ and $F=\mathbb C(T)$. The universal incidence of solutions and translates is integral. Over a fixed $H\in G$ its factors are the preimages of the reference varieties under $g\mapsto g^{-1}H$. These are locally trivial bundles with integral parabolic fiber over integral Schubert varieties. The incidence is itself locally trivial over $G$ with this product fiber, by local frames on the Grassmannian. For $D>0$ it dominates $T$. Thus $C_F$ is integral, by localization, and smooth by the general-position argument. Integrality over $F$ alone does not imply geometric connectedness.

For the generic flag $L\subset R$, the locus $\dim(H\cap L)\ge2$ is $\Omega_{(x,x)}$, of codimension $x-y+1\ge2$ inside $\Omega_\lambda$. The other general conditions miss it, even over $\overline F$. Hence the kernel line defines a morphism $C_F\to\mathbb P(L)$ given by $H\mapsto H\cap L$.

A general hyperplane $L'\subset L$ cuts out the $\mu$ problem, with flag $L'\subset R$. Indeed this new flag is general since the map forgetting $L$ from the nested flags is dominant. The identification holds scheme-theoretically. Where the kernel has dimension one, the map $L\to V/H$ factors through an injection of $L/(H\cap L)$ as a subbundle. Its restriction to $L'$ loses rank precisely on the determinant divisor of $L'\to L/(H\cap L)$, locally the one equation that the kernel line lies in $L'$. The condition on $R$ is unchanged. One can also check reducedness directly in characteristic zero. A general hyperplane avoids constant component images and the finitely many critical images on the nonconstant components, and meets each image curve transversely away from its singularities. Thus the general pullback hyperplane has degree $D$.

Choose two general $F$-linear forms on $L$. Their common projective zero locus misses the curve image by dimension, and is empty if $\dim L=2$. Such a pair exists since $F$ is infinite. The resulting map to $\mathbb P^1_F$ is nonconstant of degree $D$, because its hyperplane bundle has that positive degree. It is finite by properness and integrality. For $D=1$ it is birational onto a normal curve, hence an isomorphism [by the theory of proper curves](https://stacks.math.columbia.edu/tag/0BXX). After shrinking $T$ by generic flatness, [constancy of Euler characteristic](https://stacks.math.columbia.edu/tag/0B9T) gives $\chi(\mathcal O_C)=1$ for general complex parameters. Equation (1) again gives a tie.

## Irreducibility when $D>1$

### Removing point conditions

Let $f$ of the entries of $c$ be $m$. Then $f\le k-2$ by the prefix inequality for $\mu^\vee$ at $k-1$, since $y>0$. These inputs require $H$ to contain the $f$-plane $W$ spanned by independent general lines. Pass to $V/W$ and put $r=k-f\ge2$. The remaining conditions on $H/W$ have the same indices in $\operatorname{Gr}(r,V/W)$, still of width $m$. In fact $R$ and the remaining input spaces have dimensions at most $m+1$ and are disjoint from $W$ in general position. Projection preserves each relevant intersection dimension. The projected flags and spaces are independently general, since arbitrary such data lift by a splitting. This identifies the curves, and likewise the $\mu$ problems, so $D$ is unchanged.

Write $b$ for the remaining entries in decreasing order. Thus $b_j<m$. Write
$$
a=m-y,\qquad t=m-x,\qquad
\rho=(m^{r-2},a,t),\qquad \rho^+=(m^{r-2},a,t+1).
$$
Here $D=K_{\rho,b}$ and $\rho^+$ is the new complement of $\lambda$. For each $1\le h\le r-2$ we have $\sum_{i\le h}b_i<hm$. The crucial inequality is
$$
\sum_{i\le r-1} b_i < (r-2)m+a. \tag{2}
$$
Dominance gives the weak bound. In case of equality the letters $1,\ldots,r-1$ fill the first $r-1$ rows exactly, by column strictness. Within these rows the first $a$ columns are forced to be $1,\ldots,r-1$. If $r>2$ the other columns have height $r-2$ and omit one of those letters. The content fixes the multiset of omissions, and weakly increasing rows force the omitted letters in weakly decreasing order. For $r=2$ the first row is already fixed. The last row is sorted and forced in either case. There is at most one tableau, contrary to $D>1$.

Raising any one $b_j$ by one increases each sorted prefix by at most one. By (2) and the earlier strict inequalities the new list is dominated by $\rho^+$, with equality of the totals. Consequently for **every** $j$ the general intersection
$$
\Omega_\lambda\cap\Omega_{b_j+1}\cap\bigcap_{\ell\ne j}\Omega_{b_\ell}
$$
is nonempty and zero-dimensional.

### Successive incidence varieties

Start with the irreducible $\Omega_\lambda$ in the quotient Grassmannian. Suppose the conditions before $j$ have cut out an irreducible closed set $X$, with its reduced structure. Let $S$ be the tautological rank-$r$ bundle and consider
$$
q:\mathbb P(S|_X)\longrightarrow\mathbb P(V/W),\qquad (H,\ell)\longmapsto \ell.
$$
The domain is projective and geometrically irreducible, working throughout over algebraic closures of the preceding parameter fields. Its image has dimension at least $r+b_j$. Indeed the raised problem just proved nonempty shows that this image meets a general linear space of codimension $r+b_j$, even after dropping the later conditions. Generality is compatible with the order of choice. One may take the earlier parameters generic and choose the raised and later inputs independently over their function field.

The actual $b_j$ condition asks for $H$ to contain a line in a general linear subspace of projective codimension $u=r-1+b_j$. Cut out its inverse image by pulling back $u$ successive general hyperplanes. Before each cut the image has dimension at least two. The initial dimension is at least $u+1$, and at each step the new image is exactly the previous projective image intersected with that hyperplane, so its dimension drops by one.

By [Poonen–Slavov, Theorem 1.8](https://arxiv.org/pdf/2001.08672#page=2), the general pullback at each step is geometrically irreducible. Indeed, in a target $\mathbb P^N$ the exceptional hyperplanes outside the finitely many families containing images of divisorial fiber jumps have dimension at most $N-\dim(\operatorname{im}q)+1<N$. Each of those families is itself proper. This use of the theorem allows nonconstant fiber dimensions. Take reductions between cuts. The projection forgetting $\ell$ has image exactly $X\cap\Omega_{b_j}$, so this intersection is irreducible. No uniqueness of the marked line on the intermediate intersections is needed.

The choices of independent hyperplanes dominate the corresponding Grassmannians of linear spaces. Thus this induction proves geometric irreducibility at the generic parameters and hence [on a nonempty open set](https://stacks.math.columbia.edu/tag/0559). There is also a direct check using [Debarre, Theorem 8.4(a) and Remark 8.5(1)](https://arxiv.org/pdf/alg-geom/9503020#page=21). For the inclusion of $\Omega_\lambda$ after removing the full rows, the required strict inequalities against $\rho^+$ are precisely those above through $r-1$, and follow beyond that from $|b|=|\rho^+|-1$.

It follows that $C$ is a smooth connected projective curve. Equation (1) now gives
$$
g_x-g_y=D-1+g(C)\ge D-1>0.
$$
This completes the proof. In particular, the lower bound can be strict.

## Checks and relation to earlier results

**Lines.** For $k=2$ the condition on $R$ says $H\subset R$. If $c_j>m-y$ for some $j$, its general input space misses $R$, giving $D=0$. Otherwise $C$ is the general special curve for $(x-y-1,c)$ inside $\operatorname{Gr}(2,R)$ of width $m-y$. Intersecting the other inputs with $R$ gives their required general dimensions, and the first flag member $L$ gives exactly the displayed lowered condition. The $\mu$ problem becomes $(x-y,c)$, of degree $D$. Hence $B_x-B_y$ equals the branch count of this smaller problem moving $x-y$, by the one-input theorem and (1).

In the incidence-scroll notation of Cid-Muñoz and Pedreira one has $n=m+1$ and a row $b$ means a base $\mathbb P^{n-1-b}$ in $\mathbb P^n$. Their scroll genus is the genus of the ruling curve. Their degree is the Plücker degree of that curve. For $x=2$, $y=1$, with $i-1$ twos in $c$ and the remaining entries ones, [the proof of Proposition 2.2, p. 8](https://arxiv.org/pdf/math/0204166#page=8) explicitly gives
$$
g(n,i-1)-g(n,i)=g(n-1,i-1)+d(n-1,i-1)-1.
$$
In the range of these scrolls the right-hand terms are exactly $g(C)$ and $D-1$. Their [Theorem 2.3](https://arxiv.org/pdf/math/0204166#page=8) treats broader multiplicity lists. More generally, for $y=1$ the two components in [their degeneration, Proposition 1.3](https://arxiv.org/pdf/math/0201193#page=3), correspond where applicable to the rows $(x,c)$ and $(x-2,c)$ in projective dimensions $n$ and $n-1$. Their common rulings lie in the hyperplane and meet the two base spaces' intersection, the smaller $(x-1,c)$ problem of degree $D$. This explains the same genus correction in that setting. The proof above requires neither an embedded scroll nor any of their closed formulas.

There is a sign issue in the linked [preprint, Proposition 2.1](https://arxiv.org/pdf/math/0204166#page=7). For the curve cut by $2n-3$ hyperplanes in $\operatorname{Gr}(2,n+1)$ the authors obtain $K_C=(n-4)H$, with $H$ the Plücker class. Adjunction gives $g=1+(n-4)\deg_H(C)/2$. The printed constant $-1$ would give genus $-1$ at $n=4$. The displayed recurrence above is separate from that initial value.

**Other comparisons.** [Fayers, Proposition 1.2 and Lemma 2.2](https://webspace.maths.qmul.ac.uk/m.fayers/papers/kostka.pdf) give monotonicity of ordinary Kostka numbers under balancing the content. [Brooks, Martín del Campo and Sottile, Lemma 11](https://arxiv.org/pdf/1207.4280#page=11) prove a strict comparison for certain two-row counts in reduced Schubert problems of lines. These compare zero-dimensional counts. Here the critical threshold for genera is a difference of counts exceeding **one**. [Levinson, §5](https://arxiv.org/pdf/1504.06542#page=27) relates Schubert curve Euler characteristics to ordinary and excess-one coefficients in $K$-theory for osculating flags. His Example 5.8 illustrates that general claims of connectedness for arbitrary partitions would be unsafe.

**Small checks.** Ordinary Pieri and the [adjunction formula](BranchGeometry.md) give the following values. The two middle rows exhibit a positive-genus tie and a sharp lower bound.

| $k,m$ | $x,y$ | $c$ | $d,d'$ | $D$ | $g_x,g_y$ | $B_x-B_y$ |
| --- | --- | --- | --- | --- | --- | --- |
| $2,5$ | $3,2$ | $4,1$ | $2,2$ | $0$ | $0,0$ | $0$ |
| $2,5$ | $3,2$ | $3,1,1$ | $4,3$ | $1$ | $1,1$ | $0$ |
| $3,3$ | $2,1$ | $2,2,2$ | $3,1$ | $2$ | $1,0$ | $2$ |
| $2,4$ | $2,1$ | $1,1,1,1,1$ | $9,4$ | $5$ | $8,3$ | $10$ |

**Scope.** For one-dimensional special intersections of fixed total codimension $km-1$, the move $(p,q)\mapsto(p-1,q+1)$ with $p\ge q+2$ is the same comparison with $x=p$ and $y=q+1$, omitting other zeros. This yields weak Schur-concavity of the genus under balancing. The branch statement compares moving slots of a fixed top problem, so the common degree is essential. The proof does not address exceptional pencils, arbitrary Schubert partitions, or positive characteristic. It is a written verification and a focused literature comparison, with no claim of priority. Theorem numbering refers to the linked versions.
