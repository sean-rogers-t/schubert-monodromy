# Branch counts by the Euler characteristic of a Schubert curve

This independent calculation uses the [one-input theorem](../PENCIL.md) for connectivity, sheet count and simple branching. The K-theory argument below is a paper proof. The [Python check](../checks/branch_euler.py) tests its arithmetic. Separate Lean proofs cover general auxiliary sections and the identity comparing ordinary degree formulas. The combinatorial equality between genus and the weighted count is now [formalized](../Schubert/BKPFormula.lean) by a separate argument.

## Statement

Use the hypotheses, flags and notation of the one-input theorem over $\mathbb C$. Keep all $s$ positions. Set $b_i=a_i-1$ at the selected position and $b_j=a_j$ elsewhere. For any list $c$ of nonnegative parts of total $km$, let $D(c)$ count chains of horizontal strips of these sizes from the empty diagram to the rectangle $R=(m^k)$. A zero strip does nothing and a strip larger than $m$ is impossible. Define
$$
d=D(a),\qquad N=D(b,1),\qquad D_j=D(b+e_j).
$$
In particular $D_i=d$. The genus $g$ of the general pencil incidence and the number $B_i$ of its distinct branch values satisfy
$$
g=1+(s-k)N-\sum_j D_j
  =1-mN+\sum_j b_jD_j,\qquad
\boxed{B_i=2\left((s-k)N-\sum_{j\ne i}D_j\right)}.
$$
All these degrees can use the project's [ordinary integral](../Schubert/AlternantIntegral.lean). The formula retains a possible zero $b_i$ and handles $a_i=m$ without removing the moving condition.

## The curve and the pencil

Write $G=\operatorname{Gr}(k,V)$ and put $W_i=M$, $W_j=K_j$ otherwise. Then $\dim W_j=m+1-b_j$. In $G$ let $X$ be the scheme intersection of the conditions $H\cap W_j\ne0$. For $b_j=0$ this condition is automatic.

For a single fixed $W$ of dimension $w=m+1-p$, the stratum $\dim(H\cap W)=t$ when nonempty is smooth irreducible of codimension $t(p-1+t)$. Choose the intersection in $W$ and the image of $H$ in $V/W$, then lift the latter by a graph into the quotient of $W$ by the intersection. This gives dimension $t(w-t)+(k-t)m$. In particular the $t=1$ stratum has codimension $p$, and the $t\ge2$ strata have codimension at least $2(p+1)$. At a line intersection the usual determinantal equations also define the smooth stratum scheme-theoretically. After pivoting on the rank of $W\to V/H$, the remaining entries have differential the surjection $\operatorname{Hom}(H,V/H)\to\operatorname{Hom}(H\cap W,V/(H+W))$ up to sign.

Apply [Kleiman, Theorem 2](https://www.numdam.org/article/CM_1974__28_3_287_0.pdf#page=5) to the product of the strata and the diagonal in $G^s$, with group $\operatorname{GL}(V)^s$. There are finitely many stratum choices. The expected dimension is one for line intersections and negative as soon as one intersection is larger. Thus for general $W_j$, $X$ is smooth of dimension one if nonempty, and all the intersections are lines. Also, no $H$ meeting the stationary conditions meets $A$. For $A=0$ this is automatic, and otherwise replacing $M$ by $A$ raises the codimension by two, again giving negative expected dimension. The maps from flags to either bound are surjective and open, as are the frame maps to the input spaces. Intersect these open conditions with the good open from the pencil theorem in the irreducible parameter space. Projection of the resulting open to the stationary inputs is open, and every fiber there is a nonempty open of flags. This preserves the order of choices.

The line bundle with fiber $H\cap M$ on $X$ is the kernel of a constant-rank bundle map. Its image in $M/A$ defines a morphism
$$
f:X\longrightarrow \mathbb P(M/A),\qquad H\longmapsto ((H\cap M)+A)/A .
$$
For each $H\in X$ this gives the unique pencil member meeting $H$. Conversely every pencil solution belongs to $X$. Thus the graph on complex points is the actual incidence, with continuous inverse given by projection. The same identification holds scheme-theoretically with the determinantal incidence. Locally split $M=A\oplus\langle u,v\rangle$ and eliminate the independent image of $A$ in $V/H$. Write $\bar u,\bar v$ for the two remaining columns. On the chart of members generated modulo $A$ by $u+tv$, the equations are $\bar u+t\bar v=0$. At a solution $\bar v$ has a unit coordinate, since the two columns have rank one there. Solve for $t$ in that coordinate. The other equations become precisely the two-column rank-at-most-one minors defining $X$. Interchanging $u,v$ covers the other chart.

By the pencil theorem, $X$ is nonempty and connected. Hence it is a smooth connected projective curve and $f$ is a nonconstant finite degree-$d$ map. Each ordinary fiber has $d$ distinct points and each branch fiber $d-1$. Equivalently, the sum of ramification indices over every point is $d$ by flatness of a finite map of smooth curves (locally a torsion-free module over a discrete valuation ring). Each branch value contributes exactly one to the ramification sum. [Riemann–Hurwitz in characteristic zero](https://stacks.math.columbia.edu/tag/0C1B) gives
$$
B_i=2(d-\chi(\mathcal O_X)),\qquad g=1-\chi(\mathcal O_X).
$$

## Two coefficients suffice in K-theory

In the Grothendieck ring of $G$, use $O_\lambda$ for the class of the Schubert structure sheaf. These classes are unchanged by translating the flag. For example, join the identity to a translating matrix by the linear family on the open of invertible matrices along that line. Take the closure of the family of translates in $G\times\mathbb P^1$. Near the two specified parameters it is flat by construction. The point classes of the two parameters agree by the exact sequences of points on $\mathbb P^1$. Multiply by the class of the closure and push to $G$ to see the equality of their fiber classes.

Transversality at the common intersection gives
$$
[\mathcal O_X]=\prod_j O_{(b_j)} .
$$
Indeed, near each point of $X$ concatenate the local regular sequences of the smooth factors. Their differentials are independent, so the tensor of their Koszul resolutions resolves $\mathcal O_X$. Outside $X$ the derived product vanishes. See also [Buch and Ravikumar, §2, Lemma 2.2](https://arxiv.org/pdf/1005.2605#page=4).

For $p>0$, [Lenart's K-Pieri formula as proved by Buch and Ravikumar, §3, (6)](https://arxiv.org/pdf/1005.2605#page=9) gives the coefficient of $O_\nu$ in $O_\lambda O_{(p)}$ for a horizontal strip $\nu/\lambda$ of size $p+e$ meeting $t$ rows as $(-1)^e\binom{t-1}{e}$ for $e\ge0$. All other coefficients vanish. For $p=0$ use the identity. Their Grassmannian has the row and column parameter names interchanged relative to ours.

The sizes sum to $km-1$, so at most one step can have excess one and no higher excess is possible. The only shape one short of the rectangle is $R^-=(m^{k-1},m-1)$. Ordinary paths to it number $N$ since the final box is forced. Let $E_j$ count paths for $b+e_j$ weighted by the number of rows of the enlarged strip minus one, and put $E=\sum_j E_j$. For $b_j=0$ the enlarged strip is a single box of weight zero. Thus
$$
[\mathcal O_X]=N O_{R^-}-E O_R,\qquad \chi(\mathcal O_X)=N-E .
$$
The two varieties are a projective line and a point, both with structure sheaf Euler characteristic one. The line parametrizes planes between fixed $(k-1)$- and $(k+1)$-planes. The same two-coefficient method appears for Schubert curves with osculating flags in [Levinson, §5](https://arxiv.org/pdf/1504.06542#page=27). Here the input flags are general and the link to the branch count uses the specified pencil.

## A short calculation with Grothendieck polynomials

The coefficient $E$ can be eliminated directly. In [Buch, (8.1) and Theorem 8.1](https://arxiv.org/pdf/math/0004137#page=29), the stable Grothendieck basis element $G_\lambda$ represents $O_\lambda$, and indices outside $R$ map to zero. First compare coefficients in the stable algebra, before passage to the Grassmannian. Write $s_\lambda$ for a Schur function and $h_p=s_{(p)}$.

In sufficiently many variables the determinant in [Yeliussizov, (6), specialized at $(0,-1)$](https://arxiv.org/pdf/1601.01581#page=7) reads
$$
G_\lambda(x_1,\ldots,x_l)=
\frac{\det[x_u^{\lambda_r+l-r}(1-x_u)^{r-1}]_{u,r=1}^l}
     {\det[x_u^{l-r}]_{u,r=1}^l}.
$$
The lowest degree term is $s_\lambda$. The next is $-\sum_r(r-1)s_{\lambda+e_r}$ over addable rows. Indeed exactly one column supplies a linear term, and a nonaddable row gives duplicate exponents. In particular the term of degree $p+1$ in $G_{(p)}$ is $h_{p+1}-h_1h_p$ by ordinary Pieri, including $p=0$.

Compare the coefficient of $s_R$ in $\prod_j G_{(b_j)}$. Expanding the factors gives $\sum_jD_j-sN$. Expanding in the Grothendieck basis first gives $-(k-1)N-E$. The only smaller shape that can contribute is $R^-$ since the lowest product degree is $km-1$ and adding one box to get $R$ forces the last row. In particular, no omitted shape outside the rectangle contributes. Hence
$$
\chi(\mathcal O_X)=N-E=\sum_jD_j-(s-k)N .
$$
This proves the first genus formula and the branch formula. The next argument also gives the second genus formula and does not require the determinant expansion.

## Eliminate the weighted paths by moving one box

Place an extra single box immediately before or immediately after strip $j$. Both sets of chains have size $N$ by commutativity of the ordinary Pieri product. Group the two sets by identical chains outside these two steps. For a fixed group the intervening skew shape $\nu/\lambda$ has size $b_j+1$.

* If the shape is horizontal with $t$ nonempty rows, the extra box can be the leftmost box of any such row before the strip, or the rightmost box of any such row after it. The horizontal interlacing inequalities $\nu_{r+1}\le\lambda_r$ guarantee that each choice gives a partition. There are $t$ possibilities on either side. The sum of row numbers is unchanged. The sum of column numbers increases by $b_j+1-t$.
* Otherwise, removing one box can give a horizontal strip only if exactly one column is doubled and all others have at most one box. That column has boxes in consecutive rows $r,r+1$ at column $c$. The overlap of these rows is just that column, so $\lambda_r=c-1$ and $\nu_{r+1}=c$. Absence of a third box gives $\lambda_{r-1}\ge c$ and $\nu_{r+2}<c$ when those rows exist. Thus there is exactly one choice on each side, the upper box before and the lower box after. The row number increases by one and the column number is unchanged.

Let $V_j$ count the groups in the second case that admit a choice. There are $D_j$ horizontal groups, each counted once by the enlarged strip. The first case contributes $t-1$ to $E_j$. Hence $N=D_j+E_j+V_j$. When the extra box moves across all factors, the sum of its row numbers goes from $N$ to $kN$ and the sum of its column numbers goes from $N$ to $mN$. The two changes telescope to
$$
\sum_j V_j=(k-1)N,\qquad \sum_j (b_j D_j-E_j)=(m-1)N.
$$
Substitution gives $\chi(\mathcal O_X)=\sum_jD_j-(s-k)N=mN-\sum_j b_jD_j$, proving the displayed formulas. This argument includes zero factors and single rows or columns. For $k=m=1$, the empty path to $R^-$ contributes one and $E=0$. In every degree-one case the map is an isomorphism, giving $g=B_i=0$.

## Related Lean proofs

[BCut.general](../Schubert/BCutGeneral.lean) proves that one common dense open of actual flags gives the pencil theorem and all four assertions in [BCut.Cuts](../Schubert/BCutData.lean). Every relaxed solution meets each $W_j$ in one line and misses the lower bound. There is an extra $m$-plane giving a transverse cut with count $N$, and for each $b_j<m$ a hyperplane of $W_j$ giving a transverse cut with count $D_j$. The proof handles zero parts via the unrestricted count of transverse solutions.

The formal argument for the two intersection assertions uses a different method from Kleiman's theorem above. At the central input, each permuted marked frame chart has the same number of parameters as the target. A zero coefficient puts the source on a coordinate hyperplane. For a solution $H$ the first direction vector must also lie outside $H+K_i$. A vector in the sum has just $k+(m-a_i)$ parameters beyond those of the chart, strictly fewer than $k+m$. A [polynomial exclusion](../Schubert/BCutLoss.lean) removes the images of these two defects, simultaneously for [all changes of pivots](../Schubert/BCutAvoid.lean). This precludes any solution common to the central and infinity members. A [dimension argument](../Schubert/BCutLines.lean) now gives the two assertions on every point of the relaxed curve. The [auxiliary sections](../Schubert/BCutAux.lean) follow by restricting independent frames or adjoining a fixed frame through a suitable tuple.

[BAlt.identity](../Schubert/BAltIdentity.lean) independently proves
$$
\sum_j (b_j+1)D_j=(s+m-k)N .
$$
It applies to every finite family of natural numbers, with degrees interpreted as rectangle coefficients even outside the enumerative range. Apply $\delta=\sum x_l^2\partial_{x_l}$ to $\Delta\prod h_{b_j}$. The [complete-function formula](../Schubert/BAltDifferential.lean) is $\delta h_t=(t+1)h_{t+1}-h_1h_t$. In [the determinant](../Schubert/BAltDelta.lean), only raising the first column can avoid repeated powers, giving $\delta\Delta=(k-1)h_1\Delta$. On the [rectangle coefficient](../Schubert/BAltRectangle.lean), lowering any exponent except the last gives a tie and hence zero by antisymmetry. The remaining coefficient is $(m-1)N$, yielding the identity. These subproofs do not formalize the K-theory derivation.

## Reproducible checks

Run the following from the project root with Python 3.11. The last script uses SymPy.

~~~text
python -B checks/branch_euler.py
python -B checks/branch_euler.py 3 2 1 2 1 1 1 1
python -B checks/branch_euler.py 3 2 2 2 1 1 1 1
python -B checks/pencil.py
~~~

The first script computes $N,E$ by interlacing in both factor orders, then computes ordinary degrees independently by interpolation. For a symmetric product $F$ of complete functions of degree $km$, put $n=k+m$, $\Delta=\prod_{u<v}(x_u-x_v)$ and $\epsilon=(-1)^{\binom k2}$. By antisymmetry, the coefficient with every exponent $n-1$ in $\Delta^2 F$ is $\epsilon k!$ times the coefficient with descending exponents $n-1,\ldots,n-k$ in $\Delta F$. The latter is the [ordinary rectangle degree](../Schubert/AlternantIntegral.lean). Apply univariate Lagrange leading-coefficient weights in each variable on $S=\{1,\ldots,n\}$. The total degree is $k(n-1)$, so any other monomial has some exponent below $n-1$ and is killed. Repeated nodes vanish. For distinct nodes the internal differences cancel $\Delta^2$ up to $\epsilon$, leaving the rectangle degree
$$
\sum_{\substack{I\subset S\\ |I|=k}}
\frac{F(I)}{\prod_{u\in I,\ v\in S\setminus I}(u-v)} .
$$

Python 3.11.7 passed all 1,009 input multisets and 3,016 distinct moving choices for $1\le k,m\le5$. Decreasing lists enumerate the multisets once, and equal moving parts have the same output by commutativity. The checks include the row and column formulas and the degree-one criterion. Examples follow, with positions numbered from one.

| $(k,m)$ | $a$ | $i$ | $d$ | $N$ | $E$ | $g$ | $B_i$ |
|---|---|---:|---:|---:|---:|---:|---:|
| $(2,2)$ | $(1,1,1,1)$ | 1 | 2 | 2 | 1 | 0 | 2 |
| $(3,2)$ | $(2,1,1,1,1)$ | 1 | 2 | 5 | 5 | 1 | 4 |
| $(3,2)$ | $(2,1,1,1,1)$ | 2 | 2 | 2 | 1 | 0 | 2 |
| $(3,4)$ | $(3,3,2,2,1,1)$ | 1 | 7 | 17 | 23 | 7 | 26 |

The [explicit polynomial controls](../checks/pencil.py) independently give two and four simple values for the first two rows. The exhaustive finite check compares formulas. It does not check genericity, smoothness or the geometric meaning of the count.

## A published rank-two comparison, in the same notation

In [Cid-Muñoz and Pedreira, *Another classification of incidence scrolls*, Theorems 2.1–2.2](https://arxiv.org/pdf/math/0201193#page=4), the objects are curves of projective lines in $\mathbb P^n$ giving rise to scrolls. In the present notation $k=2$ and $m=n-1$. A fixed projective $r$-space contributes the part $m-r$. The curve parametrizing the lines is the relaxed intersection. Its Plücker degree $h$ is distinct in meaning from the degree of the projection to the parameter line. The former computes the scroll degree when the swept surface has a unique ruling through a general point. The latter is the degree of the corresponding line-of-intersection map followed by linear projection. Here is a direct comparison without any scroll assumption.

For $n\ge4$, $0\le i\le\lfloor n/2\rfloor$, use their plane, $i$ spaces of codimension three and $n-2i$ spaces of codimension two. The resulting list and auxiliary integer are
$$
b=(m-2,2^i,1^{n-2i}),\qquad M=n-i .
$$
Their Theorem 2.2 gives the degree $\binom M2+i-1$, genus $\binom{M-2}2$ and plane directrix degree $M-1$. For rank two, the two-variable alternant gives
$$
D(c)=[z^m]\,(1-z)\prod_j(1+z+\cdots+z^{c_j}).
$$
Indeed the coefficient is the middle weight multiplicity minus its adjacent multiplicity in total degree $2m$. The difference picks out the rectangle $(m,m)$.

Put $R=(1+z+z^2)^i(1+z)^{n-2i}$. It is reciprocal of degree $n$ with first three coefficients $1,M,\binom M2+i$. For $h$ multiply $(1+z)R$ by $1-z^{m-1}$ and take the coefficient of $z^m$. For the plane test use $(1-z^m)R$ instead. Raising any of the other entries multiplies the degree-$n$ product out to a reciprocal polynomial of degree $n+1$ with the same linear coefficient. The quadratic coefficient increases by one precisely when that entry was one. It follows that
$$
h=\binom M2+i-1,\quad q_{\rm plane}=M-1,\quad
q_{\rm other\ 2}=h+1-M,\quad q_{\rm other\ 1}=h+2-M .
$$
Only use the last two degrees for slots present. Substitution in the genus formula gives $g=\binom{M-2}{2}$, recovering the published genus. Taking the plane as the relaxed moving condition means that the original pencil has size $m-1$ in this slot. The number of distinct branch values of this projection is therefore
$$
B_{\rm plane}=2(q_{\rm plane}+g-1)=(M-1)(M-2).
$$
This last conclusion uses the simple branching of our pencil. The genus computation alone would only give total ramification. As a check at the other end, the line case in their Theorem 2.1 has $b=(m-1,1^m)$. In that case $h=m$, $g=0$, and moving the original maximal condition gives degree one and no branching.
