# A degree-five pencil computed from its equations

For six entries equal to one on $\mathrm{Gr}(2,\mathbb C^5)$, the example below gives
$$
d=h=5,\quad (d_1,\ldots,d_6)=(3,3,3,3,3,5),\quad
g=1,\quad |D_{\rm br}|=10 .
$$
The sixth input moves. The argument computes the genus, ramification and
sections directly. It uses neither Schubert calculus nor Riemann–Hurwitz.
This checks a specific pencil against [the uniform formulas](BranchGeometry.md).
It makes no genericity claim about the chosen flags.

Run [the polynomial certificate](../checks/branch_geometry.py) with
`python -B checks/branch_geometry.py` from the project root. It checks the
linear algebra, ideals, coprimality and determinant identities over
$\mathbb Q$. The arguments relating these identities to the geometry are
given here. The check is independent of the Lean code.

## The incidence

Write $e_i$ for the coordinate **covectors**. A pair $(\alpha,\beta)$
specifies the input $\ker\alpha\cap\ker\beta$. A solution plane with
Plücker vector $P$ meets it precisely when $(\alpha\wedge\beta)(P)=0$.
Use the following five fixed pairs
$$
(e_2,e_1+e_3),\qquad
(a e_1+b e_2+e_4,\ (a+b)e_1+(a^2-1)e_2+a e_3+e_5)
$$
where $(a,b)$ runs through $(-1,1),(0,1),(0,-1),(1,1)$.
For the sixth pair take $(e_3, e_5-e_2-t e_4)$, replacing the second
covector by $e_4$ at infinity. The three covectors $e_3,e_5-e_2,e_4$
are independent, so these are exactly the intermediate 3-planes
between their common kernel and $\ker e_3$.

In lexicographic order $12,13,\ldots,45$ the first five equations have
rank five and common kernel
$$
P=(u,X,Y,Z,u,X,Y,Z-Y,W-Z,u-X).
$$
On $u=1$, writing $x=X,y=Y$, the ideal of the five Plücker quadrics is
$$
(Z-x^2,\ W-xy,\ y^2-f(x)),\qquad f(x)=x^3-x+1 .
$$
The cubic $f$ is squarefree, so this affine curve is smooth and irreducible.
At $u=0$ successive quadrics force $X=Y=Z=0$. The only point there is
$O$, with $W=1$. In that chart the ideal is
$$
(X-YZ,\ u-Y^2 Z,\ Y-Z^2(1-Y^2+Y^3)).
$$
Both ideal equalities are checked by comparing reduced Gröbner bases.
Thus $O$ is smooth, $Z$ is a local parameter there, and $Y,X,u$ have
orders $2,3,5$. This proves the whole stationary section $E$ is a smooth
connected projective curve with $\operatorname{div}_E(u)=5O$ as a
hyperplane section. In particular $h=5$.

On $E$ the form $\omega=dx/(2y)=dy/f'(x)$ is regular and nonvanishing
on the affine chart, using whichever denominator is nonzero. At $O$ the
functions $x=X/u$ and $y=Y/u$ have orders $-2,-3$, so $\omega$ has order
zero there as well. Every holomorphic differential divided by $\omega$
is a holomorphic function on a compact connected curve and hence constant.
This gives $g=1$.

The moving equation is $N-tD=0$ in the following notation
$$
N=W-Z+u,\qquad D=Z-Y,\qquad
N|_{u=1}=xy-x^2+1,\qquad D|_{u=1}=x^2-y .
$$
At $O$, $D$ has order one and $N$ is a unit. The remaining zeros of $D$
are $y=x^2$ and $r(x)=x^4-f(x)=0$. Here $r$ is squarefree and coprime
to $n(x)=x^3-x^2+1$, the restriction of $N$ to $y=x^2$. Consequently the
incidence for the whole pencil is the graph of $t=N/D$ on $E$, even as a
scheme. The five simple poles give degree five and an unramified fiber
over infinity.

## The marked degrees

Every stationary intersection is a line. Indeed if the solution plane were
contained in the input, that incidence determinant would have zero differential
on the Grassmannian. The tangent dimension of the fivefold intersection would
then be at least two, contradicting smoothness of the curve. Containment in
the moving input would force $N=D=0$.

For a stationary pair the contraction $\iota_\alpha P$ represents its marked
line wherever nonzero. This follows by writing $P$ as a wedge of two vectors
in the solution plane. After cancellation of the common divisor of its
coordinates, the map agrees everywhere with the intersection line, which
varies regularly by constant rank. Its degree against a hyperplane is
$5$ minus the degree of the common divisor.

On $u=1$ the two rows
$$
\begin{pmatrix}1&0&-1&-x&-y\\0&1&x&y&x^2\end{pmatrix}
$$
have minors $P$. Thus the affine common zeros, including their multiplicities,
are given by evaluation of $\alpha$ on those rows. For $e_2$ the evaluations
are $0,1$. At $O$ the nonzero coordinates of the contraction are, up to sign,
$u,u,X,Y$, of minimum order two. For the other four pairs the evaluations
are $a-x,b+y$, giving one simple common zero at $(a,-b)$ because $b\ne0$.
At $O$ these contractions vanish since only $p_{35}$ is nonzero and
$\alpha$ has no $e_3,e_5$ terms. Their $e_3$ evaluations
$aX+bu-Z+Y$ have order one. Hence all five stationary degrees are three.
For $e_3$ the contraction has no common zero because $N,D$ are linear
combinations of its coordinates. The moving degree is five.

## Critical points and values

Use the nowhere vanishing affine tangent field
$\partial=2y\,\partial_x+f'(x)\,\partial_y$. Reducing
$D\partial N-N\partial D$ modulo $y^2-f(x)$ gives $A(x)+B(x)y$ with
$$
A=x^5+x^4+x^3-2x^2+4x-1,\qquad B=-2(x^3+x+1).
$$
The norm $q=A^2-B^2f$ is squarefree of degree ten and prime to $B$ and
$D_c=x^2B+A$. Thus the critical scheme is exactly the reduced set
$q(x)=0,\ y=-A/B$. Indeed $B$ is invertible on that scheme, substitution
gives the ideal $(q)$, and $D_c$ rules out poles. We already checked the
point at infinity. Every critical point therefore has ramification index two.

With $N_c=-xA+(1-x^2)B$, the primitive part of
$\operatorname{Res}_x(q,tD_c-N_c)$ is
$$
\begin{aligned}
\Delta(t)={}&108t^{10}+36t^8-544t^7+875t^6+86t^5-101t^4\\
            &-4706t^3-1174t^2+464t+5519 .
\end{aligned}
$$
It is squarefree, proving that the ten critical values are distinct.

## Analytic sections and a second computation of the discriminant

Let $T$ be the pole divisor of $t$. Consider meromorphic functions with poles
bounded by $mT$ for $m\ge0$. Multiplication by the affine function $D^m$
identifies this space with the functions with poles bounded by $5mO$,
since $\operatorname{div}(D)=T-5O$ as a function. A basis of the latter space is
$$
x^i,\quad 2i\le5m,\qquad x^i y,\quad 2i+3\le5m\qquad(i\ge0).
$$
Indeed, for a function $g$ there, split it using $\sigma(x,y)=(x,-y)$.
The functions $(g+g\circ\sigma)/2$ and $(g-g\circ\sigma)/(2y)$ descend
to entire functions of $x$. Near $y=0$ this follows from the even and odd
power series in the local coordinate $y$. Their growth at infinity is
bounded by powers $5m/2$ and $(5m-3)/2$ of $|x|$, respectively, by the
orders computed at $O$. Cauchy's estimates give polynomials of the stated
degrees. Distinct pole orders give independence. Thus the dimension is
one at $m=0$ and $5m$ for all $m\ge1$.

An explicit basis over $\mathbb C[t]$ for the union of these spaces is
$$
(g_j)=(1,1/D,x/D,y/D,x^2/D^2),\qquad (w_j)=(0,1,1,1,2).
$$
For the leading coefficients evaluate $g_j/t^{w_j}$ at the poles.
At $O$ only the constant survives. At the four affine poles, multiplying
the last four values by $n^2$ gives $n,xn,x^2n,x^2$. Their coefficient
matrix modulo $r$ in the ordered basis $1,x,x^2,x^3$ has determinant $-1$.
Evaluation at the four distinct roots is invertible. Consequently the
leading vectors are independent. The functions $t^a g_j$ with $a\ge0$ and
$a+w_j\le m$ are independent by comparing the terms of greatest weight.
Their count equals the dimension above in every degree.

For a generic fiber set $L=(1+t)x^2-1$ and
$$
F=(x+t)^2 f(x)-L^2,\qquad c=t^3+t^2-1 .
$$
Then $(x+t)y=L$, $D=n/(x+t)$, and $F$ is a monic quintic in $x$.
The raw discriminant is $-c^2\Delta$. The three additional values are
explained by $x=-t$ and $L=0$ when $c=0$. Both signs of $y$ then have
the same $x$, since $c$ is prime to $f(-t)$. None of these values is a
branch value, as $\gcd(c,\Delta)=1$.

Let $C$ have rows the coefficients of $n^2g_j$ after substitution for $y,D$
and reduction modulo $F$ in the basis $1,x,\ldots,x^4$. The script computes
$\det C=-c^3$ and $\operatorname{Res}_x(F,n)=-c^2$. At the five roots $x_i$,
the evaluation matrix is obtained from $C$ by applying the Vandermonde
matrix and dividing column $i$ by $n(x_i)^2$. Its squared determinant is
therefore
$$
\det(g_j(x_i,y_i))^2
=\frac{\operatorname{disc}_x(F)(\det C)^2}{\operatorname{Res}_x(F,n)^4}
=-\Delta(t).
$$
This identity of rational functions also determines the continuation past
the three coordinate coincidences. It recovers the same ten branch values
and gives $2\sum_j w_j=10$.
