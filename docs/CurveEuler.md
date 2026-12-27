# A second derivation of the weighted count via K-theory

This independent check uses notation from [BranchLevels §1](BranchLevels.md), with $N=A$ the Plücker degree and $H$ the Plücker class. In particular $\mu$ is the list obtained by removing **one** corner of the moving input. Its product has dimension one, and $d_{ij}$ denotes the top degree after adding a box to input $i$ in row $j$. The original degree $d$ is one of these. We also allow any general intersection curve from a list of total codimension $km-1$.

## 1. A simultaneous resolution

Put $G=\operatorname{Gr}(k,n)$ with ambient space $V$, $q_{ij}=m+j-\mu^i_j$, $L_j=E_j/E_{j-1}$ and $x_{ij}=c_1(L_j^\vee)$ at input $i$. Over $G$ take the product $Z$ of one full flag bundle of the universal $k$-plane $S$ per input. For each flag take the quotient of $\operatorname{Hom}(S,V)$ by maps carrying every $E_j$ into $F^i_{q_{ij}}$. This quotient bundle has graded pieces $L_j^*\otimes (V/F^i_{q_{ij}})$. The inclusion $S\hookrightarrow V$ for each input gives a section of the sum $\mathcal E$ of these quotient bundles, cutting out precisely the simultaneous resolution. Its zero scheme is $C$ and has the expected dimension one. We have
$$
 K_Z=-nH+\sum_{i,j}(2j-k-1)x_{ij},\qquad
 c_1(\mathcal E)=\sum_{i,j}(k-j+\mu^i_j)x_{ij}.
$$
Adding recovers exactly the same expression.

## 1.1. A content identity and two shorter formulas

We have the content identity
$$
 \sum_{i,j}(\mu^i_j+1-j)d_{ij}=(m-k)N.
$$
To prove it, apply $\sum_\ell z_\ell^2\partial_{z_\ell}$ to $\prod_i s_{\mu^i}$ in $k$ variables. The alternant determinant and the differentiated Vandermonde give
$$
 \Big(\sum_\ell z_\ell^2\partial_{z_\ell}\Big)s_\lambda
       =\sum_j(\lambda_j+1-j)s_{\lambda+e_j}.
$$
Here invalid partitions contribute zero, and calculation is in the symmetric polynomial ring before extracting the rectangle coefficient. The only input shape able to contribute to the rectangle is its one-box predecessor $(m^{k-1},m-1)$, with coefficient $N$ and added content $m-k$. Leibniz gives the identity.

Consequently
$$
 \boxed{\quad
 \tfrac12R=d-\chi(\mathcal O_C)
 =d-kN+\sum_{i,j}(j-1)d_{ij}
 =d-mN+\sum_{i,j}\mu^i_j d_{ij}.
 \quad}
$$
Transposition exchanges the two expressions. For single-row conditions these reduce to the two formulas in [Genus](../GENUS.md). All positive addable corners of the same lowered curve have the same $R-2d$. Since a degree-$d_{ij}$ finite map from the whole curve has at least one sheet per component, $c\le\min_{d_{ij}>0}d_{ij}$. An addable box of degree one forces $C$ to be a single projective line.

## 1.2. Independent proof by Grothendieck polynomials

Use [Buch, Theorem 8.1](https://arxiv.org/pdf/math/0004137#page=29) for the Grassmannian quotient. The determinant in [Hwang et al., equation (1.1)](https://arxiv.org/pdf/2104.04251#page=2) at parameters $(0,-1)$ gives the stable Grothendieck polynomial in $k$ variables. Expanding just through the next homogeneous degree gives
$$
 G_\lambda=s_\lambda-\sum_j(j-1)s_{\lambda+e_j}
                +\text{terms of degree at least }|\lambda|+2.
$$
This follows directly by choosing one linear term in the factors $(1-z_\ell)^{j-1}$ and leaving the other columns at degree zero in these factors.

In the Grassmannian quotient write $\prod_i G_{\mu^i}=N G_{\rho}-E G_{\square}$ where $\square$ denotes the full rectangle and $\rho=(m^{k-1},m-1)$. To compare the ordinary Schur coefficient of the full rectangle one may work in the stable ring first. Terms outside the box cannot enter it on adding a box. The next-degree identity above gives
$$
 E=\sum_{i,j}(j-1)d_{ij}-(k-1)N .
$$
By transversality the product of structure sheaves represents the structure sheaf of $C$. The classes indexed by $\rho$ and $\square$ are a projective line and a point, both of Euler characteristic one. Thus $\chi=N-E$, exactly the first of the two simpler formulas. This proof bypasses the calculation of the canonical class and the individual line bundle degrees.

The same coefficient comparison works with any target partition $\nu$ of size $1+\sum_i|\mu^i|$ in the stable ring. If $c^\nu$ denotes an ordinary product coefficient, the negative of the signed $G_\nu$ coefficient is
$$
 \sum_{i,j}(j-1)c^\nu_{\ldots,\mu^i+e_j,\ldots}
 -\sum_{j:\,\nu-e_j\text{ valid}}(j-1)c^{\nu-e_j}_{\mu^\bullet}.
$$
This is a direct first-order consequence of the determinant, with no priority assertion.

## 1.3. Independent numerical check

I evaluated $\chi$ on the simultaneous resolution from the first section with the Koszul class $\lambda_{-1}(\mathcal E^*)$, using [Weber and Zielenkiewicz, equation (1)](https://arxiv.org/pdf/1711.05949#page=1). Give the source space $V$ torus characters $z_u=1+tu$ for $1\le u\le n$, understood as a formal substitution into characters. Give every copy of the fixed target space in the quotient bundles the trivial torus action. Only the class needs a lift, not the section. A fixed point consists of a $k$-subset $T$ and, for each flag, an ordering $a_{ij}$ of the members of $T$. At this point the numerator is
$$
 \prod_{i,j}(1-z_{a_{ij}})^{k-j+\mu^i_j}.
$$
The denominator is the product of the factors $1-z_u/z_v$ for $u\in T,v\notin T$, and of $1-z_{a_{ij}}/z_{a_{i\ell}}$ for $j<\ell$ in each flag. There is one more denominator factor than numerator factors. Thus the constant term for the point is
$$
 \frac{\prod_{i,j}(-a_{ij})^{k-j+\mu^i_j}}
 {\prod_{u\in T,v\notin T}(v-u)\prod_i\prod_{j<\ell}(a_{i\ell}-a_{ij})}
 \left(k\sum_{v\notin T}v+\sum_{i,j}(j-1)a_{ij}\right).
$$
On summing over all points the poles cancel, and evaluation at the identity gives the ordinary Euler characteristic. The calculation factors the sums over orderings by keeping the constant and linear terms for each flag. The adjacent degrees were computed separately with the ordinary LR routine. The two simpler formulas and the proposed formula agreed in all of the following complete censuses of multisets of nonempty shapes of total area $km-1$.

| Box | Inputs | $N>0$ | $N>0$ and $\chi\le0$ | $\chi>1$ |
|---|---:|---:|---:|---:|
| $1\times5$ | 5 | 5 | 0 | 0 |
| $2\times5$ | 147 | 129 | 22 | 0 |
| $3\times4$ | 689 | 583 | 170 | 9 |
| $4\times4$ | 7,782 | 6,520 | 3,056 | 166 |
| $4\times5$ | 74,709 | 63,186 | 39,377 | 1,790 |

### Two examples that distinguish the conclusions

* On $\operatorname{Gr}(3,7)$ take the lowered shapes $(3,2),(1,1),(1,1),(1,1)$. We get $N=2$, $\chi=2$ and positive entries $d_{13}=2$, $d_{21}=d_{31}=d_{41}=2$, with all others zero. Raising the third row of the first condition gives degree two and $R=0$. The source is two projective lines, each mapping isomorphically to the pencil.
* On $\operatorname{Gr}(4,8)$ take four copies of $(2,2)$ and lower the second row of the first. The degree vectors of the lowered problem are $(3,6,3,0)$ and three copies of $(6,0,6,0)$. We get $N=12,\chi=0,d=6,R=12$. In fact there are six branch values with two swaps each. In the four-plane eigenline model the moving four-plane, in a graph chart, varies by a general rank-one affine matrix pencil $A+tuv^\top$. Its characteristic polynomial has the form $P(z)-tQ(z)$ with a monic quartic and a general cubic. For a diagonal $A$ with distinct eigenvalues the cofactors $\prod_{\ell\ne j}(z-a_\ell)$ form a basis of cubics, so general $P,Q$ occur. The eigenvalue cover is the degree-four rational function $P/Q$, generically simply branched at six distinct values. This follows also by the dimension count for rational maps. Ramification index at least three at one point imposes two conditions with one point varying. Ramification at two distinct points with the same image imposes three with two points varying. These jet conditions are independent by interpolation in degree four. The simple pole at infinity is unramified. On the generic open the Schubert cover is the action on two-element subsets. Since the pencil curve is smooth and finite it is the normalization in that generic algebra, including at omitted parameters. A letter transposition induces two swaps of two-subsets. The branch values therefore have total weight twelve as predicted.

## 2. Source comparison

The anticanonical coefficients on a single Schubert variety are established. [Perrin, Proposition 4.15](https://arxiv.org/pdf/math/0601117#page=15) gives the height-plus-one expression for minuscule Schubert varieties. [Li, Rietsch and Yang, equation (6.3)](https://arxiv.org/pdf/2506.18388#page=23) gives the root version in general type. To translate in type A let $w$ be the minimal representative with first $k$ values $q_j=m+j-\mu_j$ and both runs increasing. An addable box in row $j$ exchanges positions $j$ and $k+q_j-j=n-\mu_j$. The positive coroot of this right reflection has height $n-\mu_j-j$, so the anticanonical coefficient is $n+1-\mu_j-j$. This agrees with the projective tower after pushforward.

[Levinson, §§5.1–5.2](https://arxiv.org/pdf/1504.06542#page=27) treats Euler characteristics via the two surviving Grothendieck coefficients for Schubert curves in the osculating-flags setting and gives disconnected examples. [Gillespie and Levinson, §7](https://arxiv.org/pdf/1602.02375#page=29) discuss further such curves. [Belkale, §§2.3–2.4](https://arxiv.org/pdf/1705.10580#page=9) describes a related determinantal ramification divisor on the open universal Schubert incidence, in the context of intersection number one. [Pratt, Sodomaco and Sturmfels, Theorem 3.1](https://arxiv.org/pdf/2602.19563#page=9) treats multigraded Hurwitz degrees for products of projective spaces under additional projection and transversality hypotheses. These settings differ from a weighted branch count for any positive Schubert problem on a simple-root line of the full flag parameter space. I did not locate the precise pencil statement in this targeted search. There is no claim of priority.

## Appendix. Reproducible numerical check

Run `python -B -m checks.verify_curve_euler` with Python 3.11 from the repository root. The code is in [verify_curve_euler.py](../checks/verify_curve_euler.py). The extra empty shape tests the hyperplane count and does not enter the localization.
