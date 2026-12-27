# Adding one box to a Schubert curve

This written proof is independent of the full wreath classification and its local ramification argument. It uses only a linear section in the Plücker embedding, first-order incidence geometry, separability and Riemann–Hurwitz. All geometric assertions are over algebraically closed constants of characteristic zero.

## 1. Statement

Let $V$ have dimension $k+m$ with $k,m\ge1$, and let $C\subset\operatorname{Gr}(k,V)$ be a nonempty smooth projective curve, possibly disconnected, cut out by linear equations in the Plücker embedding of the Grassmannian. No expected-codimension condition on the list of linear equations is needed. Write $C_i$ for the connected components, with genera $g_i$ and Plücker degrees $d_i$. The moving **box** is the condition
$$
                         H\cap F\ne0,\qquad F\in P=\operatorname{Gr}(m,V).
$$
Take a general line in $P$, so $F$ runs through the $m$-planes between fixed general spaces of dimensions $m-1$ and $m+1$.

**Theorem.** The complete incidence over this line is isomorphic to $C$. Its map to the line has degree $d_i$ on $C_i$. Every branch value has exactly one double point and all other points are unramified, even when all components are considered together. There are
$$
                          \sum_i(2d_i+2g_i-2)
$$
distinct branch values. The permutation group, both on this line and for unrestricted motion of $F$, is the independent product $\prod_i S_{d_i}$. A line component contributes degree one, no branching and a trivial factor.

For each nonlinear component the reduced branch over $P$ is a single irreducible divisor $D_i$, distinct for different components. Its intersection number with a general Plücker line is $2d_i+2g_i-2$. More precisely it is birational to $C_i\times\mathbb P^{km-2}$. Here the original curve is fixed. Rationality of a branch divisor when all input flags vary is a different assertion.

**Application.** Every nonempty general ordinary Grassmannian Schubert curve of total codimension $km-1$ satisfies the hypothesis. Indeed the intersection is a smooth curve by the codimension-one cell and transversality argument in [BranchLevels §1](BranchLevels.md). Each condition $\dim(H\cap F_p)\ge r$ is linear on Plücker coordinates. In bases adapted to $F_p$ it kills the coordinates using at least $k-r+1$ rows outside $F_p$. To see this scheme-theoretically, on a chart where the matrix for $H$ has identity pivot rows, any $(k-r+1)$-minor of the rows outside $F_p$ can be completed by the identity rows of the complementary columns. A repeated row in this construction means the original minor was zero. Conversely expansion along $k-r+1$ outside rows puts each forbidden Plücker coordinate in the determinantal ideal. This argument allows different flags for the various conditions.

## 2. Lines and tangents

Any two distinct points $H,H'$ of $C$ with $\dim(H\cap H')=k-1$ span a projective line in the Grassmannian. Its members are the $k$-planes between $H\cap H'$ and $H+H'$. All the defining linear equations remain valid along that line. It is therefore a component of the curve, and smoothness makes it disjoint from the others. In particular for $H$ on a nonlinear component,
$$
                \dim(H\cap H')\le k-2
                \qquad\text{for every other }H'\in C.
$$
This includes special points at branch values.

Likewise a rank-one tangent direction $f:H\to V/H$ generates a line in the Grassmannian, obtained by taking the graphs of scalar multiples of $f$ in a splitting. All quadratic and higher minors vanish, so the Plücker coordinates are linear in the scalar. When $f$ is tangent to $C$, every defining linear equation vanishes at the point and to first order, hence everywhere on that line. Thus on a nonlinear component every nonzero tangent has rank at least two.

If $k=1$ or $m=1$ the Grassmannian is projective space, and the only possible nonempty linear-section curve is a line. This also covers $k=m=1$. In the analysis of nonlinear components below both $k$ and $m$ are at least two.

## 3. Marking a tangent point

For a fixed component $C_i$ let $X_i$ be the incidence of $(H,F)\in C_i\times P$ satisfying the box. This is the determinant equation for $H\oplus F\to V$, with the usual local frame choices. Its support is irreducible of dimension $km$, as seen by first choosing $H$, then a line $\ell\subset H$ and finally an $F$ containing $\ell$. The line is unique when $\dim(H\cap F)=1$. The locus where the intersection dimension is at least two projects into a closed set of codimension at least three in $P$. Indeed it has codimension four in $P$ for every fixed $H$ when possible, as seen by choosing a two-plane in $H$ first. The determinant equation is smooth at intersection dimension one by varying $F$.

The projection $X_i\to P$ is proper and generically finite of degree $d_i$. The box is a Plücker hyperplane on $\operatorname{Gr}(k,V)$, and a general such box does not contain the whole component since even a fixed $H$ can be avoided. Its restriction then cuts degree $d_i>0$. The nonfinite locus in $P$ has codimension at least two by the equality of the dimensions of $X_i$ and $P$ and irreducibility. Thus we may work in the smooth locus where $\dim(H\cap F)=1$ at every generic divisorial branch. For a line component the hyperplane restriction has a unique simple zero wherever it does not contain the line. Such a component gives no branch divisor.

Take a nonlinear $C_i$. At a point with one-dimensional intersection put
$$
             \ell=H\cap F,\qquad H+F=\ker n
$$
for $[n]\in\mathbb P((V/H)^\vee)$. We also regard $n$ as a form on $V$ annihilating both $H$ and $F$. Let $f_H:H\to V/H$ generate the tangent line to $C_i$. The critical equation for $X_i\to P$ is
$$
                               n f_H|_\ell=0.                     \tag{1}
$$
Indeed at corank one the derivative of the determinant pairs the first variation on the kernel with the cokernel, up to a unit on a chart with an invertible minor. Differentiating in the curve direction gives (1). Differentiating in the parameter direction gives, up to a nonzero scalar, the functional
$$
    \operatorname{Hom}(F,V/F)\ \longrightarrow\ \operatorname{Hom}(\ell,\mathbb{k}),
                    \qquad \dot F\longmapsto n\dot F|_\ell .
$$
This is nonzero. At a critical point its kernel is exactly the image of the differential to $P$. In particular the conormal line to this image recovers $\ell$ as the first factor of the projective tensor $[\ell\otimes n]$ in $\mathbb P(F\otimes (V/F)^\vee)$.

At fixed $H$ the choices of $\ell$ and $[n]$ fulfilling (1) form an irreducible reduced hypersurface in $\mathbb P(H)\times\mathbb P((V/H)^\vee)$. The bilinear form has rank at least two, whereas a nontrivial factorization would have rank one. It dominates $\mathbb P(H)$, since $m\ge2$ leaves a nonzero form annihilating any one vector. For each such pair the $F$'s are the lifts of $\ker(n:V/H\to\mathbb{k})$ into $V/\ell$ as complements to $H/\ell$ in $(\ker n)/\ell$, an affine space of dimension $(m-1)(k-1)$. These descriptions work locally in families.

Consequently the critical incidence is irreducible of dimension
$$
            1+(k-1)+(m-1)-1+(m-1)(k-1)=km-1
$$
and is generically reduced. To justify irreducibility over the entire curve, (1) is a nonzerodivisor on the smooth locus where $\dim(H\cap F)=1$. Its fibers over $H$ have the same dimension, and the geometric generic fiber is irreducible by the same rank argument. No vertical component can occur. Over a general $H$, a general $\ell$ has $f_H(\ell)\ne0$. The allowed $[n]$ form a projective space of dimension $m-2$ there, and the final lift is affine. This gives a rational generic fiber over $C_i$ of dimension $km-2$.

If this critical incidence maps onto a divisor $D_i$, the ramification index there is two. In the smooth one-dimensional-intersection locus the relative differentials are locally generated by the differential of a parameter of $C_i$ with the relation obtained by differentiating the incidence equation along $C_i$. Thus the zeroth Fitting ideal is precisely (1), with no extra multiplicity. At the generic prime above a divisor in characteristic zero the length of the relative differentials equals the ramification index minus one. Indeed in completed strict traits the map is a unit times a power of a uniformizer, and the unit has a local root after étale extension. The simple vanishing of (1) gives the claim.

**Independent second-order calculation.** Write $f=f_H$. Split $V=H\oplus Z$, $H=\ell\oplus H'$ and write the local arc of $C$ as a graph $G(t)=tf+t^2g+O(t^3)$. Put $Z'=\ker(n:Z\to\mathbb{k})$, choose a projection $\pi:Z\to Z'$, and write $F=\ell\oplus\operatorname{graph}(B:Z'\to H')$. For $x$ spanning $\ell$ the equations for intersection near $x$ are
$$
 y=B\pi G(t)(x+y),\qquad nG(t)(x+y)=0,\qquad y\in H'.
$$
The first solves uniquely for $y$, and at tangency $y=tBf(x)+O(t^2)$. The second has quadratic coefficient
$$
                            ng(x)+nf(Bf(x)).
$$
For general $(\ell,n)$ on the incidence, $f(x)\ne0$ and $nf\ne0$ since $\operatorname{rank}f\ge2$. Varying $B$ makes this coefficient nonzero generically. This also shows the image of the critical incidence has dimension $km-1$, since the indicated critical point is locally isolated in its fiber.

## 4. Why two tangencies cannot share a general branch value

Suppose the image closure is a divisor $D_i$. Work at a general point of it, where the incidence is finite and all its ramified points are general on their respective divisorial critical loci. The differential of each such critical locus onto its image has full rank by characteristic zero. Hence the image of the differential of $X_i$ is exactly the tangent hyperplane to $D_i$. A second ramified point, on this or another component, must give the same conormal and therefore the very same $\ell$. Indeed we can exclude intersections with every different image divisor and any critical image of smaller dimension.

For fixed $H$ on the nonlinear component, the lines contained in $H\cap H'$ as $H'\ne H$ ranges over the entire curve form a constructible subset of $\mathbb P(H)$ of dimension at most
$$
                              1+(k-3)=k-2
$$
by §2. When $k=2$ it is empty. This bound also holds for the closure. But a general critical point has **general** $\ell$ over $H$ by §3, a contradiction. Thus there is exactly one ramified point over the general point of the divisor and it has index two. Two nonlinear components cannot have the same branch divisor. The map from the critical incidence to its image is generically one-to-one and separable, hence birational. This proves the stated birational description whenever the image is divisorial.

## 5. Passage to a general line

A general line in $P$ avoids any prescribed finite list of closed subsets of codimension at least two and meets each reduced divisorial branch transversely in its smooth locus. For example the universal family of lines evaluates smoothly onto the homogeneous space $P$ with equidimensional fibers. Dimension excludes the codimension-two sets, and generic separability of each horizontal reduced divisor over the space of lines gives transversality. This also applies to the unique line when $P=\mathbb P^1$.

Write the chosen line as $F_-\subset F\subset F_+$ with bounding dimensions $m-1,m+1$. For every $H\in C$ one has
$$
                        H\cap F_-=0,\qquad \dim(H\cap F_+)=1.
$$
Indeed either failure costs codimension at least two for fixed $H$, or is impossible in the endpoint dimensions. Letting $H$ vary in a curve still excludes both failures for general bounds. Therefore the incidence over the parameter line is the graph of the morphism
$$
                            H\longmapsto F_-+(H\cap F_+).
$$
Constant-rank kernel recovery or the single nonzero linear equation on the parameter line gives this scheme-theoretically. The map on each component is finite of degree $d_i$, since it is defined by a base-point-free pencil of Plücker sections of positive degree. In particular a line component maps isomorphically.

If $C_i$ is nonlinear then $d_i\ge2$. Riemann–Hurwitz gives strictly positive ramification degree $2d_i+2g_i-2$. This rules out contraction of its critical incidence to codimension at least two, since the general line would miss such an image and have no ramification. There is thus a divisor for every nonlinear component. General lines avoid the exceptional subsets in §§3–4, including intersections of distinct divisors. The transverse restrictions have one ordinary double point at each branch value. Riemann–Hurwitz now counts distinct values, separately for each component and in total.

The group on the parameter line is generated by inertia since an everywhere unramified finite connected cover of the projective line is trivial by Riemann–Hurwitz. Each generator is a single transposition on one component. On each component the action is transitive by connectedness. The graph of these transpositions is therefore connected on each component and has no edges between components. The generated group is exactly the product of the symmetric groups of the separate fibers. This also equals the group for unrestricted motion in $P$. That group preserves each fixed component and contains the line group by restriction of the finite étale cover over the common open.

## 6. The full problem with a box

Now take a general Schubert curve from independent flags and add one more independent input of shape $(1)$. Let $A$ be the number of geometric components of the curve, $D$ their common Plücker degree and $Q$ the permutation group on these components from varying the original inputs. The geometric components have equal degrees and genera because the universal incidence of the curve is irreducible. To see irreducibility, for fixed $H$ the allowed flags form a product of irreducible Schubert varieties, and simultaneous changes of basis sweep out the entire incidence. Thus the generic curve over the original parameter field is integral and the geometric components are arithmetically transitive.

The entire permutation action of the enlarged Schubert problem is
$$
                         S_D^A\rtimes Q
$$
in the action on $A$ fibers of size $D$, allowing either number to be one. Indeed the action on the components is the full $Q$ because the extra independent flag adds only rational parameters, and every component contributes solutions. Its kernel contains the entire product $S_D^A$ by the preceding result applied over the algebraic closure of the original parameter field. This is also the largest possible kernel. After labeling the fibers the group is the entire preimage of $Q$ in the permutation-group wreath product.

For $D=1$ all components are lines and the group is just $Q$. For $D>1$ the moving box supplies a full natural symmetric factor independently on every component. In particular if the lowered curve is connected, adding the box gives full symmetric monodromy. If $A>1$ and $D>1$ the grouping by components gives a proper system of imprimitivity. Neither this system nor the proof of the product kernel assumes a prior classification of $Q$.

## 7. Relation to linear sections of projective varieties

A useful comparison is [Sturmfels, Theorem 1.1](https://arxiv.org/pdf/1410.6703#page=1) on the Hurwitz form and [Kohn on coisotropic hypersurfaces](https://arxiv.org/pdf/1607.05932). For each nonlinear component consider the scroll swept out by $\mathbb P(H)$ for $H\in C_i$. The incidence of a point in one of those spaces is a projective bundle over $C_i$. Its map to the scroll is birational by the dimension estimate in §4 applied to a general point of $\mathbb P(H)$. A general complementary linear section of the scroll is therefore the moving box problem, on an open where the point determines $H$. The scroll has dimension $k$ and degree $d_i$. If it is regular in codimension one, its general codimension $k-1$ section is the curve $C_i$ up to isomorphism. Indeed over a general $\mathbb P(F_+)$ the incidence is the graph from §5, and the section is smooth and birational to $C_i$. In this case the Hurwitz degree formula already gives the same numerical expression.

The argument above works on the original smooth curve without a normality assumption on the scroll, separates tangencies on different components, and gives the product action. It counts branch for the cover parametrizing $H$. An equation detecting coincidences of points on a singular image may contain other loci. No priority claim is intended.
