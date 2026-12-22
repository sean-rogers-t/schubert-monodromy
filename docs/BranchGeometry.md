# Genus and branch count for one moving input

Let $G=\mathrm{Gr}(k,V)$ for $V=\mathbb C^{k+m}$, with $k,m\ge1$. Take $s$ entries $1\le a_j\le m$ of sum $km$ and set $h_j=m+1-a_j$. Fix **any** index $i$. The stationary $h_j$-planes $K_j$ are general, then $A\subset M$ of dimensions $h_i-1,h_i+1$ is general for that choice. Write $C=\mathbb P(M/A)$ for the pencil of intermediate $h_i$-planes $K_i(t)$, where $\mathbb P$ parametrizes lines. Denote by $Y\subset C\times G$ the simultaneous determinantal incidence of pairs $(t,H)$ such that $H$ meets every input. Write $\pi:Y\to C$ for projection, and $D$ for the set of branch values, including infinity if applicable.

## Formula

Use the top integral of [the project presentation](../Schubert/PresentationNumber.lean), with $\sigma_0=1$ and $\sigma_{m+1}=0$. Lower the moving entry once, putting $b_i=a_i-1$ and $b_j=a_j$ for $j\ne i$. Define
$$
h=\int_G \sigma_1\prod_j\sigma_{b_j},\qquad
d_j=\int_G \sigma_{b_j+1}\prod_{\ell\ne j}\sigma_{b_\ell},\qquad
d=d_i=\int_G\prod_j\sigma_{a_j}.
$$
Each number is a rectangle coefficient computable by the horizontal-strip rule. A zero entry can be omitted. A raised entry above $m$ gives zero.

**Theorem.** The incidence $Y$ is a smooth connected projective curve. Its genus $g$ and the number of distinct branch values are given by
$$
\boxed{\displaystyle 2g-2=(s-k-m)h+\sum_j (b_j-1)d_j,}
$$
$$
\boxed{\displaystyle |D|=(s-k-m)h+a_i d+\sum_{j\ne i}(a_j-1)d_j.}
$$
In fact these conclusions hold for every flag satisfying [PencilTheorem](../Schubert/PenProjection.lean) with this $d$. Thus [one_input](../Schubert/PenTheorem.lean) and [InOrder](../Schubert/PenOrder.lean) give the indicated order of choices without any further restriction on their open sets.

The all-flags assertion under the pencil theorem, including the scheme comparison for the whole pencil, is a written deduction from that theorem and classical intersection theory. The combined Lean theorem [one_input_genus](../Schubert/BGenTheorem.lean) gives the genus and branch count for general flags in both orders of choice. It uses auxiliary transverse cuts and an analytic atlas on the actual incidence. For every flag satisfying the pencil theorem, [pencil_hurwitz](../Schubert/BGenEuler.lean) gives a finite Mathlib CW structure there with Euler characteristic $2d-|D|$.

The Lean formulas [canonical_eq and half_eq](../Schubert/BGenCount.lean) and [g_dual](../Schubert/BGenNonneg.lean) give equivalent expressions
$$
g=1+(s-k)h-\sum_j d_j=1-mh+\sum_j b_jd_j,\qquad
|D|=2\left((s-k)h-\sum_{j\ne i}d_j\right).
$$
In the second genus expression, inserting any number of zero parts preserves $h$ and the raised degrees at the old positions. The new terms vanish. This explains why the relaxed condition can be omitted when $a_i=1$.

## The curve and its local rings

Let $S$ and $Q$ be the universal subbundle and quotient on $G$. On $C$ let $E_j$ be the bundle of input subspaces, constant for $j\ne i$. The moving bundle has an exact sequence
$$
0\longrightarrow A\otimes\mathcal O_C\longrightarrow E_i
\longrightarrow\mathcal O_C(-1)\longrightarrow0.
$$
Pull bundles to the required products without changing their names. The equations for $Y$ are the maximal minors of each $E_j\to Q$ induced by inclusion in $V$ and projection. The complex point set with its usual topology is precisely the [unmarked incidence](../Schubert/PenTotal.lean). The [Grassmannian graph charts](../Schubert/AnalyticPlaneChart.lean) give the usual topology in the project's frame quotient, and $K_i(t)/A$ is the actual line parameter.

In the smooth projective variety
$$
B=G\times\big(\mathbb P_C(E_1)\times_C\cdots\times_C\mathbb P_C(E_s)\big)
$$
let $L_j\subset E_j$ be the tautological lines. The maps $L_j\to Q$ define a section of
$$
\mathcal F=\bigoplus_j L_j^\vee\otimes Q.
$$
Its zero scheme marks a line in every intersection. It projects isomorphically to $Y$. Indeed, on every closed fiber the intersection dimensions are one by [Transverse](../Schubert/AnalyticProblem.lean) on the ordinary locus and [SimpleInput](../Schubert/ClosedDouble.lean) in [SimpleBranchAt](../Schubert/PenProperties.lean) on the exceptional locus. Thus locally each matrix has an invertible $(h_j-1)$-minor, allowing the empty minor. After invertible operations it is an identity block of that size and a remaining column of $a_j$ entries below the block, with other entries zero. The maximal minors generate exactly those entries. On the resulting scheme the kernel is a line subbundle, giving the inverse to forgetting the marks over arbitrary test rings. These neighborhoods cover, since any nonempty closed complement would contain a closed point.

In particular the scheme fiber over each $t$ is the marked fiber used in [DegreeAt](../Schubert/SpecialDirect.lean). Both represent the choice of a solution subbundle and line subbundles contained in it and the given inputs, as in [markedEquiv](../Schubert/ClosedIncidence.lean) and [Intersection.fiber](../Schubert/IntersectionScheme.lean). Its total length is $d$ by the degree assertion in the pencil theorem, since the residue fields at closed points are $\mathbb C$.

**Smoothness of the scheme.** Fix a closed point $z$ above $t$. Write $R=\mathcal O_{Y,z}$ with maximal ideal $\mathfrak m$, and let $u$ be a centered affine coordinate on $C$ from [LocalPower](../Schubert/PenHolomorphic.lean). In that parametrization $u=w^e$, with $e=1$ at ordinary points and $e=2$ at the unique ramified point over each branch value. The unmarked solution graph entries are analytic in $w$, and for $e=2$ one has nonzero derivative at zero by [PlaneChart](../Schubert/PenGraph.lean). The parameter $u$ is algebraic because [AffineParam](../Schubert/PenGraph.lean) uses an adapted basis of $M/A$ and a translation.

Substitution along this analytic arc followed by Taylor truncation gives surjections for $r=1,2$,
$$
R/(u^r)\ \longrightarrow\ \mathbb C[w]/(w^{er}).
$$
Indeed the minors vanish on the arc, and local denominators remain units. For $e=1$ the image contains $w$. For $e=2$ subtract the central value of the indicated regular graph coordinate. Its image has invertible linear term, so its powers up to degree $er-1$, including the constant, give a triangular basis.

The first surjection gives $\operatorname{length}(R/(u))\ge e$. These lower bounds sum to $d$ in each fiber by [fiber_size](../Schubert/PenTheorem.lean) and [OneDouble](../Schubert/PenIndex.lean), so they are all equalities. Multiplication by $u$ maps $R/(u)$ onto $(u)/(u^2)$, giving $\operatorname{length}(R/(u^2))\le 2e$. The second surjection is therefore an isomorphism. As $u^2\in\mathfrak m^2$, it follows that $\dim_{\mathbb C}\mathfrak m/\mathfrak m^2=1$. The local dimension is at least one by the $km$ local equations above in dimension $km+1$. Thus $R$ is a regular local ring of dimension one. This proves smoothness over $\mathbb C$ at every closed point and hence everywhere by [Stacks, Lemma 33.25.8](https://stacks.math.columbia.edu/tag/0B8X).

The path connectedness of the complex incidence implies algebraic connectedness. A smooth connected curve is irreducible. The surjective morphism $\pi$ between projective curves is finite, and a local parameter at $t$ vanishes to order $\operatorname{length}(R/(u))=e$ at $z$. In particular $\deg\pi=d$. Every point above every member, including any ordinary companion at a branch value, has now been accounted for scheme-theoretically.

## Intersection numbers

Work in the integral Chow ring, writing $\sigma_r=c_r(Q)$, $H_1=c_1(Q)$, $\tau=c_1(\mathcal O_C(1))$ and $\xi_j=c_1(L_j^\vee)$. The top products here have the stated project integrals. Indeed $c(S)c(Q)=1$ and the rank bounds give the [ChernPair](../Schubert/UniversalChern.lean) identities. Also $\int_G c_m(Q)^k=1$ because $k$ independent vectors give a section of $Q^{\oplus k}$ vanishing only at their span $H$. Its derivative is, up to sign, evaluation of $\operatorname{Hom}(H,V/H)$ on that basis, an isomorphism. Applying [ChernPair.evaluation](../Schubert/UniversalDegree.lean) to top degree evaluation, extended by zero in other degrees, and [degree_formula](../Schubert/PresentationNumber.lean) proves the required numerical identification.

Now $\dim B=1+km+\sum_j(h_j-1)=1+sm$. Hence the smooth zero scheme $Y$ of the rank $sm$ bundle $\mathcal F$ has expected codimension, so the section is regular. By [Stacks, Lemmas 42.44.1](https://stacks.math.columbia.edu/tag/0FA9) and [42.39.1](https://stacks.math.columbia.edu/tag/02UB),
$$
[Y]=\prod_j P_j,\qquad
P_j=c_m(L_j^\vee\otimes Q)=\sum_{r=0}^m \sigma_{m-r}\xi_j^r.
$$

For the $j$th projective bundle pushforward $p_{j*}$, put $\delta_i=1$ and $\delta_j=0$ for $j\ne i$. Then
$$
p_{j*}(\xi_j^{h_j-1})=1,\qquad
p_{j*}(\xi_j^{h_j})=\delta_j\tau,
$$
and every other nonnegative power pushes to zero. For the first assertion and the lower powers use [Stacks, Lemma 42.36.1](https://stacks.math.columbia.edu/tag/02TW) on the quotient projectivization of $E_j^\vee$. The inclusion $L_j\hookrightarrow E_j$ is a nowhere vanishing section of $L_j^\vee\otimes E_j$, giving $\xi_j^{h_j}-\delta_j\tau\xi_j^{h_j-1}=0$. The rest follows from $\tau^2=0$. In particular
$$
p_{j*}P_j=\sigma_{a_j}+\delta_j\tau\sigma_{a_j-1},\qquad
p_{j*}(\xi_jP_j)=\sigma_{a_j+1}+\delta_j\tau\sigma_{a_j}.
$$
Successive pushforwards, taking the coefficient of $\tau$ on $C$, give
$$
\deg_Y\tau=d,\qquad \deg_Y H_1=h,\qquad \deg_Y\xi_j=d_j\quad\text{for all } j.
$$
For $j=i$ it is the second summand of $p_{i*}(\xi_i P_i)$ that supplies $\tau$. For $j\ne i$ this factor is stationary and $\tau$ comes from $p_{i*}P_i$.

## Adjunction and ramification

From $T_G=S^\vee\otimes Q$ we get $c_1(T_G)=(k+m)H_1$. The relative tangent bundle of the $j$th projective bundle is $L_j^\vee\otimes(E_j/L_j)$ with first Chern class $h_j\xi_j-\delta_j\tau$. Adding $c_1(T_C)=2\tau$ gives
$$
c_1(K_B)=-(k+m)H_1-\sum_j h_j\xi_j-\tau,\qquad
c_1(\mathcal F)=sH_1+m\sum_j\xi_j.
$$
The normal bundle of $Y$ in $B$ is $\mathcal F|_Y$ by regularity. Taking determinants in the tangent sequence,
$$
c_1(K_Y)=\left((s-k-m)H_1+\sum_j(a_j-1)\xi_j-\tau\right)\big|_Y .
$$
Its degree is $(s-k-m)h+\sum_j(a_j-1)d_j-d$. Since $d_i=d$, this is the claimed $2g-2$. Over $\mathbb C$, [Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B) gives $2g-2=-2d+\sum_z(e_z-1)$. Exactly one term of size one occurs per branch value and all others vanish, proving the branch formula. The topological genus agrees as well, by lifting a triangulation of the sphere with every branch value among its vertices. The Euler characteristic is $2d-|D|$.

In particular $|D|$ is even and at least $2d-2$. It vanishes exactly in degree one by the pencil theorem, when $g=0$.

## Why lowering the moving index works geometrically

The projection to $G$ cannot be constant, since $h>0$ by [positivity](../Schubert/SpecialSchubert.lean) for the list $(1,b_1,\ldots,b_s)$ with zeros omitted. If $H$ meets the stationary inputs and either $H\cap A\ne0$ or $\dim(H\cap M)\ge2$, it solves every member. The section $C\times\{H\}$ would then equal the irreducible curve $Y$, contradicting this positivity.

Consequently any $H$ meeting the stationary inputs and $M$ has $\dim(H\cap M)=1$ and $H\cap A=0$. The line projects to exactly one point of $C$. This identifies $Y$ with the determinantal intersection on $G$ obtained by replacing $K_i(t)$ by $M$, including the case $b_i=0$ where that condition is automatic. To see the scheme statement, use the same invertible blocks for the stationary inputs. The map $M\to Q$ has a kernel line on the lowered locus, regular by the block argument, with the maximal-minor condition vacuous if $\dim M=m+1$. This line maps isomorphically onto a line subbundle of $M/A$. Conversely, on $Y$ the line $L_i$ factors through $M$ and is killed in $Q$, forcing the lowered minors to vanish. Its projection to $M/A$ is the tautological pencil line. These operations are inverse on bundles.

This also checks the adjunction signs. Marking the lines in $W_i=M$ and $W_j=K_j$ for $j\ne i$ gives the same smooth curve in $G\times\prod_j\mathbb P(W_j)$ by kernel elimination. Here $\dim W_j=m+1-b_j$ and the ambient dimension is $sm+1$. With the same regular section and constant projective spaces, adjunction gives $(s-k-m)H_1+\sum_j(b_j-1)\xi_j$ on the curve, agreeing with the first computation since $L_i\simeq\pi^*\mathcal O_C(-1)$.

## Boundary checks

* For $k=1$, $G=\mathbb P^m$ and every $h,d_j$ equals one since $\sum b_j=m-1$. The formula gives $2g-2=-2$.
* For all entries maximal, $s=k$, $h=d=1$ and every stationary $d_j=0$. The first two numbers follow by putting the $k-1$ full rows first in the horizontal-strip rule. Thus $2g-2=-m+(m-2)=-2$. This includes $m=1$.
* A single moving maximal entry has $E_i=\mathcal O_C(-1)$, so its projective bundle is $C$ and $\xi_i=\tau$. For $(k,m)=(3,2)$ and $(2,1,1,1,1)$ the degree is two. Moving the $2$ gives $s-k-m=0$ and all $b_j=1$, hence $g=1$ and $|D|=4$. Moving a $1$ in the same problem gives $2g-2=-2$ and $|D|=2$, since the raised stationary $2$ contributes zero.
* For $(k,m)=(2,2)$ and four ones, $s-k-m=0$ and $d=2$, hence $g=0$ and $|D|=2$. The two- and four-branch tests can also be checked by the independent equations in [checks/pencil.py](../checks/pencil.py).
