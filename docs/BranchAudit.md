# Independent check of the branch determinant

Reviewed on 22 December 2026 UTC.

**Finding.** The scalar in [BGenCount](../Schubert/BGenCount.lean) gives the same ramification degree as the normal determinant of the original inputs. Its orders count distinct branch values because the [one-input theorem](../PENCIL.md) gives exactly one simple ramification point per branch value. The calculation also agrees with the [structure sheaf Euler characteristic](BranchEuler.md).

**Scope.** This is a mathematical review of the count through [BGen.general_count](../Schubert/BGenCount.lean), including the passage between marked and unmarked points, comparison of frames and local multiplicities. The reviewer contributed the auxiliary cut and alternating polynomial lemmas. The check below derives the bundle degree without those frame manipulations. It assumes the earlier one-input theorem and the usual facts about smooth curves. The bundle calculation and the literature comparisons are paper arguments. Kernel replay, the earlier monodromy proof and the separate construction of a cell structure on the surface lie outside this review.

## An intrinsic comparison on the original inputs

Use $k,m,a,i$ as in [PENCIL.md](../PENCIL.md), let $s$ be the number of inputs and put $b=a-e_i$. Write $D$ for the ordinary rectangle degree, $d=D(a)$, $h=D(b,1)$ and $q_j=D(b+e_j)$. Thus $q_i=d$. A part exceeding $m$ gives degree zero.

On the smooth incidence $Y$ over the pencil $C$, denote the solution bundle by $H$, the actual input bundles by $K_j$, and their intersection lines by $L_j=H\cap K_j$. Smoothness and the rank conditions follow on the general open, for example by the [relaxed curve argument](BranchEuler.md). Write $P=\det H^\vee$. The relative Jacobian with the base parameter held fixed is the square map
$$
J_{\mathrm{rel}}\colon \operatorname{Hom}(H,V/H)
 \longrightarrow\bigoplus_j \operatorname{Hom}(L_j,V/(H+K_j)).
$$
One restricts a velocity to each line and projects modulo $H+K_j$. These are the normal equations, as seen by eliminating a full-rank minor of size $\dim K_j-1$ in $K_j\to V/H$. Each summand has rank $a_j$, so both sides have rank $km$.

The determinant cuts out ramification with its exact order. Indeed the full differential including $T_C$ surjects onto the target, with kernel $T_Y$, since the local equations cut out a smooth curve of the expected dimension. In local bases take the rows of this full differential and append the base coordinate covector. Expansion along the last row gives $\det J_{\mathrm{rel}}$ up to sign. Splitting the kernel locally shows the same determinant is a unit times $d\pi$ on a generator of $T_Y$. A local power $z\mapsto z^e$ thus contributes $e-1$.

The source determinant is $P^{k+m}$ up to a constant line. The sequence
$$
0\to L_j\to H\oplus K_j\to H+K_j\to0
$$
gives $\det(V/(H+K_j))=P\otimes\det K_j^\vee\otimes L_j$ up to a constant line. Tensoring the quotient with $L_j^\vee$ gives the target determinant factor $P\otimes\det K_j^\vee\otimes(L_j^\vee)^{a_j-1}$. Only $K_i$ varies, and $K_i/A$ is pulled back from $\mathcal O_C(-1)$. Therefore $\deg\det K_i^\vee=d$. Using $\deg P=h$ and $\deg L_j^\vee=q_j$ from the auxiliary sections, the branch count is
$$
B_i=(s-k-m)h+\sum_j(a_j-1)q_j+d
   =(s-k-m)h+\sum_j(b_j-1)q_j+2d.
$$
In the second equality, one $d$ comes from the moving input determinant and the other from changing the moving exponent. This also checks the adjunction signs in [BranchGeometry](BranchGeometry.md).

## Checks against the formal proof

1. **The points counted.** Set $W_i=M$ and $W_j=K_j$ for $j\ne i$. By [BCut.general](../Schubert/BCutGeneral.lean), every relaxed solution has line intersections and misses $A$. It determines exactly one pencil member, with $K_i=A+L_i$. [Clean.bijective and Clean.cut_count](../Schubert/BGenLift.lean) transport ordinary solutions to the actual incidence, so no point acquires a multiplicity from a choice of marks.

2. **The first rows and the tangent.** In [BGenSmooth](../Schubert/BGenSmooth.lean), regularity of the relaxed problem at a fold uses surjectivity after adjoining the pencil velocity. Projecting the equations modulo $H+W_j$ kills the velocity since it lies in $W_j$. [BDetRegular](../Schubert/BDetRegular.lean) then gives surjectivity of the first rows of the augmented map. Its last row is alternating on $M/A$. Applied to the moving mark and its derivative, it is a unit times $e z^{e-1}$, since the mark misses $A$. At a fold the graph coordinate recovering the parameter ensures a nonzero tangent. Replacing the last row by a covector detecting that tangent gives a unit determinant. The [rank-one identity](../Schubert/BDetTangent.lean) compares the two determinants without dividing by the vanishing one.

3. **Frame weights.** Under the changes $G\mapsto GS$, $Q\mapsto LQ$ and mark rescaling by $r_j$, the source change has determinant $(\det S)^m(\det L)^k\prod_j r_j^{m+1-b_j}$. The target change has determinant $(\det L)^s r_i^2\prod_j r_j^{m+1}$. The extra square comes from scaling both arguments of the alternating form. These are the factors in [BDetFrames](../Schubert/BDetFrames.lean). With normalized local marks, write $J$ for the augmented determinant, $f_j$ for the fixed linear forms on the marks, and $p,u$ for the two Plücker determinants. The [row change](../Schubert/BDetRows.lean) contributes $\prod_j f_j$. The resulting [global ratio](../Schubert/BGenScalar.lean) is locally
$$
\frac{J\,(\prod_j f_j)\,p^m u^k}{u^s(\prod_j f_j^{b_j})f_i^2}.
$$

4. **Multiplicity and summation.** By [BGenTrans](../Schubert/BGenTrans.lean) and [BGenOrders](../Schubert/BGenOrders.lean), both $p$ and $u$ vanish simply on the same cut of size $h$. Each $f_j$ vanishes simply on a cut of size $q_j$. For $b_j=m$ the input is a fixed line and the cut is empty. For $b_i=0$ the moving line still exists and $q_i=h=d$. Signed orders add at coincident zeros. [BValDegree](../Schubert/BValDegree.lean) uses expansions off a finite set to handle the assigned values at poles and indeterminacies. [BValBalance](../Schubert/BValBalance.lean) gives
$$
0=\#\operatorname{Ram}(\pi)+(m+k-s)h+\sum_j(1-b_j)q_j-2q_i.
$$
[The bijection onto branch values](../Schubert/BValRam.lean) identifies the first term with $B_i$. Applying [BAlt.identity](../Schubert/BAltIdentity.lean) yields $B_i=2((s-k)h-\sum_{j\ne i}q_j)$ as claimed.

## Literature check

Search completed on 22 December 2026 UTC. I searched the public web and arXiv for incidence scrolls, genus of one-dimensional Schubert problems, Euler characteristics of Schubert intersections, and discriminant or Hurwitz multidegrees. I checked the primary texts linked below. This is a targeted comparison. It cannot establish priority, particularly in the older literature on ruled surfaces.

**Conclusion.** The genus problem for lines has explicit predecessors. The two-term K-theory method and the relation between a Hurwitz degree and sectional genus also have clear precedents. In the sources checked I did not locate the simultaneous formulas
$$
g=1+(s-k)h-\sum_jq_j,\qquad B_i=2\left((s-k)h-\sum_{j\ne i}q_j\right)
$$
stated for general special inputs of all ranks, including maximal moving parts. The first formula follows quickly by combining published Grothendieck polynomial identities, as shown in [BranchEuler](BranchEuler.md). A claim of first discovery would go beyond this evidence.

### Lines and incidence scrolls

For $k=2$ set $n=m+1$. A positive relaxed part $b_j$ asks a projective line in $\mathbb P^n$ to meet a $\mathbb P^{n-1-b_j}$. The parts sum to $2n-3$. A zero part can be omitted, leaving the same Grassmannian curve. Its Plücker degree is $h$, which is the degree of the ruled surface in the usual incidence scroll setting. The pencil sheet count is instead $q_i$.

* [W. G. Welchman, *Incidence scrolls*, Proc. Cambridge Philos. Soc. 29 (1933), 235–244](https://doi.org/10.1017/S0305004100011038). The available extract identifies the elliptic quintic given by five general planes in $\mathbb P^4$. Here $h=5$ and $g=1$. I could check only the publisher's extract.
* R. Cid-Muñoz and M. Pedreira give the dimension condition and Schubert degree in [*Classification of Incidence Scrolls (I)*, Proposition 2.4](https://arxiv.org/pdf/math/0005272v2#page=6). They treat prescribed low-dimensional base spaces in [*Another Classification of Incidence Scrolls*, Theorems 2.1, 2.2, 2.7](https://arxiv.org/pdf/math/0201193#page=4), including directrix degrees. In [*Classification of Incidence Scrolls (II)*, §2, Theorem 2.3](https://arxiv.org/pdf/math/0204166v1#page=8) they give nested sums for degree and genus by degenerating the base spaces. This is a prior general calculation for lines, in different coordinates.
* There is a numerical caution in [the 2002 preprint of part II, Proposition 2.1](https://arxiv.org/pdf/math/0204166v1#page=7). The displayed canonical class immediately above it gives $2g-2=(n-4)h$ for $2n-3$ conditions of size one. Thus $g=1+(n-4)h/2$. The printed genus there has a final $-1$, which would give $-1$ at $n=4$. The degree printed in the proposition also differs from the earlier degree in that section. The paper documents earlier work on the problem. Its printed base values do not serve as numerical checks.

### General Grassmannians

* [R. Hernández and I. Sols, *Connectedness of intersections of special Schubert varieties*, Manuscripta Math. 83 (1994), 215–222](https://doi.org/10.1007/BF02567610), [Theorem 1.1, text](https://www.academia.edu/34004526/Connectedness_of_intersections_of_special_Schubert_varieties), treats connectedness in positive expected dimension and irreducibility for general inputs. This applies to the relaxed intersection after omitting zero parts.
* [J. Levinson, *One-dimensional Schubert problems with respect to osculating flags*, §5, Lemmas 5.2–5.3](https://arxiv.org/pdf/1504.06542#page=27), uses the line and point classes in K-theory. [M. Monks Gillespie and J. Levinson, *Monodromy and K-theory of Schubert curves via generalized jeu de taquin*, §7.1, (10)](https://arxiv.org/pdf/1602.02375#page=29) computes arithmetic genera for curves from three osculating flags via an ordinary count and a K-theoretic count. These precedents concern different flag families. The special-input simplification in [BranchEuler](BranchEuler.md) uses [Buch, Theorem 8.1](https://arxiv.org/pdf/math/0004137#page=29) and [Yeliussizov, (6), pages 7–8](https://arxiv.org/pdf/1601.01581#page=7).

### Discriminants and multidegrees

[B. Sturmfels, *The Hurwitz Form of a Projective Variety*, Theorem 1.1](https://arxiv.org/pdf/1410.6703#page=1) gives the Plücker degree $2d+2g-2$ for complementary linear sections of an irreducible degree-$d$ projective variety, $d\ge2$, regular in codimension one, with sectional genus $g$.

The closest multiprojective comparison is [E. Pratt, L. Sodomaco and B. Sturmfels, *Multigraded Hurwitz forms*, v2 of 15 December 2026, Theorem 3.1](https://arxiv.org/pdf/2602.19563v2#page=9). Their [definition (8)](https://arxiv.org/pdf/2602.19563v2#page=4) imposes transversality on proper coordinate projections before taking the closure. Their upper bounds become equalities under a strict projection hypothesis in addition to transversality in codimension one and numerical assumptions. [Theorem 4.2](https://arxiv.org/pdf/2602.19563v2#page=15) writes a related expression in neighboring multidegrees for generic complete intersections of positive multidegrees. [Example 6.1](https://arxiv.org/pdf/2602.19563v2#page=23) explicitly recovers the discriminant for four lines in $\mathbb P^3$.

To compare the parameters, consider the variety $Z\subset\mathbb P(V)^s$ of tuples of points spanning vector dimension at most $k$. The full-rank locus is fibered over $\operatorname{Gr}(k,V)$ by spanning point configurations in $\mathbb P^{k-1}$. Hence $\operatorname{codim}Z=(s-k)m$. A product of projective spaces of dimensions $\alpha_j=m-a_j$ cuts out the marked Schubert problem. In the regime $d\ge2$ we have $m\ge2$. Even on the relaxed curve the marks must span $H$, since a smaller span of dimension $r$ would leave a family of containing planes of dimension $(k-r)m>1$. Recovery by span is regular at rank $k$. Thus their section of type $\alpha+e_i$ corresponds to the relaxed curve. Cutting its $j$th point by a hyperplane gives $q_j$, with zero for a stationary point factor.

Two obstructions prevent a blanket application of their degree theorem to this model.

* If $a_j=m$, then $\alpha_j=0$ and the singleton strict projection inequality (13) is impossible.
* Even without maximal parts, take $(k,m)=(2,3)$ and $a=(2,2,1,1)$, so $d=2$. On the divisor $p_1=p_2$ in the rank-two locus of $Z$, the tangent projection to the first pair has rank at most five. The first point has four tangent coordinates and the infinitesimal difference lies along their common carrier line. The first two imposed projective lines in $\mathbb P^4$ require six independent normal coordinates. Thus no transverse product of the specified type passes through such a tuple. This violates [Definition 3.3](https://arxiv.org/pdf/2602.19563v2#page=10) in codimension one.

These examples concern the hypotheses of the comparison theorem. The pencil count here is proved on the actual unmarked incidence. An equality between different global definitions of a discriminant locus is outside this review.
