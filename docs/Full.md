# Full wreath products in Grassmannian monodromy

**Theorem.** Over an algebraically closed field of characteristic zero, the geometric generic permutation group of a positive-degree Schubert problem on an ordinary Grassmannian with independent flags is an iterated full imprimitive wreath product of symmetric groups on subsets. The same holds for every finite nonempty generic subrepresentation problem with independent arrow matrices on an inward star.

More precisely, start with the one-point action. At each step take an action $Q_0$ on a finite set $I$ already obtained, and let $Y$ be the set of $j$-subsets of $[N]$, with $N\ge2$ and $1\le j\le N/2$. The next group and action are
$$
       S_N^I\rtimes Q_0,\qquad
       (i,A)\longmapsto(\pi i,\sigma_i A)
       \quad\text{on }I\times Y,
$$
where $\pi\in Q_0$ and each $\sigma_i\in S_N$ is chosen independently. The theorem concerns the permutation action up to relabeling. The [independent construction in Wreath, §1](Wreath.md) realizes every such action on an ordinary Grassmannian. Together these arguments address the Grassmannian assertion in [Sottile and Yahl, §6.2, journal Conjecture 12](https://doi.org/10.1016/j.exmath.2025.125731), [preprint Conjecture 18](https://arxiv.org/pdf/2108.07905v2#page=25). They concern independent generic flags.

**Proof status.** The [unrestricted Grassmannian classification in Lean](ClassificationLean.md) proves the stated result for the flag star. The extension in this note to arbitrary ambient inward-star dimensions is a written argument for review. It uses the [recursive reduction](Recursive.md) and the [comparison of inertia signs for different dimensions](RankTable.md). The new argument concerns the last possible obstruction in a complete nearest component. The [formal induction](RecursionLean.md) and [marked inertia proof](MixedLabels.md) give the recursive restriction in all ranks. The [mixed-rank guide](MixedRanks.md) records the verified sign transfer, rank divisor, derivative, joint support argument and full induction. [Marked comparisons](MarkedPrime.md) prove projective identities in pointed coordinates. The [frame law and tests](RankTests.md) and [specialization rules](../ThreeGlobal/ExchangeGaugeRules.lean) supply the inputs to [the geometric construction](../ThreeGlobal/ExchangeRankConstruction.lean). The [inverse direction](RealizationLean.md) is formalized independently. For the independent verification of the criterion for full symmetry see [Profiles](Profiles.md). For the consequences for arithmetic groups over arbitrary characteristic-zero constant fields see [RankTable](RankTable.md) and [Recursive, §8](Recursive.md). The permutation action can be read from the input via the [Littlewood–Richardson algorithm](Algorithm.md).

## 1. The remaining question

Use the [free-arrow model and notation of Primitive, §§1–2](Primitive.md). Over algebraically closed constants $k$ of characteristic zero, let $V$ be the generic representation of dimension $h+q$ and let $\Omega$ be the finite nonempty set of its subrepresentations of dimension $h$. Work over algebraically closed extensions when discussing geometric points. Put
$$
  \langle u,v\rangle=\sum_i u_i v_i-\sum_{e:i\to j}u_i v_j,\qquad
  Q(u)=\langle u,u\rangle.
$$
Here $\langle h,q\rangle=0$. We use the positive definiteness of $Q$ on the hyperplane of zero central coordinate. Write $R_p$ for the arrow space in dimension $p$, and $G_p$ for its group of changes of vertex bases.

All subobjects are subrepresentations, and all dimensions of representations are vertexwise dimension vectors unless we specify the central coordinate $0$. A balanced problem has Euler pairing zero between its prescribed and complementary dimensions.

For a pair $H,P\in\Omega$ let $d=h-\dim(H\cap P)$ be its displacement. Its central coordinate $\rho(H,P)=d_0$ determines the whole vector and one orbit of ordered pairs. In particular, for each realized $d$,
$$
        h-d\hookrightarrow h,\qquad d\hookrightarrow q,\qquad
        h-d\perp q-d .
$$
Here $p\hookrightarrow r$ means that a general representation of dimension $r$ admits a subobject of dimension $p$. Perpendicularity for two modules means vanishing of both Hom and $\operatorname{Ext}^1$ in the indicated direction. For dimensions it means this vanishing for independent general representatives.

We induct on $|\Omega|$, retaining the assertion that the bottom families of the wreath presentation are exactly the nearest components and their edges are the single exchanges of letters. For degree greater than one, let $b$ be the displacement of a nearest pair, and join all such pairs by edges. The reduction in [Recursive, §2](Recursive.md) gives two cases. In the noncomplete case a smaller-degree problem uses subsets of size one less in the same families of letters. We recall in §7 why full independence passes back to the original problem. In the complete case the components are cliques $C_i$, indexed by $i\in I$, of common size $m\ge2$. There is a smaller balanced problem over the same arrows whose points are precisely these cliques.

By [Recursive, §§5–6](Recursive.md), the group on $\Omega$ in the complete case is obtained from the group on $I$ by allowing one independent $S_m$ per class of an invariant partition $\mathcal B$ of $I$. Within a class the same permutation acts on the common labels in $[m]$. We must prove that all classes are singletons.

The proof uses a projective invariant of the arrows on an individual solution $H$. A branch divisor supplies an irreducible equation on the pair of arrow spaces for $H$ and $V/H$. Its coefficients in the second variable, taken up to common scale, give this invariant. In §3 we show that the invariants belonging to two ranks cannot both be determined by the other's kernel. The rest of the proof shows how a synchronization class of size greater than one would force either this mutual dependence or an equality of invariants on a nearest pair, which is the special case of the same obstruction with both ranks equal.

## 2. Rank loci and projective invariants

### 2.1. Two incidence facts

For representations $U,W$ let
$$
 \partial_{U,W}\colon
  \bigoplus_i\operatorname{Hom}(U_i,W_i)
   \longrightarrow
  \bigoplus_{e:i\to j}\operatorname{Hom}(U_i,W_j),
   \qquad f\longmapsto (W_e f_i-f_j U_e)_e.
$$
The kernel and cokernel compute quiver Hom and $\operatorname{Ext}^1$. Write $\Delta(U,W)$ for its determinant when square. Surjectivity descends on restricting the first argument to a subobject or projecting the second to a quotient, by the commutative square of the two differentials and surjectivity on arrow terms.

For $p\hookrightarrow r$, a general point of the single incidence with a subobject of dimension $p$ gives, in adapted bases, arrows of the form
$$
                   \begin{pmatrix}P_e & B_e\\0&L_e\end{pmatrix}
                   \qquad(\dim P=p,\ \dim L=r-p).
$$
The two diagonal blocks and all extension entries are independently general in this chart. In particular $\partial_{P,L}$ is surjective by generic smoothness. After adjoining changes of bases, the chart maps smoothly to $R_r$ **at every choice of extension entries over general diagonal blocks**. In fact the missing lower left blocks of the differential are supplied by $\partial_{P,L}$ up to sign.

We will also use the following criterion for applying genericity to an intrinsically defined subobject. Suppose a general $M\in R_r$ has some subobject $U$ of dimension $p$ for which
$$
                           \operatorname{Hom}(U,M/U)=0 .
$$
The single incidence is dominant with dimension excess $\langle p,r-p\rangle\ge0$. Hom vanishing at this actual point gives the opposite inequality. Thus the excess is zero, $U\perp M/U$, and the generic incidence is finite. Every point of its geometric generic fiber is general in the irreducible single incidence, since the complement of a dense open cannot dominate. In particular $U$ and $M/U$ are independently general up to bases. In all such uses, generality up to bases means that changes of bases are allowed in the chart and only invariant properties are asserted of the original modules.

### 2.2. The invariant of a rank

Consider the incidence of $H\in R_h$, $Z\in R_q$ and a morphism $f:H\to Z$ of vertex ranks $b$. For now take any nonzero rank vector for which the closure of the pair image is a hypersurface dominating each arrow space separately. Section 4 verifies this condition for every displacement of the pairs exchanged by a divisorial inertia generator.

The rank incidence is irreducible. Choose kernels, images and isomorphisms of the vertex quotients onto the images. In adapted bases both arrow families are block upper triangular with the common image block identified. All other permitted blocks are free. In particular the projection to $H$ with its kernel marked dominates the single incidence of an $(h-b)$-subobject. Its dimension excess over $R_h\times R_q$ is
$$
          \langle h,q\rangle-\langle h-b,q-b\rangle .
$$
Indeed the vertex choices of the rank matrices contribute $\sum_i b_i(h_i+q_i-b_i)$, and each arrow $i\to j$ imposes $h_i b_j+b_i q_j-b_i b_j$ independent equations.

Let $J_b(H,Z)$ be a reduced irreducible polynomial for the hypersurface. It involves both variables and is a semi-invariant separately under $G_h$ and $G_q$, since the locus is invariant. Regard it as a polynomial in the entries of $Z$. Its coefficient vector on $H$ has no common nonconstant factor by irreducibility. Its projective value
$$
                           \Phi_b(H)=[J_b(H,-)]
$$
is a nonconstant rational invariant of the isomorphism class of $H$. Constancy would factor the mixed polynomial into a product of polynomials in the separate variables.

For a projective invariant $\Phi$ we say it **depends only on the subobject** in the chart of §2.1 if its coordinate ratios at the generic point belong to the field of $P$ alone. Dependence only on the quotient means the analogous statement for $L$. The ratios are invariant under changes of bases of the indicated block.

**Differential of the rank invariant.** Fix a geometric generic $H$. If a subrepresentation $U\subset H$ is contained in the kernels of the general choices of rank $b$ on every geometric component, then
$$
                d\Phi_b(\dot H)=0
                \quad\text{whenever }\operatorname{im}\dot H_e\subset U_j
                \quad(e:i\to j).
$$
It suffices that $U$ lie in the general $(h-b)$-subobject on every geometric component of the subobject Grassmannian of $H$.

To see this, fix a rank-$b$ morphism $f$ with kernel containing $U$. It remains a morphism to the same $Z$ after any such arrow perturbation of $H$. Thus the derivative of $J_b$ in this direction vanishes at that $Z$. At the generic $H$, the image of the rank incidence is dense on every geometric component of $J_b(H,-)=0$. Indeed a dense constructible image contains a dense open, which stays dense on each component after taking the geometric generic fiber. The free-block description also gives density for the prescribed general choices of kernel. Equivalently, over the kernel Grassmannian the choices of image spaces, isomorphisms and remaining arrow blocks form locally trivial irreducible families. The polynomial $J_b(H,-)$ is squarefree over the geometric generic field, by irreducibility over $k(H)$ and characteristic zero. Hence it divides its indicated derivative as a polynomial in $Z$. The degree in $Z$ has not increased, so the multiplier is scalar. This is exactly the projective differential assertion.

## 3. Two rank invariants cannot both descend through the other's kernel

**Lemma.** Take two ranks $b,v$ satisfying the hypotheses of §2.2. The following two statements cannot hold together.

1. In the general chart with an $(h-v)$-subobject of $H$, the invariant $\Phi_b$ depends only on that subobject.
2. In the general chart with an $(h-b)$-subobject of $H$, the invariant $\Phi_v$ depends only on that subobject.

The ranks are allowed to coincide. We prove the lemma in this section.

### 3.1. Weights and stable factors

First consider either invariant, denoted by $\Phi$. Write $\mathbf p$ for its polynomial coefficient vector. All its coordinates have the same weight $\sigma$ under $G_h$, in the convention
$$
                  \mathbf p(gH)=
               \left(\prod_i\det(g_i)^{\sigma_i}\right)\mathbf p(H).
$$
Here $gH$ denotes the family of arrows after base change by $g$. We set $\sigma_i=0$ at unused vertices. Write $\sigma(M)$ for the value on the dimension vector of $M$.

A general $H$ is $\sigma$-semistable, in the convention
$$
                 \sigma(H)=0,\qquad \sigma(U)\ge0
                         \quad\text{for every }U\subset H .
$$
The equality follows from simultaneous scalar base change. For the inequality, scale the vertex spaces of $U$ by $t$ and leave chosen complements unchanged. The transformed arrows have a regular limit at zero. A polynomial coordinate nonzero at $H$ scales by $t^{\sigma(U)}$, giving the assertion.

Let $\mathcal C_\sigma$ be the full subcategory of $\sigma$-semistable representations, using the displayed conditions in every dimension. It is an abelian category of finite length, closed under extensions. In fact the image of a morphism between semistable objects has weight at least zero as a subobject and at most zero as a quotient. Thus its weight is zero, and kernels, images and cokernels are again semistable. Extension closure follows by intersecting a subobject with the first term of the extension and projecting to the last. Finite length follows from the bound on total dimension. Within a semistable object the subobjects in $\mathcal C_\sigma$ are precisely the subrepresentations of weight zero. We call the simple objects in this category $\sigma$-stable. The multiset of stable factors, up to isomorphism, is unique by Jordan–Hölder.

For general $H$ the multiset of dimensions of its stable factors is fixed. There are finitely many possible dimension sequences for a filtration, and existence of each type with stable factors is constructible. Indeed stability is open in weight-zero dimension by properness of the subobject incidences. For any such sequence occurring at the generic point, the flag incidence has an irreducible open with stable factors. In adapted frames the arrows are block upper triangular with independent general diagonal blocks. Thus the stable factors of a geometric generic $H$ are general up to bases, jointly and separately. One can take a generic flag over $H$ after enlarging the field, then use uniqueness of the multiset of isomorphism classes for every other flag with stable factors.

On such a flag chart the polynomial vector $\mathbf p$ has the same value as on the block diagonal representation. Scale the successive blocks by strictly decreasing integral powers of $t$ and let $t$ tend to zero. All the blocks have weight zero, so the value is unchanged. Hence the projective value is a rational function of the independent stable blocks, invariant under their separate base changes.

Define $D_\Phi$ to be the set of dimensions of stable factors on which this last function varies. More precisely, a block contributes its dimension when some coordinate ratio depends on its variables over the field of the other blocks. Since permuting the summands of a direct sum preserves the projective value, the test does not distinguish repeated occurrences of a dimension or depend on a possible reordering of the filtration. The set $D_\Phi$ is nonempty because $\Phi$ is nonconstant.

For a geometric generic $H$, every stable factor whose dimension lies in $D_\Phi$ has isomorphism class **not defined over $k$**. In other words, it is not isomorphic over the enlarged field to a representation with entries in the constant field. Indeed, if it were, the orbit closure of that constant representative would be defined over $k$ and contain the generic representation up to bases. The orbit would be dense open in that dimension. The projective function on the block diagonal representation would then be independent of this input.

Let $\mathcal N_\Phi$ be the full subcategory of $\mathcal C_\sigma$ consisting of the objects none of whose stable factors has dimension in $D_\Phi$. This is a Serre subcategory. Subobjects, quotients and extensions in $\mathcal C_\sigma$ preserve membership, by the description using stable factors.

### 3.2. The effect of dependence on a single block

In a general chart with $P\subset H$ and $L=H/P$, suppose $\Phi$ depends only on $P$. Then
$$
                    \sigma(P)=0,\qquad L\in\mathcal N_\Phi .
$$
If it depends only on $L$, then
$$
                    \sigma(P)=0,\qquad P\in\mathcal N_\Phi .
$$

First we prove the weight equality, common to both statements. Fix general diagonal blocks and view the entries of $\mathbf p$ as polynomials in the extension variables $B_e$ of §2.1. Since the projective ratios are independent of these variables, all entries are scalar multiples of one polynomial in them over the field of the diagonal blocks. A nonconstant such polynomial would give a common zero divisor dominating the diagonal parameters. Adjoin arbitrary changes of bases on $H$, which preserve the common zero locus by the weight identity. Over the open of general diagonal blocks the map to $R_h$ is smooth at every extension by §2.1. The common zero locus in $R_h$ has codimension at least two since the original coefficient vector is primitive. Its inverse image under this smooth map cannot contain a divisor. This contradiction proves that the polynomial entries themselves are independent of the extension variables. Scaling $P$ relative to its complement gives $\sigma(P)=0$.

Now refine $P$ and $L$ by stable filtrations. In the resulting flag charts their stable factors are independent general blocks, and the value on $H$ is the block diagonal value of §3.1. If it depends only on $P$, no factor of $L$ can have dimension in $D_\Phi$, and likewise with the two roles interchanged. These statements hold on every component at the geometric generic point of the subobject incidence over $H$. Indeed the conditions on stable dimensions are constructible and hold on a dense open in the irreducible incidence, which stays dense on every component of the geometric generic fiber.

### 3.3. A general subquotient with two direct summands

Assume the two dependencies in the lemma. Write $\Phi=\Phi_b$, $\Psi=\Phi_v$, with respective weights $\sigma,\tau$. In a geometric generic $H$ there is a smallest subobject $X$ in $\mathcal C_\sigma$ with $H/X\in\mathcal N_\Phi$. To see this, start with $H$ and observe that the intersection of two choices is again a choice. The new quotient embeds into the sum of the previous quotients in $\mathcal C_\sigma$. Thus a choice of smallest total dimension lies inside every other one. No nonzero quotient of $X$ in $\mathcal C_\sigma$ belongs to $\mathcal N_\Phi$, by minimality and extension closure. In particular
$$
                            \operatorname{Hom}(X,H/X)=0 .
$$
By §2.1, $X$ belongs to a finite generic subobject incidence. It is intrinsic, so transitivity on that finite set makes it the unique subobject of its dimension. The construction is preserved by automorphisms over the field of $H$ and by further algebraically closed extensions, since the defining stable-factor conditions are constructible.

Construct $Y$ using $\Psi$ and $\tau$ in exactly the same way. By §3.2 and the assumed dependencies, $X$ is contained in every general $(h-v)$-subobject, and $Y$ in every general $(h-b)$-subobject, on every geometric component. By §2.2 the differential of $\Phi$ kills every arrow change with image in $Y$ at the targets.

Pass to the chart with $Y\subset H$ marked. The preceding differential assertion holds at its generic point by finiteness and uniqueness. It covers all variations of the $Y$ block and of the extension entries. In characteristic zero a rational function of independent variables with vanishing derivatives in those variables is independent of them. Hence $\Phi$ depends only on $H/Y$ on this chart. By §3.2, $Y$ has $\sigma$-weight zero and belongs to $\mathcal N_\Phi$. By interchanging the two ranks, $X$ has $\tau$-weight zero and belongs to $\mathcal N_\Psi$.

Consequently $X,Y$ and both their quotients in $H$ belong to
$$
                         \mathcal C=\mathcal C_\sigma\cap\mathcal C_\tau .
$$
This intersection category is again abelian, of finite length and closed under extensions, since both categories compute kernels and cokernels in the ambient representation category. Within it $\mathcal N=\mathcal N_\Phi\cap\mathcal N_\Psi$ is a Serre subcategory.

Put $S=X+Y\subset H$. The quotient $H/S$ is in $\mathcal N$, being a quotient both of $H/X\in\mathcal N_\Phi$ and of $H/Y\in\mathcal N_\Psi$. The minimality properties exclude nonzero maps from $X$ or $Y$ to this quotient. Hence $\operatorname{Hom}(S,H/S)=0$, so $S$ is general in its dimension by §2.1.

Let $I$ be the largest subobject of $S$ in $\mathcal N$, obtained by taking sums. There is no nonzero subobject of $S/I$ in $\mathcal N$, by extension closure. Thus $\operatorname{Hom}(I,S/I)=0$, and applying §2.1 **inside the general $S$** shows that $S/I$ is general in its own dimension. This argument does not require a composite of two generic incidences to be generic.

Write $X',Y'$ for the images of $X,Y$ in $S/I$. Their intersection is in $\mathcal N$, since $X'\in\mathcal N_\Psi$ and $Y'\in\mathcal N_\Phi$. We have proved
$$
                              S/I=X'\oplus Y'.
$$
Both summands are nonzero. For example $X\ne0$ since $H$ has a stable factor of dimension in $D_\Phi$, and $X\subset I$ would put $X$ itself in $\mathcal N_\Phi$, contrary to minimality. Also $\operatorname{Hom}(X',Y')=0$, since any such map induces a map from $X$ to an object in $\mathcal N_\Phi$. The reverse Hom vanishes likewise. Applying §2.1 to each summand of the general $S/I$ gives
$$
                        X'\perp Y',\qquad Y'\perp X'
$$
for these actual modules.

### 3.4. The obstruction on a star

Every nonzero subobject of $X'$ in $\mathcal C$ has a $\sigma$-stable factor of dimension in $D_\Phi$. Otherwise it would belong to $\mathcal N$, ruled out in $S/I$. Likewise every nonzero subobject of $Y'$ in $\mathcal C$ has a $\tau$-stable factor of dimension in $D_\Psi$. In particular none of these subobjects can have isomorphism class defined over $k$. Indeed these factors are also stable factors of the original $H$, so §3.1 applies. A module defined over $k$ would have a stable filtration over $k$, with stability unchanged on extending algebraically closed fields by the subobject tests.

Pass from $X'$ to the nonzero proper image of an endomorphism whenever the current module is not Schur, meaning that its endomorphisms are not all scalar. Such an image exists by subtracting an eigenvalue from a nonscalar endomorphism of the total vertex space. Repeat until we have a nonzero Schur subobject $B$ in $\mathcal C$. Both perpendicularities to $Y'$ persist. For example if $M\perp Y'$, an endomorphism image of $M$ is a quotient for the Hom vanishing to $Y'$ and a subobject for the Ext vanishing to $Y'$. The reverse perpendicularity is dual. Next pass from $Y'$ to a Schur subobject $D$ in the same manner, obtaining
$$
                            B\perp D,\qquad D\perp B .
$$

Write $\beta,\delta$ for their dimensions. The codimension of a base-change orbit is the dimension of self-$\operatorname{Ext}^1$, by the two-term differential. Neither orbit can be open, since a nonempty open orbit contains a $k$-point by density. Both modules are Schur, so $Q(\beta),Q(\delta)\le0$. Their symmetric Euler pairing is zero. Both central coordinates are positive by positive definiteness on the zero-center hyperplane. Therefore $\delta_0\beta-\beta_0\delta$ has central coordinate zero and nonpositive square. It vanishes. Proportionality and orthogonality imply
$$
                            Q(\beta)=Q(\delta)=0 .
$$

Each module is now **generic up to bases over $k$**. In fact a Schur module of square zero has orbit of codimension one. If such an orbit lies in a proper invariant closed subset defined over $k$, it is dense open in an irreducible component of that subset. Since $k$ is algebraically closed, the components over $k$ remain irreducible after extension. Their $k$-points stay dense after extension, so the open orbit would contain a $k$-point. This is impossible here. Thus every invariant constructible condition over $k$ satisfied by $B$ or $D$ holds at the generic point of its respective dimension. Otherwise its closure would be such a proper invariant closed subset.

Finally a direct sum of any number of independent general representatives of dimension $\beta$ is general in the corresponding multiple dimension up to bases. Indeed the square matrix $\partial_{B,B}$ has kernel spanned by the identity and cokernel of dimension one. Perturb the second $B$ by an arrow vector outside its image. The first variation of the matrix applied to the identity gives precisely this vector. Thus the determinant has nonzero first derivative, so two independent general copies are perpendicular. In a direct sum of independent general copies all off-diagonal arrow variations are therefore available by infinitesimal base change, and all diagonal ones by varying the copies. This proves dominance of the direct-sum map with frames. The same argument works for $\delta$.

Take a common positive integral multiple of $\beta$ and $\delta$. A generic representative in this dimension is obtainable by both direct sums. Its $\sigma$-stable dimension multiset must contain a member of $D_\Phi$ by the copies of $B$, and must contain none by the copies of $D$, since $D\subset Y'$ in $\mathcal C$ and $Y'\in\mathcal N_\Phi$. The use of general representatives here is legitimate by constructibility of the multiset conditions and generality up to bases just proved. This contradiction proves the lemma.

## 4. The rank invariant of a branch divisor

Take a divisorial inertia generator for the original independent arrows. By [Recursive, §§3–4](Recursive.md), its nontrivial cycles are transpositions, all of one displacement $b$. Here $b$ need not be nearest. We work at a geometric generic point of the corresponding branch divisor in the full arrow space. In particular the map is finite there. Each exchanged pair specializes to a double point $H$ in the fiber. Put $Z=V/H$ and split the vertex spaces so the arrows of $V$ have the form
$$
                  M_e=\begin{pmatrix}H_e&B_e\\0&Z_e\end{pmatrix}.
$$
The tangent space of that fiber at $H$ is the kernel of $\partial_{H,Z}$, of dimension one. Take a nonzero generator $f$.

### 4.1. The rank of the tangent

The vertex ranks of $f$ are exactly $b$. We include the local argument, since a first derivative by itself could have smaller rank than the general difference of the two sheets.

In the diagonal graph chart of [Recursive, §3](Recursive.md), write $Y$ for the difference matrices of the two subspaces. After replacing the first diagonal arrows by $H'_e=H_e+B_eY_i$ on $e:i\to j$, the equations are
$$
                            Z_eY_i=Y_jH'_e.
$$
These are linear homogeneous equations in $Y$ over free diagonal and extension coordinates, with the zero section the diagonal. Work in charts over the constant field. The required open frame conditions at the geometric point are attainable over that field by density.

Localize the coefficient ring at the generic ramification divisor of the zero section. It is a discrete valuation ring. The linear presentation has just one nonunit Smith factor, a uniformizer $\pi$, by the length-one differential calculation for simple ramification in [Recursive, §3](Recursive.md). Thus each $Y_i$ has the form $s C_i$, with a single remaining variable $s$, matrices $C_i$ over that coefficient ring and the relation $\pi s=0$. On the nondiagonal branch $\pi=0$, and $s$ is a parameter there. In particular the ranks on that branch are exactly the ranks of the coefficient matrices modulo $\pi$. The first derivatives have those same ranks. By the two opposite sheet derivatives they are a nonzero scalar multiple of $f$, as claimed.

### 4.2. The generic rank divisor

The rank-$b$ incidence of §2.2 has dimension $\dim R_h+\dim R_q$, since $\langle h-b,q-b\rangle=0$. Its pair image has codimension at least one because every nonzero morphism can be scaled. At the indicated ramification point the Hom space has dimension one. Upper semicontinuity and the nonzero morphism give the same dimension generically on the rank incidence. Thus the generic fiber of the pair projection is a punctured line. The image closure has codimension one, and it dominates the two arrow spaces separately by $h-b\hookrightarrow h$, $b\hookrightarrow q$ and the free rank-incidence blocks. This gives $J_b$ and $\Phi_b$ as in §2.2.

The pair $H,Z$ above is generic on $J_b=0$, and the extension entries $B_e$ are generic over that pair. Indeed the ramification point lies over the generic point of a base divisor, so has codimension one in the smooth single incidence, which has the dimension of the arrow base. In the chart the pulled-back rank divisor is itself irreducible of codimension one, with the extension coordinates and vertex-subspace coordinates free. The ramification point lies on it by §4.1. In particular $H$ and $Z$ are individually general.

### 4.3. A derivative formula

Let $N$ be the common conormal of the branch from [Recursive, §§3–4](Recursive.md), viewed in the splitting at $H$ as reverse maps $N_e:Z_j\to H_i$ for $e:i\to j$. The trace pairing identifies these maps with a generator of the dual cokernel of $\partial_{H,Z}$. The derivative of $\Delta(H,Z)$ in the $H$ entries is, up to a nonzero common scalar,
$$
                        \sum_{e:i\to j}\operatorname{tr}
                                  (N_e f_j\,\dot H_e).
$$
Indeed the derivative of a determinant at corank one pairs the first variation on a kernel generator with a cokernel functional. This expression is nonzero for $\dot H_e=B_e f_i$. It is then the quadratic obstruction from [Recursive, §4](Recursive.md), nonzero because the double point has length two. Thus $\Delta$ has a simple zero on $J_b=0$, and the derivative formula applies up to scalar to $J_b$ there.

## 5. Specializing a comparison between two swaps

Suppose the same inertia generator exchanges two different pairs. The two distances between their endpoints, one from each swap, are distinct by [Recursive, §4](Recursive.md). Let $d$ denote the displacement of the shorter comparison. The two special double points $H,P$ have exactly this displacement by the constant-rank branch calculation there. Put
$$
       A=H\cap P,\qquad U=H/A,\qquad W=P/A\subset Z,\qquad
       D=V/(H+P),\qquad Z=V/H .
$$

### 5.1. Genericity of the marked blocks

The ordinary incidence of ordered pairs of displacement $d$ is smooth irreducible of the dimension of the arrow base, with four free diagonal blocks of dimensions $h-d,d,d,q-d$ in adapted frames. At the present special pair
$$
                             \operatorname{Hom}(A,D)\ne0 .
$$
Indeed the signed tangents agree after restriction to $A$ and projection to $D$. The resulting map is nonzero by the common nonzero restriction $E\to V/F$ in [Recursive, §4](Recursive.md), since $E\subset A$ and $H+P\subset F$. But $h-d\perp q-d$ generically. Hence our special pair lies on the proper divisor
$$
                                  \Delta(A,D)=0
$$
in the fixed-displacement incidence. It is generic on a component of this divisor, since it lies over the generic point of a base divisor and therefore has codimension at most one in that incidence. In adapted frames every other permitted arrow block is consequently free over $A,D$. In particular, over $A,D$ the two $d$ blocks and the two extensions by $A$ giving $H$ and $P$ are independent.

We also need $A,D$ individually general. Here a dimension count ensures that even positive-dimensional choices of marked subobjects are sufficiently general. Return to the **single-solution** chart of §4.2. Here the splitting at $H$ is chosen independently of $P$. In a frame adapted to both points some extension entries would already be constrained. Fix the $H,Z$ of that single-solution chart. The choices of $A\subset H$ and $W\subset Z$ belong to the respective subrepresentation Grassmannians
$$
                    \operatorname{Gr}_{h-d}(H),\qquad
                    \operatorname{Gr}_{d}(Z).
$$
Since $H,Z$ are individually general, these are smooth of pure dimensions $\langle h-d,d\rangle$ and $\langle d,q-d\rangle$ by the single incidence. Fixing $A,W$, a lift of $P$ uses vertex maps $Y_i:W_i\to U_i$ satisfying
$$
                  U_eY_i-Y_j W_e+\overline B_e|_{W_i}=0
                         \qquad(e:i\to j),
$$
where $\overline B_e$ is the projection of $B_e$ modulo $A_j$. These equations in $Y$ and the ambient extension entries $B$ are independent because the indicated entries of $B$ are free. The dimension of their solution space is the number of extension entries plus $Q(d)$. The two Grassmannian dimensions add to $-Q(d)$, by the two Euler equalities for $h,q$ and $h-d,q-d$.

The actual special pair has the generic extension entries over $H,Z$ by §4.2. Thus the marked choices cannot lie in a locus of smaller dimension in that product of Grassmannians, even after adjoining an algebraic closure of the $H,Z$ field. They are generic in a product of geometric components. It follows from the single incidences that $A$ and $D$ are individually general up to bases. For example a dense open condition on $H$ with $A$ marked holds generically on every geometric component over the generic $H$, hence at the point in question.

### 5.2. Specialization of equal invariant values

Let $L$ be a rational projective invariant of the arrows on a representation of dimension $h$. Suppose two generic sheets, one in each of the swaps, have equal $L$ values. They may be the **longer** comparison. Then $L$ depends only on $A$ in the general chart of $A\subset H$, and its values agree on every generic pair of displacement $d$.

Indeed the equality specializes to $L(H)=L(P)$, since the two double points are individually general so the projective values are defined there in local frames. The remaining variables of $H$ and $P$ are independent over $A,D$ by §5.1. Comparing coordinate ratios on the two sides therefore forces each ratio to be independent of the $d$ block and the extension by $A$. Since it is a function of $A$ and those variables alone and $A$ is general, this is the asserted rational dependence on the general pointed chart. The generic pair incidence then gives equality at every generic pair of that displacement.

We will also use the simpler observation that equality on one ordinary generic pair of any displacement $d$ gives dependence on the intersection block. This follows directly from the four free diagonal blocks and the independent extensions of the ordinary pair incidence.

### 5.3. Descent of the branch invariant

Suppose **either** of the two Grassmannians
$$
                    \operatorname{Gr}_{h-b}(H),\qquad
                    \operatorname{Gr}_{h-d}(H)
$$
is geometrically connected for general $H$. Then $\Phi_b$ depends only on $A$ in the general chart with an $(h-d)$-subobject marked.

To prove this, pull back $J_b(H,Z)$ to that chart, leaving $Z$ free. Over the generic $H$ the pullback locus is the product of the fiber of the rank divisor and that of the marked subobject incidence. Both fibers are integral over the field of the generic $H$ by irreducibility and dominance of the total spaces. The product is integral if either fiber is geometrically integral. Geometric connectedness of the smooth $(h-d)$-subobject Grassmannian suffices for the second fiber. The analogous hypothesis in dimension $h-b$ suffices for the first, since the rank incidence over this Grassmannian has irreducible fibers given by the free blocks of §2.2, locally trivial in adapted frames, and has dense image on the rank divisor. Geometric reducedness holds in characteristic zero.

Explicitly, let $K=k(R_h)$, let $X/K$ be the generic $(h-d)$-subobject variety and let $Y/K$ be the hypersurface in the $Z$ variables. Integrality of $X\times_K Y$ implies that $J_b$ is irreducible in $K(X)[Z]$ up to scalar. This is the field needed for the derivative argument. Adjoining adapted frames adds only free parameters. The special point with $A$ marked is generic on this pullback by §4.2 and the dimension argument of §5.1. At that point every $N_e$ has image in $A_i$ for $e:i\to j$, by the common conormal equations at the two ramified solutions. Thus the formula of §4.3 gives vanishing of the derivatives of $J_b$ in all arrow changes of $H$ killing $A$ at the source. These include every entry of the $d$ block and of the extension block in the pointed chart.

Consequently each of these derivatives, as a polynomial in $Z$ over that function field, is divisible by $J_b$. Since the degree in $Z$ has not increased, the multiplier is scalar. The projective coordinate ratios of $\Phi_b$ have zero derivatives in all the indicated variables, so they depend only on $A$ by characteristic zero. This proves the descent.

**Why connectedness matters.** Consider the four $4$-planes in $8$-space from [Primitive, §6](Primitive.md), with one step on each arm and $\gamma=(2;1,1,1,1)$. Here $h=q=2\gamma$. On an open, normalize a $2\gamma$ module to the two coordinate planes and the graphs of the identity and a $2\times2$ matrix $X$. The corresponding morphism to a second module is an intertwiner $YP=PX$. Rank $\gamma$ requires a common eigenvalue. On marking one of the two $\gamma$-subobjects of the first module, both eigenvalues $\lambda,\mu$ become rational. The common-eigenvalue locus splits into the two components $\chi_Y(\lambda)=0$ and $\chi_Y(\mu)=0$. Both subobject varieties in the connectedness test for $b=d=\gamma$ are disconnected. This noncomplete component never calls for that application of the test below. The example forbids an unconditional appeal to transitivity after marking.

All the assertions through this section apply on dualizing the incidence and reversing the arrows. In fact $H$ is replaced by $(V/H)^*$ and $Z$ by $H^*$. The displacements are unchanged by the dimension formula for annihilators, and the ordering of comparisons is identical. The branch statements for the reversed incidence are transported from the original one by this isomorphism. In particular the nonzero map on $A\to D$ gives the dual map on $D^*\to A^*$, and the conormal equations transpose. The quadratic form is independent of the orientation.

## 6. Complete nearest components

Assume now that the nearest components are cliques of size $m\ge2$ and write $b$ for the nearest displacement. By [Recursive, §§5–6](Recursive.md) there is a divisorial inertia generator interchanging a pair inside one clique. All such generators have displacement $b$, and the stabilizer of each clique induces $S_m$. In particular §4 gives the rank invariant $\Phi_b$.

### 6.1. A connected Grassmannian and separation in a clique

At a generic marked solution $H$, put $Z=V/H$. Send each nearest neighbor $P$ of $H$ to the two geometric components containing $H\cap P$ and $(H+P)/H$ in
$$
                  \operatorname{Gr}_{h-b}(H),\qquad
                  \operatorname{Gr}_b(Z).
$$
This is an equivariant map onto the **product** of the component sets. Indeed, over the field with $H$ marked, the two arrow families $H,Z$ are independent in adapted frames, and the remaining variables are free. The product of their two single incidences is irreducible over the algebraically closed constants. The geometric generic components of its fiber are precisely the products of components of these smooth Grassmannians. Hence they are conjugate under the absolute Galois group of the marked field. The image of the neighbor map is nonempty and invariant under that group, proving surjectivity.

The action on the neighbors is the natural action of $S_{m-1}$, primitive when $m>2$ and a singleton otherwise. Both component sets cannot have size greater than one. Otherwise the fibers of the map to the first set would give a nontrivial proper invariant partition. Thus after dualizing if necessary we have
$$
                         \operatorname{Gr}_{h-b}(H)
                    \quad\text{geometrically connected}.
$$
Use this orientation for all the rank invariants below. This one connected Grassmannian suffices in §5.3 both when $b$ is the rank of a branch and when it is the shorter comparison for a different branch.

The invariant $\Phi_b$ separates all distinct members of any clique. Equality at any nearest pair would make $\Phi_b$ depend only on the $(h-b)$-intersection block by §5.2. This contradicts §3 with both ranks equal to $b$.

### 6.2. Matching labels within a synchronization class

Suppose some class of $\mathcal B$ contains two different clique indices $i,j$. Use the common labels $x\in[m]$ in that class from [Recursive, §6](Recursive.md), and write $H_{i,x}$ for the corresponding solution. Each transposition of labels is realized by one inertia generator of displacement $b$ acting simultaneously throughout the class. Label permutations in different classes are independent.

The distances between the two cliques have two values, for equal and unequal labels. The smaller value is a shorter comparison of two swaps of a $b$ generator, by taking the same label transposition at $i$ and $j$. By §§5.3 and 6.1, $\Phi_b$ therefore depends only on the intersection block of that shorter comparison and takes equal values at both ends of every pair with that displacement.

If $m\ge3$, the shorter comparison must be the equal-label one. Otherwise two distinct labels at $i$ would have the same $\Phi_b$ value as a third label at $j$, contradicting separation in the first clique. If $m=2$, the common labeling was chosen by the simultaneous inertia signs to make equal labels the shorter comparison. Hence in all cases
$$
                          \Phi_b(H_{i,x})=\Phi_b(H_{j,x}).
$$

### 6.3. No generator moves one clique to another in its class

Suppose some inertia generator sends clique $i$ to a different clique $j$ of the same class. If it sends a label $x$ to a different label, choose $y\ne x$ whose image is $x$. Then $H_{i,x}$ and $H_{j,x}$ belong to two different swaps and have equal $\Phi_b$ values by §6.2. The shorter comparison of those swaps is $b$, since their endpoints in $i$ have that displacement and every cross-clique pair is farther. By §5.2 this forces equality of $\Phi_b$ on a nearest pair, contrary to §6.1.

Thus the generator preserves the labels in moving from $i$ to $j$. Write $v$ for its displacement. It is the matching displacement between those cliques, so §6.2 shows that $\Phi_b$ depends only on the $(h-v)$-intersection block. Conversely, by choosing two labels in $i$ we see that $b$ is a shorter comparison for the generator of displacement $v$. By §§5.3 and 6.1, $\Phi_v$ depends only on the $(h-b)$-intersection block. This contradicts the lemma of §3. We have proved that an inertia generator can never move a clique to a distinct clique of its own class.

### 6.4. The possible class of complementary children

The action on the clique indices $I$ is that of the smaller balanced component problem over the same arrows. By induction it is an iterated full wreath action. We use the presentation in which its bottom families are the nearest components of that problem, with adjacency given by single exchanges of letters on $j$-subsets of $[N]$. This property is retained in the induction, as explained in §7. The case of one index needs no argument.

We recall two consequences about the bottom families.

* Every invariant equivalence relating points in different bottom families contains the whole of each family it meets. Indeed the independent transitive factor in one such family fixes a point in the other and so preserves its equivalence class. Within a family the only possible proper nontrivial equivalence consists of complementary pairs for $2j=N$, by the subset stabilizer argument of [Recursive, §7](Recursive.md).
* At any bottom family there are projected inertia generators realizing each letter transposition. For a transposition $(u\,w)$, subsets containing $u$ but not $w$ have one sign, and those containing $w$ but not $u$ have the opposite sign, up to common reversal. Upon lifting the inertia to the original problem, every point of a moved clique has the sign of its index.

For the second assertion see [RankTable, §§3.1–3.2](RankTable.md). Here are the details needed for this full wreath induction. A generator moving a point between bottom families moves every moved point between families, by the common orbit of the swaps. In particular it fixes pointwise every family it preserves. In the full wreath group the product of the signs of the bottom letter permutations is a nontrivial character. An involution exchanging families and acting trivially on fixed ones gives positive product, since inverse transports cancel. Apply the affine branch principle in [Recursive, §3](Recursive.md) to the quadratic extension defined by the product of the signs **on the letters**. Some divisorial inertia has negative character value. Its generator must act within bottom families.

At a family where such a generator acts nontrivially its letter permutation is a single transposition. For $j=1$ two transpositions would have equal cross comparisons. For $j\ge2$ suppose there are $t\ge2$ transpositions and $f$ fixed letters. A moved subset has exchange size $r$ if it takes one letter each from $r$ transposed pairs and uses only whole pairs and fixed letters otherwise. If $f>0$, both $r=1,2$ occur. Indeed every integer through $2(t-r)+f$ is obtainable as the remaining size, and $j-r$ is within range since $j\le N/2$. For $f=0$ and odd $j\ge3$ take $r=1,3$, and for $f=0$ and even $j\ge4$ take $r=2,4$. Distinct exchange sizes contradict the common orbit of the swaps. For $f=0$, $j=2$ use two transpositions $(12),(34)$. The swaps on the four subsets taking one letter from each have adjacent comparisons on both sides, again impossible. This proves the assertion about a single transposition. Conjugation gives all required transpositions in every family.

For $(u\,w)$, compare two subsets containing $u$ but not $w$ whose other $j-1$ letters differ by one exchange. They are adjacent while replacing $u$ by $w$ in one of them gives a nonadjacent comparison. The strict comparison of [Recursive, §4](Recursive.md) forces agreement of their signs. Connectivity on the $(j-1)$-subsets of the remaining letters proves the stated orientation, with the assertion immediate for $j=1$.

Each such generator lifts at the same divisor. The splitting field of the component problem lies in the original splitting field, and after passage to the completed strict trait each nontrivial ramification uses the same square root of the parameter. The sign transfer is precisely [RankTable, §§3.1–3.2](RankTable.md), applied to the incident point and its component representative. In the notation of [Recursive, §§2 and 5.1](Recursive.md), for the zero transform we have $\dim(H\cap T_H)=h-x$, $\dim T_H=h-x+y$ and $b=x+y$. At the center the intersection of $H$ with its representative $T_H$ has strictly larger dimension than the intersection with the opposite representative $T_P$. Indeed the latter is at most $\dim(H\cap P)_0+y_0$ for a point $P$ in the opposite clique, and $\rho(H,P)>x_0+y_0$. For the nonzero transform, first transfer signs along the bijective nearest transform as in [RankTable, §3.2](RankTable.md). The transformed point then contains its clique's common intersection or lies in its clique's common sum, according to the construction of the representative. This containment fails for the opposite representative. In both cases the larger mixed intersection identifies agreeing signs by the mixed comparison theorem. These assertions concern the original inward-star problems and are unchanged if §6.1 uses dual representations to evaluate the projective invariants.

Now a synchronization class containing a whole bottom family would allow a generator to move a clique to another one of the same class, contradicting §6.3. Thus the only possible nonsingleton class consists of complementary children $T,T^c$ of a family with $N=2j$ and $j\ge2$.

Choose $u\in T$, $w\notin T$ and lift a projected bottom transposition $(u\,w)$ at this family. Take equal labels over $T$ and $T^c$. By §6.2 the two points have equal $\Phi_b$ values. They are in distinct swaps since $j\ge2$, and have opposite signs by the preceding comparison. Thus the shorter comparison of their swaps is between a point over $T$ and one over $(u\,w)T^c$. These indices are distinct and are not complementary, so they belong to different synchronization classes. The specialization rule of §5.2 gives equal $\Phi_b$ values on every pair of that shorter displacement. But the label permutations of those two classes are independent. Every label pair between these very cliques has that displacement. This contradicts separation inside a clique.

All classes of $\mathcal B$ are therefore singletons. This proves the full wreath assertion in the complete case, with these nearest cliques as the bottom families and $j=1$.

## 7. Closing the degree induction

The one-point case is immediate. For noncomplete nearest components, use [Recursive, §7](Recursive.md) and its notation. The nearest transform is a bijection preserving the nearest graph. Each component is a Johnson graph on the $l$-subsets of $N=l+u$ letters, where $2\le l\le u$. The intersection or sum problem replaces these by the $(l-1)$-subsets of the same component-indexed letter sets, of total degree
$$
                           |\Omega|\,\frac{l}{u+1}<|\Omega| .
$$
Both actions are faithful on the same permutation group since the subset actions are faithful on the letters. The smaller-degree action has an invariant partition by these families. Each class stabilizer acts there as $S_N$ on $(l-1)$-subsets. This action is primitive of degree at least four since $2(l-1)<N$.

By induction the smaller action is a full wreath action. The indicated partition must be its bottom partition. In fact a part meeting different bottom families contains every family it meets by independent transitivity. If it contained several it would have a nontrivial invariant partition under its own stabilizer. If instead it were strictly inside a bottom family, it could have size at most two by the subset stabilizer argument. Both alternatives are excluded.

Consequently the smaller action allows the full independent local permutations on the $(l-1)$-subsets in every component. On the actual letters these are precisely the independent $S_N$ actions, by the faithful subset action. Transport one chosen letter labeling to the other families using lifts acting by identity transport in the bottom coordinates of the smaller wreath action. Such lifts exist by the full wreath presentation, and they transport actual letter sets by the geometric construction. Agreement on the $(l-1)$-subsets implies agreement on letters. Replacing those subsets by $l$-subsets now gives exactly the full wreath action on the original solutions, retaining every higher level. Its bottom families are the original nearest components with adjacency given by single exchanges, as required in §6.4.

This completes the induction. In particular the invariant partitions form a chain by [Recursive, §8](Recursive.md). The passage from the independent-arrow model to the ordinary Grassmannian preserves the full permutation action by [Primitive, §1](Primitive.md).
