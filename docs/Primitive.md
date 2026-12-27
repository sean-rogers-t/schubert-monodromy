# Primitive monodromy of ordinary Grassmannian Schubert problems

*The [Lean proof and audit](Exchange.md) cover the canonical transformation and the primitive classification, including the converse for a given action and the unique parameters. This note gives the underlying geometric argument. Some intermediate proofs in Lean take a different route.*

## The classification for primitive actions

Let $K$ be an algebraically closed field of characteristic zero. Give an ordinary Grassmannian $\mathrm{Gr}(k,k+m)$ a list of partitions $\lambda^i$ contained in the $k\times m$ rectangle with total size $km$. Take independent full flags. Suppose the geometric generic problem has positive degree $d$. Write $G\leq S_d$ for its Galois permutation group.

**Theorem.** If the action is primitive and $d>1$, it is permutation-isomorphic to the symmetric group on $N$ letters acting on the $r$-element subsets. We can take $1\le r\le N/2$. When $r>1$ we have $2r<N$. Conversely the nonmiddle subset actions occur and are primitive. In degree two the action is the ordinary symmetric action.

Here primitivity means there is no invariant partition other than singletons and the indiscrete partition. The number of orbits on ordered pairs is $r+1$, so the [integer classification](../ThreeGlobal/ProfileRank.lean) gives $r$ directly. Then $\binom Nr=d$ determines $N$. Degree one may be handled separately.

The [invariant partition test](Blocks.md) decides the primitivity hypothesis directly from the partitions. The broader description by iterated wreath products is treated separately in [Recursive](Recursive.md) and [Full](Full.md). The proof below addresses primitive actions. The [survey of Sottile and Yahl, §6.2](https://doi.org/10.1016/j.exmath.2025.125731) gives the inverse problem and the proposed classification, also [preprint, Conjecture 18](https://arxiv.org/pdf/2108.07905v2#page=25). The subset examples go back to the eigenline construction discussed by [Vakil, §§3.13–3.14](https://annals.math.princeton.edu/wp-content/uploads/annals-v164-n2-p03.pdf#page=19). The primitive argument avoids the more delicate ramification comparisons for imprimitive groups.

## 1. Pass to free arrows

Use the inward star quiver with central vector space of dimension $k+m$ and one arm per flag. The vertices on arm $i$ can be taken at dimensions $m+j-\lambda^i_j$ for $1\le j\le k$, with arrows toward the center. Prescribe subrepresentation dimensions $k$ at the center and $j$ at these vertices. Each arrow matrix is independent. The Euler pairing is
$$
  \langle u,v\rangle=\sum_i u_i v_i-\sum_{e:i\to j}u_i v_j,
  \qquad Q(u)=\langle u,u\rangle.
$$
Write $h$ for the prescribed dimension, $q$ for the complementary dimension, and $n=h+q$ for the ambient dimension vector. Summing by parts along each arm gives $\langle h,q\rangle=km-\sum_{i,j}\lambda^i_j=0$.

On the open of injective arrows, the composites identify the arm spaces with subspaces of the center. A solution $H$ has exactly the prescribed dimensions at each mark. For fixed $H$, an earlier jump than prescribed places the flag in a cell of strictly greater codimension. The sum of the prescribed codimensions already equals the dimension of the Grassmannian, excluding all such excesses for generic flags. Thus there is a unique subrepresentation over each solution plane. The choices of bases of the marked spaces give a product of general linear groups over the generic partial flags. Filling in the unmarked spaces gives products of rational flag varieties over the same field. These extensions of function fields are purely transcendental and preserve the entire permutation action. Equivalently one can include all steps, as in the Lean development.

After this passage we allow **any** nonnegative dimension vectors on the same inward star, with independent arrows, zero Euler pairing and nonempty generic fiber. The new problems arising below need no relation to complete flags. The central vertex is denoted by $0$.

## 2. Facts about generic representations

Write $u\hookrightarrow v$ if a general representation of dimension $v$ has a subrepresentation of dimension $u$. Write $U\perp W$ for simultaneous vanishing of $\mathrm{Hom}_Q(U,W)$ and $\mathrm{Ext}^1_Q(U,W)$, and $u\perp w$ if this holds for independent general representations of those dimensions. The linear map
$$
 \partial_{U,W}\colon
 \bigoplus_i \mathrm{Hom}(U_i,W_i)\longrightarrow
 \bigoplus_{e:i\to j}\mathrm{Hom}(U_i,W_j),\quad
 (f_i)\longmapsto (W_e f_i-f_j U_e)
$$
has kernel and cokernel these two spaces, respectively. The cokernel description follows by writing an extension in upper triangular arrow matrices and varying the splittings at the vertices.

Here are the precise uses of genericity.

* The incidence of a subrepresentation of dimension $u$ in a representation of dimension $u+w$ is a vector bundle over a product of Grassmannians. It is smooth and irreducible. Its dimension minus that of the representation space is $\langle u,w\rangle$, by counting the forbidden blocks. The projection is projective. If $u\hookrightarrow u+w$, this difference is nonnegative. At a general incidence point the differential of the projection is surjective by generic smoothness. Equivalently $\partial_{U,W}$ is surjective. In bases adapted to the subspaces the two diagonal representations $U,W$ are independent general representatives and the extension blocks are arbitrary. This gives surjectivity for general independent $U,W$. Compare [Derksen, Schofield and Weyman, §2 and Proposition 13](https://arxiv.org/pdf/math/0507393).
* If the generic set of subrepresentations is finite and nonempty, the Euler value is zero and $u\perp w$. Conversely, dominance and Euler value zero imply generic finiteness. The generic fiber is then finite étale and transitive. A dense open condition on the incidence, invariant under changes of adapted bases, holds at **every** geometric generic solution, since the complement cannot dominate. If the projection has positive-dimensional fibers, this last conclusion does not follow. We only take a generic incidence point when such a fiber occurs.
* Surjectivity of $\partial_{U,W}$ descends to $\partial_{I,W/C}$ for any subobjects $I\subset U$ and $C\subset W$. Both terms map by restriction and projection. They commute with the differentials and the arrow-space map is onto by elementary linear algebra. Hence $\langle\dim I,\dim W/C\rangle\ge0$, and equality means perpendicularity.
* For each dimension vector there are only finitely many possible subobject dimension vectors. Existence is closed by projectivity. Their list is therefore constant at a general representation and is unchanged after extension of algebraically closed fields. Use freely varying adapted bases for the independent diagonal coordinates. Only conditions invariant under coordinate changes are then asserted in arbitrary bases.

### The rank of an ordered pair

For any ordered pair $H,P$ of solutions of dimension $h$, set
$$
 b=h-\dim(H\cap P),\qquad a=h-b,\qquad c=q-b.
$$
All dimensions here are taken vertex by vertex. Call $b$ the displacement. Its central coordinate $\rho(H,P)=b_0$ will be the distance on the set of solutions. We use the following facts.

1. $a\hookrightarrow h$, $b\hookrightarrow q$, and $\langle a,c\rangle=0$.
2. Every realized $b$ specifies one orbit of ordered pairs. In the corresponding incidence the representations on $H\cap P$, $H/(H\cap P)$, $P/(H\cap P)$ and $V/(H+P)$ are independently general in adapted bases.
3. Two realized displacement vectors with the same central value are equal, and distinct central values differ by at least two.

For (1) and (2), at each vertex take coordinates in four blocks of dimensions $a,b,b,c$ for the intersection, the two exclusive parts and the exterior. The locus of pairs at given dimensions is homogeneous of dimension $2h_i q_i-a_i c_i$. The two arrow restrictions impose $2h_iq_j-a_i c_j$ independent linear equations on arrow $i\to j$, since the forbidden blocks overlap exactly on the maps from the intersection to the exterior. The pair space is a smooth irreducible vector bundle over the product of the homogeneous loci, with the asserted free diagonal blocks. The same calculation appears in [Fei, Lemma 2.4](https://arxiv.org/pdf/1405.6468#page=6), in a discussion focused on a proper image. A realized stratum dominates with finite generic fiber, so its excess $-\langle a,c\rangle$ is zero. Its irreducible finite generic fiber over the rational function field gives one Galois orbit. Intersection in $H$ and projection to $V/H$ give the two inclusions by the single-incidence argument.

For (3), put two pairs over the same first solution using transitivity. If the displacements are $b,d$, restrict the differential for $(H,V/H)$ to $H\cap P$ from the first pair and project to the exterior of the other. Thus $\langle h-b,q-d\rangle\ge0$, and likewise in the other order. Subtracting gives
$$
 Q(b-d)=-\langle h-b,q-d\rangle-\langle h-d,q-b\rangle\le0.
$$
For any integer vector $z$ with central value $\ell$ and $s$ arms, twice $Q(z)$ is
$$
 (2-s)\ell^2+\sum_{\text{arms}}\sum_{\text{steps}}(\Delta z)^2,
$$
where each sequence starts at zero and ends at the center. For $\ell=0$ nonpositivity forces $z=0$. For $|\ell|=1$ each arm contributes at least one, which is impossible. The diagonal is included in this comparison. This explains why the center remains faithful even after changing the prescribed dimensions. See the [direct formal proof](../ThreeGlobal/ProfileCentral.lean) on the full flag quiver.

## 3. Reducing one displacement

Fix a realized displacement $b$. The aim is to change the solution problem equivariantly so that this displacement has Euler square zero. Fix one generic solution $H\subset V$, and put $Z=V/H$. We have $H\perp Z$.

**Canonical lower and upper subspaces.** Let $H_*$ be the largest subobject $I$ of $H$ satisfying $\langle\dim I,c\rangle=0$. Such a largest object exists. Fix a dimension-$b$ subobject of $Z$ and project modulo it. The pairing is nonnegative on all subobjects of $H$, so by additivity the zero locus is closed under sums and intersections. Take a sum of maximal total dimension. Every dimension-$a$ subobject lies in $H_*$. Write $\alpha=\dim H_*$.

Let $Y$ be the smallest subobject $C$ of $Z$ satisfying both
$$
 \langle a,q-\dim C\rangle=\langle\alpha,q-\dim C\rangle=0.
$$
Use a dimension-$a$ subobject of $H$ and $H_*$ to see that both values are nonnegative for every $C$. The same lattice argument applies. Every dimension-$b$ subobject contains $Y$. Let $H^+$ be its inverse image in $V$. Set
$$
 x=h-\alpha,\qquad y=\dim Y,\qquad B=\alpha-a=b-x,\qquad W=b-y .
$$
The extremal dimensions and subobjects are canonical and invariant under isomorphisms. Each is unique at its dimension, since every subobject of that dimension passes the same numerical test. Thus
$$
 \langle\alpha,x\rangle=\langle y,W+c\rangle=0.
$$

**Inside a general representation of dimension $b$.** At a general incidence $A\subset H$ of dimension $a$, the quotient $U=H/A$ is general of dimension $b$. In $U$, the subobject $H_*/A$ is the largest subobject pairing to zero against $c$, by taking preimages in $H$. It has dimension $B$. At a general incidence of a dimension-$b$ subobject of $Z$, the subobject $Y$ is intrinsically the smallest subobject for which the quotient pairs to zero against both $a$ and $\alpha$. Indeed the remaining dimension $c$ pairs to zero against both. Thus these two constructions coexist on a general $b$-representation. They are unique in dimensions $B,y$ and apply to both exclusive parts of every generic pair by (2).

The two summands in
$$
 0=\langle\alpha,x\rangle=\langle a,x\rangle+\langle B,x\rangle
$$
are nonnegative. For the first, $a\hookrightarrow h$ gives generic surjectivity for $(a,b)$, and a general $b$-representation has a general quotient of dimension $x$ by the canonical $B$-subobject. The second follows from $B\hookrightarrow b$. Likewise both summands in $\langle y,W\rangle+\langle y,c\rangle=0$ are nonnegative using $y\hookrightarrow b$ and $b\hookrightarrow q$. They all vanish. In particular the canonical $y$-subobject lies inside the canonical $B$-subobject by maximality and $\langle y,c\rangle=0$.

Put $\beta=B-y$. In the resulting filtration of a general $b$-representation the successive dimensions are $y,\beta,x$. The canonical subobject of dimension $B$ and quotient of dimension $W$ are general. Therefore $y\hookrightarrow B$ and $\beta\hookrightarrow W$, giving $\langle y,\beta\rangle,\langle\beta,x\rangle\ge0$. Also $\langle y,x\rangle\ge0$ by restricting the surjective differential for $(B,x)$ to the canonical $y$-subobject. Its generality and independence of the $x$-quotient follow by the two successive single incidences. Since $\langle y,W\rangle=\langle B,x\rangle=0$, all three vanish. We get $y\perp x$. Now $a,\alpha$ pair to zero with $W$ by subtraction of the two defining equalities. Hence $0=\langle B,W\rangle=Q(\beta)$. The full table is
$$
 \begin{array}{c|ccc}
 \langle\, ,\,\rangle &\beta&x&c\\\hline
 a&0&0&0\\
 y&0&0&0\\
 \beta&0&0&0
 \end{array}
$$

**Changing the solution.** The extension
$$
 0\longrightarrow H/H_*\longrightarrow H^+/H_*\longrightarrow Y\longrightarrow 0
$$
has independently general end terms of dimensions $x,y$. It splits uniquely by $y\perp x$. Define $T_H$ to be the inverse image of the unique complementary copy of $Y$. Then $H\cap T_H=H_*$ and $H+T_H=H^+$. The dimension of $T_H$ and its complement are
$$
 t=a+2y+\beta,\qquad n-t=2x+\beta+c.
$$
The table gives $\langle t,n-t\rangle=0$. Existence at the generic point gives a dominant finite generic problem of dimension $t$. The equivariant map $H\mapsto T_H$ is onto by transitivity of that problem.

For a pair $H,P$ of displacement $b$, set $A=H\cap P$. Modulo $A$ inside $H+P$ the ambient space splits as $H/A\oplus P/A$. In the two summands use $B_H,Y_H$ and $B_P,Y_P$ to denote the canonical subobjects of dimensions $B,y$. We have $H_*/A=B_H$ and $H^+/H=Y_P$, and the exchanged identities. In particular $P\cap H^+$ maps onto $H^+/H$ with kernel $A\subset H_*$. Uniqueness gives $T_H=H_*+(P\cap H^+)$, and likewise for $P$. Thus, modulo $A$, the two transformed solutions are
$$
 B_H\oplus Y_P,\qquad Y_H\oplus B_P.
$$
Their displacement is exactly $\beta$.

For any other pair of solutions with displacement $d$ and transformed displacement $d'$, one has the componentwise inequality
$$
 d\le x+y+d'.
$$
In fact $H\cap T_H$ has codimension $y$ in $T_H$. Intersecting the two transformed solutions and imposing both such cuts leaves dimension at least $t-d'-2y$ inside the original intersection.

## 4. Apply the transform to nearest neighbors

Join solutions at the least positive central distance $b_0$. This defines a $G$-invariant graph. Under primitivity it is connected, since its connected components form a system of blocks. If the graph is complete then (3) and double transitivity give full symmetry by the [general-flag theorem](../ThreeGlobal.lean). Suppose it is not complete.

If $\beta_0=0$ then $\beta=0$ by the sum of squares. The transform is constant on each component. The inequality just proved forces all distinct vertices of a component to have distance $b_0$, contradicting connectedness and noncompleteness. Thus $\beta_0>0$. Nearest edges become edges of distance $\beta_0$. All more distant pairs remain strictly more distant by the same inequality. We have an equivariant bijection to a new balanced problem with the very same nearest-neighbor graph. From here on write $L$ for a transformed solution and $t$ for its dimension.

## 5. The labels exchanged by a nearest edge

**The rectangle of neighbors.** For fixed $L$, let $\mathcal I_L$ be all dimension-$(t-\beta)$ subrepresentations of $L$. Let $\mathcal J_L$ be all dimension-$\beta$ subrepresentations of $V/L$. They are nonempty since there is an edge at $L$. They are finite since the two Euler values $\langle t-\beta,\beta\rangle$ and $\langle\beta,n-t-\beta\rangle$ vanish by the table. Every neighbor $P$ gives the pair
$$
 (I,J)=(L\cap P,(L+P)/L).
$$
Conversely choose any such $I,J$. In the inverse image $S$ of $J$ consider
$$
 0\longrightarrow L/I\longrightarrow S/I\longrightarrow J\longrightarrow0.
$$
For a pair coming from an edge this sequence splits. A nonzero map $J\to L/I$ would give infinitely many other splittings by adding scalar multiples, hence infinitely many solutions. Therefore $\mathrm{Hom}_Q(J,L/I)=0$ and $Q(\beta)=0$ gives $\mathrm{Ext}^1_Q(J,L/I)=0$.

These two vanishings hold for **every** choice of $I,J$. Indeed they hold on a nonempty open of the product of the two representation spaces of dimension $\beta$, by the matrix of the differential. In independent general $L,V/L$ the product of the two smaller single incidences is irreducible and generically finite over the product of their parameter spaces. Its two indicated diagonal blocks are independently general. Thus the complement of this open cannot occur at any of the finitely many pairs over the geometric generic point. The extension splits uniquely. The preimage of the splitting gives the required neighbor. We have proved an equivariant bijection
$$
 \{\text{neighbors of }L\}\ \longleftrightarrow\ \mathcal I_L\times\mathcal J_L .
$$

**Independence of the two actions.** The stabilizer of $L$ acts on this product as the direct product of two transitive permutation groups. Indeed the generic solution field is the function field of the single incidence. Over a rational chart of the vertex Grassmannians, choose adapted bases. Its function field consists of independent entries of $L$ and $V/L$, the free extension entries and the chart parameters. The two smaller problems are defined over the two disjoint sets of diagonal entries. Their Galois closures over the corresponding rational function fields have independent compositum after the other variables are adjoined. To see this, take integral varieties with those finite Galois function fields as generically finite covers of the two parameter spaces. Over algebraically closed constants their product is integral and the degree is the product of the two degrees on a finite étale open. The independent automorphisms already have this order. Extra transcendental variables leave the result unchanged. Restriction of the absolute stabilizer action gives the asserted direct product. Both sets are read off from the neighbors, so this statement applies to the actual permutation group.

**Labels.** Write
$$
 A_L=\{[L/I]:I\in\mathcal I_L\},\qquad
 B_L=\{[J]:J\in\mathcal J_L\},
$$
using isomorphism classes of quiver representations over the geometric generic field. The two sets are disjoint by the Hom vanishing and $\beta\ne0$. Distinct $I$ give distinct labels. Indeed two surjections onto the same representation with different kernels would yield a pencil of surjections with infinitely many distinct kernels. The maps are surjective at every vertex on a nonempty open of the pencil. If two different parameters there had the same kernel, both original maps would kill it, and equality of dimensions would give identical original kernels. The same argument for injections, or duality, gives distinct labels in $B_L$. Write $r=|A_L|$ and $s=|B_L|$. These are positive and independent of $L$.

The labels carry a genuine action of the Galois group. Any automorphism fixing all solutions fixes the labels because each is read off from a pair of solutions. Thus the action factors through $G$.

**Exchange.** Suppose $P$ corresponds to $(I,J)$ at $L$, with labels $u=[L/I]$ and $v=[J]$. Then
$$
 A_P=(A_L\setminus\{u\})\cup\{v\},\qquad
 B_P=(B_L\setminus\{v\})\cup\{u\}.
$$
The reverse edge exchanges the two displayed labels. For $I'\ne I$ let $Q$ correspond to $(I',J)$. Both $P,Q$ lie in $S=L+P$. Thus their central distance is at most $\beta_0$. They are distinct, hence adjacent, and (3) identifies their **whole** displacement with $\beta$. Therefore $P+Q=S$ at every vertex, giving
$$
 P/(P\cap Q)\simeq S/Q\simeq L/I'.
$$
This accounts for the other $r-1$ labels. For $J'\ne J$ use $Q$ corresponding to $(I,J')$. The common $I$ forces adjacency and $P\cap Q=I$. The added label is $(P+Q)/P\simeq Q/I\simeq J'$. Counting gives both equalities.

## 6. Identify the permutation group

By connectedness the union $\Lambda=A_L\cup B_L$ is independent of $L$. Every exchange of an element of $A_L$ with one of its complement is available. Hence $L\mapsto A_L$ is equivariant and onto the set of $r$-subsets of $\Lambda$. It is nonconstant and primitivity makes it a bijection. The action on $\Lambda$ is faithful, since a permutation fixing every label fixes every solution. This identifies the neighbor graph with the Johnson graph on the $r$-subsets of an $(r+s)$-element set.

If $r=1$ or $s=1$ this graph is complete, which was already settled. Replace subsets by their complements if necessary so $2\le r\le s$. For every $r$-subset of $\Lambda$ its setwise stabilizer contains a transitive group supported on that subset alone, by the direct product assertion. Given three distinct labels $u,v,w$, choose two $r$-subsets meeting only in $u$ and containing $v,w$ respectively. This is possible since $2r\le r+s$. Choose supported permutations $g,h$ taking $u$ to $v,w$ respectively. The commutator $ghg^{-1}h^{-1}$ is the three-cycle $(u\,v\,w)$, as one checks on the two supports. Therefore the group contains the alternating group on $\Lambda$. A transposition on one side together with a compensating transposition on the other belongs to that alternating group. Independence of the two stabilizer actions now supplies a transposition on its own. Thus $G=S_{r+s}$ on the labels.

If $r=s>1$, complementary pairs of subsets form a nontrivial block system, contrary to primitivity. This proves the asserted restriction. For $r<s$, an invariant equivalence identifying two distinct $r$-subsets also identifies two adjacent ones. Indeed fix the first subset. Its stabilizer can change one element of the second outside the first to an unused element outside their union. Both versions of the second subset are equivalent to the first. The symmetric group is transitive on adjacent pairs and their graph is connected. Hence the equivalence is indiscrete, proving primitivity.

For existence take four general $N$-planes in $2N$-space and ask for $2r$-planes meeting each in dimension at least $r$. In coordinates on the first two complementary planes the last two are graphs, which may be taken as the identity and a generic invertible matrix. Solutions are the sums of two copies of the same invariant $r$-plane. A matrix with simple spectrum has precisely the spans of $r$ eigenlines as invariant $r$-planes. Ordering the eigenlines and eigenvalues gives an irreducible cover, parametrized by ordered independent lines and ordered distinct scalars. Therefore the permutation group on the labels is $S_N$. The action on $r$-subsets has one orbital per possible intersection size $0,\ldots,r$ for $2r\le N$, proving the parameter recovery.

## 7. Scope beyond the primitive case

For an arbitrary problem the reduction through §4 gives either complete nearest components or an equivariant bijection to the transformed problem preserving the nearest graph. In the latter case §5 works unchanged. Within each connected component the map to the $r$-subsets of its own label set is a graph covering. Every edge lifts uniquely at each vertex by the rectangle of choices. Moreover **every triangle lifts to a triangle**. Indeed the two moves from its first vertex either remove the same element or add the same element. The proof of exchange shows that the lifted endpoints are adjacent.

For completeness this covering has one sheet. The Johnson graph is the one-skeleton of
$$
 \{(x_i)\in[0,1]^{r+s}:\textstyle\sum x_i=r\}.
$$
Faces arise by fixing coordinates to zero or one. With $d$ free coordinates a positive-dimensional face has dimension $d-1$, and every two-dimensional face is a triangle. The two-skeleton of a convex polytope is simply connected, since attaching cells of dimension at least three does not change the fundamental group. In dimension one the graph is a segment. Thus loops in the graph are generated by backtracks and the triangle relations. Every such loop lifts closed, so connectedness gives injectivity. On a noncomplete component the setwise stabilizer induces the full symmetric group on the labels by §6, since the stabilizer of any one vertex preserves that component.

This identifies the nearest components. The [size bound and its equality cases](Size.md) quantify how large an ambient space they require. Describing how their actions are coupled across components and determining the permutation action on the component set are additional requirements for a general wreath-product classification. In particular a direct product description for the two factors at one vertex does not imply independent actions in different components.
