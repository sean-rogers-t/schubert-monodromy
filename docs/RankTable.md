# Recovering Schubert monodromy from intersections of at most three solutions

**Lean status.** [The labeled theorem is verified for ordinary Grassmannians](RankTableLean.md), including the converse and the actual incidence action. The proof below is the earlier written argument. The Lean proof uses the full classification, an ordered numbering, a single lifted corner and a direct comparison of marks. It treats the complete flag star with arbitrary balanced rank vectors. The wider scope in this draft for arbitrary inward stars is outside the formal result.

## 1. What the rank table knows

Work over algebraically closed constants of characteristic zero with a positive-degree problem on an ordinary Grassmannian, using independent general flags. Let $\Omega$ be the geometric generic solutions and let $G$ be their geometric Galois group. Use the following two tables on the **same** labeled set
$$
   d_2(H,P)=\dim(H\cap P),\qquad
   d_3(H,P,R)=\dim(H\cap P\cap R).
$$
Only the solution planes in the ambient vector space enter.

**Rank-table theorem.** The permutations of $\Omega$ preserving these tables are precisely $G$. In fact it suffices to preserve $d_2$ on pairs and $d_3$ on triples for which the three pair dimensions are equal.

In [§7 of Billey and Vakil](https://math.stanford.edu/~vakil/files/flagsdec28.pdf#page=27) the question uses the ranks of the intersections over **all** subsets of the solution set. The statement above implies the affirmative answer for the generic Grassmannian problems under consideration. Indeed every Galois permutation preserves every intersection rank. We prove a statement about permutations of the entire set. We do not assume that two triples with equal central data can always be carried to one another by Galois.

Why ask for triples? Four general $4$-planes in $8$-space give six $4$-planes meeting all four in dimension at least two. In the [eigenline model](Primitive.md) the six solutions are indexed by pairs from four letters. Complementation preserves all pair ranks. It lies outside the letter action since it exchanges triples of edges in a star with triples in a triangle. The corresponding triple ranks are two and zero.

Here is the proof strategy. The recursive argument gives a hierarchy of choices of subsets. We have to see the distinction between removing a common letter and adding a common letter even if several other choices follow that step. First we read a particular common-intersection condition after a change of problem from the original ranks (§2). Then we prove that minimum distance between solutions over different choices at a given step detects single exchanges of letters (§3). A rectangle of auxiliary subspaces makes the two observations apply to the same triples (§4).

Throughout we work on the common affine space of independent arrows of [Primitive, §1](Primitive.md). The proof works more generally for all finite positive generic subrepresentation problems on an inward star, using the dimensions at its center. Use the Euler form $\langle\ ,\ \rangle$ and the notation for general representations from that note. Dimensions of subrepresentations are vectors unless a subscript $0$ denotes their central coordinate. Write $\rho(H,P)=h_0-d_2(H,P)$.

## 2. Equilateral triples before and after the transform

Fix **any** nonzero realized displacement $b$ and set $a=h-b$, $c=q-b$. Use the canonical transform of [Primitive, §3](Primitive.md), with objects $H_*,H^+,Y$, dimensions $\alpha,x,y,B=y+\beta$, and transformed solution $T_H$ of dimension $t=a+2y+\beta$. We will use the case $\beta\ne0$. All the pairings in the following array vanish
$$
\begin{array}{c|ccc}
 &\beta&x&c\\\hline
 a&0&0&0\\
 y&0&0&0\\
 \beta&0&0&0
\end{array}
$$
For a pair of displacement $b$ the intersection $I_{HP}=T_H\cap T_P$ has dimension $t-\beta$. For an equilateral triple $H,P,R$ of central distance $b_0$, the [center theorem](Profiles.md) gives the same full displacement $b$ on its three pairs. We will show that **the central triple intersection dimension determines whether $I_{HP}=I_{HR}$**.

### 2.1. The triple rank at the center determines a full vector

Write $i=\dim(H\cap P\cap R)$, $j=\dim V/(H+P+R)$, $s=a-i$, $v=c-j$, and $\tau=b-s-v$. All are dimension vectors. In the [three-subspace decomposition](Blocks.md), $s$ counts each of the three pair-only atoms, $v$ each of the three single-only atoms, and $\tau$ counts copies of the exceptional atom of three distinct lines in a two-space.

The triple incidence gives the identity
$$
 \langle i,j\rangle=\langle i,\tau\rangle+\langle\tau,j\rangle .
$$
Here are details of the count. At any two vertices use the dimension of the space of linear maps modulo those preserving the three subspaces. Its contribution for each single subspace is $h_{\rm src}q_{\rm tgt}$, and one subtracts $a_{\rm src}c_{\rm tgt}$ for each pair. The remaining correction is
$$
 i_{\rm src}j_{\rm tgt}-i_{\rm src}\tau_{\rm tgt}
                         -\tau_{\rm src}j_{\rm tgt}.
$$
Indeed on a pair of one-dimensional membership atoms this is ordinary inclusion-exclusion, with the triple overlap exactly the all-in to all-out case. From a three-line atom to a membership atom, the linear functional must vanish on the indicated lines, so the only overcount is one when all three vanish. Dually there is one overcount from the all-in atom to a three-line atom. Between two three-line atoms the three conditions are independent, since the preserving maps form a one-dimensional space in dimension four. Subtract arrow contributions from vertex contributions to get the incidence excess. The vertex terms are the dimensions of the frame orbits and the arrow terms the linear restrictions, as in [the triple test](Blocks.md). The single and pair excesses vanish and the realized triple stratum is dominant and generically finite, proving the identity.

Let $A$ denote an intersection of two solutions of the triple, $B$ an exclusive quotient, and $C$ an exterior of a pair. The dimension vector $s$ occurs both as a quotient of a general $A$ and as a subobject of a general $B$. Indeed use
$$
 S=((H\cap P)+(H\cap R))/(H\cap R)\ \subseteq\ H/(H\cap R).
$$
Similarly $v$ is a subobject of a general $C$ and a quotient of a general $B$, using the extra image of the third solution modulo the sum of the first two. The facts $a\perp c$, generic $\operatorname{Ext}^1(a,b)=0$, and generic $\operatorname{Ext}^1(b,c)=0$ follow from the single and pair arguments. Consequently
$$
   \langle s,c\rangle=\langle a,v\rangle=0 .
$$
For example $S$ as a quotient of $A$ has no map to a general $C$, and as a subobject of $B$ has no extension obstruction against a general $C$. These give opposite weak inequalities for the same integer. The dual argument gives the second equality.

Hence $\langle i,j\rangle=\langle s,v\rangle$. The first value is nonnegative by restriction and projection from $(a,c)$. The second is nonpositive because $s$ is a quotient of $a$ and $v$ a subobject of $c$, so the corresponding Hom space vanishes. Both values vanish, as do $\langle i,v\rangle$ and $\langle s,j\rangle$. The two terms on the right of the triple identity are therefore
$$
 \langle i,\tau\rangle=\langle i,b-s\rangle\ge0,\qquad
 \langle\tau,j\rangle=\langle b-v,j\rangle\ge0 .
$$
The inequalities follow by restriction and projection from the differentials for $(a,b)$ and $(b,c)$, respectively. Both must vanish.

In particular every such $s$ obeys $\langle a-s,b-s\rangle=0$. For two triples with vectors $s,s'$, the mixed values $\langle a-s,b-s'\rangle$ and $\langle a-s',b-s\rangle$ are nonnegative by the same restriction and projection. Thus $Q(s-s')\le0$, so equality of their central coordinates implies $s=s'$ by the star sum of squares. Since $s_0=a_0-i_0$, this proves the assertion about the original central triple rank.

### 2.2. The transformed intersection test

Write $I_{HP}=T_H\cap T_P$, and analogously for the other pairs. Each of these has dimension $t-\beta=a+2y$. In $H/(H\cap R)$, let $Y_H^{HR}$ be the canonical dimension-$y$ object of §3 of the primitive proof. It is the image of $H\cap T_R$ in that quotient by the pair formula. Then $S\subseteq Y_H^{HR}$ is equivalent to $H\cap P\subseteq T_R$. Equality $I_{HP}=I_{HR}$ implies this containment. We prove the converse.

Assume $A=H\cap P\subseteq T_R$. Then
$$
 I_{HP}/A=Y_H^{HP}\oplus Y_P^{HP}.
$$
The map $I_{HP}\to T_H/I_{HR}$ factors through this direct sum. It kills $Y_P^{HP}$. Indeed $Y_P^{HP}=H^+/H$ is a canonical dimension-$y$ object of the general $V/H$, and $T_H/I_{HR}$ is a dimension-$\beta$ quotient of $H_*$ by the pair formula. The latter subobject $H_*$ depends only on the independent general $H$. It is general of dimension $\alpha$. All its dimension-$\beta$ quotients constitute a finite generic incidence, since one occurs and $\langle\alpha-\beta,\beta\rangle=0$ by the table. The invariant open $y\perp\beta$ therefore applies to **all** these quotients against $H^+/H$. Here $y\perp\beta$ follows by $y\hookrightarrow y+\beta$ and Euler zero. In the same way the map $I_{HP}\to T_P/I_{PR}$ kills $Y_H^{HP}$. The two maps have identical kernel $I_{HP}\cap T_R$. This kernel thus contains the entire direct sum modulo $A$. It follows that $I_{HP}\subseteq T_R$, proving $I_{HP}=I_{HR}$.

### 2.3. The test depends only on $s$

For every triple the object $S$ is contained in the canonical $B_H=H_* /(H\cap R)$ of dimension $B=y+\beta$ inside the generic dimension-$b$ exclusive quotient. This is because every dimension-$a$ subobject of $H$ is contained in $H_*$. We have
$$
      \langle s,b-y\rangle=\langle s,\beta+x\rangle=0.
$$
For the nonpositive sign, $S$ is a quotient of a general dimension-$a$ object and $a\perp (\beta+x)$ by projecting from the surjection for $(a,b)$ and using the table. For the opposite sign restrict from $(B,\beta+x)$. A general dimension-$B$ object has a filtration with factors $y,\beta$, and a general dimension-$(\beta+x)$ object one with factors $\beta,x$. All four pairings give generic perpendicularity. For $y,\beta$ and $\beta,x$ this follows from the nested incidences and zero Euler values, and for $y,x$ from §3 of the primitive proof. For $\beta,\beta$ use the edge in the transformed balanced problem. Its two exclusive parts are independently general, and a morphism from one to the other would give a nonzero tangent by quotient and inclusion. The Euler square is zero. Extension closure now proves the required surjectivity for $(B,\beta+x)$.

Suppose one triple with vector $s$ gives $S\subseteq Y_H^{HR}$. Then in a general representation of dimension $b$ there is a flag of subobjects of dimensions $s,y$. The dimension-$y$ subobject is unique at a general ambient representation. Thus the projection forgetting it is generically one-to-one on the flag incidence. The dimension excess of the latter over the arrow space is
$$
   \langle s,y-s\rangle+\langle y,b-y\rangle
     =\langle s,b-s\rangle ,
$$
by the preceding equality and the table. This is exactly the excess of the single dimension-$s$ incidence. Both are irreducible, and the projection is proper, hence onto. Every dimension-$s$ subobject of a general dimension-$b$ object is contained in its unique dimension-$y$ subobject. This proves the test for every other triple of the same vector, and §2.1–§2.2 finish the claim.

## 3. Coherent inertia signs on every level

In this section all external section references are to the [recursive proof](Recursive.md). Use its §§3–4 for each balanced finite generic problem over the **same full arrow space**. Write $\mathcal W$ for its recursive class. A prefix of length $k$ records all choices through the $k$-th level in the displayed recursive construction, including the choice at that level. Prefixes of each length give a group-invariant partition.

### 3.1. A local comparison for two different dimensions

Let two positive balanced problems over the same arrows have prescribed dimensions $h,t$, possibly different. Suppose a divisor of the arrow space has a moved pair in each problem. At a geometric generic point of the divisor take the two special double solutions $H,T$. The common conormal $N$, its generated $E$, and its saturated $F$ depend on the divisor and the representation, hence are the same for both problems. The signed derivatives over a common square-root parameter have nonzero restrictions $E\to V/F$, by §4 of that note for the two problems separately.

The mixed pair has a nodal stalk in completed strict coordinates, because both single maps ramify with index two. The fixed special intersection ranks persist along one branch, just as for equal dimensions. Here is a chart verifying this without assuming a common complement for differently sized subspaces.

At each vertex use constant blocks $A,B,C,D$ of sizes given by the common, the two exclusive and the exterior dimensions. The two successive invertible projections below are open requirements on the initial frame. A frame adapted to the special pair over the geometric residue field satisfies them. Constant frames are dense after field extension, so we may choose one over the constants. This keeps the computation in the ambient local ring. First straighten $H=A\oplus B$ on its Grassmannian chart. On the chart for the other subspace project isomorphically to $A\oplus C$. The remaining independent coordinates are its $B,D$ entries on those two summands. Shears preserving $H$ remove both $B$ entries and the $D$ entry on $C$, leaving the second subspace
$$
       C\oplus \operatorname{graph}(Z:A\longrightarrow D).
$$
These changes are regular invertible frame changes depending on the subspace coordinates, so the arrow entries remain free subject to the transformed tests. Write arrow blocks $M_{XY}$ with target $X$ and source $Y$. The first subobject already makes $M_{CA},M_{CB},M_{DA},M_{DB}$ zero. On an arrow $s\to t$ the second subobject imposes
$$
 M_{BC}=0,\quad M_{DC}=Z_tM_{AC},\quad
 M_{BA}=-M_{BD}Z_s,\quad
 M_{DD}Z_s=Z_t(M_{AA}+M_{AD}Z_s).
$$
Eliminate the first three blocks and replace $M_{AA}$ by $M_{AA}+M_{AD}Z_s$. The remaining equations are linear homogeneous in the $Z$'s over a polynomial coefficient ring, and the zero section is exactly the stratum of special intersection dimensions. At the node over the generic divisor its local dimension cannot be zero, since the coefficient ring would be a field and linear elimination would give a regular local ring. Thus it contains a branch after completed strict base change.

On this branch differentiation of the constant-rank intersections identifies the signed tangents on $H\cap T\to V/(H+T)$, hence on $E\to V/F$. The other branch cannot have all the same ranks by nonvanishing in characteristic zero. It follows that if one of the two mixed comparisons has strictly larger intersection dimension at some vertex, it is the comparison of agreeing signs. This retains the intrinsic geometric signs, up to a common reversal of the entire set of derivatives.

### 3.2. Sign transfer for the actual maps in the recursion

* **Nearest transform.** For any $H$ the mixed intersection $H\cap T_H$ has dimension $\alpha=h-x$. If $T_P\ne T_H$, then at the center
  $$
    \dim(H\cap T_P)_0\le\dim(H\cap P)_0+y_0<\alpha_0.
  $$
  Indeed $P\cap T_P$ has codimension $y$ in $T_P$. In the zero-transform case $P$ is farther than $b_0=x_0+y_0$. In the nonzero case its distance is at least $b_0=x_0+y_0+\beta_0$ with $\beta_0>0$. Thus for inertia moving $T_H$, its sign at $H$ equals that at $T_H$ by §3.1. This includes both the bijective change of problem and the projection collapsing the cliques.
* **Components given by containment.** At a complete transformed component with unique common intersection or sum, use the mixed containment between a vertex and its component representative. If inertia moves the component, the opposite representative does not have that containment by §5.1 of the recursive note. Thus some intersection rank decreases and §3.1 identifies the signs.
* **Adjacent Johnson problems.** The two actions in §7 are on $l$-subsets and $(l-1)$-subsets within the same families of letters. Their incidence as subsets is actual containment of the corresponding subobjects, in one direction for the intersection construction and the other for the sum construction. If an inertia moves the entire family, every choice on either side moves. An incident choice and its opposite cannot still be incident since they now belong to different families. Thus §3.1 identifies the sign of each $l$-subset with that of each incident $(l-1)$-subset in its own family. This argument only transfers signs for movement above that final family. The signs of transpositions inside a family follow directly from nearest adjacency below.

### 3.3. Strengthened induction statement

The presentation in $\mathcal W$ may be chosen with the following properties for the full-arrow divisorial inertia generators, including their conjugates.

1. For any nonidentity generator $g$, take the first level where it acts nontrivially on prefixes. It fixes all preceding prefixes. At each parent of this level it acts as the identity or a single transposition of letters on the selected subsets. Every full point whose prefix through this level is fixed is fixed altogether. Indeed all swapped pairs belong to the same orbital, so their first differing level is the same.
2. At a parent with transposition $(u\,v)$, the orientation of every moved point depends only on whether its subset contains $u$ or $v$, up to reversal at that parent. In particular it is independent of **all later choices**.
3. Every level occurs as the first moved level of some generator. By transitivity and conjugation, at any specified parent and for any specified two letters one can realize their transposition there as the first movement of a generator. Simultaneous transpositions at other parents are allowed.

For a given inertia permutation strict pair comparison determines all signs up to one common reversal, also for a single swap. They may thus be read at the specific prolongation of the divisor used in each argument.

The degree-one start is vacuous. At the complete-component step a generator moving a component inherits the assertions from the smaller component problem by §3.2. A generator fixing the components acts by at most one transposition at each, by the nearest-clique argument of §6. Its sign condition within that component is automatic. The existence of a generator of this last kind is precisely §5. Every earlier generator can be taken at the same divisorial place as in the smaller problem. More explicitly the projection to components is defined over the original base, so the component splitting field lies in the original splitting field. Prolong a place to the larger field. The tame indices are at most two in both, so a nontrivial inertia generator downstairs is the projection of the one upstairs. Conjugates lift as well by the surjective group map.

For noncomplete Johnson components, pass to the smaller action on $(l-1)$-subsets, apply induction, and reorder its family partition to the end as in §3.4 below. Its Galois kernel agrees with that of the $l$-subset action. A generator first moving a level before the last has its signs on the $l$-subsets determined by its signs on incident $(l-1)$-subsets, by §3.2. The prefix through its first moved level is identical for all those incident choices. Its letter action on the earlier levels is unchanged.

The last-level transpositions in the reordered presentation of the smaller problem are also transpositions on its **actual** $N$ letters. Indeed the order of the induced symmetric group determines $N$, and the degree determines $l-1$ in the range below $N/2$. Among nontrivial involutions, a single letter transposition fixes strictly more $(l-1)$-subsets than any product of at least two disjoint transpositions. Every set fixed by the product is fixed by each factor. A set fixed by the first factor and not by the second exists by including exactly one letter of the second and neither letter of the first, using $1\le l-1<N/2$, $N\ge4$. The identification of the actions therefore preserves the transposition class. This also deals with $N=6$.

After replacing the $(l-1)$-subsets by $l$-subsets, each such transposition has the required orientation within the family. Compare two $l$-subsets containing $u$ and not $v$ whose remaining $l-1$ letters differ by one exchange. They are adjacent, whereas replacing $u$ by $v$ in just one of them gives a nonadjacent comparison. The nearest inequality and the strict comparison of [Recursive, §4](Recursive.md) force agreement of their signs. The graph of $(l-1)$-subsets on the remaining $N-2$ letters is connected, so this agreement holds throughout. Existence at every level passes from the smaller action. This completes the induction subject to reordering.

### 3.4. Reordering preserves the stronger properties

The reordering argument in §7 is a sequence of adjacent exchanges of levels. The level moved toward the end has a primitive action on $Y$ of degree at least four. At an adjacent exchange write the prefix as $(j,y,x)$, with earlier data $j$, $y\in Y$, $x\in X$. The $X$-permutations depend only on a partition of the $j$'s, not on $y$, because the entire $Y$-fiber lies in one synchronization class for $X$. The $Y$-permutations act independently of $X$. The new order is $(j,x,y)$. This is exactly the exchange at the end of the inductive reordering proof, applied successively to prefixes. Later coordinates, if present, are reindexed by the exchange.

One can use signs and centralizers on a prefix even when later levels have not yet been exchanged. For a prefix length at or after the first moved level, the signs on moved prefixes are well-defined by property 2. Average the original central distance over all lifts of each pair of prefixes. The average is invariant under the projected group. The strict comparison of [Recursive, §4](Recursive.md) still holds on distinct swapped prefix pairs, since every pair of lifts has the same sign comparison and $g$ permutes the lifts bijectively. Thus the sign assignment on moved prefixes is unique up to simultaneous reversal, including the single-pair case. An element centralizing the projected involution preserves or reverses all its signs at once. In particular a centralizing element fixing a moved prefix preserves every sign. No assertion about lifting centralizers through the lower levels is needed.

If first movement precedes both exchanged levels or follows both, the properties are unchanged. If it occurs at $Y$, then over each $j$ there is a fixed $y$, since an identity or a transposition on this primitive action of degree at least four has a fixed subset. All descendants of such a fixed prefix are fixed by property 1. The permutation on $X$ is independent of $y$, so it must be trivial at that $j$. Thus after reordering first movement is still at $Y$, now later, with the same sign property.

If first movement occurs at $X$, then all $y$'s are fixed. Work on the prefix through $X$ in the old order. At any $j$ with nontrivial $X$ movement, the pure $Y$-factor there commutes with the projected $g$, since the $X$ action is independent of $y$. Each generating letter transposition of that $Y$-factor fixes a $y$, and therefore fixes a moved prefix above that $j,y$. It preserves all signs by the preceding average argument. Transitivity of the $Y$-factor makes the signs at the given $X$ independent of $y$. This proves property 2 after moving $X$ earlier. Property 1 persists, and these cases show the first moved levels of the original generators follow their respective coordinates. Hence existence at each level persists as well.

### 3.5. A distance gap with arbitrary descendants

Fix any level, one parent and two full points over distinct child subsets $A,B$ of that parent. If $|A\setminus B|\ge2$, choose $u\in A\setminus B,\ v\in B\setminus A$. By §3.3 there is a generator $g$ first moving this level, acting by $(u\,v)$ at this parent. The two points are in different swaps and have opposite signs by property 2, regardless of their later coordinates. The strict comparison of [Recursive, §4](Recursive.md) gives
$$
             \rho(H,P)>\rho(H,gP).
$$
The two child subsets on the right differ by one fewer exchange. By iteration the original distance therefore strictly exceeds the minimum distance between any lifts of adjacent child subsets at this level. This includes the four-letter middle action and also synchronization across complementary child subsets.

## 4. Central intersection ranks on pairs and triples recover the entire action

### 4.1. The rectangle for a chosen level

Fix a level with $r$-subsets of $N$ letters and $r\ge2$, $2r\le N$. For a point $H$, consider full points over adjacent child subsets of the same parent at this level. Take the minimum central distance to these points. This number $b_0$ is independent of $H$, and all pairs realizing this minimum in this way have one displacement $b$ and form one orbital. Conversely every pair of that displacement has that parent agreement and adjacency, since these properties are group invariant. Call those points the $b$-neighbors of $H$. If its current child subset is $A$, the neighbors map onto the whole grid
$$
                      A\times([N]\setminus A)
$$
by the removed and inserted letter. Indeed the stabilizer of $H$ realizes the entire product of symmetric groups on these two sets. Local permutations stabilizing $A$ can be lifted leaving every descendant choice of $H$ unchanged. By §3.5 two $b$-neighbors whose two grid entries both differ have distance strictly greater than $b_0$.

Apply the transform of §3 of [the primitive proof](Primitive.md) to this $b$ in the **original** problem. Here $b$ need not be globally nearest. If $\beta=0$, all the neighbors have the image of $H$. Two of them with disjoint moves would then have central distance at most $x_0+y_0=b_0$, impossible. Thus $\beta\ne0$ and $\beta_0>0$.

Write $L=T_H$. For each $b$-neighbor $P$, take
$$
       I=L\cap T_P,\qquad J=(L+T_P)/L.
$$
These pairs range over a full rectangle even when the transform has fibers. Here are details justifying precisely the action of the stabilizer of the **original** $H$. Put $Z=V/H$ and consider
$$
 \mathcal I_*=\operatorname{Gr}_{\alpha-\beta}(H_*),\qquad
 \mathcal J_*=\operatorname{Gr}_{\beta}(Z/Y).
$$
The pair formula gives $I_*=I\cap H_*$ of dimension $\alpha-\beta$, and the projection of $J$ isomorphically onto $J_*\subset Z/Y$. For the latter assertion $T_P\cap(H+L)=I$, as follows immediately in the two exclusive blocks modulo $H\cap P$. The two displayed incidences are nonempty and balanced by the table, hence finite. Their inputs $H_*$ and $Z/Y$ are independently general. Indeed the incidence of flags $H_*\subset H\subset H^+$ of dimensions $\alpha,h,h+y$, with $H^+/H=Y$, is an irreducible vector bundle over vertex flag varieties. It is birational to the incidence marked only by $H$ by generic uniqueness of the other two spaces in characteristic zero. In adapted frames its other diagonal, extension and subspace parameters are free. Thus the stabilizer of $H$ is transitive on $\mathcal I_*\times\mathcal J_*$, by the integral product of the independent single incidences.

The original $I$ is recovered from $I_*$ by the unique splitting of $L/I_*$ over $Y$, with kernel $H_*/I_*$, using $y\perp\beta$. The original $J$ is the unique lift of $J_*$ under $V/L\to Z/Y$, using $\beta\perp x$. These perpendicularities hold simultaneously at the geometric generic point by independent parameters and finite incidence as in §2.2. The existence of a single neighbor and transitivity on the rectangle now give every pair of the two choices. In particular the stabilizer is transitive on lines of each kind in the rectangle. We do not need its action on the two factors to be faithful.

### 4.2. From this rectangle to the grid of child moves

The map from $b$-neighbors to the grid factors through the rectangle. Indeed the same $I,J$ determine a unique transformed neighbor by the unique-splitting argument in §5 of [the primitive proof](Primitive.md). For this use only a pair of transformed displacement $\beta$, the square-zero Euler value and finiteness, with no assumption of nearest distance. Two original points with this same image have distance at most $x_0+y_0=b_0-\beta_0<b_0$. They already have the same parent here, so §3.5 and the minimum defining $b_0$ force the same child subset.

If two entries of the rectangle agree in either coordinate, their transformed points have displacement at most $\beta$ componentwise. This follows from the common intersection $I$ or the common sum given by $J$. Thus the original distance is at most $b_0$. It follows from §3.5 that the images of each line of the rectangle lie in a single row or column of the grid. Indeed no two cells in the image can differ in both coordinates, which gives precisely this condition.

Each type of line has image size at least two. Otherwise all lines of that type would be constant by transitivity. A line of the other type would then have to cover the entire grid, impossible. Thus the orientation of the image of a line is well-defined. The stabilizer of $H$ acts on the grid preserving its two coordinate types, so all lines with fixed $I$ have the same orientation. All lines with fixed $J$ likewise have the same orientation. The two orientations are opposite, since if both were rows, for example, intersecting lines would have to map into the same row and the whole grid would be missed. The orientation assigned to fixed $I$ is independent of $H$, by transitivity on full points and the fact that genuine group transport comes from letter bijections at this level.

Pick two entries with the same $I$ whose images are distinct, and choose corresponding neighbors $P,R$. They have distance at most $b_0$ from each other. Their children are adjacent since their grid images agree in exactly one coordinate, so their distance is $b_0$. Thus $H,P,R$ form an equilateral $b$-triple with common transformed intersection. By §2, **every** equilateral $b$-triple having its original central triple rank must also have the common transformed intersection. Whenever the grid moves in such a triple are distinct, they must therefore share the same type of grid coordinate as in the chosen triple. This argument allows repeated entries of the projection to grid cells and needs no gap between arbitrary variants of the same move.

### 4.3. Recovering the group

Let a permutation preserve every original central pair rank and the central triple ranks of all equilateral triples. It preserves each pair orbital by the center theorem, hence each invariant partition, in particular every prefix partition. On the child sets at any level it preserves the adjacency relation on $r$-subsets. Indeed the condition on two full points of lying over the same parent and having adjacent child subsets is a union of pair orbitals. It also preserves the relation of having equal child labels over parents in the same synchronization class.

Proceed down the levels, composing by genuine group elements at each step to fix all earlier prefixes. At a given parent, an adjacency automorphism of the $r$-subsets is a letter permutation, possibly followed by complementation when $2r=N$. For completeness, for $r\ge2$ the maximal cliques consist of the stars extending one $(r-1)$-subset and the tops inside one $(r+1)$-subset. This follows by inspecting the common neighbors of an edge. If $2r<N$, the stars are larger and hence preserved. In the middle case the stars and tops are the two parts of the connected graph on maximal cliques where an edge means intersection in two vertices. A star and a top do this exactly when the smaller indexing set lies in the larger. Connectivity follows by connecting the $(r-1)$-subsets by single exchanges and extending their unions to $(r+1)$-subsets. Thus complementation, which exchanges the parts, suffices to reduce to preservation of stars. Descend to $(r-1)$-subsets by their stars and then to letters. Each larger subset is determined by its immediate predecessors. The $r=1$ assertion is immediate.

Complementation on a middle layer with $r\ge2$ is excluded by §4.2. Choose $H$ over the given parent and the two distinct moves of the equilateral triple there. Complementation exchanges the types of a common removal and a common insertion, whereas preservation of the central pair and triple ranks forces that type to be unchanged. Consequently each parent action is by an actual letter permutation. Over parents in the same synchronization class those permutations agree, by the invariant equal-label relation and faithfulness on subsets. The full product allowed at this level can correct all of them simultaneously. Continuing to the final level proves the permutation is in the group. Conversely every group element preserves the indicated ranks, completing the deduction.
