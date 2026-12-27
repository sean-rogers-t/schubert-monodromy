# A recursive restriction on Grassmannian monodromy

**Status.** Ordinary mathematical argument under internal review. Only the results explicitly linked to Lean statements have been formally verified. In particular the proof of the recursive restriction uses new geometric arguments about ramification and a separate group-theoretic induction. No assertion of priority or external review is intended.

## 1. Statement and scope

Start with the one-point action. Allow the following operation.

* Given an action $Q$ on a finite set $I$, take any $Q$-invariant partition $\mathcal B$ of $I$.
* Choose $N\ge2$ and $1\le j\le N/2$. Over every $i$ put a copy of the set $Y$ of $j$-subsets of $[N]$.
* Use the entire permutation group
  $$
     S_N^{\,\mathcal B}\rtimes Q
     \quad\text{on }I\times Y,\qquad
     (i,A)\longmapsto(\pi i,\sigma_{B(i)}A).
  $$
  Here $\pi\in Q$, $B(i)$ denotes the class containing $i$, and one arbitrary permutation $\sigma_B$ of the letters is chosen independently per class. Within a class use the same permutation in each copy.

Call the class obtained by iterating this operation $\mathcal W$. Singleton classes give the full imprimitive wreath product with the subset action at the bottom. One class gives the direct product in its product action. We refer to a class of size greater than one as synchronization of the corresponding actions.

**Recursive restriction.** Over algebraically closed constants of characteristic zero the geometric generic permutation group of any positive ordinary Grassmannian Schubert problem with independent flags belongs to $\mathcal W$. The same argument applies to a finite positive generic subrepresentation problem for independent matrices on an inward star. The statement is up to permutation isomorphism.

**Consequences.**

1. If the invariant partitions form a chain under refinement, the group is an iterated full wreath product of symmetric groups acting on subsets. Conversely every such full iterated wreath action has that chain property. This gives a precise remaining obstruction to the group containment direction in the [Sottile–Yahl survey, journal Conjecture 12](https://doi.org/10.1016/j.exmath.2025.125731), [preprint Conjecture 18](https://arxiv.org/pdf/2108.07905v2#page=25), for ordinary Grassmannians.
2. The group is the group of permutations preserving each of its orbits on ordered triples. In particular it can be recovered from the simultaneous subspace configurations described below. This also gives equality of arithmetic and geometric generic groups over characteristic-zero constants.
3. For primitive actions one obtains the ordinary symmetric group on the $j$-subsets with $2j<N$, or the natural two-point group. The [shorter proof](Primitive.md) of that assertion avoids the geometric steps in §§3–6 of this note.

The result of this note leaves open whether nonsingleton synchronization can occur in Schubert geometry. The assertion that every full wreath product in the conjecture actually occurs is a separate inverse problem. The [Lean test for invariant partitions](Blocks.md) detects the chain property on a given input without this recursive theorem.

## 2. Geometric setup and the two cases

Use the notation and proofs of [§§1–5 and §7 of the primitive argument](Primitive.md). In particular $V$ denotes a generic representation on an inward star quiver, $n$ its dimension vector, $h$ the subobject dimensions and $q=n-h$. We assume the geometric generic fiber is nonempty and finite. Then $\langle h,q\rangle=0$. For arbitrary dimension vectors on this star the ordered-pair count and Euler argument of [§2 there](Primitive.md) show that the displacement vector
$$
 b(H,P)=h-\dim(H\cap P)
$$
is determined by its central coordinate. Its value specifies one ordered-pair orbit. The central coordinate is a distance since it is the ordinary subspace distance in the center, and central distance zero implies equality at all vertices.

For degree greater than one join pairs at the least positive distance, writing $b$ for their common displacement. All connected components of this graph are permuted transitively. The canonical change of problem in [§3 there](Primitive.md) is defined for this $b$, without any assumption of primitivity. In its notation write
$$
 h=a+x+y+\beta,\qquad q=x+y+\beta+c,\qquad
 t=a+2y+\beta,\qquad n-t=2x+\beta+c .
$$
Every pairing of a row in $(a,y,\beta)$ with a column in $(\beta,x,c)$ is zero. Each $H$ gives a solution $T_H$ of the finite balanced dimension-$t$ problem. The nearest displacement becomes $\beta$. Other displacements $d$ change to $d'$ with $d\le x+y+d'$ coordinatewise.

If $\beta=0$, the fibers of this map are exactly the components, all complete graphs. Indeed each edge has constant image, and distinct solutions with equal image have distance at most $b_0$. If $\beta\ne0$, we have an equivariant bijection preserving the nearest graph. By the label and lifting arguments each component of this transformed problem is a Johnson graph on the $r$-subsets of a set of $r+s$ letters. All letter sets travel by actual bijections under Galois. For a noncomplete component $r,s\ge2$, and its stabilizer induces the full symmetric group on its letters.

The complete components require a different argument. Write $C_i$, $i\in I$, for those components, of common size $m\ge2$. The stabilizer of any one acts doubly transitively on it by the ordered-pair orbit statement. We will prove that there exists a divisorial inertia element interchanging two points of one component. The effect in other components is the central issue.

## 3. Ramification for independent arrows

Here are the local inputs used in the induction. They are stated for the full affine space $\mathcal A$ of independent arrows, including noninjective arrows. They do not require a boundary comparison with flags. Write $X$ for the single subrepresentation incidence. It is a smooth irreducible vector bundle over a product of Grassmannians and is projective over $\mathcal A$.

**An affine branch principle.** Every nontrivial finite extension of the rational function field of affine space over algebraically closed constants in characteristic zero ramifies at a divisor of that space. For instance, apply [purity of the branch locus](https://stacks.math.columbia.edu/tag/0BMB) to the finite normalization and use triviality of finite étale covers of affine space. One can also argue by induction on the variables. View the last variable as a coordinate on a line over the field of the others. Each finite place comes from an affine divisor by clearing denominators and taking a primitive polynomial. In the absence of ramification there, each connected cover after extending the other variables' field to its algebraic closure could ramify only at infinity. [Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B) forces degree one in characteristic zero. Thus the original extension in the last variable was constant, by taking the relative algebraic closure of the other variables' field. A ramified prime of that finite constant extension remains ramified on adjoining the last variable, giving the induction.

**Index bound.** At the generic point of a divisor of $\mathcal A$, $X$ is finite and flat. A positive-dimensional fiber there would give a proper closed subset of $X$ of dimension at least $\dim X$, and flatness over the discrete valuation ring follows by torsion freeness. The self-product over this ring is reduced, by flatness and reduced generic fiber.

At the diagonal pair of subrepresentations choose bases adapted to the first and write the second as a graph with vertex matrices $Y_v$. The arrow matrices have blocks
$$
 M_e=\begin{pmatrix}A_e&B_e\\0&W_e\end{pmatrix}.
$$
Replacing the independent coordinates $A_e$ by $A'_e=A_e+B_eY_s$ turns the graph equations for $e:s\to t$ into
$$
                   W_eY_s=Y_t A'_e .
$$
This is an invertible change on the total pair chart. The new projection to the zero section generally differs from the original projection to the first incidence point. At the zero section the linear presentation is precisely that of the diagonal conormal, that is, relative differentials. Over the diagonal local ring there the chart is the symmetric algebra of that module localized at the zero section.

At a generic ramification divisor upstairs the diagonal coefficient ring is a discrete valuation ring with parameter $\pi$. A relation $\pi^j z=0$ in Smith coordinates with $j\ge2$ would give the nonzero square-zero element $\pi^{j-1}z$. It survives localization since a denominator has invertible constant term. In characteristic zero a ramification index $e$ gives torsion exponent $e-1$ in relative differentials, either by differentiating the parameter or by passing to the completed strict trait where the map is $t=s^e$. Thus $e\le2$. Nontrivial inertia simultaneously exchanges the two sheets at every double point.

**A single orbit of transposed pairs.** Let $D$ be an irreducible branch divisor. At any ramified solution over a geometric generic $M$ on $D$, the image of the differential is precisely $T_MD$. Indeed it has codimension one, and the ramification component maps dominantly and separably to $D$. This gives a common conormal line $[N]$ to all such solutions. Work on a dense open where the map is finite, the relevant divisors are smooth, all these differential properties hold and other branch components are absent.

Use the trace pairing, so $N_e:V_t\to V_s$. The full critical incidence on $(M,[N],H)$ has equations
$$
 M_e H_s\subset H_t,\qquad \operatorname{im}N_e\subset H_s,\qquad N_e H_t=0,
 \qquad \sum_{e:t=v} M_eN_e=\sum_{e:s=v}N_eM_e .
$$
In fact perturbations preserving $H$ and frame changes $X_tM_e-M_eX_s$ generate the image of the differential. Their annihilator gives precisely these equations.

Let $\mathcal D$ be the closure of the Gauss image $[N]$ of $D$. At fixed $[N]$ define
$$
 E_v^0=\sum_{e:s=v}\operatorname{im}N_e,\qquad
 F_v^0=\bigcap_{e:t=v}\ker N_e .
$$
On a dense open of $\mathcal D$ these have fixed dimensions and $E^0\subset F^0$. The permitted $H$ form a relative product of Grassmannians, $E^0\subset H\subset F^0$. The groups acting identically on $E_v^0$ and on $V_v/F_v^0$ preserve $N$ and act transitively on these choices. Thus the rank of the remaining linear equations in $M$ is independent of $H$ and constant after shrinking the Gauss base. The entire critical incidence there is a vector bundle over this product of Grassmannians, hence irreducible. Intersecting with the chosen open of the arrow space retains all the geometric generic ramified points of $D$. There the incidence maps into $D$, so the ramified points are one orbit over the residue field.

Over the completed strict trait all quadratic factors can use the same square root of a base parameter. Residue automorphisms act on the factors and lift to the sheets, as is also seen by extending the coefficient field and keeping that square root. The resulting permutations belong to the generic group. Thus **all pairs transposed by one inertia element are conjugate**, and have a common displacement.

## 4. Comparing the sheets in different swaps

We need a slightly stronger fact. For the pairs transposed by one inertia element one can label their ends $H_i^+,H_i^-$ **simultaneously** so that for distinct $i,j$ the central distances satisfy
$$
   \rho(H_i^+,H_j^+)=\rho(H_i^-,H_j^-)
       <\rho(H_i^+,H_j^-)=\rho(H_i^-,H_j^+).
$$
In particular the points equidistant to the two ends of any one swap are exactly the fixed points. Coherent signs matter for two-point components.

**Residual arrows.** At a generic conormal pair $(M,N)$ let $E$ be the subrepresentation generated by $E^0$, and $F$ the largest subrepresentation contained in $F^0$. Generate $E$ by propagating images toward the center. Compute $F$ backwards starting with $F_0=F_0^0$, using $F_s=F_s^0\cap M_e^{-1}(F_t)$ on the unique outgoing arrow. For every ramified $H$ we have $E\subset H\subset F$. The raw spaces $F^0$ need not themselves be a subrepresentation.

The arrows on $F/E$ are general up to adapted bases. Here is a proof of the needed genericity. The branch divisor is a cone, by simultaneous scalar multiplication of the arrows. Let $\widehat{\mathcal D}$ be the affine cone over its Gauss image. For generic nonzero $N$ the conormal pairs are dense over $N$ in the linear space $(T_N\widehat{\mathcal D})^\perp$. Indeed $N(M)=0$ by conicity. Differentiation gives $\dot N(M)=0$ since $N(\dot M)=0$. The projection to the cone is generically submersive by separability, and the total conormal space has dimension $\dim\mathcal A$, giving equality of dimensions with the annihilator bundle.

At a smooth point of constant outgoing ranks, differentiating the joint matrix into each $V_s$ sends its kernel into its image. In particular $\dot N_e(F^0_t)\subset E_s^0$. Hence every independent perturbation $X_e$ vanishing on $E_s$ with image in $F_t$ belongs to this annihilator under the trace pairing. Such perturbations keep $E,F$ unchanged by their two recursions and induce arbitrary arrow changes on $F/E$. More precisely take the vector bundle of such $X$ over the open of fixed ranks of $E,F$. The map $(M,N,X)\mapsto(M+X,N)$ lands in the conormal closure and is dominant since $X=0$ recovers the original pair. At general $X$ the pair remains generic while the residual arrows are general. All residual solutions lift to solutions of the original problem. Thus the residual problem is finite and nonempty, and at every such $H$,
$$
                  H/E\perp F/H
$$
by generic smoothness of the single incidence. As in the [primitive proof](Primitive.md), perpendicularity means vanishing of both kernel and cokernel of the vertex-to-arrow differential.

**A common nonzero tangent restriction.** At a ramified solution $H$ take a nonzero tangent $f:H\to V/H$, unique up to scale. In the graph coordinates of §3 its obstruction to lifting at fixed arrows to order two is the class of $(f_tB_e f_s)_e$ modulo the vertex-to-arrow image. Pairing with $N$ gives a nonzero scalar. Otherwise the unique obstruction functional vanishes, giving a lift over the truncated ring modulo $\epsilon^3$, impossible for the geometric local algebra of length two. In particular a nonzero $f$ cannot vanish on $E$ or take values in $F/H$, by tracing against $N$.

In fact the composite $f^*:E\to V/F$ is nonzero. Otherwise $f|_E$ maps into $F/H$ and extends to a morphism $H\to F/H$ by the vanishing of $\mathrm{Ext}^1(H/E,F/H)$. This extension must vanish by the previous paragraph, forcing $f$ to vanish on $E$, again impossible.

**The branch with constant ranks.** At two distinct ramified points $H_i,H_j$ over the generic divisor the pair stalk has dimension one, with transverse node after completed strict base change, from $s_i^2=s_j^2$. Use a common graph chart at each vertex, possible by a common complement. The graph chart can be chosen over the constants. Transversality of a complement to both special planes is open on frames and achievable over the geometric residue field, so constant frames satisfying it exist by density. In the equation $W_eY_s=Y_t A'_e$ pivot on the special ranks of $Y_v$ to make $Y_v=\operatorname{diag}(1,Z_v)$ with the identity of the pivot size and $Z_v=0$ at the special point. The accompanying basis changes in $W_e,A'_e$ are invertible changes of free variables. Three blocks can be eliminated, leaving $W_{22,e}Z_s=Z_t A'_{22,e}$. The coefficient ring of the zero section is a localization of a polynomial ring. These computations take place in the total pair stalk. Localizing the base at its divisor adds no equations.

If this coefficient ring had local dimension zero, it would be a field. Linear elimination would make the pair stalk regular, contradicting the node. Thus the zero section, which imposes all special ranks, has dimension one and contains a branch after completion and separable residue extension.

Use a common parameter $s$ with base parameter $s^2$. At each ramified point the two sheets have opposite derivatives $\pm f_i$. Constancy of rank on a branch implies equality of the corresponding signed derivatives on
$$
       H_i\cap H_j\longrightarrow V/(H_i+H_j).
$$
Indeed the derivative of a constant-rank matrix sends its kernel into its image. Restriction and projection give equality of the signed $f_i^*,f_j^*$. All of these maps are nonzero, so the signs can be chosen at once by comparison with the first map. Then only the equal-sign branch can have constant ranks. The other branch increases some displacement coordinate and decreases none by specialization. Its central distance must be strictly larger because the center determines the whole profile. This proves the comparison.

## 5. Finding inertia inside a complete component

The components are now cliques. We exhibit a balanced problem parametrizing them and a branch at which the component is fixed but a point of it moves. Merely having a ramification divisor on a parameter space recording one component is insufficient. It could be contracted on forgetting that component.

### 5.1. The component problem

If $\beta=0$, choose the transformed solution $T$. Write $U=V/T$. Its class consists of the original $H$ with
$$
 \dim(H\cap T)=a+y=\alpha,\qquad
 \dim((H+T)/T)=x.
$$
Indeed the two subobjects involved, $H\cap T$ in $H$ and $(H+T)/H$ in $V/H$, have the unique dimensions singled out by [§3 of the primitive proof](Primitive.md). The unique splitting then recovers $T=T_H$. Write $I_H=H\cap T$, $J_H=(H+T)/T$. For distinct $H,P$ over this $T$ one has
$$
                   I_H+I_P=T,\qquad J_H\cap J_P=0 .
$$
Their intersections inside $T$ have dimension at least $2\alpha-t=a$ and lie in $H\cap P$ of dimension $a$. Hence equality holds and projecting $H+P$ gives dimension $2x$.

If $\beta\ne0$, move to the transformed problem. A complete Johnson component has $r=1$ or $s=1$. For $r=1$ the unique intersection at a vertex is shared along every edge and hence across the component. Its dimension is $t-\beta$. Every solution containing this intersection is in the component by minimality of central distance. Conversely the common sum of dimension $t+\beta$ serves when $s=1$. The two dimensions are balanced by the pairing table, and transitivity gives all solutions of the smaller problem. The common subspace is read off from a pair in the component. Call it $T$ in both cases. Over $T$ the residual problem is respectively that of $\beta$-subobjects of $V/T$ with pairwise zero intersections, or dimension-$t$ subobjects of $T$ with every distinct pair spanning $T$.

### 5.2. Extension coordinates

In a chart of the incidence with $T$ marked there are free coordinates for $T$, $U=V/T$, the vertex subspaces, and the extension entries $B_e:U_s\to T_t$. They are independent. First suppose $\beta=0$. For variable extensions the incidence for a point over $T$ is a vector bundle over
$$
             \operatorname{Gr}_{\alpha}(T)\times\operatorname{Gr}_x(U),
$$
where the Grassmannians denote varieties of subrepresentations. In fact over $I,J$ a lift has vertex maps $f_v:J_v\to T_v/I_v$ satisfying
$$
 \overline T_e f_s-f_t U_e|_{J_s}+\pi_{I_t} B_e|_{J_s}=0 .
$$
The bundle map in $f,B$ is surjective by varying the extension entries. This makes no independence assumption on the choices $I,J$ at **fixed** extension.

Over the algebraic closure of the coefficient field of all coordinates except $B$, the two factors are smooth and equidimensional by generic smoothness. Their geometric components are irreducible and permuted transitively on the product. Indeed the two single incidences are integral in independent variables over algebraically closed constants, so the product is integral before geometric base change. Every component of the extension incidence dominates the $B$-space since some component does by existence and all are conjugate. Its geometric generic fiber is finite, by the description in §5.1.

If both factors are geometrically connected, over that algebraic closure the resulting cover of affine extension space is integral of degree $m>1$. By §3 it ramifies along a divisor. This descends to a divisor in the marked chart which dominates the other coordinates. One can define the divisor over a finite extension of the coefficient field, contract and take closure. An unramified cover would stay unramified under the separable constant extension. The marked map forgetting $T$ is étale at this generic divisor because $T\perp U$ is independent of $B$. Thus its image is a divisor on the full arrow space. Inertia at a suitable prolongation fixes $T$ and moves a point over it.

If a factor is disconnected, sending $H$ to the component containing its $I_H$ or $J_H$ is onto by dominance. The map is an equivariant bijection by double transitivity on the clique. The component action is unchanged by the independent transcendental parameters. Every pair of distinct components admits a spanning pair in the first factor or a disjoint pair in the second. These are open conditions, so they hold at a general pair in any two different components. In §5.3 we show that the corresponding component ramification still gives a divisor downstairs. This argument will include the finite residual problems when $\beta\ne0$.

### 5.3. A component ramification lemma

Let $X\to B$ be a single incidence for a free-arrow representation of dimensions $p+q$ with prescribed dimension $p$, of generic relative dimension $l=\langle p,q\rangle\ge0$. Suppose it is dominant, there are at least two geometric generic components and a general pair in different components spans the ambient representation at every vertex. Then over a ramification divisor of the component field the ambient representation has a filtration with successive dimensions
$$
                            p-q,\ q,\ q .
$$
The first and second factors are general representatives, and the last two are isomorphic. In the dual case, where a general pair from different components has zero intersection, the dimensions are $p,p,q-p$, with the first two factors isomorphic. Only the appropriate variant of the lemma is used each time.

**Proof.** Normalize $B$ in the relative algebraic closure of its function field in that of $X$, obtaining $B'$. Since $X$ is normal, it maps to $B'$. At the generic point the geometric points of this finite cover are precisely the components. Indeed the smooth projective generic fiber has a ring of global functions which after algebraic closure gives one scalar factor per connected component. Before extension this is a field, and every element algebraic over the base is regular on the normal generic fiber. Each connected component is irreducible by smoothness.

By §3 some prime of $B'$ ramifies over an affine divisor. Take a divisor $R$ of $X$ above the generic point of this prime. It exists by proper surjectivity and the principal ideal theorem for the pullback of a local parameter. Let $e\ge2$ be its total ramification order over the base divisor. The map to $B$ is flat over the base DVR and its self-product is reduced because the generic fiber is smooth. At the DVR of $R$ the module of relative differentials has free rank $l$ and one torsion summand of exponent $e-1$. Lift separating parameters of the base divisor and a separating transcendence basis of the remaining residue extension. Together with a parameter $\pi$ of $R$ these give differential coordinates since the reduced divisor map is generically smooth. The remaining base parameter pulls back to a unit times $\pi^e$. Its differential has coefficient a unit times $\pi^{e-1}$ in the normal direction, with all other coefficients divisible by $\pi^e$.

Apply the graph calculation of §3 at the generic point of the diagonal of $R$. The Smith argument still applies with $l$ free variables. It gives $e=2$, with a localization of
$$
              \mathcal O_{X,R}[z_1,\ldots,z_l,z]/(\pi z)
$$
as the local model. By multiplicativity of ramification orders, $X\to B'$ has order one here and is smooth at the generic point of $R$ by the same differential calculation. The closed subspace $X\times_{B'}X$ is smooth there at the diagonal pair and has full dimension $\dim B+2l$, accounting for one branch. Both branches dominate $B$ by flatness over the original base DVR. The other branch generically has different images in $B'$, hence has spanning pairs. Such pairs are generic in the corresponding products of components by the dimension $2l$ in the geometric generic fiber.

No pair in the same geometric generic component spans. To see this, the locus of pairs with full sum is a single fixed-profile stratum, irreducible by the bundle count. Its generic fiber is integral over the base field and contains pairs from different geometric components. The same-component and different-component loci are disjoint open and closed loci defined over that field, by descent of the finite component set. Thus the first cannot meet the spanning stratum generically.

In the **changed** coordinates the branch $z=0$ uses the generic diagonal coefficient point of $X$. Its graph is an ordinary tangent morphism there. A surjective such morphism would give a formal arc on the smooth geometric generic fiber, in the same component, with that tangent. At each vertex a full-rank minor at first order would give a spanning pair in the same component over a field extension, impossible by the preceding paragraph. Thus the spanning branch must be $\pi=0$. Its graph matrix is a general vector in the tangent kernel at generic $R$, because all $l+1$ coordinates are free modulo $\pi$. In particular a general such tangent $f:I\to V/I$ is surjective.

The incidence of triples $(V,I,[f])$ with a surjective tangent is irreducible of dimension $\dim B+2l-1$. Indeed the projective full-rank vertex maps contribute $\sum_v p_v q_v-1$ parameters. The morphism equations for fixed such maps impose $\sum_{e:s\to t}p_s q_t$ independent conditions by surjectivity of $f_t$. Over generic $R$ the fiber contains an open of a projective space of dimension $l$. Since $\dim R=\dim B+l-1$, this already gives the full dimension. Hence the triple is generic in the surjective incidence. In adapted coordinates the arrows on the kernel and the image are independent and general, and the quotient of $I$ is identified with $V/I$. This proves the filtration assertion. Reverse arrows and dualize to obtain the disjoint variant.

### 5.4. Returning to the original affine space

In the disconnected first-factor case of §5.2, use $p=a+y$, $q=y$ in the lemma. The general $T$ has subobjects of dimensions $a,a+y$ by §5.1. Both pair to zero with $\dim U$ by the table. Restrict the differential for $T,U$ to obtain perpendicularity for these subobjects against $U$. The quotient of the larger subobject by the smaller is perpendicular as well by the exact sequence. The successive factors really can be taken general. For instance the fixed-displacement pair of original solutions has general intersection of dimension $a$ and general exclusive blocks of dimension $x+y$. The canonical $y$-subobject in either exclusive block is general by the single incidence. Equivalently the nested pair of subobjects of $T$ exists generically, and its flag incidence over the representation space is a vector bundle with free diagonal blocks. These arguments yield $a\perp\dim U$ and $y\perp\dim U$ as statements for independent general representatives.

Thus at the divisor furnished by §5.3 the filtration of the specialized $T$ has all its factors perpendicular to an independent general $U$, so $T\perp U$ remains true. In the disconnected second-factor case use the disjoint version, giving general factors $x,x,c$ for $U$. At generic $U$ there are subobjects of sizes $x,2x$ by §5.1. Project to the corresponding quotients and use the table and the exact sequence to get $T$ perpendicular to the general $x,c$ factors. Again $T\perp U$ at this component divisor. The same reasoning in the two cases of §5.1 with $\beta\ne0$ uses the obvious nested dimensions for a pair of disjoint or spanning solutions. More explicitly the common intersection case gives factors $\beta,\beta,c'$ in $U$ with $c'=n-t-\beta$, and the common sum case gives $t-\beta,\beta,\beta$ in $T$. All the required pairings are zero by the original table.

The divisor of the smaller problem therefore stays a divisor when we adjoin the other independent parameters and forget the marked $T$. The forgetful map is étale there by $T\perp U$. The residual component field is the point field of the clique by the equivariant bijection of §5.2 or the actual finite residual problem of §5.1. Thus a suitable inertia element fixes the marked component and moves a point in it. Combined with §§3–4 this proves the required existence of a swap inside the component.

## 6. The exact action over complete components

Let $\mathcal R$ be all conjugates of the divisorial inertia generators. An element interchanging two members of one clique has all its swaps inside cliques, by §3. By §4 it swaps at most one pair in any clique since distances there are constant off the diagonal. It is determined by any one of its swapped pairs. Indeed that pair determines the fixed points as its bisector, and the remaining points in each clique must be interchanged.

There is such a generator by §5. Since the nearest pairs are one orbit, every pair in every clique occurs in exactly one such generator. Let $\Sigma_i$ be exactly those generators interchanging two distinct members of $C_i$. They generate a group $H_i$ fixing the set of cliques pointwise and inducing the full $S_m$ on $C_i$. Conjugation by $H_i$ is transitive on $\Sigma_i$. Any overlap of $\Sigma_i$ with $\Sigma_j$ implies equality since the two groups fix the clique indices. These equalities partition the indices into classes $\mathcal B$, permuted by the group $Q$ on the components. The generators in $\Sigma_i$ act precisely in the cliques of $B(i)$.

For $m\ge3$, any element of $H_i$ trivial on $C_i$ centralizes each of its generators by uniqueness. Its restriction to every other clique of $B(i)$ is central in $S_m$, hence trivial. Thus $H_i$ is a single $S_m$ acting on those cliques, with its transpositions matching up. Isomorphisms preserving transpositions are induced by bijections of letters. Indeed transpositions are the edges of a complete graph, with noncommuting pairs precisely the incident ones. The maximal sets of pairwise incident edges are stars and triangles. For $m\ge5$ stars are larger. At $m=4$ they generate $S_4$ while triangles generate $S_3$. At $m=3$ every edge permutation comes from a vertex permutation. Hence we can choose common letter coordinates over a class.

Between two cliques of that class there are two $H_i$-orbits, the matching and its complement. The distances on the two orbits are different by §4 applied to a common transposition. The matching is recognizable by its valency one for $m\ge3$. For $m=2$ there is just one generator on the class. The simultaneous choice of signs in §4 gives a common labeling, and equal labels give the shorter distance. Thus in every case the whole group transports the matchings. A group element uses the same label permutation at all indices of a class. A singleton class has no constraint.

The different $H_i$ for distinct classes have disjoint supports. They supply the entire product of symmetric groups, and any chosen lift of an element of $Q$ can be corrected by that product to preserve label coordinates. Consequently the action is exactly the one in §1 with $j=1$, over the smaller balanced component problem.

## 7. Passing through a noncomplete Johnson component

Suppose the nearest components are noncomplete. Work with the transformed problem. Set $N=r+s$, $l=\min(r,s)\ge2$ and $u=\max(r,s)$. For each edge of solutions take their intersection of dimension $t-\beta$ or their sum of dimension $t+\beta$. Both problems are balanced by the pairing table and nonempty. All solutions of the new problems arise this way by transitivity.

Consider first the intersection $J$ of an edge at $L$. Any transformed solution containing $J$ has central distance from $L$ at most $\beta_0$, so if distinct it is a neighbor with intersection exactly $J$. All these solutions lie in the same component. By the rectangle of choices in the [label argument](Primitive.md), they are exactly the $r$-subsets extending the $(r-1)$-subset obtained by removing the label corresponding to $J$ from $L$. Their collection determines $J$ as the intersection of any two of them. Conversely every $(r-1)$-subset is obtained. Dually the sums correspond to $(r+1)$-subsets, or by taking complements, to $(s-1)$-subsets.

Use the intersection problem when $r\le s$ and the sum problem otherwise. The new problem has degree
$$
                     d' = d\,l/(u+1)<d .
$$
Thus we have two Galois actions on subsets of the **same family of label sets**, one on the $l$-subsets and the smaller on the $(l-1)$-subsets. Here and throughout take the disjoint union indexed by connected components, retaining the component index even if the same isomorphism class occurs among the letters in two components. Each auxiliary intersection or sum determines the component by its incident old solutions. Thus the two actions have the same kernel since the subset actions are faithful on letters. The smaller action has an invariant partition into families with induced stabilizer action $S_N$ on $(l-1)$-subsets. This action is primitive because $2(l-1)<N$, and its degree is at least four. We do not need these families to be nearest components in the new problem.

### Reordering two levels

We need the following group lemma. Let $G$ in $\mathcal W$ have an invariant partition $\mathcal P$ such that the stabilizer of a part acts primitively on it, in degree at least four. Then the action on the parts belongs to $\mathcal W$, and $G$ can be written with $\mathcal P$ as its final level, using that actual induced action and possibly some synchronization.

For precision recall the invariant partitions of $S_b$ on the $j$-subsets, $1\le j\le b/2$. Only complementary pairs can give a proper nontrivial one, and only if $2j=b$. Indeed a block containing $A,A'$ contains the orbit of either under the subgroup generated by their two stabilizers. For distinct noncomplementary subsets the union of the complete graphs on $A,A^c,A',(A')^c$ is connected. Its transpositions generate $S_b$. If only complements occur we have the asserted pair partition.

Prove the lemma by induction on the construction of $\mathcal W$. Write the final coordinates as $(i,x)\in I\times X$, with label group $S_b$ acting on $X$ as above, old group $Q$ on $I$, and synchronization partition $\mathcal B$. Write $\mathcal C$ for the partition by $i$. Its intersection with a part of $\mathcal P$ gives an invariant partition of that part under its stabilizer. By primitivity either $\mathcal P$ refines $\mathcal C$, or each part meets each fiber of $\mathcal C$ at most once.

If $\mathcal P$ refines $\mathcal C$, the subset-action observation and the lower bound four force equality. Otherwise each part projects injectively into $I$. Two of its points must lie over indices of the same synchronization class, since independent transitivity at one index would contradict injectivity. The projections give an invariant partition $\mathcal L$ of $I$. To see this, between two indices that are related, the pairs of labels occurring in a common part form an equivariant matching by diagonal transitivity and injectivity at both indices. These matchings compose by transitivity of the equivalence. Each projected set is an entire class of this relation.

A matching commuting with every letter permutation is either identity or, when $2j=b$, complement. Indeed the subset stabilizer fixes only those possible subsets. Within a class of $\mathcal L$ the indices joined by identity form an invariant equivalence with at most two parts, by composition. It is preserved by the setwise stabilizer in $Q$ since $Q$ lifts with identity transport on $X$. This stabilizer acts primitively, as it contains the primitive action from the corresponding part of $\mathcal P$ via its injective projection. Its degree is at least four, so the identity equivalence is universal there. The parts of $\mathcal P$ are therefore $L\times\{x\}$ with $L\in\mathcal L$, and the induced action on each is exactly the one from $Q_L$ on $L$.

Apply induction on $Q$ to $\mathcal L$. In suitable coordinates $I=J\times Y$, the old group is a product of copies of the induced action on $Y$, one per class of a partition $\mathcal D$ of $J$, extended by the group on $J$. Since $\mathcal L$ refines $\mathcal B$, the latter descends to a partition of $J$. The permutations of $Y$ fix all these classes and commute with the label factors acting on $X$. We may therefore put $X$ first over $J$ with the descended partition, and $Y$ last over $J\times X$ with the pullback of $\mathcal D$. This is precisely the required description with $\mathcal P$ last.

### Restoring the original letters

By induction on degree the smaller Schubert action belongs to $\mathcal W$. Apply the lemma to its partition by label sets. It gives coordinates with identity transport on the $(l-1)$-subsets for a transitive group of lifts of the action on parts. Choose actual letter coordinates in one part and carry them to the others by these lifts. Every lift is a genuine Galois permutation transporting the original letter sets. Agreement on all $(l-1)$-subsets forces agreement on letters. Thus in these common coordinates the independent factors in the lemma act by precisely the corresponding letter permutations, synchronized on the indicated classes. Replacing the $(l-1)$-subsets by $l$-subsets gives the original action, also in $\mathcal W$. No theorem on abstract automorphisms of symmetric groups is required.

Degree one starts the induction, §6 treats complete components and this section treats the rest. This proves the recursive restriction.

## 8. Reading the group from the configurations

**Chain criterion.** For a full wreath product at the last step, any block meeting two last-level fibers contains each fiber that it meets. Independent permutations in one of them fix a point of the block elsewhere, hence preserve the block and fill out the fiber. Thus every invariant partition either refines the last level or is the inverse image of a partition of the preceding action. The refinements are ordered by the subset-action observation in §7, including the possible complementary pairs. Induction gives a chain.

Conversely suppose a class of size greater than one is synchronized at some step. At that stage, equality of the subset coordinate over indices of the same class defines an invariant equivalence incomparable with the partition by index. Pull them both back through any later stages. The final action cannot have a chain of invariant partitions. Therefore the chain condition on the original problem is exactly the condition under which this construction uses only full wreath products. Equivalently, finding two incomparable admissible sets in the [triple test](Blocks.md) for an actual problem would disprove this direction of the full wreath assertion.

**Recovery from ordered triples.** A permutation group is called 3-closed if every permutation that sends each ordered triple to another in its own orbit belongs to the group. Repeated entries are allowed. Every group in $\mathcal W$ is 3-closed.

First consider $S_N$ on $j$-subsets. The assertion for $j=1$ is immediate. For $j\ge2$, preserving pair orbits preserves the adjacency relation of the Johnson graph. Maximal cliques are the stars of all subsets containing a fixed $(j-1)$-subset and the tops of all subsets contained in a fixed $(j+1)$-subset. Indeed relative to an edge every common neighbor contains the shared intersection or lies in the sum of the two sets, and new choices of opposite kinds cannot be adjacent. A triple of distinct members of a star has common intersection of size $j-1$. A triple in a top has common intersection of size $j-2$. Thus a permutation preserving triple orbits preserves stars even when $N=2j$. It induces a permutation of $(j-1)$-subsets preserving adjacency by intersection of stars. At every subsequent step the stars are the larger maximal cliques, so one descends to single letters. A subset is determined by its immediate predecessors, recovering the original permutation from that on letters.

Now suppose the assertion holds on $I$. A permutation preserving all triple orbits on $I\times Y$ preserves the partition by $I$ and acts on $I$ by a permutation preserving all triple orbits, since any triple of indices has lifts. After applying an element of $Q$ we may assume each index fixed. On each fiber the restriction preserves the orbits of $S_N$ on triples, so is induced by a letter permutation. Over two indices in the same synchronization class the relation of equal label is invariant under the whole group, so it is preserved. Hence the letter permutations are the same there. This proves the assertion.

For ordinary Schubert problems use the three-subspace normal form in [the last section of the block note](Blocks.md). A permutation lies in the geometric group precisely when on every triple it preserves, at every vertex, the dimensions of the pairwise intersections, the triple intersection and the total sum. This is a finite prescription from the input. Determine $d$ by Schubert calculus, label all $d$ points, and find one realizable list of these dimensions. Such a list can in principle be found by finite enumeration and polynomial tests with all $d$ planes at once. Require the planes distinct by the pair tests. For triple sums use another projection onto the sum of a pair and the third plane. For intersections use the same construction on the annihilators, represented by the transposes of $1-P$ for idempotents $P$. At a marked flag step first obtain an idempotent onto the flag space by taking a sum with the zero space, since a cut flag matrix need not itself be idempotent. This yields the intersections with the flag and supplies the configuration data for the marked arm vertices. Use consistently the marked star of [Primitive, §1](Primitive.md). Taking the permutations preserving the realizable list recovers the group up to relabeling. This prescription is meant to establish determination in principle. It can be much more expensive than the full-symmetry test.

The geometric group over algebraically closed constants lies in the arithmetic group, and the arithmetic group preserves all these dimensions. Thus they agree. To compare constants of different transcendence degree, one embedding carrying all the independent entries to their namesakes identifies the finite solution configurations, as in [the rational coefficient argument](Blocks.md). This concerns generic independent flags, with no assertion on arithmetic specializations.

This recovery uses ranks **also on the arms** and the dimensions of sums. The [question of Billey and Vakil, §7](https://math.stanford.edu/~vakil/files/flagsdec28.pdf#page=27) asks about dimensions of intersections in the ambient space alone. Removing the additional ranks requires another argument. The [rank-table proof](RankTable.md) takes that step using equilateral triples.

## 9. Verification boundary

The profile theorem, rank bounds, polynomial realization of pair tables and the order isomorphism describing all invariant equivalences are checked in Lean for the independent Grassmannian problem. The quiver transform, rectangle of choices, branch calculations on unrestricted arrows, component ramification lemma, induction, and 3-closure proof above are written mathematics. They need independent scrutiny, in particular the use of the changed diagonal coordinates in §5.3 and the passage from local actions to the global group. The geometric question left by this proof is whether two incomparable invariant partitions are possible. The abstract construction permits them. No example of such an ordinary Grassmannian problem is asserted.
