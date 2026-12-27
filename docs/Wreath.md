# Full wreath products from independent flags

**Status.** Ordinary proofs, with a short argument for the inverse problem that is independent of the recursive classification, the rank-table theorem, and even the all-rank double-transitivity theorem. The [four-rectangle family](../ThreeGlobal/ExchangeExample.lean) has a Lean proof. The field independence criteria and the realization step given the required extension data also have Lean proofs. This does not yet construct those data from arbitrary flags. See [the verification guide](RecursionLean.md) for the scope of the formalization.

## 1. The inverse problem on ordinary Grassmannians

Work with geometric generic monodromy over algebraically closed constants of characteristic zero. In a wreath product below the outer group permutes blocks and the inner group acts on each block in its specified permutation action.

**Existence theorem.** Every iterated imprimitive wreath product of symmetric groups acting on subsets of a fixed size at each stage occurs as the monodromy of an ordinary Grassmannian Schubert problem.

This is the Grassmannian existence direction in the [Sottile–Yahl survey](https://doi.org/10.1016/j.exmath.2025.125731), see [preprint Conjecture 18](https://arxiv.org/pdf/2108.07905v2#page=25). We prove equality in the inclusion discussed immediately after [preprint Proposition 22](https://arxiv.org/pdf/2108.07905v2#page=28). That proposition, drawing on [Sottile, Williams and Ying, Theorem 3.8](https://arxiv.org/pdf/1910.06843v2#page=18), already supplies the construction and the upper bound. The step required here is independence of the different copies of the inner cover.

Use the following flag construction. Let $A\subset S\subset U$, put $q=\operatorname{codim} S$, $n=\dim(S/A)$, and associate to a full flag $F$ of $U$ the flag with steps
$$
                  ((A+F_{q+j})\cap S)/A,\qquad 1\le j\le n.
$$
Use the domain $F_q\oplus S=U$, $F_{q+n}\oplus A=U$. On this domain the map is a product projection with irreducible rational fiber. Indeed choose a splitting $U=A\oplus M\oplus C$ with $S=A\oplus M$. Write $F_{q+n}$ as the graph of a linear map $M\oplus C\to A$. In this graph $F_q$ projects to the graph of a map $C\to M$. The lower steps specify a flag in $C$, the upper ones a flag in $A$, and the middle ones a flag in $M$ via the quotient by the second graph. These choices are independent and reversible. The same argument works on products and after replacing any target flag by its reversed annihilator.

### Separation lemma

Let $X=\prod_t\operatorname{Fl}(U_t)$ and use finitely many systems of these maps, indexed by $p$, with intervals $A_{pt}\subset S_{pt}$. Take a finite Galois extension of each target function field and pull it back to the function field of $X$. Suppose
$$
             A_{p't}\not\subset S_{pt}\quad
                  \text{for every }p\ne p'\text{ and every }t .
$$
Then the compositum has Galois group the direct product of those Galois groups.

First, an individual group is unchanged by the purely transcendental extension just proved. Each branch divisor on the whole source of a pulled back field is invariant under two types of changes of the $t$th flag. We may use transformations fixing $S_{pt}$ pointwise or transformations inducing the identity modulo $A_{pt}$ and preserving $A_{pt}$. These preserve the rational map. They lift to the field by acting trivially on the inner extension in the tensor product, hence preserve the branch locus of the normalization. Each connected one-parameter subgroup fixes every component.

A shared branch divisor for $p,p'$ would therefore be invariant under all elementary matrices acting independently on each $U_t$. Indeed take a basis with $e_1\in A_{p't}\setminus S_{pt}$ and with the other vectors spanning a hyperplane containing $S_{pt}$. The first group for $p$ contains $1+xE_{i1}$, $i\ne1$. The second for $p'$ contains $1+xE_{1j}$, $j\ne1$. Commutators give the remaining elementary matrices. They generate the special linear group, transitive on the flags. This is impossible for a proper nonempty divisor. This argument includes divisors in the complement of the domains of definition.

For completeness, a nontrivial finite extension of a flag-product function field must ramify at a divisor. Restrict to the large affine cell and use the following elementary affine-space argument. Regard the last variable as a coordinate on a line over the field of the others. Finite places come from affine divisors by clearing denominators. If there is no ramification there, after extension to an algebraic closure of the other variables' field each connected cover of the line can ramify only at infinity. [Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B) forces degree one in characteristic zero. Thus the original extension comes from a finite constant extension in this last variable, by taking the relative algebraic closure of the coefficient field. Ramification in that smaller extension persists under adjoining a variable. Induct down to the algebraically closed constants.

The intersection of one field with the compositum of all the others is unramified at every divisor, because the branch supports are disjoint and composita of unramified extensions of a discrete valuation ring remain unramified. Thus this intersection is trivial. Induction proves joint independence. Merely checking pairwise field intersections would not suffice.

### The four-rectangle construction

Let $1\le u<v$ and let the inner problem be arbitrary on $\operatorname{Gr}(m,n)$, with group $P$. In a space of dimension $2v+n$ take the problem of $(2u+m)$-planes $H$ meeting two general $v$-planes in dimension at least $u$, and two general codimension-$v$ spaces in dimension at least $u+m$. Append the inner partitions unchanged on additional independent flags. These are precisely the conditions of Sottile–Yahl's proposition in this notation.

Write $\Lambda$ for the sum of the first two spaces and $M$ for the intersection of the last two, of dimensions $2v,n$. They are complementary. The conditions force $\dim(H\cap\Lambda)\ge2u$ and $\dim(H\cap M)\ge m$ by elementary dimension bounds. Hence $H=h\oplus D$ with $h\subset\Lambda$, $D\subset M$. The outer solution $h$ meets each of four general $v$-planes in $\Lambda$ in dimension at least $u$. The last two planes are the intersections of the codimension-$v$ inputs with $\Lambda$. Conversely a general ordered splitting and these four planes reconstruct the four inputs. The extra splitting, frame and flag parameters are purely transcendental over the four-plane problem in coordinates.

Use the first two planes as coordinate summands. The others are graphs of invertible maps which after identification are the identity and a generic matrix. Thus $h$ is two copies of the span of $u$ of the $v$ eigenlines. The cover ordering the eigenlines is irreducible, parametrized by ordered independent lines and distinct nonzero eigenvalues. The outer group is the full $S_v$ on $u$-subsets, as in [Vakil, §§3.13–3.14](https://annals.math.princeton.edu/wp-content/uploads/annals-v164-n2-p03.pdf#page=19).

Over an algebraic closure of the outer parameter field use the interval $h\subset h+M$ for each inner flag. At the relevant steps $q+j$, where $q=2v-2u$, the intersections of $H$ with the flag identify with the intersections of $D$ with the induced flag in $M$, since $F_{q+j}\cap h=0$. Here $j=n-m+i-\mu_i$ for an inner row $i$ of a partition $\mu$. For $h\ne h'$ one has $h'\not\subset h+M$. The separation lemma therefore gives all $\binom vu$ independent copies of $P$ even after this extension of constants. The outer group still occurs as quotient over the original field. For the upper inclusion, mark one outer solution $h_0$. In adapted bases its induced flags are independent generic flags, and extending the algebraically closed constant field of a geometric generic cover leaves the group unchanged by geometric integrality. Thus the action of the stabilizer inside this block is contained in $P$. Label the other blocks by actual group elements transporting $h_0$ to their outer solutions. Every transport between two blocks, conjugated back by these identifications, belongs to the first stabilizer. This puts all the inner permutations in $P$ in the specified labeling. The upper inclusion now has the same order on both sides, giving
$$
                       P^{\binom vu}\rtimes S_v
$$
in the stated action. Starting with the eigenline construction and adjoining outer actions recursively proves the existence theorem. Trivial factors can be omitted. The [separate forward argument](Full.md) treats the assertion that all Grassmannian groups arise by these operations.

## 2. An inner Schubert cover needs at least three flag variables at a branch divisor

We need a little more for an arbitrary [SWY composition](Composition.md), where some of the inner flags share their initial steps with outer conditions.

Say that a divisor uses a flag variable if it is not the inverse image of a divisor after forgetting that variable. Equivalently it is not invariant under independent changes of basis on that factor. Any branch divisor of the splitting field of a Schubert problem with independent complete flags uses at least three flags.

Indeed the branch locus is invariant under simultaneous changes of basis and its components are fixed by connectedness. One flag admits no such divisor. On two flags the only possibilities are the components of the complement of the open orbit of opposite flags. These test nonzero intersection between complementary steps, by the opposite-flag criterion. We now check that no such divisor ramifies.

Use the inward star with all proper flag steps as vertices. Write $V$ for its center and take independent linear maps on all arrows, of the appropriate successive sizes. On the open of injective maps their composites give full flags with frames of all the proper steps, a smooth extension with purely transcendental generic fiber. For each step prescribe the dimension of its intersection with the unknown plane in the exact Schubert position. The single incidence of subrepresentations is a vector bundle over the product of vertex Grassmannians, and proper over the arrow space. Its function field is that of the solution cover after adjoining the frames. Indeed all generic intersections have the prescribed dimensions and hence supply the unique subrepresentation above the solution plane.

On the injective open the test for complementary steps to meet is the determinant formed by concatenating the two composite matrices leading from those steps to the center. It is nonzero generically. On any adapted chart of the single incidence choose bases at the vertices carrying the selected subspaces to the coordinate ones. This changes the determinant by a unit. The allowed arrow entries are now free coordinates, with the forbidden blocks zero. The determinant has degree at most one in **each** free entry. To see this expand along the first block of columns, obtaining products of one minor for each path. Cauchy–Binet expands each into products of one minor of each arrow in that path. The two paths are on distinct arms. Every entry thus occurs at most linearly. The resulting polynomial has constant coefficients in these coordinates. Such a nonzero polynomial is squarefree, since squaring any nonconstant factor would force degree at least two in some variable.

The incidence is finite above the generic point of a divisor on the base. Otherwise a proper closed subset of the integral incidence would have at least the dimension of the incidence, by equality of the two total dimensions. The normal incidence therefore sees every prime extending this valuation. The multiplicities just computed are one. Residue extensions are separable in characteristic zero, so there is no ramification there, also in the Galois closure. Since extending by independent frames does not remove a ramification index, this excludes every putative two-flag branch divisor.

## 3. Independence for all compositions

Use the notation of the [outer tuple construction](Composition.md) and let $Q$ denote its geometric Galois group. Let $P$ be the group of the inner problem $\rho$. We prove
$$
                 G_{\lambda\circ\rho}=P^{\delta(\lambda)}\rtimes Q
$$
with the natural action on the fibers. The separate [transfer argument](OuterTransfer.md) concerns $Q=G_\lambda$. The equality with $Q$ here does not require the rank-table theorem.

### 3.1. How many inner variables could the two tuples share?

For distinct outer tuples $A,B$ and $A',B'$ over the same generic data, both $A\ne A'$ and $B\ne B'$ by the kernel conditions (1) of the composition note. Write
$$
 p=a-\dim(A\cap A'),\quad s=b-\dim(B\cap B'),\quad
 t_i=a_i-\dim(A_i\cap A_i'),\quad T=\sum t_i .
$$
Here $s$ denotes displacement, independently of the length of a list in the input. Put $z=c+d>0$. We claim
$$
                t_i\le s,\qquad p=\min(T,s+z).
$$
The first inequality follows because $A_i$ pairs with $B'$ through $B'/(B\cap B')$ and its kernel is exactly $A_i\cap A_i'$. In the second, take the quotient by the sum of those common spaces, of dimension $a-T$. The two available ambient spaces $B^\perp,(B')^\perp$ become spaces of dimension $T+z$ with intersection dimension $T+z-s$. The two remaining $T$-planes are general there. They intersect in dimension $\max(0,T-z-s)$ by first intersecting each with the common ambient subspace. This gives the claim.

Here is why the general-position statement is valid, including on an individual component of the pair incidence. Fix the $B$ data and the common spaces of the $A_i$. The $t_i$ extra vectors on the two sides vary freely in their respective annihilators subject to independence and open conditions. The constraints of exact kernels in (1) are open after the required containment and annihilation. For each $i$ the choices of $K_i$ and its flag depend, up to linear coordinates, only on the dimensions and intersection dimension of the ordered pair $A_i,A_i'$. Indeed these pairs form a single general linear orbit with local adapted bases obtained by pivot minors. Thus the allowed completions before the open restrictions are locally a product with a fixed fiber, even if that fiber has several components. Every component dominates the vector choices. The $L_j$ completions can be left fixed. Nonempty open restrictions do not change the conclusion. In particular, a special intersection rank cannot be forced by one of the flag components. The same reasoning is valid with the two sides dualized.

For an $\alpha^i$ input the remaining flag is a flag in $V/K_i$. Its projection kernel is $(A+K_i)/K_i$. If the two projection kernels coincide, $A'\subset A+K_i$. We show this forces $p=t_i$. With the two tuples fixed, $K_i$ is general among spaces of the indicated size containing $A_i+A_i'$. This follows by the same adapted-basis argument for the ordered pair inside $K_i$. More explicitly $A\cap K_i=A_i$, and projection of a general completion modulo $A$ gives a general $b$-plane containing the prescribed $t_i$-space in the $(b+z)$-space $V/A$. Unless $A'\subset A+A_i'$ such a general plane cannot contain the remaining image of $A'$, since $z>0$. Hence $p=t_i$. Since $t_i\le s<s+z$, the formula forces $T=t_i$. So **at most one** $\alpha$ variable has equal projection kernels. Dually at most one $\beta$ variable does. For a $\gamma$ input the intervals are $A\subset B^\perp$ and $A'\subset (B')^\perp$, with $A'\not\subset B^\perp$ by the kernel condition.

### 3.2. Separation on every branch

Pass to an algebraic closure of the outer parameter field, and use the product $X$ of the remaining flag spaces. For each tuple the induced flag map on the product domain of §1 is a product projection. In particular every target branch divisor pulls back to an irreducible divisor, ramified in the pulled back splitting field, by the product coordinates. Take its closure using its own domain. Such a divisor cannot coincide with the closure of a pullback from a different tuple.

Indeed it uses at least three flag variables by §2. Thus for at least one of them the intervals are separated as in §1 for a $\gamma$ variable or the projection kernels differ for an $\alpha$ or $\beta$ variable. In the first case the proof in §1 forces invariance under arbitrary changes of that flag. Surjectivity on the product domain would give the same invariance downstairs, a contradiction.

For the second case let $D,D'$ be different kernels in a common space $U$. Take $v\in D'\setminus D$. The elementary transvections $1+t v\ell$ with $\ell(D)=0$, $\ell(v)=0$ act identically modulo $D'$, and act on $U/D$ by transvections adding multiples of the fixed nonzero image of $v$. They preserve the two projection domains. If the divisors agreed, they would preserve the first target branch divisor under this change of one flag. The target divisor is invariant under **simultaneous** change of all flags in the residual space. Conjugating therefore gives every elementary transvection on this one flag. This also works on dual flags by contragredient change of basis. Again this contradicts dependence on the indicated variable.

Nor can such a pullback closure lie in the complement of any other domain. The latter is a union of sets defined on single flag factors, while the closure depends on at least three. In particular every relevant pulled back divisor for one tuple is unramified for each of the others.

To rule out a common extension it suffices to use these divisors, even without classifying all possible boundary valuations. A subextension of the first pulled back splitting field comes by base change from a subextension of the first target splitting field, by the unchanged Galois group. Every nontrivial one ramifies at a target divisor, by §1. The ramification persists at its product pullback, where the other extensions and their compositum are unramified. This proves joint independence.

### 3.3. The permutation action over the original base

The group on the tuples is $Q$ since the remaining flags introduce only rational parameters. A point stabilizer for the action on tuples acts on its fiber through a subgroup of $P$. Indeed over the field marking that tuple one may choose rational bases of its residual space and use the induced independent flags. This realizes the fiber as a base change of the generic $\rho$ problem. Extending algebraically closed constants preserves the geometric group, since irreducible covers over algebraically closed constants stay irreducible. Choose labels in one fiber and transport them along lifts taking its tuple to every other tuple. In these coordinates the transition permutations lie in $P$, giving the wreath upper bound. The already proved direct product over algebraically closed outer parameters supplies the entire kernel. The quotient is $Q$, so the upper bound is attained.

The general arguments of §§2–3 are unnecessary for the four-rectangle construction with all inner conditions on new flags. Section 1 gives the existence direction directly.
