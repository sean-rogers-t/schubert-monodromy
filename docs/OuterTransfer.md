# The monodromy on the outer tuples is the original group

**Theorem.** Enlarge the ambient vector space in the [outer tuple problem](Composition.md) by any $z\ge0$ dimensions. The geometric generic permutation action on the tuples is permutation-isomorphic to $G_\lambda$, the action on the original Grassmannian solutions. Consequently for every positive composition in the sense of Sottile, Williams and Ying the [wreath formula](Wreath.md) becomes
$$
        G_{\lambda\circ\rho}=G_\rho^{\delta(\lambda)}\rtimes G_\lambda .
$$

**Proof status.** This is a written deduction depending on the [rank-table theorem](RankTable.md), including its use of the [recursive proof](Recursive.md). The proof of imprimitivity and the fixed-subspace counterexample in the composition note and the existence theorem in the wreath note are independent of this deduction. Here we compare two different ambient dimensions by transporting the ranks in the abstract spaces at the individual inputs. Intersections in the enlarged ambient space need not have their original dimensions.

## 1. Set-up and absence of boundary solutions

Use the composable partition of [Sottile, Williams and Ying, §2.2 and Definition 2.7](https://arxiv.org/pdf/1910.06843v2#page=10). Assume an ordinary positive-degree Schubert problem $\lambda=(\mu,\nu)$ on $\operatorname{Gr}(a,a+b)$, with $\sum_i a_i=a,\ \sum_j b_j=b,\ \ell(\mu^i)\le a_i,\ \nu^j_1\le b_j$. Work over algebraically closed constants of characteristic zero. Put
$$
 K=\bigoplus_i K_i,\quad \dim K_i=a_i+b,\qquad
 L=\bigoplus_j L_j,\quad \dim L_j=a+b_j .
$$
Fix full flags in these summands. Let X be the product of the Schubert varieties of $a_i$-planes in $K_i$ of shapes $\mu^i$ and of $b_j$-planes in $L_j$ of shapes $(\nu^j)^\top$. For a point write $A=\bigoplus A_i,\ B=\bigoplus B_j$. Then
$$
       \dim X=\sum_i(a_i b-|\mu^i|)+\sum_j(ab_j-|\nu^j|)=ab .
$$
Let $N=a+b+z,\ z\ge0$. With $\dim V=N$ take the affine frame parameter space
$$
       \mathcal P_z=\operatorname{Hom}(K,V)\times\operatorname{Hom}(L,V^*)
$$
with coordinates $R,S$. Consider the **closed** zero scheme over this space with equations
$$
           (S\ell)(Rk)=0\qquad(k\in A,\ \ell\in B).
$$
These are $ab$ equations locally on X. The projection is proper since X is projective. Fixing the summand flags causes no loss of generality. If they are allowed to vary, rational adapted bases on their big cells reduce to the displayed model with extra independent parameters.

For fixed $A,B$, let the deficiencies of $R|_A,S|_B$ be $u,v$. The codimension imposed in $\mathcal P_z$ by these ranks and the equations is
$$
\begin{aligned}
 u(N-a+u)+v(N-b+v)+(a-u)(b-v)
 &=ab+z(u+v)+u^2+uv+v^2 .
\end{aligned}
$$
The last term on the left is the cost of requiring the second image to annihilate the first among pairs of fixed ranks. Thus generic solutions have both restrictions injective. The same count excludes the complement of the product of open Schubert cells, and proves generic finiteness if the cover is dominant. On the injective locus the restrictions off A and B are still free. The map $K_i/A_i\to S(B)^*$ has size $b\times b$ and can be chosen invertible, and likewise $L_j/B_j\to R(A)^*$ of size $a\times a$. Failure of any of these open conditions costs at least one further dimension. In particular **all** points of the generic closed zero scheme are admissible, including at $z=0$. Individual frame maps from a summand are injective generically. These arguments allow $a_i=0$ or $b_j=0$.

## 2. The initial problem, degree, and group inclusion

At $z=0$, the two images are exact annihilators. Set $H=R(A)$. The rank conditions in §1 give
$$
 R(A_i)=H\cap R(K_i),\qquad
 S(B_j)=H^\perp\cap S(L_j).
$$
These are the ordinary Schubert conditions. For example, the Schubert inequalities for $\mu^i$ use positions $b+t-\mu^i_t$ for $t\le a_i$. The later inequalities are automatic and the first ones involve only the flag through $R(K_i)$. The dual statement uses $(\nu^j)^\top$.

Conversely every solution of the ordinary problem with general flags yields such a tuple. The displayed intersections have dimensions exactly $a_i,b_j$ by the open Schubert cell positions. For a general pointed solution the flags are independently general in their prescribed cells relative to H. The resulting $a_i$-planes inside H are independently general, since the flag-cell incidence is equivariant under all changes of basis of H. They therefore span H directly. The same applies to the $b_j$-planes in $H^\perp$. This argument holds simultaneously for all generic solutions by finiteness. In the other direction the general independent summand frames produce independently general partial flags, and the omitted flag data and adapted bases are purely transcendental choices on big cells. The ordinary geometric Galois group is therefore unchanged by use of these frames.

The maps by image and by intersection are inverse scheme morphisms on these open rank loci. Constant ranks give vector subbundles and the same identities hold locally over the base. The single ordinary incidence is smooth on its exact cells, with independent choices of flags over the solution plane. Its generically finite projection is generically étale in characteristic zero. Thus ordinary transversality gives a finite reduced generic zero scheme at $z=0$, with $\delta(\lambda)$ points. Equivalently the $ab$ equations have invertible differential in the X variables at each point, since the points lie on the smooth product of Schubert cells of dimension $ab$.

Choose a splitting $V=V_0\oplus Z,\ \dim V_0=a+b,\ \dim Z=z$. Embed $\mathcal P_0$ in $\mathcal P_z$ by zero extra components in $Z,Z^*$. At the embedded generic point the equations on X are **identical** to those at $z=0$. By the differential test the total zero scheme is étale there at every point of the fiber. Properness permits shrinking the base to an open $\mathcal U_z$ containing the embedded generic point over which the entire closed cover is finite étale. Its degree is $\delta(\lambda)$. This direct argument also works for $z=1$.

For clarity, fix an ordering of every point of the embedded geometric generic fiber. Take the finite étale cover $\mathcal Y_z$ of $\mathcal U_z$ of ordered lists of all distinct points of its fibers. The chosen ordering lies in exactly one irreducible component $\mathcal C_z$ since the components are disjoint. The stabilizer of $\mathcal C_z$ in the permutation group of the slots is precisely the generic geometric Galois group $G_z$ under this labeling. Indeed the geometric generic points of a component form a single Galois orbit of lists, and slot permutations act freely and transitively on all lists. At $z=0$ the analogous component maps into $\mathcal C_z$, so its stabilizer preserves $\mathcal C_z$. This proves
$$
                       G_\lambda\le G_z .
$$
We will use the same component both to test different ranks and to obtain the reverse inclusion.

## 3. Genericity at a fixed tuple and the pair formula

We repeatedly use a simple local observation. At $z=0$ choose any ordered pair or triple from the geometric generic fiber. The incidence of such lists is étale over the frame base near this point. A rank measured by minors in these data is locally constant on an open neighborhood of the point in this incidence, since the point lies over the generic point and belongs to only one component. Equivalently all minors above its generic rank vanish identically on that component and some minor at the generic rank is a unit locally. This holds after extending constants to the geometric generic field used to fix the tuple. In particular there can be no deformation through this point, even at fixed abstract tuple, that increases this rank generically. For sums and intersections one can use the direct-sum-to-ambient map and its dual variants to express the ranks.

For two solutions at $z=0$, put
$$
  A^0=A^1\cap A^2,\quad B^0=B^1\cap B^2,\quad
  T=a-\dim A^0,\quad U=b-\dim B^0.
$$
Keep their abstract tuples fixed. Write $C=R(A^0),\ D=S(B^0)$ and fix the frame restrictions on the two common spaces. Then $D^\perp/C$ has dimension $T+U$ and has dual $C^\perp/D$. Modulo C the two ordinary solution planes $H^1,H^2$ are arbitrary T-planes in this space. The dual planes modulo D are their annihilators. Indeed one may vary both T-planes independently. Choose arbitrary isomorphisms to them from $A^\ell/A^0$, and to their annihilators from $B^\ell/B^0$, then arbitrary lifts of these isomorphisms on complements. The choices extend to R and S freely on the remaining directions. These are irreducible parameter spaces with the given point, and all previously imposed open conditions still hold on an open neighborhood. No extra flag condition enters because the abstract tuples are fixed.

Thus the two T-planes have generic relative position by the local observation. Their ordinary displacement satisfies
$$
         p=a-\dim(H^1\cap H^2)=\min(T,U).
$$
In particular R is injective on $A^1+A^2$ if $p=T$, and S on $B^1+B^2$ if $p=U$. The corresponding rank tests use $\dim(H^1+H^2)=a+p$ and $\dim((H^1)^\perp+(H^2)^\perp)=b+p$.

The ordinary pair-orbit theorem implies T and U are each constant on ordered pairs of fixed p. They are intrinsic frame-model ranks, hence Galois invariant. Consequently on an equilateral triple either R is injective on all three A pair sums, or S is injective on all three B pair sums, or both.

## 4. The fixed-tuple differential

For any chosen pair or triple define
$$
                   W=\sum_\ell A^\ell\otimes B^\ell\subset K\otimes L.
$$
The simultaneous equations in the frame variables are the vanishing of their pairing on W. The differential maps to $W^*$ and has dual kernel
$$
                   W\cap(\ker R\otimes\ker S).
$$
Indeed variations in S test $R\otimes 1$ and those in R test $1\otimes S$, and the two kernels intersect as displayed. This is zero for a pair by §3. For a triple, suppose R is injective on $A^1+A^2$. Project a tensor in the displayed kernel to $K\otimes(L/B^3)$. It lies in $(A^1+A^2)\otimes(L/B^3)$ and is killed by $R\otimes1$. Thus the original tensor is in $K\otimes B^3$, where $1\otimes S$ is injective. The case of S injective on a pair sum is dual. In fact this proves surjectivity for **every** triple, without equilateral hypotheses.

## 5. The equilateral triple formula at $z=0$

Write $n_0=a+b$, and set
$$
      A_\cap=\bigcap_\ell A^\ell,\qquad
      B_\Sigma=\sum_\ell B^\ell,\qquad
      g=\dim A_\cap,\quad w=\dim B_\Sigma .
$$
If R is injective on all three A pair sums, a vector common to the central planes has the same preimage in the three A spaces, so their central triple intersection has dimension g. It also contains the annihilator of $S(B_\Sigma)$, in fact equals it, so $g\ge n_0-w$.

Suppose instead S is injective on all B pair sums. Put $D=\ker S\cap B_\Sigma,\ r=\dim S(B_\Sigma)$. Then
$$
           W\cap(K\otimes\ker S)=A_\cap\otimes D .
$$
To prove it, a tensor on the left belongs to $K\otimes D$ because all B spaces are in $B_\Sigma$. For each index $\ell$, project the L factor modulo the sum of the other two B spaces. This projection is injective on D by pair injectivity, and the tensor maps into the subspace with K factor in $A^\ell$. It must therefore have its original K factor in $A^\ell$ as well. Intersecting the three conditions proves containment, and the reverse follows from $A_\cap\otimes B_\Sigma\subset W$.

In particular $r\le\min(w,n_0-g)$. Suppose the inequality were strict. Take $0\ne d\in D$ and choose a covector $\psi$ in the annihilator of $R(A_\cap)$ outside $S(B_\Sigma)$. Choose a rank-one variation $\dot S:L\to V_0^*$ with image spanned by $\psi$ and $\dot S(d)=\psi$. Its induced variation of the pairing on W vanishes on $A_\cap\otimes D$. By the last display this is exactly the condition for cancellation by a variation $\dot R$. Thus we have a tangent to the incidence at fixed tuple. But it increases the rank of S on $B_\Sigma$ to first order in the determinantal sense. Namely it sends a kernel vector outside the image, so some minor of size $r+1$ has nonzero derivative. This contradicts the local observation of §3, applied to the map $\bigoplus_\ell B^\ell\to V_0^*$. Therefore $r=\min(w,n_0-g)$.

There is a second way to see the dimension bound. With all tuples fixed the equations in R at such an S have rank $\dim W-(w-r)g$. The rank condition on S costs $(w-r)(n_0-r)$. Thus the loss relative to the smooth local dimension given by §4 is $(w-r)(n_0-r-g)$. A positive loss would again force a higher rank in a deformation through the point. The tangent argument avoids the need to stratify the locus of abstract configurations.

In both cases the central triple intersection dimension is the same expression
$$
 \boxed{\dim(H^1\cap H^2\cap H^3)=\max(g,n_0-w).}
$$
This formula is used for equilateral triples. Repeated entries reduce immediately to pair data.

## 5a. A variant for arbitrary triples

There is no need to know that T and U are individually constant on an ordinary pair orbit if a slightly longer formula is acceptable. On a triple with $p=T$ on at least two edges, R is injective on the corresponding two pair sums. The edges share an index, so the vector-preimage argument of §5 still gives triple dimension g.

Otherwise $p=U$ holds on at least two edges. Relabel them as 13 and 23. With D as in §5, set
$$
     D_{12}=\ker S\cap(B^1+B^2),\qquad
     \delta=\dim D_{12}=U_{12}-p_{12}.
$$
Then the triple dimension is
$$
                        \max(g,n_0-w+\delta).
$$
Indeed S is injective on $B^1+B^3$ and $B^2+B^3$. By the same projection argument used in §5, tensors in $W\cap(K\otimes D)$ have K factor in $A^1\cap A^2$. Modulo $D_{12}$ the projection of D to $L/(B^1+B^2)$ is injective. Thus in $K\otimes(D/D_{12})$ every such tensor has K factor in $A_\cap$. If $r<\min(w-\delta,n_0-g)$, choose a variation as in §5 with $\dot S$ zero on $D_{12}$ and nonzero in the desired direction on some vector of $D\setminus D_{12}$. The tensor observation gives cancellation by $\dot R$ and the same rank contradiction. The reverse inequalities are automatic. This proves the formula using only the transported abstract pair and triple data.

## 6. Simultaneous transport of all required ranks

We explain carefully why one may keep a *different* pair or triple fixed in each deformation and still obtain a single labeling. Use the component $\mathcal C_z$ of §2 with its chosen embedded point over the geometric generic frame $(R_0,S_0)$ at $z=0$. It suffices to compare constructible ranks on its generic point to those on that one ordering.

Work over an algebraic closure F of the field of the $z=0$ frame entries. For a fixed pair or triple of abstract tuples at the chosen ordering, use fresh independent formal variables $u$ for all extra components $K\to Z,\ L\to Z^*$. By §4 choose $\dim W$ entries among the original components $K\to V_0,\ L\to V_0^*$ on which the differential to $W^*$ is invertible. Keep all other original entries fixed. The formal implicit function theorem solves for the chosen entries in $F[[u]]$ with the prescribed constant terms, so that the pairing vanishes identically on W. Equivalently one solves successively by total degree using the same invertible matrix. Thus these chosen slots remain **the original abstract tuples**, with all their ranks.

The resulting frame is generic over the original constant field. In fact the old entries have constant terms algebraically independent over that field and the new entries are the variables u. In any purported nonzero polynomial relation, the terms of least degree in the new entries would give a nonzero homogeneous part after specialization to those independent constant terms. The deformation therefore gives a generic point of the full frame space, not merely a point of some proper family.

Since $F[[u]]$ is strictly henselian and the full solution scheme here is finite étale, the ordering lifts uniquely from the embedded fiber. The slots kept fixed above coincide with their lifted values by this uniqueness. The lift belongs to $\mathcal C_z$, since the components are disjoint open and closed and its closed point is the chosen point. Its generic point is a generic point of $\mathcal C_z$ over the original constants by finiteness over the frame base. Every rank of the chosen pair or triple consequently agrees with its value at the generic point of that same component. Repeating this reasoning with other choices of slots proves the assertions jointly in the chosen labeling. No individual deformation is required to fix more than three solutions.

## 7. Conclusion

The generic $G_z$ action preserves the transported abstract data on every pair and triple. By §3 it preserves every original ordinary pair dimension. It therefore preserves the set of equilateral triples. By §§5–6 it preserves their original central triple intersection ranks. The [rank-table theorem](RankTable.md) gives $G_z\le G_\lambda$, and §2 supplies the reverse inclusion. This proves the assertion. In particular, equality of the outer permutation actions is compatible with the [failure of a common space cutting out the blocks](Composition.md).

When $G_\lambda$ is already the full symmetric group, §2 proves the equality by itself. More generally the transfer of the pair data through §4 and §6 suffices if the original action is determined by the orbits of its ordered pairs. The full rank-table result handles the possible ambiguity at an action on half-size subsets.
