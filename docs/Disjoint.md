# Disjoint solutions, nonemptiness and the obstruction to a common subspace

## The square theorem

Use independent complete flags on $\operatorname{Gr}(k,k+m)$, in characteristic zero. Write $\lambda^i_j$ for row $j$, **starting at one**, padding each partition by zeros to $k$ rows. Assume the total area is $km$.

**Theorem.** If $m=k$ and the geometric generic fiber is nonempty, it has solutions $H,P$ with $H\cap P=0$ if and only if
$$
                       \lambda^i_j+j\le k \qquad\text{for all }i,j.
$$
In particular every partition must fit inside $(k-1,k-2,\ldots,0)$. For $k>0$ the two solutions are necessarily distinct. Nonemptiness matters. On $\operatorname{Gr}(4,8)$ the partitions $(3,2),(3,1,1),(1,1,1),(1,1,1)$ fit the staircase but have Schubert number zero. Indeed the complements of the two possible products of the columns are $(4,2,2,2)$ and $(3,3,2,2)$. In either skew shape after removing $(3,2)$, the last two rows form a two-by-two square and one box sits above it. With content $(3,1,1)$ the lower row of the square would have to be $2,3$ by column strictness. Reading that row from the right violates the lattice word condition.

The criterion is proved in Lean as [disjoint_iff_staircase](../ThreeGlobal/DisjointSquare.lean). [The independent consumer](../checks/BlocksRaw.lean) restates it with only ranks, coordinate spans and the explicit algebraic closure of a rational function field. We give three proofs to distinguish the geometry from the implementation.

### A short derivation using the smaller problems

Necessity works for any rectangle. Both intersections with the flag step of dimension $m+j-\lambda^i_j$ have dimension at least $j$ and are disjoint. Thus $k\le m$ and $\lambda^i_j+j\le m$. In the [profile criterion, §3](Profiles.md), take the entire common dimension vector to be zero. Euler balance is automatic and the first problem is empty of conditions. The second asks for a $k$-plane in an $m$-space meeting the induced step of dimension $m-\lambda^i_j$ in dimension at least $j$. For $m=k$ the only candidate is the entire space, and the test is exactly the displayed bound. This argument uses both directions of the dominance criterion. The need for a separate test in rectangular problems is why the sufficiency statement specifies a square.

### Direct proof by two simultaneous transverse solutions

Here is a check independent of the entire orbit criterion. Write the ambient space as $X\oplus Y$ with both summands of dimension $k$. Choose general full flags $A^i$ on $X$ and $B^i$ on $Y$. Write $q^i_j=k-\lambda^i_j$. By the standard Schubert tangent test, nonemptiness and total codimension $k^2$ give
$$
   \{T:X\to Y \mid T(A^i_j)\subseteq B^i_{q^i_j}\text{ for every }i,j\}=0 .
$$
See [Belkale, Lemma 2.1 and Proposition 2.3](https://arxiv.org/pdf/math/0208107#page=8). Equivalently, use generic transversality at a marked solution, where the induced flags on the plane and quotient are independently general by the single incidence. The same test holds with the two summands and flag systems reversed. Both open conditions hold simultaneously by irreducibility.

For each flag independently choose adapted bases $x_j,y_j$ of the two summands. Put $x_j$ in position $p_j=q_j+j$ and $x_l+y_l$ in the $l$-th remaining position. An initial segment containing $r$ pivot positions and $s$ other positions has $s\ge r$ by the staircase bound. Its intersections with the two summands are $A_r,B_r$ and its projections are $A_s,B_s$. Both $X,Y$ therefore lie in the prescribed open cells. At each pivot $r=j$ and $s=q_j$, so the two tangent tests apply. Each solution is transverse, and the pair projection is étale at this pair. The open disjoint locus therefore dominates the flag base.

### The proof formalized in Lean

At a vertex $v$ on a flag arm use the standard space of dimension $d_v$ and let $h_v$ count the pivots reached so far. At the center $(d_v,h_v)=(2k,k)$. The staircase condition says $2h_v\le d_v$ throughout. It suffices to check the marked steps since $h_v$ is constant between successive marks. See [DisjointShape](../ThreeGlobal/DisjointShape.lean).

Choose disjoint coordinate sets $L_v,R_v$, each of size $h_v$, at every vertex. We use the same names for their spans. For each arrow require a matrix $M$ to preserve both sets of subspaces. We must prove dominance after changing bases **at all vertices simultaneously**.

First loosen the constraint on $R$ to $M R_s\subseteq L_t+R_t$ on $s\to t$, retaining $M L_s\subseteq L_t$. This relaxed chart is dominant. Indeed start with any solution to the independent-arrow problem, supplied by nonemptiness and the [frame comparison](../ThreeGlobal/ProfileFree.lean). On each arm extend the chosen $L$ by a disjoint plane of the same size at each step. The incoming second plane spans at most $h_s\le h_t$ dimensions modulo the next $L_t$, so one can choose $R_t$ to contain its projected image. At the center the sum is the full space. Independently adapted bases now give the relaxed pattern. The same argument interchanges the two sides. See [DisjointAdapt](../ThreeGlobal/DisjointAdapt.lean) and [DisjointOne](../ThreeGlobal/DisjointOne.lean).

Use a common tuple of independent variables for every possible matrix entry. Set forbidden positions to zero separately for each of the three patterns. For either relaxed pattern every arrow perturbation $N$ can be corrected by vertex velocities $X_v$ so that
$$
                       N_e-(X_tM_e-M_eX_s)
$$
satisfies that pattern. Indeed the map from bases and allowed entries to arrows is dominant, so its differential is surjective at the generic point in characteristic zero. The converse holds as well. [DisjointChart](../ThreeGlobal/DisjointChart.lean) and [DisjointDifferential](../ThreeGlobal/DisjointDifferential.lean) prove this directly using independent variables, specialization and derivations of fields.

For the strict pattern, form a single velocity at each vertex, taking its $L$ columns from the first correction and its $R$ columns from the second. All other columns can be arbitrary. On an $L$ column and a row outside $L$ the first correction remains valid. Passing to the strict matrix never changes the $L$ columns or the rows outside $L$, and the product $X_tM_e$ in these columns uses only $L$ columns of $X_t$. The same reasoning works for $R$. This proves surjectivity for the strict pattern. [DisjointMerge](../ThreeGlobal/DisjointMerge.lean) carries out the entry calculation. The strict profile is therefore realized at the geometric generic fiber.

## A separate sufficient test for positivity

Here we allow any rectangle. Order the $k+m$ axes independently for each flag, with the first $k$ axes of the **ambient coordinate system** occurring in the prescribed pivot columns in each ordering. For flag $i$, assign to it every pair $(r,s)$ where $s$ is one of those $k$ axes and $r$ one of the remaining $m$, with $r$ coming **later** than $s$ in that flag's ordering.

**Packing test.** If no pair is assigned to two different flags then the generic problem has a solution. The number of pairs assigned to flag $i$ is $|\lambda^i|$, so every pair of the rectangle is used. This is a sufficient condition only. Geometrically it displays independent conormal coordinate spaces at the given coordinate solution.

Here is a polynomial proof. Write $P_i$ for the permutation matrix with columns ordered by $\sigma_i$. Introduce independent variable matrices $X_i$ of size $k+m$. Define $T_{rs}$ by taking the entry of $X_i$ in row $r$ and column $\sigma_i^{-1}(s)$ when flag $i$ owns the pair. For the remaining entries one may select any flag. Put $D_i=X_i-TP_i$. Write
$$
                D_i=U_i+P_iV_i
$$
by putting all entries in $U_i$ except those outside the first $k$ rows in pivot columns, which go in $P_iV_i$. Then $V_i$ is upper triangular, since every entry placed strictly below its diagonal was already made zero by the choice of $T$. Thus
$$
               (1+T)(P_i+U_i)(1+V_i)
$$
are invertible flag matrices over the rational function field. They admit the common solution $(1+T)\langle e_1,\ldots,e_k\rangle$. Indeed the last factor preserves the initial spans and the middle one puts every pivot column in the desired coordinate subspace. The expansion is $P_i+X_i$ to first order, so the joint Jacobian is the identity at the origin. Hence the flags are algebraically independent. This gives a genuine generic solution.

The Lean proof [nonempty_of_packing](../ThreeGlobal/TilePositive.lean) uses [the polynomial first-order test](../ThreeGlobal/TileJet.lean), [the explicit matrices](../ThreeGlobal/TilePacking.lean), [the flag incidence](../ThreeGlobal/TileSolution.lean) and [the transfer to the geometric cell](../ThreeGlobal/TileGeneric.lean). The last step factors the independent frames into lower unitriangular and upper triangular matrices with independent parameters and descends a solution of the finite problem to the algebraic closure of the flag field.

## The square counterexample

On $\operatorname{Gr}(5,10)$ use the ordered list
$$
 (4),(4),(4),(1^4),(1^3),(2),(2),(1),(1).
$$
The following table assigns the $25$ pairs to the nine flags numbered from one. Rows are the five ambient axes inside the coordinate solution, columns the five outside it. The entries for each flag form the required diagram up to row and column permutations.

| | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|
| 1 | 4 | 1 | 1 | 1 | 1 |
| 2 | 4 | 2 | 2 | 2 | 2 |
| 3 | 3 | 5 | 3 | 3 | 3 |
| 4 | 4 | 5 | 8 | 6 | 6 |
| 5 | 4 | 5 | 9 | 7 | 7 |

[TileExample](../ThreeGlobal/TileExample.lean) verifies the permutations, positivity and disjointness. A space $V$ cutting each solution in dimension at least three would contain two disjoint three-spaces, so it would have dimension at least six. The theorem **Gr510.no_cut** rules out every five-space even over the algebraic closure of the generic flag field. This conclusion also holds on a dense open of instances. For example the incidence of a disjoint pair is constructible over the flag base and contains its generic point.

[Composition](Composition.md) explains why these are exactly the hypotheses that obstruct the fixed-subspace proposal for compositions by Sottile, Williams and Ying. The translation of composition data and the Schubert numbers in that discussion are written arguments. Nonemptiness and the obstruction in this example require neither the composition degree formula nor a computation of its Galois group.

## Independent numerical checks

Run `python -B checks/verify_compositions.py` from the repository root. On all 12,800 multisets of nonempty conditions on $\operatorname{Gr}(4,8)$, the LR implementation of the two smaller problems confirms the staircase criterion. Of 2,697 multisets passing the staircase test, 2,676 have positive degree. The remaining 21 illustrate why nonemptiness cannot be inferred from the staircase alone. The same script checks the input and composed degrees in the two counterexamples by a separate exact interpolation formula. The off-diagonal ranks are $\{0,3\}$ and $\{0,4\}$ respectively. These are regression checks, independent of the Lean proof.
