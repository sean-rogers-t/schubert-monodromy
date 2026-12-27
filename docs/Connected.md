# When is a general Schubert intersection connected?

Take an ordinary Grassmannian $\operatorname{Gr}(k,k+m)$ and independent flags in characteristic zero. Let $Y$ be a **nonempty** general Schubert intersection with input partitions $\lambda$ and expected dimension $t=km-\sum_i|\lambda^i|>0$. Work geometrically, so components are taken over an algebraic closure. Complete the input to a finite problem $\Lambda$ by adjoining $t$ single boxes at fresh independent flags. Let $d$ be its degree, equivalently the Plücker degree of $Y$. Nonemptiness is equivalent to $d>0$ by general transversality and positivity of degree.

**Decision theorem.** Compute the set $T$ for $\Lambda$ as in [Profiles](Profiles.md). Let $R$ be the weighted ramification degree for the **last** box, given explicitly by [BranchLevels §1](BranchLevels.md). Then
$$
 \boxed{\quad Y\text{ connected}\quad\Longleftrightarrow\quad
 d=1\quad\text{or}\quad(R>0\ \text{and}\ |T|\le2).\quad}
$$
The same criterion detects geometric irreducibility. Only the finite symmetry test here is proved in Lean. The geometric reduction is a written proof using [OneBox](OneBox.md), **independent of the full wreath classification**. In particular the symmetry hypothesis alone would miss disconnected unions of linear spaces.

The two integer inputs beyond $T$ can be calculated with ordinary Schubert products. Write $\mu$ for the list with $t-1$ fresh boxes plus one empty condition. Let $d_{ij}$ count the top product obtained by adding a box in row $j$ at flag $i$ of $\mu$, or zero for an illegal addition. Then $d$ is the count for adding to the empty condition and
$$
          R=(2-k-m)d+\sum_{i,j}(\mu^i_j+j-1)d_{ij}.
$$
Here the Plücker degree in the curve formula equals $d$ itself.

## Proof

**Normality.** Take the universal incidence over the product of parameter flag varieties. It is integral and normal. Over a fixed $H$, each allowed flag locus pulls back on $\mathrm{GL}(V)$ to the inverse image of the ordinary Schubert variety by the smooth map $g\mapsto g^{-1}H$. Both projections to the flag and Grassmannian are locally trivial with smooth connected stabilizers. Thus the allowed locus is integral and normal by [Schubert normality, Brion §§2.1–2.2](https://arxiv.org/pdf/math/0410240#page=22) and descent. Take products of these loci over the algebraically closed constants and use local trivializations over $H$. The generic fiber over the parameter field is integral and normal by localization. Characteristic zero gives geometric normality. The geometric components are disjoint, and Galois acts transitively on them. These conclusions about the components and their dimensions hold over a dense open by generic flatness and spreading out. The argument applies at each intermediate stage.

**Cutting to a curve.** A new box is a Plücker hyperplane section. A general box contains none of the finitely many components, as it can avoid even a specified point on each. For an irreducible projective component $Z\subset\mathbb P^N$ of dimension at least two, every hyperplane section is connected. Apply Fulton–Hansen to $Z\times H_{\mathrm{lin}}\subset\mathbb P^N\times\mathbb P^N$ for that hyperplane, of product dimension greater than $N$. See [Bădescu, Theorem 0.1](https://arxiv.org/pdf/alg-geom/9505010#page=1). This applies even though the box hyperplanes lie in a restricted family. The next general intersection is normal by the first paragraph, so the connected section is irreducible. The section is reduced and of the same degree as $Z$ by the hyperplane formula. Iterating $t-1$ times preserves the components and their degrees bijectively. The bijection is equivariant, and the extra independent flags give purely transcendental parameters. The result is a smooth general curve $C$.

Write $A$ for the number of components, $D$ for their common Plücker degree, $g$ for the common genus after cutting and $Q$ for the original action on components. Thus $d=AD$. By [the direct box proof, §§3–6](OneBox.md), the completed action on the $d$ solutions is the full
$$
                  S_D^A\rtimes Q,\qquad R=2A(D+g-1).
$$
This gives $R=0$ exactly when $D=1$, since a degree-one projective curve is a line. For $D=1$ connectedness therefore means $d=1$. For $D>1$, connectedness gives the natural symmetric action, while $A>1$ gives a proper nontrivial invariant partition. Apply the symmetry criterion.

## Recovering all components

If $R=0$, every component has degree one, so there are $d$ components and their permutation action is the completed action. If $R>0$, grouping the solutions by component is the **least invariant partition strictly above the discrete partition**, allowing the one-part partition. Indeed relating two distinct points in a component forces the whole component to be related by its independent symmetric group. Relating two points across different components also forces this, by moving one point and fixing the other. Transitivity propagates the relation over all components.

Consequently the [finite block and table tests](Blocks.md) suffice in principle to compute $A,D$ without any classification of $Q$. The number of parts is $A$, their size is $D$, and $g=1+(R-2d)/(2A)$. Faster computation uses [the written classification](Full.md). When $R>0$ the innermost level must be $(D,1)$ and removing it leaves $Q$. Indeed the independent transpositions within each component fix every other solution. In a full wreath action a transposition cannot move two distinct bottom blocks because each has size at least two. On a bottom block a non-natural subset action has no transpositions, since moving a letter moves at least $2\binom{N-2}{j-1}$ subsets for $2\le j\le N/2$. Thus the bottom action is natural, and its partition is the least one above the discrete partition by the same argument.

## A geometric check in arbitrary dimension

For all $k,m\ge3$ take two copies of the row $(m-1)$ and two of the column $(1^{k-1})$. Then $t=(k-2)(m-2)$. The general intersection is **two disjoint copies of $\operatorname{Gr}(k-2,k+m-4)$**.

Indeed the rows say $H$ meets two general two-planes $A_1,A_2$. The columns require $H$ to meet two general codimension-two spaces $B_1,B_2$ in dimensions at least $k-1$. Put $W=B_1\cap B_2$. Generically $V=A_1\oplus A_2\oplus W$ and each $A_i$ projects isomorphically onto each $V/B_j$. The three intersection bounds on $A_1,A_2,W$ add up to $k$, so
$$
                H=L_1\oplus L_2\oplus T,\qquad
                L_i\subset A_i,\quad \dim L_i=1,\qquad
                T\in\operatorname{Gr}(k-2,W).
$$
The lines must have the same images in each $V/B_j$. One equation identifies them, the other asks for an eigenline of an invertible two-by-two matrix. That matrix is general since each $B_j/W$ is a general graph independently after fixing $W$. There are two choices, and $T$ is arbitrary. Constant intersection ranks give the inverse in families. This family uses only rows and columns, with the two kinds mixed.

Put $p=k-2$ and $q=m-2$. The hook-length formula gives the component degree $D=(pq)!\prod_{i=0}^{p-1}\frac{i!}{(q+i)!}$, where the product includes the factorial ratio for each $i$. On the sectional curve adjunction gives $K_C=(pq-1-p-q)H$ on each component, with $H$ the Plücker class. Thus $R=2D(p-1)(q-1)$. The checks compare these expressions to the calculator for all sixteen input sizes $3\le k,m\le6$.

For $k=m=4$ one obtains two four-dimensional quadrics, each of degree two. The completed degree is four. Each component cuts down to a conic with two simple branch values on the last pencil, giving $R=4$. Varying the original flags exchanges the two quadrics, so the completed group is $S_2\wr S_2$. When $k=3$ or $m=3$ the two components are linear and the completed group is $S_2$.

## Examples and reproduction

~~~sh
python -B checks/schubert_components.py 3 4 3,2 1,1 1,1 1,1 --connected-only
python -B checks/schubert_components.py 4 5 4,2 4,1 2,1,1 2,1,1
python -B -m checks.verify_components
~~~

* On $\operatorname{Gr}(3,7)$ the first curve has degree two, with $R=0$. Its two lines are exchanged by the parameter group. The completed problem has full $S_2$ even though this curve is disconnected.
* On $\operatorname{Gr}(4,9)$ the second curve has degree six and $R=8$. It has two components of degree three and genus zero. Last-box motion acts independently by $S_3$ on each. Varying all flags also exchanges the components.

[The calculator](../checks/schubert_components.py) uses the smaller LR tests in connected-only mode and the written group algorithm for the detailed output. [The independent checks](../checks/verify_components.py) use the Koszul fixed-point calculation, duality and the reduction by boxes. The four rectangles $1\times5,2\times5,3\times4,4\times4$ gave 21,233 input multisets of positive expected dimension, including the empty list in each rectangle. Among the nonempty intersections, 205 were disconnected and 30 of those had dimension at least two. These are tests of internal consistency. An Euler characteristic by itself does not determine the number of components.

The question of connectedness has an established history. See [Hernández and Sols on special Schubert varieties](https://geodesic.mathdoc.fr/item/MM2_1994__83_3-4/) and [Debarre on connectedness for products and Grassmannians](https://perso.imj-prg.fr/olivier-debarre/wp-content/uploads/debarre-pub/34.pdf). The present argument reduces the arbitrary-partition question to a zero-dimensional symmetry decision plus the vanishing test for the ramification of a box. No priority claim is made.
