# Independent calculation of Grassmannian pair valencies

27 December 2026 UTC. Internal review of [the classifier](../checks/schubert_group.py). The replay is [checks/verify_valencies.py](../checks/verify_valencies.py). Nothing here certifies the full wreath theorem for arbitrary problems. The calculations use the supplied list of displacements, the ordered-pair incidence argument and the zero-square rectangle argument of [Primitive](Primitive.md). They make no assumption of independence of the permutations on different components.

## Review of the implementation

The calculation of the levels was checked separately from the geometric independence question. Here are the implementation details that matter for correctness.

* For an injective ambient arm with dimensions $p_i$, a required dimension $l$ at $p_i$ bounds central pivot $l$ by $p_i$. In partition notation it is the lower bound $m+l-p_i$ on row $l$. Since the earlier rows are at least as long, suffix maxima with zero give the minimal partition. Only the first appearance of $l$ matters. A skipped value of $l$ imposes no separate bound. Given a central plane satisfying the constraints, build the nested arm subspaces outwards from the smallest vertex, extending the previous subspace inside the next intersection. These choices form a tower of Grassmannians. In a finite nonempty problem each such fiber is a single point. Generic central incidence then forces the compressed area to be exactly the area of the rectangle. Choices of additional flag steps and of frames are independent rational parameters. These facts justify compression for the recursively generated balanced problems.
* In the maximization over subobjects of $H$, the score is $\langle I,c\rangle$. In the minimization over subobjects $Y$ of $Z$, the two scores are $\langle a,q-y\rangle,\langle\alpha,q-y\rangle$. The argument order and the signs of the terminal arrows match the vertex-minus-arrow calculation. The lattice lemma gives an actual largest or smallest subobject respectively. Its center optimizes first, and its sum of arm dimensions breaks ties at that center. Future choices depend only on the score and the current LR shape. Positive LR coefficients justify discarding lower-weight paths with the same state.
* When $Q(b)=0$, the nonnegative numbers $\langle a,b\rangle,\langle b,c\rangle$ sum to zero by balance. Thus $\alpha=h$, $y=0$ already satisfy the extremal conditions, validating the early return.
* With $r,s$ the two rectangle counts, $d_-,d_+$ the adjacent degrees, $d r=d_-(s+1)$ and $d s=d_+(r+1)$. Therefore $d^2-d_-d_+>0$ and solving gives the two positive-integer ratios used in the code. The smaller adjacent problem comes from the minus sign when $r\le s$, including ties. For $j>1$ the smaller action has a bottom $(N,j-1)$ which is replaced by $(N,j)$. For $j=1$ the smaller action is on components. The group order also agrees with the independent recursion $o\leftarrow o^{\binom Nj} N!$ from inner to outer.

## A direct count on a star

Let $D(u,n)$ count subrepresentations of dimension $u$ in a general representation of dimension $n$, with $\langle u,n-u\rangle=0$. On the product of the vertex Grassmannians let $S_i,Q_i$ be the universal subbundle and quotient. The arrows give a section of $\bigoplus_{i\to j} S_i^*\otimes Q_j$. The section space used here generates every fiber, and the rank equals the dimension of the product. The integral of its top Chern class gives $D(u,n)$, including zero.

For an entirely integer computation assign weights $0,\ldots,n_i-1$ at vertex $i$. With $T_i$ the selected $u_i$ weights, the fixed-point sum is

$$
D(u,n)=\sum_{(T_i)}
\frac{\prod_{i\to j}\ \prod_{a\in T_i,\ b\notin T_j}(b-a)}
     {\prod_i\ \prod_{a\in T_i,\ b\notin T_i}(b-a)} .
$$

Each complement uses the full weight list at its own vertex. For an arrow factor this allows coincident source and target weights, making many terms vanish. No vertex denominator vanishes. The code contracts each arm from leaf to center, clearing the denominator at a vertex of size $l$ with $\prod_{j=0}^{l-1}j!$, and checks every division. This computation also works when some arrows in the derived problem cannot be injective. There is no LR product or pivot compression in the integral.

## Constructing the extremal objects by linear algebra

For each displacement $b$ put $a=h-b,\ c=q-b$. Work first at a sample over the prime field of order 65521. For an input pair with displacement $d$, fix the two subspaces at each vertex in four coordinate blocks of sizes $h-d,d,d,q-d$, and sample the allowed arrow blocks. Write $Z=V/H$. The following calculation is performed separately at both solutions.

1. Start with $K=H$ and an independent representation $C$ of dimension $c$. Replace $K$ by the common kernel of all maps $K\to C$ until none is nonzero. The result is $H_*$. Indeed the computed Hom dimension equals the Euler value at every step, so Ext vanishes. For every subobject of $K$ this surjectivity descends. Therefore every subobject with zero Euler score has zero Hom to $C$ and is preserved at every step. The terminal object has score zero.
2. Start with $Y=0$. In $Z/Y$ take the sum of all images from an independent representation of dimension $a$ or $\alpha=\dim H_*$. Lift back to enlarge $Y$ and repeat until neither source gives a nonzero map. Each used Hom calculation again tests equality to the Euler value. Any desired larger subobject containing the current $Y$ must contain the additions, since Ext vanishing descends to its quotient and the score there is zero. At termination both scores vanish.
3. Check $D(\alpha,h)=D(y,q)=1$, all nine entries in the Euler table from [Primitive](Primitive.md), and invertibility of the two single-incidence differentials at the actual subobjects. Construct $T_H$ by solving the square linear system for the unique splitting of the extension of $Y$ by $H/H_*$ in $V/H_*$.
4. At both original solutions and both transformed solutions verify that the tangent Hom spaces vanish. Check balance of the original and transformed pair strata using the measured ranks of the concatenated subspace frames, at **all** vertices. For the $b$-pairs check that the transformed displacement is exactly $\beta=\alpha-a-y$.

The Hom implementation eliminates the maps along each arm, intersects the constraints at the center, then pulls back the possible maps along the arms. Forty independently assembled dense systems check both the dimensions and the projected spaces of maps at every vertex.

### Why the modular samples give rank witnesses

The universal single incidence in a given dimension is proper over the space of arrows over the integers. If a subobject dimension occurs generically in characteristic zero, the image contains the generic point of that integral base, hence every geometric point of every characteristic. This applies equally to a hypothetical larger object in step 1 or smaller object in step 2 with the specified scores. The sampled calculation excludes it even after extension of the finite field, since kernels and images of the linear systems commute with scalar extension. The degree-one integrals give existence and uniqueness in characteristic zero. The lattice argument identifies the computed extremal dimensions there.

For transfer of the measured displacement, a fixed-rank ordered-pair incidence is smooth over the integers in adapted frames, with relative dimension equal to that of the arrow space when its Euler excess is zero. Projection has zero tangent kernel at our sample, since the two individual solution differentials are invertible. Thus it is étale there. This holds for both pairs, including when the transformed pair is diagonal. One can lift the ambient arrows to the $p$-adic integers, with algebraically independent entries in the specified residue classes. Such lifts exist by uncountability. Hensel lifting gives the original pair in its rank stratum, then the two auxiliary subobjects on each side and the unique splittings. Independently lift the transformed pair in its rank stratum. The two lifts of each transformed solution agree by uniqueness in its étale single incidence. Thus the measured transformed ranks hold for a geometric generic pair. Irreducibility of the original fixed-rank incidence and equivariance make this the only image displacement for that orbital.

## Recovering the number of points in each pair orbit

Treat the supplied nonzero displacements $b$ in increasing order of central coordinate. In the transform for this particular $b$, put $n=h+q$, $t=\alpha+y$, $f=D(h,n)/D(t,n)$. The equivariant image contains every transformed solution by transitivity. Every fiber has size $f$.

For $\beta\ne0$ the degree of the relation of displacement $\beta$ on the transformed set is

$$
r s=D(t-\beta,t)\,D(\beta,n-t).
$$

These are counts in the **two local problems**, computed independently of the adjacent global degrees used by the classifier. To justify the product, fix a transformed solution $L$ and choose the intersection inside $L$ and the added subobject of $V/L$. Both problems are finite and nonempty. For a pair arising from an actual edge, its extension splits uniquely by finiteness. Thus Hom vanishes between the exclusive objects in the required order, and $Q(\beta)=0$ forces Ext to vanish. By the independent, generically finite pointed incidences the same two vanishings hold for every combination of the two choices. This is the rectangle argument, which only needs a realized square-zero displacement with the relevant balanced incidences. No minimality of $b$ is required. For $\beta=0$ use the diagonal relation, of degree one.

The pullback of this relation has degree $f r s$ and contains the $b$-orbital. Every original displacement $d$ in it satisfies $d\le x+y+\beta=b$ coordinatewise, since $H\cap T_H$ has codimension $y$ in $T_H$. All other nonzero displacements in it have smaller center, by uniqueness at a fixed center. For each possible shorter displacement the rank witness above decides whether it too maps to $\beta$. If $x_0=y_0=0$, central intersections are unchanged and no such test is necessary. Subtracting those already counted valencies and, for $\beta=0$, the diagonal gives the sought valency.

This is a triangular computation based on the supplied profile list. It does not independently prove that the list is exhaustive. For each recursive problem the resulting counts sum to degree minus one and are compared, in order, with the products
$$
 \left(\prod_{\ell<i}\binom{N_\ell}{j_\ell}\right)
 \binom{j_i}{u}\binom{N_i-j_i}{u},\qquad 1\le u\le j_i
$$
of the predicted wreath action, with levels numbered from the inside. Valency agreement is a test of the prediction. Among arbitrary transitive groups, pair statistics need not determine the group. Within the class established in the written proof, the [ordered counts suffice](Algorithm.md).


## Test families

The independent inputs include both the four-plane eigenline construction of [Primitive](Primitive.md) and its three-flag analogue in [Profiles](Profiles.md), as well as transposes, repeated SWY compositions and the two examples of [Composition](Composition.md). For compositions, the predicted inner and outer levels are a hypothesis being tested. The eigenline calculations have a direct interpretation by invariant subspaces of one generic matrix.

A level $(N,j)$ denotes the action of $S_N$ on $j$-subsets. For the table a single integer $N$ abbreviates $(N,1)$. Levels run inner first. Each pair in the last column gives a central displacement and its independently computed valency.

| Box | Degree | Levels | Displacements and valencies |
|---|---:|---|---|
| $8\times8$ | 70 | $(8,4)$ | (2,16), (4,36), (6,16), (8,1) |
| $8\times6$ | 35 | $(7,3)$ | (2,12), (4,18), (6,4) |
| $9\times6$ | 10 | $(5,2)$ | (3,6), (6,3) |
| $6\times6$ | 12 | $(4,2),2$ | (2,4), (4,1), (6,6) |
| $6\times6$ | 12 | $2,(4,2)$ | (2,1), (4,8), (6,2) |
| $8\times8$ | 36 | $(4,2),(4,2)$ | (2,4), (4,1), (6,24), (8,6) |
| $8\times8$ | 24 | $2,(4,2),2$ | (2,1), (4,8), (6,2), (8,12) |
| $8\times8$ | 16 | $2,2,2,2$ | (2,1), (4,2), (6,4), (8,8) |
| $5\times5$ | 84 | $42,2$ | (3,41), (5,42) |
| $5\times7$ | 12012 | $6006,2$ | (3,6005), (5,6006) |

Three degree-four compositions explicitly exercise a nonzero transformed displacement with a different center. In the last four tests of the full batch the first three nearest transforms change the center from 5 to 6, from 5 to 4, and from 6 to 8 respectively, each with $\beta_0=2$. The final test composes four single boxes on a $2\times2$ rectangle with fifteen single boxes on a $3\times5$ rectangle.

## Replay details

Run from the repository root with CPython 3.11.7 and NumPy 1.26.4, using one worker.

    python -B checks/verify_valencies.py full
    python -B checks/verify_valencies.py census

The full run passed 42 inputs. It covered 107 problem instances counting recursive calls, 65 degree reductions, 1157 direct localization integrals, 292 pair witnesses and 201 individual orbital valencies. These include ten subtractions of shorter orbital valencies. Among the nearest transformations the smaller problem used the minus side 82 times, the plus side seven times, and the collapsed case 17 times, including checks of what the transformation would give at terminal symmetric levels. Separately, 60984 synthetic arm compression tests passed. These try every weakly increasing sequence of four ambient dimensions through center size six and each compatible weakly increasing sequence of prescribed dimensions, admitting repeated marks, equalities and zeros.

The census mode regenerates the inputs by scanning all multisets of top area in both rectangles. They cover the complete two-profile censuses, including reducible inputs, and need no external archive download. All modular calculations use the fixed seed 20261227. A sampled original pair having nonzero tangent Hom at either solution cannot serve as an étale witness. Only this condition is retried, at most four trials total per requested witness. No count, Euler check or transformed-rank comparison is retried.


The census replay passed all 250 inputs. It evaluated 4992 direct localization integrals, obtained 996 pair witnesses, and checked 750 orbital valencies including the recursive problems. One singular original pair was discarded and replaced. The classification counts were as follows, with the same inner-first level convention.

| Levels | Gr(4,8) | Gr(4,9) |
|---|---:|---:|
| $2,2$ | 13 | 179 |
| $(4,2)$ | 1 | 3 |
| $3,2$ | 0 | 25 |
| $5,2$ | 0 | 9 |
| $2,3$ | 0 | 20 |

Separate smoke tests confirmed degree zero with no group order or symmetry predicate, one-point problems in empty rectangles, and insertion of a zero condition.
