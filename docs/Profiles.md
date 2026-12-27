# Which ordinary Schubert problems have full symmetric monodromy?

Take a $k\times m$ rectangle, $n=k+m$, and a finite **labeled** list of weakly decreasing partitions $\lambda^i$ fitting the rectangle. Pad each with zeros to length $k$ and require $\sum_i|\lambda^i|=km$. For independent full flags $F^i$ consider the solutions
$$
 H\in\mathrm{Gr}(k,n),\qquad
 \dim(H\cap F^i_{m+j-\lambda^i_j})\ge j
 \quad(1\le j\le k).
$$
Work over the function field of the flag parameters in characteristic zero. Let $\Omega$ be the geometric generic solutions and $G$ the permutation group induced by the absolute Galois group of this field. Over algebraically closed constants this gives geometric monodromy. Write $d=|\Omega|$.

## The result

**Ordered pairs.** Two ordered pairs $(H,P)$ and $(H',P')$ are in the same orbit if and only if
$$
 \dim(H\cap P)=\dim(H'\cap P').
$$
Distinct realized dimensions differ by at least two, including the diagonal value $k$. In particular the permutation rank, the number of orbits on $\Omega^2$, satisfies
$$
 \operatorname{rank}(G,\Omega)\le 1+\lfloor\min(k,m)/2\rfloor .
$$

**Full symmetry.** Let $T$ be the set of integers computed from the partitions in §1, equivalently by the faster rule of §3. It includes $k$ precisely when $d>0$. For $d>0$,
$$
       G=\operatorname{Sym}(\Omega)\quad\Longleftrightarrow\quad |T|\le2 .
$$
This holds for both the solution action and the action on embeddings of the unmarked generic incidence field. With one solution there is just the diagonal. With at least two, the test says that all *distinct* solutions meet in one common dimension. For $\min(k,m)\le3$ the bound itself implies full symmetry.

**Other consequences.** Every ordered pair can be reversed. Every $G$-invariant matrix on $\Omega$ is therefore symmetric, and invariant matrices over a commutative ring commute, by transposing the product. Over $\mathbb C$ this means that the permutation representation is multiplicity-free by semisimplicity and Schur's lemma. Distinct intersection sizes determine the orbit partition, which in general gives less information than the entire permutation group.

The [block test](Blocks.md) adds triples and recovers all invariant partitions. The integer criterion and theorems through commutativity are formalized in Lean. The Schur-theoretic interpretation, the ordinary geometric proof below and the Littlewood–Richardson implementation are separate.

**Sharpness.** Four general $N$-planes in $2N$-space give the problem of finding $2r$-planes meeting each in dimension at least $r$. These are four copies of $(N-r)^r$. Using the first two planes as complementary coordinate spaces identifies the last two with graphs. After normalizing the first graph to the identity, the solutions correspond to invariant $r$-planes for a generic matrix. Thus they correspond to $r$-subsets of its $N$ eigenlines. For $N=2r$ the possible intersection dimensions of solutions are exactly $0,2,\ldots,2r$, attaining the bound. This is [Derksen's example and Vakil's family, §§3.13–3.14](https://annals.math.princeton.edu/wp-content/uploads/annals-v164-n2-p03.pdf#page=19).

## 1. A finite integer test proved in Lean

Use a directed star with a central vector space of dimension $n$ and one arm per flag. On arm $i$ use all steps $j=0,\ldots,n$ of dimension $j$, with an arrow from each step to the next and from the last step to the center. Denote ambient dimensions by $N_v$. Prescribe
$$
 h_0=k,\qquad h_{ij}=\#\{l:m+l-\lambda_l^i\le j\}
$$
at the center and arm vertices respectively. Here $0$ as a standalone subscript denotes the center. A pair of solutions gives vertexwise intersection dimensions $a_v$ of their prescribed subspaces. At a flag step this is $\dim(H\cap P\cap F^i_j)$.

1. Enumerate the integer vectors $0\le a_v\le h_v$ with $2h_v-a_v\le N_v$.
2. At $v$ take two coordinate subspaces. The first uses indices $[0,h_v)$ and the second uses $[0,a_v)\cup[h_v,2h_v-a_v)$. For each arrow $e:v\to w$ take a matrix $M_e$ carrying both subspaces into their respective successors. Put independent variables in every allowed position and zeros elsewhere.
3. Take independent square variable matrices $R_v$ and concatenate the entries of
   $$
           R_w M_e\operatorname{adj}(R_v)
   $$
   over all arrows. Form the Jacobian of this list in all the variables. Retain $a_0$ if **some minor using every row** is a nonzero polynomial over $\mathbb Z$. The empty determinant is one. The set of retained values is $T$.

On invertible frames the adjugate gives the usual change of basis up to a nonzero scale per arrow, absorbable in the free entries. Every pair of subspaces with these dimensions admits such bases. Thus dominance of this parametrization is exactly realizability for general arrows. In characteristic zero dominance is algebraic independence of the entries and is equivalent to full row rank of their differential over the rational function field. Testing integer polynomials makes this independent of the constant field.

The formal test is a bounded mathematical specification. Expanding its generic determinants would be expensive. The practical calculator below uses smaller Schubert products.

### Why the test describes the actual action

General arrows are injective. The composites identify each arm with a full flag at the center. Trivializing the spaces of the flag gives exactly the extra basis choices. Over the big cells these are independent rational parameters. Conversely a generic system of arrows gives independent flags. The imposed inequalities become equalities at the marked steps for every generic solution. For fixed $H$ an extra jump would put a flag in a Schubert stratum of strictly larger codimension, and the imposed codimensions already sum to $km$. This also gives the prescribed dimensions at unmarked steps, by the same cell count. Every solution therefore lifts uniquely to its arm subspaces. Adding the frame parameters preserves the permutation group because purely transcendental extension preserves the generic splitting field degree.

A pair space with its intersection dimensions fixed is irreducible. At every vertex the subspace pairs form a single general linear orbit. The arrows over such a pair form a vector bundle, with exactly the linear restrictions in step 2. For a dominant profile this irreducibility gives one orbit over the generic field. Indeed a finite reduced generic fiber irreducible over the parameter field has its geometric points permuted transitively. The profile is also invariant, so the orbits are exactly the realized profiles. The Lean argument uses compatible frames, specialization to and from free arrows, and a common integral-domain family of pairs to prove conjugacy of the evaluation fields. It does not require a library construction of this quiver moduli space.

## 2. Why a single intersection number suffices

For vectors on the star put
$$
 \langle x,y\rangle=\sum_v x_v y_v-\sum_{e:v\to w}x_v y_w,
 \qquad Q(x)=\langle x,x\rangle,\qquad q=N-h .
$$
The area condition gives $\langle h,q\rangle=0$ by telescoping along the arms. For a pair with intersection $a$ put $b=h-a$ and $c=q-b$. The dimensions at each vertex of the intersection, the two exclusive parts and the exterior are $a,b,b,c$.

The space of pairs of subspaces at vertex $v$ has dimension $2h_vq_v-a_v c_v$. For an arrow $v\to w$ the two subspace requirements impose $2h_vq_w-a_v c_w$ independent conditions. The forbidden blocks overlap exactly on maps from the intersection to the exterior. Consequently the excess of the pair-incidence dimension over the arrow-space dimension is
$$
 2\langle h,q\rangle-\langle a,c\rangle=-\langle a,c\rangle .
$$
For a realized pair this must be zero, since the projection is dominant and generically finite.

For a single solution let $Z=V/H$ where $V$ is the ambient representation. The linear map
$$
  \bigoplus_v\mathrm{Hom}(H_v,Z_v)\longrightarrow
  \bigoplus_{e:v\to w}\mathrm{Hom}(H_v,Z_w),
  \qquad (f_v)\longmapsto(Z_e f_v-f_w H_e)_e
$$
is an isomorphism. Its kernel is the vertical tangent to the incidence, found by writing graphs over the dual numbers. The single incidence is smooth by the same bundle description and generically finite separable in characteristic zero. The dimensions of the two sums agree by the area identity. Restricting to any subrepresentation $A\subset H$ and projecting to any quotient $C$ of $Z$ preserves surjectivity. The restriction and projection commute with the displayed map, and on the right the map of direct sums is onto. Thus $\langle\dim A,\dim C\rangle\ge0$.

Apply this to two pair profiles with displacements $b,b'$. By transitivity we may give them the same first solution. Take the intersection from one pair and the exterior from the other. Both mixed pairings are nonnegative. Subtracting them from the two zero pairings yields
$$
 Q(b-b')=-\langle h-b,q-b'\rangle-\langle h-b',q-b\rangle\le0.
$$
For any integer vector $z$ with center $\ell$ and $s$ arms one has
$$
 2Q(z)=(2-s)\ell^2+\sum_{\text{arms}}\sum_{\text{steps}}(\Delta z)^2 ,
$$
where each sequence starts at zero and ends at the center. If $\ell=0$, nonpositivity forces $z=0$. If $|\ell|=1$, each arm contributes at least one and the right side is positive. This proves uniqueness and spacing. The interval $\max(0,k-m)\le\dim(H\cap P)\le k$ now gives the rank bound.

The Lean proof derives these inequalities directly from the motion of generic arrow entries and ranks of linear constraints. In particular it does not assume transversality of an arbitrary pair incidence. To pass from rank at most two to full symmetry it uses the [ramification and ordered-pair argument](UniformAudit.md) after algebraic closure of the constants. The integer test describes the same orbits before and after that extension. The larger arithmetic action contains the geometric symmetric action, so is symmetric too.

### A sharp improvement for three independent flags

The sum of the squared integer steps on an arm ending at $\ell>0$ is at least $\ell$, since $z^2\ge z$ for every integer. Thus any positive difference $\ell$ of realized intersection dimensions must satisfy
$$
                2\ell^2\le s(\ell^2-\ell).
$$
For at most two flags no positive difference is possible. With three flags the gap is at least three, so the rank is at most $1+\lfloor\min(k,m)/3\rfloor$ and **full symmetry holds whenever $\min(k,m)\le5$**. See [the formal estimate](../ThreeGlobal/ProfileFew.lean) and `ThreePlane.Place.schubert_symmetric_three_flags`.

For sharpness use [Vakil's three-flag family, §3.15 and Figure 12](https://annals.math.princeton.edu/wp-content/uploads/annals-v164-n2-p03.pdf#page=21). In $3N$-space take three general flags $F_N\subset F_{2N}$, asking for $3r$-planes with intersection dimensions at least $r,2r$ respectively at each flag. Each partition has $r$ parts $2(N-r)$, $r$ parts $N-r$ and $r$ zeros, so the sum of the three areas is $3r\cdot 3(N-r)$. Two opposite flags have the form $A\subset A+B$ and $C\subset B+C$ for a direct sum $A\oplus B\oplus C$ of three $N$-spaces. The solution meets $B$ in dimension at least $2r+2r-3r=r$. Its intersections with $A,B,C$ therefore have dimension $r$ each and sum directly to the whole solution.

Use the projections of the first space of the third flag to identify $A,B,C$ with a common $N$-space $V$. That first space becomes the diagonal. The $r$-dimensional meeting condition makes the three summands copies of a single $r$-space $U$. Modulo the diagonal the ambient space is $V\oplus V$ via $(a,b,c)\mapsto(b-a,c-a)$, and the solution maps to $U\oplus U$. The second space of this flag becomes the graph of a generic operator $M$ on $V$. Its required intersection of dimension at least $r$ with $U\oplus U$ is precisely $MU\subset U$. Thus the solutions have the symmetric subset action on eigenlines. Indeed ordering the eigenlines and eigenvalues for simple spectrum gives a connected cover of degree $N!$, parametrized by ordered independent lines and distinct scalars. All auxiliary flag and frame choices add only rational coordinates.

For $N=2r$ the possible dimensions are $0,3,\ldots,3r$, giving equality. Taking $r=2$ yields degree six on $\mathrm{Gr}(6,12)$ with three copies of $(4,4,2,2)$ and group $S_4$ on pairs. The cutoff five cannot be raised to six.

## 3. A practical test using two smaller Grassmannians

Only the marked steps $j=1,\ldots,k$ are needed on each arm. Write their dimensions as $N_{ij}=m+j-\lambda^i_j$, with $h_{ij}=j$ and $q_{ij}=m-\lambda^i_j$. The last arrow still goes to the center. Filling in the missing steps changes the parameter field only by rational flag coordinates.

Write $u\hookrightarrow v$ when a general representation of dimension $v$ has a subrepresentation of dimension $u$. Assume $d>0$. On this shorter star a candidate $a$ with $a,b,c\ge0$ occurs exactly when
$$
 \boxed{\quad\langle a,c\rangle=0,\qquad a\hookrightarrow h,\qquad b\hookrightarrow q.\quad}
$$

**Proof of necessity.** The dimension equation was proved above. In adapted bases of a single incidence the arrow blocks on $H$ and $Z$ are freely and independently variable. Thus they are independently general at a generic incidence point. Intersection with the other solution and its image in $Z$ give the two subrepresentations. Equivalently, failure of a generic inclusion would put the generic incidence point in a proper closed locus, by projectivity of the auxiliary subspace choices.

**Proof of sufficiency.** Take independently general $H,Z$ of dimensions $h,q$. The displayed linear map in §2 is invertible for them by the single-incidence calculation. Choose subobjects $A\subset H$ and $B\subset Z$ of dimensions $a,b$. In $V=H\oplus Z$ take the pair $H,P=A\oplus B$. At this point of the profile stratum the tangent for the first subspace with fixed arrows is zero. This condition is open. Swapping the two subspaces gives a nonempty open for the second. Irreducibility of the stratum gives a common point. There the vertical tangent of the pair is zero as it injects into the sum of the two vertical tangents. The source and target are smooth of equal dimension by the Euler equation, so the projection is dominant. No assertion that the original direct sum itself has generic arrows is needed.

This argument works for any finite quiver with free arrows, zero Euler pairing and a positive finite generic single problem. The passage from a vector to its central coordinate uses the star. That passage is what permits the much simpler final output.

### From the two inclusions to partitions

Compute $d$ by the ordinary top Littlewood–Richardson product. Return the empty set for $d=0$, and otherwise start with the diagonal $k$. For each candidate $t<k$ put $u=k-t$ and require $0\le t$ and $u\le m$. On each arm choose a $t$-subset $I_i=(i_1<\dots<i_t)$ of $[k]$, with complement $J_i=(j_1<\dots<j_u)$. Suppress the arm label in these indices. Define
$$
 \tau^i_l=u+l-i_l,\qquad
 \mu^i_l=\max\bigl(\{0\}\cup\{\lambda^i_{j_p}+p-u:l\le p\le u\}\bigr).
$$
Discard a choice with $\mu^i_1>m-u$. Retain $t$ if some choices satisfy all three tests
$$
 \begin{aligned}
 t(m-u)&=\sum_i\sum_{l=1}^t(\lambda^i_{i_l}-\tau^i_l),\\
 \prod_i\sigma_{\tau^i}&\ne0\quad\text{on }\mathrm{Gr}(t,k),\\
 \prod_i\sigma_{\mu^i}&\ne0\quad\text{on }\mathrm{Gr}(u,m).
 \end{aligned}
$$
The last two products need only be nonzero, with no requirement that their degrees be top.

Indeed the arm coordinates of $a,b$ must be nondecreasing by the two inclusions and injectivity of general arrows. They sum to $j$ and end at $t,u$. Thus they count the jumps at $I_i,J_i$. Telescoping the Euler form gives the first equation. For the inclusion into $h$ the prescribed pivots are $i_l$. For the inclusion into $q$ the $l$-th pivot has upper bound $m-\lambda^i_{j_l}$. Strictly increasing pivots mean that a later bound forces all earlier bounds to decrease by the difference in index. This gives exactly the suffix maximum defining $\mu$, including for repeated dimensions. These conditions suffice because the nested spaces on each arm can be chosen successively within the solution plane at the prescribed jumps. Nonemptiness for general flags is the classical Schubert product test, by transversality and positivity of effective classes against a complementary power of the ample hyperplane class.

**A failed simplification.** Even imposing the three equalities $\langle a,c\rangle=\langle a,b\rangle=\langle b,c\rangle=0$ cannot replace either inclusion. In a $4\times4$ box the following degree-two inputs give false candidates at $t=2$. Strings in the third column list the two jumps, one string per flag.

| Partitions in order | Failed inclusion | Candidate $I_i$ |
|---|---|---|
| $(2,2),(1,1,1),(2,2),(2,2,1)$ | $b\hookrightarrow q$ | 24, 34, 24, 23 |
| $(2),(3,1),(2,1,1),(2,2,2)$ | $a\hookrightarrow h$ | 34, 14, 34, 23 |

In each row the other inclusion holds. The [independent quiver check](../checks/verify_profiles.py) gives a negative Euler witness for each failure.

## 4. Reproduction and scope of the checks

The [Lean entry point](../ThreeGlobal.lean) is `ThreePlane.Place.classify_schubert`. See the [consumer guide](../checks/ThreeGlobalGuide.lean) for the types. Important intermediate files are the [integer determinant specification](../ThreeGlobal/ProfileInteger.lean), [realization by general flags](../ThreeGlobal/ProfileFree.lean), [orbit equivalence](../ThreeGlobal/ProfileOrbit.lean), [central dimension theorem](../ThreeGlobal/ProfileCentral.lean), [rank bound](../ThreeGlobal/ProfileRank.lean), [commuting operators](../ThreeGlobal/ProfileConsequences.lean) and [constant-field comparison](../ThreeGlobal/ProfileArithmetic.lean). For a clean build and kernel replay use the [verification instructions](UniformAudit.md).

The [calculator](../checks/schubert_profiles.py) uses exact integers and the Python standard library. From the repository root run

```text
python -B checks/schubert_profiles.py 4 4 2,2 2,2 2,2 2,2
python -B -m unittest -v checks.test_schubert_profiles
python -B checks/verify_profiles.py
python -B checks/profile_census.py
python -B checks/verify_census.py
```

The first command gives degree six and two off-diagonal profiles. At center zero all four jump sets are empty. At center two all four are $(2,4)$. Restoring the diagonal gives $T=\{0,2,4\}$. The action is the familiar $S_4$ on six pairs. As a warning, complementation of two-subsets preserves these pair dimensions but is not induced by a permutation of four letters.

The independent small checks use a recursive subrepresentation test and an exact degree computation. The [large comparison](../checks/verify_census.py) recomputes Schubert products via Jacobi–Trudi and integer interpolation, tries quotient pivot sets directly and evaluates the Euler pairing from its vertex and arrow terms. It compares the labeled profiles and degrees on **every** top-area multiset of nonempty partitions in the two boxes. Zero partitions can be inserted arbitrarily and are tested separately. Both implementations share the mathematical criterion. Agreement checks the implementations, and does not establish the geometric proof.

| Grassmannian | All inputs | $d=0$ | $d=1$ | $d>1$ with two off-diagonal orbits | Essential $d>1$ | Of these, two off-diagonal orbits |
|---|---:|---:|---:|---:|---:|---:|
| $\mathrm{Gr}(4,8)$ | 12,800 | 3,101 | 2,413 | 14 | 2,987 | 14 |
| $\mathrm{Gr}(4,9)$ | 121,564 | 26,089 | 13,942 | 236 | 31,806 | 149 |

Here essential uses the reduction tests in the [census code](../checks/profile_census.py). The count of 149 agrees with the exceptional essential problems of [Martín del Campo, Sottile and Williams](https://arxiv.org/pdf/1902.06809v4#page=18). Care is needed with the larger archived pools. The authors' [initial undecided list](https://franksottile.github.io/research/stories/GIVIX/Williams/Unknown_Galois_Group.txt) has 174 records. Their [statistics](https://franksottile.github.io/research/stories/GIVIX/Williams/Schubert_Stats.txt) have 154. Both contain the same 149 essential cases. The remaining 25 and five respectively are nonessential, with 20 additional degree-four cases in the first list. These counts concern different lists, and the files do not establish how each historical filtering decision was made.

## 5. Relation to previous work

* [Sottile and White, Lemma 2.1 and §4, especially Lemma 4.7](https://content.algebraicgeometry.nl/2015-4/2015-4-018.pdf#page=11) use ordered pairs, irreducibility at fixed relative position and a numerical dimension test. Their Theorems 5.1 and 5.2 treat special problems and three-planes. A dimension equality alone does not guarantee dominance.
* The single-subrepresentation geometry and generic diagonal blocks are classical. See [Derksen, Schofield and Weyman, Proposition 13](https://arxiv.org/pdf/math/0507393#page=13). The pair bundle and dimension count occur in [Fei, Lemma 2.4](https://arxiv.org/pdf/1405.6468#page=6). The independent recursive check uses Schofield's criterion, also stated in [Baldoni, Vergne and Walter, §1](https://arxiv.org/pdf/1901.07194#page=7).
* The deductions here are the exact criterion by two inclusions and a tangent argument, the central-dimension invariant with spacing, and the resulting all-rank symmetry decision using the earlier ramification theorem. That theorem addresses the ordinary Grassmannian case of [Sottile and Yahl, §6.4, journal Conjecture 18](https://doi.org/10.1016/j.exmath.2025.125731), [preprint Conjecture 24](https://arxiv.org/pdf/2108.07905v2#page=30). The classification of all possible groups is a stronger question. These results do not treat arbitrary flag manifolds or special parameter restrictions such as osculating flags.
* [Billey and Vakil, §7](https://math.stanford.edu/~vakil/files/flagsdec28.pdf#page=27) ask about preserving a richer collection of intersection ranks. Ordered pairs alone do not settle that question. See [RankTable](RankTable.md) for the further written argument with triples. No priority claim is made here.
