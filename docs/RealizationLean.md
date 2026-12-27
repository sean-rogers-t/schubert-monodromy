# Realization of full wreath products in Lean

[UniformRealization.lean](../ThreeGlobal/UniformRealization.lean) proves the existence theorem of [Wreath, §1](Wreath.md#1-the-inverse-problem-on-ordinary-grassmannians) with a uniform choice of partitions. Every full iterated imprimitive wreath action of symmetric groups on subsets occurs as the geometric generic permutation action of an ordinary Grassmannian Schubert problem with independent flags. **One problem works over every algebraically closed field of characteristic zero.**

The argument for independence here uses quadratic characters of quotients of the inner group. This is enough for the inverse problem because every inner problem in the construction already has a full tower action. The proof uses no assumption about the classification of all Schubert groups.

[`schubert_classification`](../ThreeGlobal.lean) combines this proof with the [unrestricted forward theorem](ClassificationLean.md) to give an equivalence.

## 1. Statement and scope

The strongest statement is [`ThreePlane.Exchange.Realize.realize_both`](../ThreeGlobal/UniformRealization.lean). It first chooses a Grassmannian $\operatorname{Gr}(k,n)$ with $0<k<n$ and a finite tuple of nonempty partitions. For **every** algebraically closed field $K$ of characteristic zero it then identifies both the action on solution subspaces and the action on geometric points of the incidence cover with the prescribed permutation image. The same partitions serve both identifications.

For a fixed field the shorter entry point is [`ThreePlane.Exchange.Realize.realize`](../ThreeGlobal/RealizeAll.lean). In its namespace the statement reads

```lean
theorem realize (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    {Q Ω : Type} [Group Q] {π : Q →* Equiv.Perm Ω}
    (h : Wreath.Full π) : Occurs K π
```

* [`Wreath.Full`](../ThreeGlobal/ExchangeWreath.lean) starts with one point. A step adds a coordinate consisting of the $j$-subsets of a finite alphabet of size $N$, with $1\le j$ and $2j\le N$. It requires independent letter permutations over the points of the previous action. This includes the middle level $2j=N$. Larger proper subsets correspond to smaller ones by complementation, and the empty and full subsets give one-point actions.
* [`Occurs`](../ThreeGlobal/RealizeOccurrence.lean) supplies a finite index set of flags, dimensions $n=k+m$ and weakly decreasing rows of width at most $m$ and total area $km$. The solution set consists of all $k$-planes satisfying the Schubert inequalities. [`geometricAction`](../ThreeBridge/ActionCell.lean) uses the absolute Galois group of the rational function field in the strictly lower triangular flag coordinates. [`SameAction`](../ThreeGlobal/ExchangeImages.lean) gives one bijection of point sets that identifies the permutation images in both directions. The presenting group $Q$ may have a kernel.
* The statements concern geometric generic points. The corresponding incidence morphisms have the same action by [`incidence_equivariant`](../ThreeBridge/SchemeAction.lean) and `SameAction.of_equivariant`. Arithmetic over smaller constants, loops on a chosen curve and specialization to particular flags are separate questions.

The construction uses the four rectangles of [Wreath, §1](Wreath.md#the-four-rectangle-construction). For the background and the previously known upper bound see [the discussion of Sottile–Yahl and Sottile–Williams–Ying](Wreath.md#1-the-inverse-problem-on-ordinary-grassmannians). The [separation lemma for arbitrary finite Galois groups](Wreath.md#separation-lemma) and [general composition statements of Wreath, §§2–3](Wreath.md#3-independence-for-all-compositions) are outside the theorem here.

## 2. The extension to prove

Suppose $a$ is an inner problem on $\operatorname{Gr}(k,n)$, with $n=k+m$, and its permutation image $P$ is full in the above sense. Choose $1\le j$ and $2j\le N$. Write
$$
d=n+2N,\qquad q=2(N-j),\qquad r=q+n=d-2j .
$$
On $\operatorname{Gr}(k+2j,d)$ keep the old partitions padded with $2j$ zero rows. Add the following four independent conditions. The rectangle notation gives the row length followed by its multiplicity.

| Flag indices | Partition | Step used | Required intersection |
|---|---|---:|---:|
| $0,1$ | $((m+N-j)^j)$ | $N$ | $\ge j$ |
| $2,3$ | $((N-j)^{k+j})$ | $n+N$ | $\ge k+j$ |

The new width is $m+q$. [`shape`](../ThreeGlobal/RealizeShape.lean) checks the partition bounds and area. [`solution_iff`](../ThreeGlobal/RealizeConditions.lean) reduces the rectangle inequalities to the four tests in the table and shifts each old step $t$ to $q+t$.

For the four spaces $G_i$ in the table put $W=G_0+G_1$ and $M=G_2\cap G_3$. The generic construction below gives $G_0\cap G_1=0$ and $W\oplus M=L^d$, with $\dim M=n$. A solution $H$ has
$$
\dim(H\cap W)\ge 2j,\qquad
\dim(H\cap M)\ge 2(k+j)-(k+2j)=k.
$$
The dimensions add up to $\dim H$, so both bounds are equalities. [`Base.factor`](../ThreeGlobal/RealizeSplit.lean) writes $H=A\oplus D$ with $A=H\cap W$ and $D=H\cap M$. An outside solution is a $2j$-plane $A\subseteq W$ meeting each $G_i$ in dimension at least $j$. For an old flag $B$ the step in $M$ is
$$
B_t^A=(A+B_{q+t})\cap M.
$$
When $A\cap B_r=0$, projection gives $\dim(H\cap B_{q+t})=\dim(D\cap B_t^A)$ for $t\le n$. [`Regular.equiv`](../ThreeGlobal/RealizeComposition.lean) gives the bijection with the disjoint union of the inner solution sets. The disjointness hypothesis will be verified for every outside solution.

The target of [`four_extension`](../ThreeGlobal/RealizeAll.lean) is [`FourExtension`](../ThreeGlobal/RealizeInduction.lean). In one labeling by a $j$-subset $S$ of $N$ letters and an inner solution $Y$, the entire permutation image consists of the maps
$$
(S,Y)\longmapsto \bigl(pS,\ \rho_S Y\bigr),\qquad
p\in S_N,\qquad \rho_S\in P
$$
with no relation among the $\rho_S$. This is the two-sided condition [`Wrap`](../ThreeGlobal/RealizeWrap.lean). The proof needs both the upper bound for all transports and the simultaneous choice of all the inner permutations. The construction in `ambient_extension` works for $1\le j\le N$. The stronger bound $2j\le N$ is the convention in `Full`.

## 3. A single field containing generic flags and all the labels

Use the following fields, instantiated in [`ambient_extension` and `four_extension`](../ThreeGlobal/RealizeAll.lean).

| Field | Construction | Role |
|---|---|---|
| $K$ | Algebraically closed, characteristic zero | Constants of the desired Schubert action |
| $E$ | Algebraic closure of a rational function field over $K$ | Outer matrices, auxiliary variables, spare columns and all outside solutions |
| $F$ | $E(y)$ with $r$ free columns of length $d$ for each old flag | Parameters for the joint inner action |
| $L$ | Algebraic closure of $F$ | All the solutions and field automorphisms |

### The outer matrices

Take four free square arrays of size $2N$ over $K$, and denote their first $N$ columns by $P_i$. Take a further free square array $[Z\ U]$ of size $d$ with $n$ and $2N$ columns in its two blocks. For $i=0,1$ take $X_i=UP_i$. For $i=2,3$ put
$$
X_i=UP_i+ZR_i,\qquad T_i=X_iD_i+ZS_i
$$
using further independent arrays $R_i,D_i,S_i$ of sizes $n\times N,N\times n,n\times n$. The spaces $G_i$ are spanned by $X_i$ for the first two flags and $[X_i\ T_i]$ for the last two. Invertibility of $S_i$ makes the latter spaces $U(\operatorname{im}P_i)+\operatorname{im}Z$. The first two $P_i$ have complementary images, as do the last two. Thus $W=\operatorname{im}U$, $M=\operatorname{im}Z$, and the outside problem in $W$ is the four equal rectangles in dimension $2N$. See [`Spread.geometry`](../ThreeGlobal/RealizeOuterSpread.lean) and [`outer_geometry`](../ThreeGlobal/RealizeOuterGeometry.lean).

Why are all the displayed output entries independent? [`Spread.velocity`](../ThreeGlobal/RealizeSpreadVelocity.lean) solves the linearized equations for arbitrary variations of $X_i,T_i$. The variations of the first two $X_i$ determine a possible $\dot U$ since $[P_0\ P_1]$ is invertible. For the last two put
$$
Y_i=(\dot T_i-\dot X_i D_i)S_i^{-1}.
$$
Choose one $\dot Z$ so that each $Y_i-\dot Z$ has columns in $G_i$. This is possible because $G_2+G_3=L^d$, so one can split $Y_2-Y_3$ between them. This gives $\dot D_i,\dot S_i$. The remaining equations for $\dot X_i$ can be solved for $\dot P_i,\dot R_i$ using $[Z\ U]$. [`output_free`](../ThreeGlobal/RealizeSpreadFree.lean) applies the [separating derivations criterion](../ThreeGlobal/ExchangeExampleData.lean) in characteristic zero.

[`pack_mapped_free`](../ThreeGlobal/RealizePackFree.lean) adjoins the $y$ columns and fills every unused position with independent spare entries from $E$. The result is a family of complete square arrays algebraically independent over $K$. [`pack_planes` and `pack_front`](../ThreeGlobal/RealizePackGeometry.lean) identify exactly the steps in the construction.

### Passing to the standard flag cell

[`array_action`](../ThreeGlobal/RealizeSquareFrame.lean) compares the geometric action with conjugation in $L$ by $K$-automorphisms fixing the full packed arrays. Triangular factorization gives independent coordinates with the same generated field. The strictly lower triangular subtuple determines the flags. [`flag_equiv`](../ThreeGlobal/ExchangeBridge.lean) identifies all solutions after embedding the geometric cell field and its algebraic closure. It uses finiteness of the generic incidence to rule out additional solutions. [`subtuple_lift`](../ThreeGlobal/RealizeChart.lean) extends each cell automorphism while fixing the complementary parameters. Conversely an automorphism fixing the arrays restricts through the cell embedding. Thus adjoining extra frame variables has preserved both directions of the action.

### Why the outer group has exactly the required action

[`Four.family`](../ThreeGlobal/ExchangeExampleFamily.lean) labels the four-plane solutions at all levels by subsets of one alphabet. It identifies containment with inclusion and realizes every letter permutation. [`label_surj` and `label_incidence`](../ThreeGlobal/RealizeLabels.lean) transport the entire family to the outside solutions in $L$.

A $K$-automorphism of $L$ fixing the packed arrays preserves the four $G_i$. It may move the auxiliary bases. Nevertheless it acts on the outside singletons, and the singletons contained in each outside solution determine its subset. [`induced_letters`](../ThreeGlobal/RealizeOuterNormalize.lean) therefore gives the upper inclusion even when $2j=N$. Conversely [`SquareFrame.lift`](../ThreeGlobal/RealizeSquareLift.lean) lifts a permutation of the four-plane solutions, fixing the four original arrays, all auxiliaries, spare entries and $y$. It fixes the packed arrays as well. [`label_action`](../ThreeGlobal/RealizeLabelAction.lean) combines these two statements.

## 4. Comparing the inner actions over the original constants

For a given $A$ choose a basis ordered by a complement of $A+M$, then $M$, then $A$. The three block sizes are $q,n,2j$. Use the same injection $b:E^n\to M$ for every $A$, normalized so that its first $n$ coordinates form the identity matrix. [`normalized_Z`](../ThreeGlobal/RealizeOuterNormalize.lean) obtains it by inverting the top square block of $Z$. By uniqueness, after extension to $L$ it commutes with every field automorphism preserving $M$, even one that moves the chosen basis of $A$ or the field $E$. See [`normalized_fixed`](../ThreeGlobal/RealizeNormalized.lean).

[`unmix`](../ThreeGlobal/RealizeUnmix.lean) gives triangular coordinates on the $r$ columns over $E$. Their field is $F$. Their first $r$ rows have an invertible triangular block, proving disjointness from $A$. The strict coordinates in the middle block form a free subtuple. The [adapted projection](../ThreeGlobal/RealizeAdapted.lean) and [`Models.equiv`](../ThreeGlobal/RealizePoints.lean) identify the projected problem with the original shape in these coordinates.

Two different field comparisons are needed.

1. **Individual action.** For each $A$, [`lift_over`](../ThreeGlobal/RealizeLiftOver.lean) extends any automorphism of the inner geometric field over its cell coordinates to an automorphism fixing $F$. It separates the middle coordinates from both the other triangular coordinates and a transcendence basis of $E/K$. The [tensor product argument](../ThreeGlobal/ExchangeIndependent.lean) lets the extension fix all elements algebraic over this complementary family, in particular all of $E$. Conversely a member of $\operatorname{Gal}(L/F)$ restricts to the individual cell action.
2. **Transport between fibers.** An automorphism of $L$ fixing the packed arrays takes the projected flags at $A$ to those at its image $A'$. The normalization of $b$ lets us compare their cell coordinates. [`transport_coordinates`](../ThreeGlobal/RealizeTransport.lean) recovers each lower unitriangular column from its flag and prescribed initial entries. Normality of the algebraic closure then gives a single inner automorphism through the two embeddings for the entire fiber. [`Describes.transport`](../ThreeGlobal/RealizeDescription.lean) proves the upper bound in these labels.

The first comparison gives surjectivity on each inner copy. It leaves open whether one automorphism can realize all choices simultaneously.

## 5. Joint independence from quadratic characters

This is where the argument differs from the [branch-divisor proof in Wreath](Wreath.md#separation-lemma). It works in the polynomial ring of the $r$ columns and uses the special structure of the permutation image $P$.

### A group criterion

Every nontrivial quotient of $P$ admits a nontrivial homomorphism to $\{\pm1\}$. In the last wreath step consider the image of the subgroup acting independently inside the fibers. If this image is proper in the proposed quotient, dividing it out reduces the claim to the previous tower. Otherwise the kernel of the quotient still moves any fiber to any other. Conjugation in that kernel shows that one supported symmetric group already maps onto the quotient. The ordinary sign descends to every nontrivial quotient of a symmetric group. These steps are [`vertical_quotient` and `detect_of_full`](../ThreeGlobal/RealizeQuotient.lean), using [`sign_of_permutation_quotient`](../ThreeGlobal/RealizeLetterCharacter.lean).

Let $I$ be the outside labels. A subgroup of $P^I$ surjecting onto each coordinate is the whole product if no nontrivial sign character of $P^I$ restricts trivially to it. Indeed, assume the projection onto a collection of coordinates is full. The image in a new coordinate of the kernel on this collection is normal in $P$. A proper image would give a nontrivial quotient character in the new coordinate factoring through the old projection. Taking the ratio would give the forbidden character. Induction proves [`NoRelation.surjective`](../ThreeGlobal/RealizeIndependence.lean). This tests relations involving arbitrarily many coordinates.

### Signs as square classes

For a character $\chi_i$ in a single coordinate, [`observe`](../ThreeGlobal/RealizeProjected.lean) records the pivot columns of every solution in that fiber. These entries separate the solutions and transform by conjugation. Distinct permutations of the observed tuples give distinct evaluations on the ring of integer polynomials in those entries. By linear independence of multiplicative characters one can choose a polynomial whose signed sum over $P$ is a nonzero $z_i\in L$. Then
$$
g(z_i)=\chi_i(g_i)z_i,\qquad x_i=z_i^2\in F,\qquad g\in\operatorname{Gal}(L/F)
$$
where $g_i$ is the permutation in the $i$th fiber. Any field automorphism fixing all the observed entries also fixes $x_i$, even if it moves the parameters. See [`signed_read` and `radical_read`](../ThreeGlobal/RealizeObserver.lean).

A product character trivial on the joint action makes $\prod_i z_i$ fixed, hence $\prod_i x_i$ a square in $F$. If each $x_i$ is itself a square, the corresponding $z_i$ lies in $F$. Individual surjectivity forces each $\chi_i$ to be trivial. [`radical_product` and `Radical.trivial`](../ThreeGlobal/RealizeRadical.lean) implement this argument.

### Separating the factors, including poles

Write $A_i$ for the outer plane labeled by $i$ and $S_i=A_i+M$. For each old flag, act on its columns by a shear
$$
v'\longmapsto v'+t\varphi(v')v,\qquad \varphi(v)=0 .
$$
If $\varphi$ kills $S_i$ or $v\in A_i$, this preserves the interval projection at $i$. The induced automorphism of $F$ has a [lift to $L$](../ThreeGlobal/RealizeLiftExists.lean) that permutes that finite solution set. To obtain a lift fixing the solutions pointwise, first use parameter $t/c$, where $c$ is the order of the entire permutation group of the finite set. Take the $c$th power of this lift. Characteristic zero permits division, and nilpotence makes the resulting parameter $t$. This proves that $x_i$ is invariant under every allowed shear. See [`lift_fixing`](../ThreeGlobal/RealizeLift.lean) and [`independent_of_reads`](../ThreeGlobal/RealizeLiftClass.lean).

Write $x_i=H_i/J_i$ in reduced form in the polynomial ring over $E$. After clearing denominators, coprimality shows that zeros of $H_i$ stay zeros along each allowed shear. The inverse shear gives the converse. On a line where $H_i$ is nonzero it has no root, so it is constant by algebraic closure. The same holds for $J_i$. Every divisor of $H_iJ_i$ is invariant as well, first on lines with nonzero product and then everywhere by polynomial continuation. See [`RationalInterval.product`](../ThreeGlobal/RealizeRational.lean) and [`LineInvariant.factor`](../ThreeGlobal/RealizeAlongLine.lean).

For $i\ne i'$ one has $A_{i'}\not\subseteq S_i$, since $W\cap S_i=A_i$ and the outside planes are distinct of equal dimension. A common factor of $H_iJ_i$ and $H_{i'}J_{i'}$ would be invariant for both intervals. Take $v\in A_{i'}\setminus S_i$.

* The second interval allows all shears with direction $v$ and functional killing $v$. For any chosen column we can annihilate $v$ and all other columns of this flag by a nonzero functional, since $r=d-2j<d$. If it is nonzero on the chosen column, this gives arbitrary translations of that column along $v$. When the functional also kills that column, [`translation_of_shear`](../ThreeGlobal/RealizeTranslation.lean) varies the column and uses polynomial continuation.
* Choose $\varphi$ killing $S_i$ with $\varphi(v)\ne0$. The first interval allows all shear directions $w\in\ker\varphi$ for this functional. Conjugating a translation along $v$ and subtracting the original translation gives translation along $\varphi(v)w$. Together these directions span the ambient space.

The putative factor is therefore invariant under every column translation in every flag, so it is constant. [`interval_separation`](../ThreeGlobal/RealizeSeparation.lean) proves relative primality on the entire affine parameter space. Each $H_iJ_i$ represents the class of $x_i$ modulo squares. Unique factorization and the existence of square roots of constant units imply that a square product of these pairwise coprime polynomials forces every factor to be a square. [`independent_square_classes`](../ThreeGlobal/RealizeSquareClass.lean) finishes the sign argument.

[`independent_projected`](../ThreeGlobal/RealizeJointAction.lean) and [`independent_choices`](../ThreeGlobal/RealizeIndividual.lean) now give a single member of $\operatorname{Gal}(L/F)$ realizing any specified tuple in $P^I$. This is the actual direct product on the inner fibers.

## 6. Assembly and induction

[`bundle`](../ThreeGlobal/RealizeBundle.lean) combines regularity, transport and the independent permutations. Every vertical lift fixes $E$ and the $y$ columns, hence all packed entries. [`assemble`](../ThreeGlobal/RealizeAssemble.lean) uses the same bijection $H=A\oplus D$ for both inclusions. It lifts a prescribed outer permutation first, then corrects its resulting inner transports by independent vertical permutations at the source fibers.

The geometric construction adds an outer factor, whereas `Full.layer` appends an inner coordinate. [`wreath_assoc`](../ThreeGlobal/RealizeAssociate.lean) proves associativity for the actual point actions. [`full_wreath`](../ThreeGlobal/RealizeTower.lean) ensures the accumulated inner action is full at each stage. [`FourExtension.realize`](../ThreeGlobal/RealizeInduction.lean) starts with a one-point example and iterates the extension in the required order. This proves the inverse direction without needing the forward classification.

For the uniform statement, [`uniform_point`](../ThreeGlobal/UniformRealization.lean) starts instead with a single box on $\operatorname{Gr}(1,2)$. The unknown line must equal the prescribed line. [`Uniform.layer`](../ThreeGlobal/UniformRealization.lean) applies the dimension and rectangle formulas before introducing the field $K$. Both Grassmannian dimensions $k,m$ stay positive. Each added rectangle has positive height and width because $1\le j$ and $2j\le N$, and padding retains a positive row in each old partition. [`realize_uniform` and `realize_both`](../ThreeGlobal/UniformRealization.lean) carry this choice through the tower and identify the two actions.

### A small instance

Begin with [the four single boxes](../ThreeGlobal/ExchangeExample.lean) on $\operatorname{Gr}(2,4)$ and add the level $N=3,j=1$. The resulting problem on $\operatorname{Gr}(4,10)$ has two partitions $(4)$, two rectangles $(2,2,2)$ and four single boxes. The area is $2\cdot4+2\cdot6+4=24$. The six solutions lie in three pairs. The action is the full group of order $2^3\cdot 6=48$ permuting the pairs and independently exchanging their members. The following application uses the theorem with no hypotheses about this specific solution set.

```lean
import ThreeGlobal.UniformRealization

open ThreePlane ThreePlane.Frame ThreePlane.Exchange
open ThreePlane.Exchange.Realize ThreePlane.Exchange.Letters

example (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    ∃ e, SameAction (geometricAction K 10 6 (parts (Four.parts 2 1) 2 3 1))
      (wreath (subsetAction (Fin 3) 1) (subsetAction (Fin 2) 1)) e := by
  obtain ⟨s,_,h⟩ := Four.realize K (show 1 ≤ 2 by decide)
  have f := full_subset (Λ := Fin 2) (j := 1) (by decide) (by decide)
  obtain ⟨_,r⟩ := four_extension K s (f.transfer h.symm)
    (show 1 ≤ 1 by decide) (show 2*1 ≤ 3 by decide)
  exact ⟨_,r.same.trans (wreath_right _ h)⟩

#print axioms ThreePlane.Exchange.Realize.four_extension
#print axioms ThreePlane.Exchange.Realize.realize
#print axioms ThreePlane.Exchange.Realize.realize_both
```

All three axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. The full theorem supplies the partitions existentially. The explicit extension formula in Section 2 gives a construction for any chosen presentation of the tower.
