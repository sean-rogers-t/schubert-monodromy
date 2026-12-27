# The field of a single Schubert solution

Let $F$ be the rational function field of the independent labeled flags over **any characteristic-zero field** $K$. Take a solution $P$ over an algebraic closure $E$ of $F$ and write $L=F(P)$. In a coordinate chart on the Grassmannian, normalize the pivot rows of a basis matrix of $P$ to the identity. Adjoin the resulting matrix entries to $F$. This gives $L$ for **any** valid chart. The [splitting field](ArithmeticLean.md) involves all solutions. This note concerns just $L$.

## Theorem

Let $x$ be the tower recovered from a single [ordered row](RecoveryLean.md), innermost level first. Define a list $B(x)$ by the recursion
$$
\begin{aligned}
B([])&=[1],\\
B((N,j)::y)&=[1]\mathbin{+\!\!+} C(N,j)\mathbin{+\!\!+}\binom{N}{j} B(y).
\end{aligned}
$$
Here $C(N,j)=[2]$ if $N=2j$ and $j\ge2$, and $C(N,j)=[]$ otherwise. The operation $+\!\!+$ concatenates lists and multiplication scales all the entries.

* The degree $D=[L:F]$ is the number of solutions. The intermediate fields $F\subseteq M\subseteq L$ form a chain. The map $M\mapsto[L:M]$ identifies it in reverse order with $B(x)$. Each displayed index occurs exactly once. The base degrees are $[M:F]=D/[L:M]$.
* An intermediate field is Galois over $F$ precisely when $[M:F]\le2$. There is a nontrivial such field exactly when the **outermost** level is $(2,1)$. It is then quadratic and unique.
* The order of $\mathrm{Aut}_F(L)$ is two if the **innermost** level has $N=2j$, including $(2,1)$, and one otherwise. Equivalently, there is a nontrivial automorphism exactly when one of the positive off-diagonal counts equals one.

In degree one the list of levels is empty, $B=[1]$, and the automorphism group is trivial. In degree two the quadratic field itself is included. Galois over $F$ and having a nontrivial $F$-automorphism are different questions.

For example, take $x=[(4,2),(2,1)]$. Then $D=12$, the ordered row is $[4,1,6]$, and $B=[1,2,6,12]$. There is a quadratic subfield, and the full degree-twelve field has two automorphisms. Reversing the levels gives the same degree and a row $[1,8,2]$. The intermediate indices are now $[1,2,4,12]$. The field still has two automorphisms but has no quadratic subfield.

One can compute these two lists and the corresponding permutation image orders directly.

~~~lean
import ThreeGlobal
open ThreePlane.Exchange.Wreath

#eval (decodeCounts [4,1,6]).map fun xs => (xs, sizes xs, towerDegree xs, towerOrder xs)
-- some ([(4,2),(2,1)], [1,2,6,12], 12, 1152)
#eval (decodeCounts [1,8,2]).map fun xs => (xs, sizes xs, towerDegree xs, towerOrder xs)
-- some ([(2,1),(4,2)], [1,2,4,12], 12, 1536)
~~~

The index list by itself need not recover $x$. Both $[(6,3)]$ and $[(2,1),(10,1)]$ give $[1,2,20]$. The prescribed recovery theorem uses more information.

## Proof and Lean guide

**The point stabilizer.** [Normalized pivot coordinates](../ThreeBridge/ActionPlane.lean) separate planes, and field automorphisms act entry by entry. Thus an absolute automorphism fixes the chosen plane precisely when it fixes the generators of $L$. This stabilizer is open because finitely many algebraic coordinates suffice. [solutionField_eq](../ThreeGlobal/ExchangeIntervalPoint.lean) identifies $L$ with the fixed field. The implementation takes the coordinates of all pivots with a unique normalized lift and uses zero otherwise. The single-chart argument in the [independent consumer](../checks/ThreeGlobalRaw.lean) reconstructs the field using one chart with $k(n-k)$ free entries.

**The interval.** Write $\Gamma=\mathrm{Aut}(E/F)$ and $\Gamma_P$ for its point stabilizer. For each invariant partition $R$ the subgroup
$$
H_R=\{\gamma:R(\gamma P,P)\}
$$
contains $\Gamma_P$. Conversely, for $H$ above $\Gamma_P$ use $R_H(gP,hP)$ exactly when $h^{-1}g\in H$. This is well-defined by containment of $\Gamma_P$. Transitivity gives both inverse identities. Each such subgroup is open, so infinite Galois correspondence applies without a closure ambiguity. The class size is $[H_R:\Gamma_P]$, and hence $[L:E^{H_R}]$. See [subgroups](../ThreeGlobal/ExchangeIntervalSubgroup.lean), [the anti-isomorphism](../ThreeGlobal/ExchangeIntervalField.lean) and [relative degrees](../ThreeGlobal/ExchangeIntervalIndex.lean).

**The class sizes.** At one full layer, every invariant equivalence either refines the parent fibers or is pulled back from the parents. A proper nontrivial subset equivalence inside a fiber can relate a subset only to its complement. This gives the extra class of size two for $N=2j\ge4$. For $N=2,j=1$ the pair already fills the whole fiber. Pullback multiplies every size by the size of the fiber. [The recursion](../ThreeGlobal/ExchangeSizes.lean) proves both directions and strict divisibility. Comparability of fields plus finite degree gives uniqueness. See [the solution interval](../ThreeGlobal/ExchangeInterval.lean).

**Galois subfields.** A normal subgroup containing one point stabilizer contains all of them. Every motion fixing any point therefore acts trivially on the quotient. When there are two or more parents, single-fiber motions fix points over other parents, so the quotient descends to the parent action. At the outermost layer on at least three letters, every transposition fixes some $j$-subset, and transpositions generate the group. Only the two-letter action survives. Conversely that layer really does have a two-element quotient. [The normal bound](../ThreeGlobal/ExchangeNormalBound.lean) and [the field criterion](../ThreeGlobal/ExchangeIntervalGalois.lean) formalize this argument. A separate check derives the bound from reversibility of ordered pairs. In a quotient killing all point stabilizers, an element swapping $P$ and $gP$ has the same image as $g$ and squares into the stabilizer. Every element therefore has order at most two. Two distinct nonidentity elements would give incomparable preimages of subgroups, contradicting the chain property.

**Automorphisms.** An $F$-automorphism of $L$ extends to $E$. Its value on $P$ is a solution fixed by $\Gamma_P$. If $gP$ is fixed by $\Gamma_P$, the same argument in reverse shows $g(L)\subseteq L$. Finite degree upgrades this to equality. Two extensions induce the same automorphism exactly when they send $P$ to the same point. Thus the number of automorphisms is the [number of fixed points](../ThreeGlobal/ExchangeIntervalAuto.lean) of $\Gamma_P$. No other parent can supply such a point, by independent local motions. Within the marked parent only $P$ and, in the balanced case, its complementary subset can be fixed. [The row criterion](../ThreeGlobal/ExchangePointCount.lean) includes the two-letter case.

## Verification boundaries

The combined result is [schubert_solution_field](../ThreeGlobal/ExchangeIntervalFlags.lean) in `ThreePlane.Place`. The [explicit-coordinate audit](../checks/ThreeGlobalRaw.lean) uses one chart, treats actual intermediate fields of $L$ and compares the index in both directions. A second proof counts automorphisms via embeddings and the ordered-pair orbits. The Galois correspondence, index identities and dimension formulas are standard Mathlib inputs. These deductions concern generic labeled flags and make no assertion of publication priority or external review.
