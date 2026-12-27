# Labeled rank tables in Lean

**Result.** Let $\Omega$ be the solutions in the geometric generic fiber of an ordinary Grassmannian problem with independent complete flags over algebraically closed constants of characteristic zero. Write $V_x$ for the solution plane labeled by $x$. Let $G$ be the image of the field automorphisms over the generic flag field, acting on these labels. For an arbitrary permutation $\sigma$ of $\Omega$, the following are equivalent.

1. $\sigma\in G$.
2. $\sigma$ preserves every pair dimension $p(x,y)=\dim(V_x\cap V_y)$, and every dimension $t(x,y,u)=\dim(V_x\cap V_y\cap V_u)$ with $p(x,y)=p(x,u)=p(y,u)$.
3. For every subset $S$ of $\Omega$, the intersection over $\sigma S$ has the same dimension as the intersection over $S$.

The Lean statement [`schubert_rank_table`](../ThreeGlobal.lean) proves the equivalences twice, for the solutions and for the field-valued lifts of the actual incidence morphism. It includes degree one and the vacuous empty-set case. This tests membership of a **specified** permutation. It does not say that every two triples with identical ranks are in the same orbit. [Reading a tower](RecoveryLean.md) answers the different question of determining the action up to relabeling.

## Proof in the formalization

The [original argument](RankTable.md) motivates the rank test. The following version uses full independence, the ordering by geometric distance and a shorter witness at each layer. Its setting for intermediate subobject problems is the complete flag star with an arbitrary balanced rank vector. The wider scope of that draft for arbitrary inward stars is separate.

### 1. Move all labels to the same field

[`packet_bridge_three`](../ThreeGlobal/ExchangeTripleBridge.lean) chooses the equivariant relabeling at the same time as one field embedding taking **every** solution to the central subspace of its packet. Thus it preserves triple ranks as well as pair ranks. Each lift corresponds to its underlying plane under the same field automorphism. Field transport respects membership in every subspace and consequently every intersection, including the empty intersection. This gives 1 ⇒ 3. Restricting to pairs and triples gives 3 ⇒ 2. For 2 ⇒ 1 assume the fiber is nonempty and finite.

### 2. Recovering a full comparison from a triple at the center

Write $r$ for the packet rank vector. The common displacement $b$ of an equilateral triple $X,Y,Z$ is determined by its central value. Put $i=\operatorname{rk}(X\cap Y\cap Z)$. The [triple calculation](../ThreeGlobal/ExchangeThree.lean) gives
$$
   \langle i, 2b-r+i\rangle=0 .
$$
For a second triple with the same displacement and triple vector $i'$, both mixed values with $i$ and $i'$ are nonnegative. To see the sign, identify an ordered edge by actual transport and apply the relative Euler bound to the transported subobject and the other quotient. No identification of whole triples is required. Subtraction gives $\langle i-i',i-i'\rangle\le0$. If the central triple dimensions agree, the sum of squares on the arms forces $i=i'$. The proof works also for isosceles triples with matched displacements $b,b,c$, replacing $2b$ by $b+c$.

Here is an independent way to check the diagonal calculation. For a matrix from one vertex to another write $\mathrm{St}(A,U)$ for the subspace of maps carrying $A$ into $U$. Use $A,B,C$ at the source and $U,V,W$ at the target. Define
$$
 I=A\cap B\cap C,\quad D=A\cap C,\quad E=B\cap C,\quad F=(A+B)\cap C.
$$
The sum $(\mathrm{St}(A,U)\cap\mathrm{St}(B,V))+\mathrm{St}(C,W)$ consists exactly of maps taking $I,D,E,F$ respectively into $(U\cap V)+W,U+W,V+W,U+V+W$. Count first on $I$, then on the two independent spaces $D/I,E/I$, then on $F/(D+E)$. Dropping the last constraint fails for three distinct lines in a plane. Lean proves the [matrix equality](../ThreeGlobal/ExchangeThreeSum.lean) by successive corrections. [Simultaneous velocities](../ThreeGlobal/ExchangeThreeMotion.lean) then give the required inequality for the incidence excess. The [relative bounds](../ThreeGlobal/ExchangeThreeEuler.lean) force the diagonal term to vanish. This avoids any assumption of genericity or smoothness for an independently chosen triple stratum.

### 3. Seeing transformed intersections

For the canonical reduction at $b$, write $T_X=fX$, $I_{XY}=T_X\cap T_Y$ and $C_Z=Z+T_Z$. In an equilateral triple
$$
    I_{XY}=I_{XZ}\quad\Longleftrightarrow\quad X\cap Y\subseteq C_Z.
$$
The [cut calculation](../ThreeGlobal/ExchangeThreeMarkCriterion.lean) uses the mixed surjections and zero Euler pairings to kill the two complementary contributions to the quotient. Equality of ranks promotes inclusion to equality. The remaining point is to prove that the answer depends only on $i$ for a fixed $b$.

Align the third packet by transitivity. In the generic representation on the quotient by $Z$, the upper cut $C_Z/Z$ is fixed by any automorphism fixing the quotient entries. Indeed pull a conjugate subobject back to the ambient space and use leastness and equality of ranks. This yields [rational formulas](../ThreeGlobal/ExchangeThreeMarkFixed.lean) for the projection and target arrows without fixing the whole ambient representation.

For $A=X\cap Y\subseteq C_Z$ the mixed differential and pairing give $\operatorname{Hom}((A+Z)/Z,\mathcal V/C_Z)=0$ in ambient representation $\mathcal V$. Compare the mark $(A+Z)/Z$ with the other mark of equal ranks on a common graph chart. Connect their marked coordinates by a line with the prescribed quotient representation at both endpoints. Its arrow entries can vary between the endpoints. [Clear denominators](../ThreeGlobal/ExchangeThreeMarkTransfer.lean) for the target arrows and projection separately. A first nonzero coefficient in the projected inclusion would give a nonzero morphism at the original endpoint, where the target denominator is nonzero. Thus the whole polynomial composition is zero. At the opposite endpoint the projection denominator is nonzero, proving containment there. Reversing the comparison proves the [equivalence](../ThreeGlobal/ExchangeThreeMark.lean). This method permits special marks and avoids evaluating an unproved generic identity at a pole.

### 4. One triangle at the start of each layer

Number the ordered-pair orbits by increasing codimension, with zero on the diagonal. A threshold $d$ has two properties. Two successive comparisons of numbers $<d$ compose to one $<d$. A comparison $<d$ followed by one $\le d$ gives one $\le d$. These hold at $d=1$ and a threshold in a quotient gives the threshold $j+d$ across a layer of $j$-subsets.

Suppose $X,Y$ and $X,V$ have number $d$ while $Y,V$ have number $>d$. Their first two displacements are the same vector $b$. Set $\beta=\operatorname{shift}(T_X,T_Y)$. The arbitrary-displacement reduction gives
$$
 \operatorname{shift}(P,Q)\le b-\beta+\operatorname{shift}(T_P,T_Q).
$$
If $\beta_0=0$, both transformed neighbors equal $T_X$, contradicting the comparison of $Y,V$. In the transformed rectangle choose the corner with lower cut from $Y$ and upper cut from $V$. By transitivity on ordered edges, lifting this corner gives an original edge $R,Z$ with $T_R=T_X$. Importantly, **$R$ may differ from $X$**.

The displayed bound gives a number strictly below $d$ for $R,X$, and at most $d$ for $X,Z$ and $Z,V$. The shared intersection also bounds $Y,Z$ by $d$. If $X,Z$ were below $d$, so would $R,Z$ be. If $Y,Z$ were below $d$, then $Y,V$ would be at most $d$. Both are impossible. Thus $X,Y,Z$ form the required equilateral triangle with $I_{XY}=I_{XZ}$. See [the lifted corner](../ThreeGlobal/ExchangeGridBound.lean) and [the two threshold implications](../ThreeGlobal/ExchangeGridAcross.lean).

A candidate $\sigma$ preserving ranks preserves the numbers. Correct it by a genuine element $g$ so that $g\sigma$ fixes $X,Y$. With $W=g\sigma Z$, the preceding triple comparison gives $I_{XY}=I_{XW}$. Hence the number for $Z,W$ is at most $d$. This proves the [anchor condition](../ThreeGlobal/ExchangeGridProof.lean), which [descends](../ThreeGlobal/ExchangeGridDescend.lean) to each quotient.

### 5. Concluding on the original labels

Neighbors of a $j$-subset $A$ are the cells of $A\times A^c$, a removal and an insertion. Two distinct cells are adjacent exactly when they share a coordinate. If $j\ge2$, there are cells differing in both coordinates. Apply the preceding argument at $d=1$. With one neighbor fixed, the third point and its corrected image share the same coordinate type with that neighbor, since all three cells have mutual distances at most one. A locally aligned isometry factors into permutations of rows and columns. For a subset $D$ the moves that strictly decrease the distance to $D$ form the rectangle $(A\setminus D)\times(D\setminus A)$. These rectangles determine all subsets, so the isometry is induced by a permutation of letters. When $j=1$ this is automatic.

Induct on the quotient. The local corrections may vary from parent to parent, and the full product realizes them simultaneously. This is where the [unrestricted classification](ClassificationLean.md) is essential.

```text
triple matrix sums → Euler inequalities → full triple rank
rank comparison + canonical cut + line argument → common transformed intersection
ordered pair numbers + mixed corner + intersection → corrected triangle
triangle descent + Johnson neighborhood + full product → Problem.rankTable
single field embedding + equivariant incidence lifts → schubert_rank_table
```

## Audit boundary

[`ExplicitLabelAudit.raw`](../checks/ThreeGlobalRaw.lean) checks both equivalences starting with explicit lower-unitriangular columns, vector membership and pullback on the actual lifts. It uses the packet theorem directly. A separate internal check used simultaneous transport of all three points to recover the anchor implication. The [build records](../three-global-evidence/verification.txt) and [dependency scan](../three-global-evidence/explicit.txt) cover the public and independent consumers. The question about all intersection ranks in the [earlier note](RankTable.md) is historical context. These Lean arguments are project deductions, with no claim of external review or publication priority.
