# Computing monodromy from the partitions in Lean

## Result

Let $k,m$ be natural numbers. Put $n=k+m$ and label the entries of a finite list of partitions by their positions. Require each partition to be weakly decreasing, of length at most $k$ and width at most $m$, with total area $km$. Pad missing rows with zeros. In the Grassmannian of $k$-planes in $n$ dimensions impose

$$
 \dim(P\cap F^i_{m+j-\lambda^i_j})\ \ge j,\qquad 1\le j\le k.
$$

Use independent generic complete flags, including separate parameters for repeated conditions. The field of constants has characteristic zero. Over algebraically closed constants the image below is geometric monodromy. The [arithmetic comparison](ArithmeticLean.md) covers arbitrary characteristic-zero constants with the flag coordinates still generic.

**Theorem.** The executable Lean function `ThreePlane.Compute.classify k m partitions` has three outcomes.

* A rejected input gives a failed length, width, order or area test with a proof that the indicated violation occurs in the raw list.
* A valid empty problem gives `Answer.zero`.
* Otherwise it gives the exact generic degree $d$ and a unique ordered list $[(N_1,j_1),\ldots,(N_t,j_t)]$ with $1\le j_i\le N_i/2$ and $d=\prod_i\binom{N_i}{j_i}$. This includes the empty list for a single solution.

Read the list from the right, starting at one point. Each level replaces every parent with the set of $j_i$-subsets of $N_i$ letters. One can apply every allowed permutation of the parents and every independent choice of letter permutation at each source parent. The resulting permutations are exactly the permutation image under one fixed labeling. The same answer describes both the solution planes and the geometric lifts of the actual closed determinantal incidence. The [independent statement](../checks/PartitionStatement.lean) spells out the image in both directions. The [consumer](../checks/PartitionConsumer.lean) also deals with arbitrary presentations and proves existence of a presentation.

The [public root](../ThreeGlobal/ExchangePartitionMethods.lean) is separate from the earlier classification root to keep its archived checks reproducible. The theorem concerns generic problems. It does not supply solution coordinates, the group of a specialized numerical problem, or an efficiency guarantee.

## Why the counting procedure terminates

### Passing from frames to distinct pairs

For a validated shape let $\Omega$ be its finite set of geometric generic solutions. To determine the count $C_b$ at distance $b=k-\dim(P\cap Q)$, ask successively whether there are $c$ distinct ordered pairs in this bin, starting at $c=1$. A frame for a solution is an $n\times k$ matrix $A$ of rank $k$. With $t=m+j-\lambda^i_j$ the inequality on the plane is exactly

$$
 \operatorname{rank}[A\mid F^i_{1:t}]\le k+t-j.
$$

Here the first $t$ columns of the lower unitriangular representative are used. A pair of frames $A,B$ has distance $b$ exactly when the concatenation has rank $k+b$. Two positions in the proposed list of pairs must differ in at least one plane. For a given side the test is that concatenating its two frames has rank at least $k+1$. Merely testing that the matrices differ would overcount.

[Rank tests](../ThreeGlobal/ExchangeRankTerms.lean) use minors, including the empty minor. [The equivalence](../ThreeGlobal/ExchangePairSystem.lean) constructs an injection from the positions to the subtype of distinct geometric pairs and conversely chooses two bases at each position of any injection. No length of a nonreduced ring, multiplicity of a chart, or number of frames enters the count.

### A decision procedure over the parameter field

The finite conditions are Boolean combinations of equations and inequations with integer coefficients in unknowns and independent parameters $T$. Every [pair threshold](../ThreeGlobal/ExchangeCompactRanks.lean) is a conjunction of equations and clauses each of which asks for at least one nonzero value. The [compact compiler](../ThreeGlobal/ExchangeCompressed.lean) turns a clause $a_0,\ldots,a_s$ into $a_0+\cdots+a_s Z^s$. Multiply the clause polynomials to obtain $P(Z)$. At fixed old coordinates every clause holds exactly when $P$ is nonzero. In an algebraically closed field this is equivalent to the existence of $Z$ with $ZP(Z)=1$. Indeed if $P\ne0$ then $ZP(Z)-1$ has positive degree. Empty clauses are rejected. The [general Boolean compiler](../ThreeGlobal/ExchangeDNF.lean) handles other expressions by distributivity and an inverse for the product of the nonvanishing terms.

Let $F=\operatorname{Frac}(\mathbb Z[T])$. Independence gives an embedding of $F$ in the algebraically closed target. For finitely many equations $f_i$ in finitely many unknowns, exactly one kind of certificate exists.

1. A nonconstant $h\in F[Z]$, coordinates $y_j\in F[Z]$ and quotients $q_i\in F[Z]$ satisfy $f_i(y)=h q_i$ for every $i$. Evaluate at any root of $h$. For completeness, a proper ideal lies in a maximal one and the residue field is a finite extension by Zariski's lemma. It is separable in characteristic zero. A primitive element gives simultaneous polynomial coordinates and its minimal polynomial supplies $h$.
2. A tuple of multivariate polynomials $g_i$ over $F$ satisfies $\sum_i g_i f_i=1$. Such an identity prevents any common zero. Conversely no point over the algebraically closed extension forces the ideal to contain one by the weak Nullstellensatz.

The [existence proof](../ThreeGlobal/ExchangeExistence.lean) uses Mathlib's field theory and ideal theory. [Sparse codes](../ThreeGlobal/ExchangeSparse.lean) compare all coefficients after collecting words up to permutation. [Rational codes](../ThreeGlobal/ExchangeFractions.lean) interpret zero denominators as one before cross multiplication, so malformed codes cannot force a false equality. [Verification](../ThreeGlobal/ExchangeCertificates.lean) checks every original equation, including repetitions. It checks the actual nonconstant condition after cancellation. Neither an irreducibility test nor a supplied extension field is needed.


[Run both searches](../ThreeGlobal/ExchangeSolve.lean) at each natural code. At least one succeeds and the two answers are incompatible. The stopping proof is erased at execution. An initial implementation used a recursive search that exhausted the evaluation stack in a boundary case. The current inner scan is tail recursive and tries simple sections and identities before enumeration. A failed trial supplies no negative information.

### From counts to the actual action

There is a first impossible threshold $c+1$ in each bin by finiteness. The [threshold theorem](../ThreeGlobal/ExchangeCompute.lean) identifies $c$ with $C_b$. The [pair identities](../ThreeGlobal/ExchangePairCounts.lean) give

$$
 d=C_0,\qquad \sum_{b=0}^k C_b=d^2,\qquad C_b=d\,v_b
$$

where $v_b$ for $d>0$ counts neighbors of any one plane in bin $b$. The last equality uses transitivity and invariance of intersection dimension. Handle $d=0$ separately. For $d>0$ divide positive off-diagonal counts by $d$ in increasing distance, retaining repetitions. The ordered row is exactly the input to the earlier [recovery theorem](RecoveryLean.md). The row $(4,1)$ gives degree six with one level $(4,2)$, whereas $(1,4)$ gives two levels $(2,1),(3,1)$ in that order. Sorting the row would lose information.

## Second algorithm and recursion bound

[The packet algorithm](../ThreeGlobal/ExchangeAlgorithmPartitions.lean) uses the same algebraic decision procedure with different geometric questions. Retain the original star of spaces and arrows throughout. A subspace is the image of an idempotent $p$ and its dimension is its trace in characteristic zero. Use $qAp=Ap$ for arrow compatibility, $qp=p$ for inclusion. Distinctness is tested on images. Counting projections themselves would count choices of complements.
Search all vertex ranks with the required Euler form. The [search proof](../ThreeGlobal/ExchangeAlgorithmSearch.lean) justifies extremal choices using simultaneous incidence and the existing transitive action. In particular maximizing central intersection alone would leave ambiguity at the other vertices. The [step proof](../ThreeGlobal/ExchangeAlgorithmStep.lean) connects the resulting vectors to $t=\alpha+y$ and $\beta=\alpha-a-y$ in the fixed star. This avoids any assumption of injectivity for quotient arrows. It also avoids having to recompute marked rows after compression.

For $\beta=0$ the complete components are indexed by a problem of degree $0<e<d$. Prepend $(d/e,1)$ to its tower. Otherwise the adjacent degrees satisfy

$$d r=d_-(s+1),\qquad d s=d_+(r+1).$$

Use the decreasing side, minus for $r\le s$, plus otherwise. With $N=r+s$, $j=\min(r,s)$ prepend $(N,1)$ if $j=1$, and otherwise lift the first level $(N,j-1)$ to $(N,j)$. The action comparison uses the existing rectangle equivalences. The triple $(10,10,5)$ illustrates why strict decrease on both sides cannot be used.

[Agreement](../ThreeGlobal/ExchangeAlgorithmCompare.lean) holds on **all** raw inputs. On a positive-degree shape [the exact number of reducing steps](../ThreeGlobal/ExchangeAlgorithmDepth.lean) is $\sum_i j_i$, at most $\lfloor\min(k,m)/2\rfloor$, improved to $\lfloor\min(k,m)/3\rfloor$ with at most three input labels. This bounds recursion depth, excluding time spent on each algebraic decision.

## Proof dependencies and limits

    sparse arithmetic + field and ideal theory
       → complete positive and negative certificates → decision of finite formulas
            ├─ frame ranks → pair counts → ordered recovery → raw classifier
            └─ subspace projections → ranked packets → dimension-bounded recursion
    geometric classification + incidence comparison → both correctness theorems
    raw classifier + explicit generic flag coordinates → independent consumer

The underlying classification and recovery proofs are those in this repository. Mathlib supplies the algebraic foundations, including the weak Nullstellensatz and primitive element theorem. The reductions to executable data, proofs of agreement and checks here are internal project results. This note makes no assertion about priority or external review.

For a second derivation of the decision step and rank conditions see [alternate proofs](../checks/PartitionAlternate.lean) and [compact conversion](../checks/PartitionCompact.lean). [Controls](../checks/PartitionControls.lean) and [executable tests](../checks/PartitionRun.lean) distinguish malformed certificates, empty problems, degenerate rectangles and order-sensitive decoder inputs. Testing the decoder on a row alone does not compute that row from partitions.

The exhaustive search may be prohibitively slow even on small examples. Neither proof verifies the Littlewood–Richardson implementation of the separate [Python algorithm](Algorithm.md). These are exact computability results with elementary input and output. Practical general computation remains a separate question.
