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

The recommended entry point is now `ThreePlane.Compute.byPartitions`. It adds elementary formulas and dimension reduction, with equality to `classify` on every raw input. For an independently bounded computation see `ThreePlane.Compute.Eliminate.measuredRaw`.

[Calculator and verification instructions](PartitionChecks.md) include
the exact recorded checks. See also the [polynomial with the same action
on its roots](SchubertEquationLean.md) and the [inverse problem for a
prescribed action on all rectangles](OptimalRectangle.md).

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


## A degree certificate determines the action

This improves the data one needs to supply for independent verification. The additional result is about a **witness for the degree**. The integer $d$ itself cannot distinguish even the two degree-six examples.

[One row](../ThreeGlobal/ExchangeRowSystem.lean) suffices. Build a system $S_c$ for $c$ distinct solution planes using $c$ frames. Omit all distance prescriptions. Along with a proposed $d$, supply

* a positive univariate certificate for $S_d$,
* a negative polynomial identity for $S_{d+1}$.

[The verifier](../ThreeGlobal/ExchangeDegreeProof.lean) checks these finite data without calling the general solver. For $d>0$ the injection into the solution set is then a bijection. For $d=0$ the negative certificate alone excludes solutions and the row is empty. The two systems use at most $dnk+1$ and $(d+1)nk+1$ unknowns, respectively, before adjoining univariate certificate coordinates. There is no claim of a small upper bound on the lengths of the polynomial identities.

### Why it is legitimate to read the distances

Even a verified witness need not have an irreducible or squarefree modulus $h$. The rank of a matrix evaluated in the quotient need not be determined by testing whether each minor is zero as an element of that quotient. For $h=X^2(X-1)$, the tests $X=0$ and $X=1$ can each succeed at a root, yet never together. With $h=X^2$, $X$ is nonzero modulo $h$ and vanishes at every root.

To answer a zero test for $u$, [compute a polynomial](../ThreeGlobal/ExchangeUniMeet.lean) with the common roots of the current $h$ and $u$. For nonzero $p,q$ with $\deg p\ge\deg q>0$ replace $p$ by

$$
 \operatorname{lc}(q)p-\operatorname{lc}(p)X^{\deg p-\deg q}q.
$$

This preserves common roots and [strictly lowers the degree](../ThreeGlobal/ExchangeUniCancel.lean) of the selected polynomial, using the actual leading term after [coefficient collection](../ThreeGlobal/ExchangeUniDegree.lean). A zero polynomial or a nonzero constant terminates the process. Since the starting modulus is nonzero, the common-root polynomial is nonzero.

If the intersection polynomial has positive degree, retain it and answer true. Otherwise retain the previous modulus and answer false. At every step **every** root still available gives the answer just recorded. Positive degree guarantees at least one root over the algebraic closure. [Simultaneous evaluation](../ThreeGlobal/ExchangeUniBatch.lean) and [projection from the auxiliary equation](../ThreeGlobal/ExchangeUniInspect.lean) establish this for arbitrary finite families of Boolean tests. Thus [one pass through the rank tests](../ThreeGlobal/ExchangeReadRow.lean) yields the exact list of distances at a single first solution. The other rows have the same distribution by transitivity.

The data-only generator and the verifier are separate. The full raw function `ThreePlane.Compute.Row.fromDegree` uses the general solver only for degree thresholds. [The first version](../ThreeGlobal/ExchangeRowCertificate.lean) searched for a consistent prescribed row as well. Its comparison theorem supplies a second proof step. [A hand-constructed witness](../checks/PartitionWitness.lean) exercises the stronger version with a repeated, reducible modulus and a genuine upper-bound identity. [Root tests](../checks/PartitionRootTests.lean) guard against treating incompatible solutions as one.

## Fast paths and how to run them

```lean
import ThreeGlobal.ExchangePartitionMethods
open ThreePlane.Compute

#eval accelerated 2 2 [[2], [1,1]]
#eval accelerated 4 4 (List.replicate 4 [2,2])
#eval statistics (accelerated 4 6 [[2,2,2],[1],[4],[2,2,2],[1],[4],[1],[1]])
```

[The combined classifier](../ThreeGlobal/ExchangeAccelerated.lean) validates the raw data before removing trailing zero rows. It has the same answer as the reference function on every input.

* [Opposite flags](../ThreeGlobal/ExchangeOpposite.lean) yield a zero test when two different labels violate $\lambda_i+\mu_{k+1-i}\le m$. This works even in the presence of additional labels. With at most two nonempty conditions, the area condition and these inequalities force the complementary case and give a unique point. Passing all pairwise tests is not claimed sufficient with more flags.
* For a positive residual problem in a $k\times m$ rectangle, adjoin two copies of $((m+w)^j)$ and two of $(w^{k+j})$ with $j,w>0$. [The result](../ThreeGlobal/ExchangeAlgorithmWrapFour.lean) in the $(k+2j)\times(m+2w)$ rectangle acquires the outer level $(j+w,\min(j,w))$. The procedure tests its guess by matching the actual list up to permutation. The reverse implication needed by the accelerator is restricted to positive residual answers. If that check fails the implementation uses the general solver. [Completeness for iterated constructions](../ThreeGlobal/ExchangeAlgorithmWrapComplete.lean) proves that no fallback is needed starting from a valid degenerate rectangle, including relabeling and both aspect ratios. In particular every valid abstract tower can be encoded and recovered by this fast method.
* Separately, [the integer Jacobian test](../ThreeGlobal/ExchangeJacobianCodeClassify.lean) computes exactly which intersection dimensions occur. Its executable symbolic rank uses [fraction-free elimination](../ThreeGlobal/ExchangeJacobianCodeElim.lean) checked against all maximal minors. It distinguishes zero, one and many points and can skip the unoccupied bins. It does not by itself count an occupied bin. Even a support calculation can be expensive.

The order is the order of the permutation image. [The statistics theorem](../ThreeGlobal/ExchangeAccelerated.lean) identifies it for both actions and identifies the ordered counts with the off-diagonal quotients of the actual pair histogram. Some executable [raw-input tests](../checks/PartitionExamples.lean) and their [independent Python LR checks](../checks/partition_fixtures.py) follow.

| Rectangle | Degree | Ordered row | Inner-first levels | Order |
|---|---:|---|---|---:|
| $4\times 4$ | 6 | 4, 1 | (4,2) | 24 |
| $4\times 6$ | 6 | 1, 4 | (2,1), (3,1) | 48 |
| $4\times 6$ | 6 | 2, 3 | (3,1), (2,1) | 72 |
| $6\times 4$ | 10 | 6, 3 | (5,2) | 120 |
| $6\times 6$ | 12 | 4, 1, 6 | (4,2), (2,1) | 1,152 |
| $6\times 6$ | 12 | 1, 8, 2 | (2,1), (4,2) | 1,536 |
| $6\times 6$ | 20 | 9, 9, 1 | (6,3) | 720 |

The Python controls also check the nonmonotone quotient dimensions in the $\operatorname{Gr}(4,9)$ example of [Algorithm §2](Algorithm.md) and the $(10,10,5)$ adjacent degrees. These are checks of the separate implementation. The fixed-star Lean route needs no arm reset.

The [label comparison](../checks/PartitionLabels.lean) works in the standalone interface of the earlier classification verification with arbitrary finite label types. The [packet compactness check](../checks/PartitionPacketSize.lean) bounds the number of systems per query. These bounds do not control the algebraic sizes of the systems. For example, for four lines in $\operatorname{Gr}(2,4)$ the initial unpruned packet search space alone has $5^{21}$ elements.

## A bounded algorithm independent of the certificate race

[Eliminate.classifyBounded](../ThreeGlobal/ExchangeEliminate.lean) and [Eliminate.measuredRaw](../ThreeGlobal/ExchangeEliminateCost.lean) compute the same answer. Neither enumerates polynomial certificates. All loops are bounded by explicit finite data. The second implementation also returns the number of threshold calls. Neither is a recommendation for speed.

### Eliminating one scalar

Fix values for all other unknowns. In a conjunction write $J=(f_i)\subset E[X]$ for the equations and $g\ne0$ for the product of the inequations. Choose a syntactic bound $D\ge1$ for the degrees of the $f_i$ and of **the product** $g$. The following are two independent membership tests, proved equivalent for every specialization in algebraically closed characteristic zero.

* The [power test](../ThreeGlobal/ExchangeEliminateRoots.lean) says there is no acceptable point precisely when $g^D\in J$. If $J$ has a nonzero generator $h$, each root of $h$ has multiplicity at most $D$. The power catches all multiplicities. If $J=0$, absence means $g$ vanishes identically. [Reducing multipliers](../ThreeGlobal/ExchangeEliminateBound.lean) modulo a nonzero equation gives the sufficient degree bound $M=\max(D^2,2D)$. It suffices to evaluate the resulting polynomial identity at $M+D+1$ distinct integers.
* The [derivative test](../ThreeGlobal/ExchangeDerivativeRoots.lean) used in the executable projection treats $J=0$ separately. For $J\ne0$, absence is equivalent to $g f_i'\in J$ for **every** $i$. By the product rule this tests whether $g\,d/dX$ preserves $J=(h)$. At any root of multiplicity $e$, differentiation lowers the multiplicity to $e-1$. For the target $g f_i'$ reduce the multipliers modulo $f_i$ itself. If the derivative vanishes the zero identity suffices. Otherwise the corrected [multipliers have degree less than $D$](../ThreeGlobal/ExchangeDerivativeBound.lean). Only $2D$ grid rows and $D$ columns per equation are needed. Filtering terms independent of $X$ and checking them separately preserves the assertion.

The grid tests polynomial **identities**. The sought root need not lie on it. Membership means consistency of a linear system. A rank increase after adjoining a target proves existence, with a separate zero-ideal branch for the derivative test. [Projection](../ThreeGlobal/ExchangeEliminateProject.lean) distributes over disjunctions and eliminates the variables one at a time. This works even after leading coefficients cancel. Only the last polynomial identity check uses independence of the flag variables.

### A cap from the partitions

Normalize each full-rank frame to the identity on some tuple of pivot rows. Each plane has at least one normalized frame, and for a fixed tuple at most one. Thus the resulting set of frames is finite. Project this set to each scalar coordinate by the elimination just proved. Off the zeros of the specialized nonzero atoms in that one variable, the truth value is constant. Because the projection is finite and the field infinite, that value must be false. The sum of the syntactic degree bounds of all atoms therefore bounds the size of the projection. Multiply these bounds over coordinates, with empty product one. The result $B$ satisfies [degree $\le B$](../ThreeGlobal/ExchangeEliminateDegree.lean).

Overlapping charts can worsen $B$. They never contribute to the exact threshold counts, which use plane distinctness. An [independent proof and overlap test](../checks/PartitionBounded.lean) verifies this distinction. The measured solver first determines $d$ up to $B$ and then tests $C_b\ge td$ for each $b>0$, searching up to $d-1$ if $d>0$. Its total number of threshold calls is at most

$$
 \operatorname{log2}(B)+1+k\big(\operatorname{log2}(d-1)+1\big),
$$

where subtraction is truncated and $\operatorname{log2}(0)=0$. This counts calls, not the cost of forming $B$ or of expanding disjunctions and minors.

## A common line and a closed four-weight formula

[Compute.byPartitions](../ThreeGlobal/ExchangePractical.lean) is the combined solver. It retains invalid inputs, tries the small-rank tests directly, and validates before trimming zeros. It alternates dimension reduction with recognition of the four-rectangle construction, then retries the elementary tests. For $\min(k,m)\le3$, and also for at most three flags with $\min(k,m)\le5$, the [depth bound forces a single natural symmetric level](../ThreeGlobal/ExchangePieriLow.lean) in every degree $d>1$. Even if the quick tests fail here, an ordinary degree computation suffices. Outside this range the general procedure remains available.

### Arbitrary rank

In a $k\times m$ rectangle with $k>0$ mark one **one-based** row $r_i$ per flag and require $\sum_i(k-r_i)=k-1$. Set $s=\sum_i\lambda^i_{r_i}$. Each solution meets the marked flag steps in codimensions totaling at most $k-1$, so the common intersection contains a line in that solution. Ambient codimensions total $k-1+s$. Independent flags rule out $s>m$. At $s=m$ there is a unique common line and every solution contains it. Quotient by the line and delete precisely the marked row in every partition.
The independence assertion for the smaller flags needs proof. Recover the original matrices from the projected columns, removed coordinates, common direction and its expressions at the marked steps. The number of recorded scalars equals the number of original independent entries. Recovery forces independence, including the nonvanishing needed to recover omitted columns. Extra independent parameters do not change the action. The [formal comparison](../ThreeGlobal/ExchangeSimplifyCommonAction.lean) gives equality of classification and degree and transports the geometric and incidence actions. Transposition allows column removal as well. A [dynamic program](../ThreeGlobal/ExchangeSimplifyOptimize.lean) maximizes $s$ at the prescribed cost. It finds a maximizing witness when one exists. A stopped reduction proves neither nonemptiness nor irreducibility of an action. Different witnesses may have different downstream costs.

### Two planes and the dual problem

For a valid two-row input put

$$
 w=m-\sum_i \lambda^i_2,\qquad
 a_i=\lambda^i_1-\lambda^i_2,\qquad A=\{i:a_i>0\}.
$$

Then $\sum_i a_i=2w$. Empty partitions and equal rows are allowed. In the dual case use the two column lengths. The [geometric trichotomy](../ThreeGlobal/ExchangePieriGeometry.lean) has no bound on the number of labels.

* Degree is zero if and only if some $a_i>w$.
* With all $a_i\le w$, degree is one if and only if $|A|\le3$ or some $a_i=w$.
* Otherwise the two actual actions are both the natural action of $S_d$ on $d>1$ points.

The formal proof uses [first-order interpolation for existence](../ThreeGlobal/ExchangePieriJet.lean), [uniqueness arguments](../ThreeGlobal/ExchangePieriUnique.lean), and [two solutions for the same independent tuple of flags](../ThreeGlobal/ExchangePieriMany.lean) in the strict case. At four active labels the numerical computation is also elementary. For $|A|=4$ with all $a_i\le w$,

$$
 d=1+\min_{i\in A}\min(a_i,w-a_i).
$$

[The proof](../ThreeGlobal/ExchangeFourThreshold.lean) compares $d>t$ for positive integer $t$ with all the inequalities $t\le a_i\le w-t$ on the active set. In the strict case delete full columns first, preserving all weights and $w$. If two weights sum to more than $w$, use the dual common-line relation to lower both by one and lower $w$ by one. The complementary pair sums to less than $w$. This preserves all four simultaneous bounds in both directions. Otherwise complementary pairs force every weight to equal $b=w/2$. The problem with four equal rows is the [one-level realization on $b+1$ letters](../ThreeGlobal/ExchangeFourEqual.lean), including the extra independent empty labels.

[An independent Lean consumer](../checks/PartitionInterval.lean) proves agreement with the two-pair interval count in every ordering. For instance $a=(4,3,3,2)$ and $w=6$ give $d=3$, also after adding full columns and extra flags. [Executable controls](../checks/PartitionFour.lean) include the transposed instance and four equal rows of length 500,000 in width 1,000,000. No Littlewood–Richardson comparison theorem is assumed. The interval identity is classical combinatorics. This construction verifies its geometric interpretation here and does not assert priority for it or for the symmetric-group conclusion.

## Recovering the group from bounded configurations

[Local monodromy](LocalMonodromyLean.md) gives a second way to avoid
enumerating all ordered pairs. It proves exactly which information
survives if one only observes the distance tables that occur on at most
$L$ solutions. The resulting classifier reads the same input, recovers
the same two actions and needs no prior degree.

[Recovery at fixed degree](DegreeMonodromyLean.md) gives the sharp
uniform arity for every degree, with matching examples. [Two-frame
counting](ScalarMonodromyLean.md) goes in a different direction.
A single pair of canonical frames and a scalar projection suffice
to count each distance bin directly, with no dependence on a prior
degree or on thresholds for tuples of growing size.
