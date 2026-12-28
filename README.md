# Schubert monodromy

[![Verify Lean](https://github.com/sean-rogers-t/schubert-monodromy/actions/workflows/lean.yml/badge.svg?branch=main&event=push)](https://github.com/sean-rogers-t/schubert-monodromy/actions/workflows/lean.yml)

**Which permutation groups occur in ordinary Grassmannian Schubert problems?**
The [classification in Lean](docs/ClassificationLean.md) gives exactly the
iterated full imprimitive wreath products of symmetric groups on subsets.
It applies to positive degree, independent generic flags and algebraically
closed constants of characteristic zero. Each local permutation of the
letters can be chosen independently. Both the solution planes and the
lifts to the incidence scheme have this action.

[Mathlib-only statement](checks/ClassificationStatement.lean) · [Public theorems](ThreeGlobal.lean) · [Proof guide](docs/ClassificationLean.md) · [Verification and limits](docs/ClassificationChecks.md)

**Can we compute this action just from the partitions?** Yes.
[The verified partition algorithms](docs/PartitionAlgorithmLean.md) take
the number of rows, the width and a list of partitions. They distinguish
invalid input, no solutions and a positive degree with its unique ordered
tower. No degree or geometric data have to be supplied. For example,

```lean
import ThreeGlobal.ExchangePartitionMethods
open ThreePlane.Compute

#guard byPartitions 4 4 (List.replicate 4 [2,2]) == .positive 6 [(4,2)]
#guard byPartitions 4 6 [[2,2,2],[1],[4],[2,2,2],[1],[4],[1],[1]] ==
  .positive 6 [(2,1),(3,1)]
```

Both have six solutions. The first action has order 24, the second 48.

**Can we use Littlewood–Richardson products directly?** The
[Lean LR solver](docs/LittlewoodRichardsonLean.md) recovers the full action
from the partitions in any rectangle. Use [`LR.Pivot.algorithm`](ThreeGlobal/ExchangeLRPivotPublic.lean)
for the ordered levels and [`LR.Orbit.report`](ThreeGlobal/ExchangeLROrbit.lean)
for the ordered-pair orbits and the full-symmetry test. Both are available
through the [JSON calculator](checks/run_lr.lean).

In [two rows and two columns](docs/LRTwoRows.md), the group is symmetric
whenever the degree is positive. A gap is the first row length minus
the second, after transposing for the two-column calculation.
Select one gap $A$, and let the remaining
$r\ge2$ gaps sum to $A+2h$ with $h\ge0$. The degree is at most
$\binom{h+r-2}{r-2}$, with equality exactly when every remaining gap
is at least $h$. Only smaller gaps contribute shifts in the signed sum.
The [verification record](docs/LittlewoodRichardsonChecks.md) separates
the Lean proofs, arithmetic estimates, and independent tests.

[Counting with two frames](docs/ScalarMonodromyLean.md) and
[sharp bounds on how many solutions to observe](docs/DegreeMonodromyLean.md)
give alternative algorithms. All are exact. The general algebraic
fallback can be prohibitively slow. The Lean proofs and checks on this
branch are separate from the workflow badge for `main` above.

[Run the calculator and reproduce the checks](docs/PartitionChecks.md).
The same partitions also yield an [irreducible equation](docs/SchubertEquationLean.md)
over the generic flag field in positive degree, with this action on its roots.

**On which Grassmannians can a prescribed action occur?** For an ordered
tower of subset actions $(N_i,j_i)$, the smallest attainable value of
$\min(k,m)$ is $2\sum_i j_i$. Every larger value occurs. The
[inverse algorithm](docs/OptimalRectangle.md) computes one finite table
deciding all rectangles for that tower. It also computes the least
ambient dimension and the minimum flag count on each specified rectangle.
These are existence and computability results. The general search can
be very expensive.

**How much of a Schubert problem has to move to permute all its solutions?**
For special Schubert problems on complex Grassmannians, one input suffices.
Choose any input, fix the others generally, and move the chosen one along a
general projective line in its parameter space. Loops avoiding the branch
values realize every permutation of the solutions.

The choice of input can still change the geometry. Consider the two solutions
of the problem $(2,1,1,1,1)$ on $\operatorname{Gr}(3,5)$.

| Moving condition | Degree | Genus of the solution curve | Distinct branch values | Monodromy |
| --- | ---: | ---: | ---: | --- |
| The size-two condition | 2 | 1 | 4 | $S_2$ |
| Any size-one condition | 2 | 0 | 2 | $S_2$ |

[Lean proofs of both rows](PencilExample.lean) · [Explicit discriminants](docs/BranchPair.md) · [Compute the numbers](#reproduce-the-example)

**Which problems have full symmetric monodromy?** For independent flags in
any ordinary Grassmannian, [the input partitions decide it](docs/Profiles.md).
For a positive-degree problem in characteristic zero, the group is $S_d$
exactly when all pairs of distinct generic solutions meet in one common
dimension, with the condition vacuous in degree one. The central intersection
dimension identifies each ordered-pair orbit. This criterion and a finite
integer determinant test are proved in Lean.

[Proof and literature](docs/Profiles.md) · [Lean statement](ThreeGlobal.lean) · [Faster Python calculator](checks/schubert_profiles.py) · [Independent audit](docs/UniformAudit.md)

**What happens when full symmetry fails?** Lean also [recovers the lattice
of invariant partitions](docs/Blocks.md). The [staircase theorem](docs/Staircase.md)
gives full symmetry for two arbitrary conditions and any number contained
in $(2,1)$. For three flags in total the [stronger spacing estimate](ThreeGlobal/ProfileFew.lean)
gives full symmetry through $\min(k,n-k)=5$.

**Which primitive groups occur?** The [primitive classification](docs/Exchange.md)
is proved in Lean. Whenever $d>1$ and the action is primitive, it is exactly
$S_N$ on the $j$-subsets of $N$ letters. Here $j$ is one less than the number
of ordered-pair orbits, and $N$ is determined by $\binom{N}{j}=d$.
The middle level $2j=N$ is excluded unless $j=1$. The proof also establishes
the converse for an action of this form. [Four equal rectangles](ThreeGlobal/ExchangeExample.lean)
realize every allowed pair. [Connected nearest graphs](docs/RecursionLean.md)
are also classified in Lean. The only additional possibility is the middle
layer of subsets paired by complementation.

**How do the layers fit together?** Starting at one point, replace
each point $i$ by all $j$-subsets of $N$ letters, where $1\le j\le N/2$.
A permutation of the previous points moves these copies. Within each
copy, an arbitrary permutation of its letters acts on the subsets.
The [recursive argument](docs/RecursionLean.md) initially allowed some
copies to have synchronized permutations. The [two geometric tests](docs/RankTests.md)
and [specialization argument](docs/ClassificationLean.md) rule this out
in every rank. The invariant partitions always form a chain.

**Does every such tower occur?** Yes. The [realization theorem](docs/RealizationLean.md)
constructs one list of nonempty partitions that works over every
algebraically closed field of characteristic zero. The [independent consumer](checks/ThreeGlobalRaw.lean)
starts with a predicate on permutations and proves a necessary and
sufficient condition for its realization on the actual solutions.

**What happens over the rationals?** For [independent generic flags](docs/ArithmeticLean.md),
the arithmetic image equals the geometric image on the same solutions.
The finite Galois splitting field has no extra algebraic constants.
This holds over any characteristic-zero field. Numerical flags require
a separate specialization argument.

**How much information identifies the tower?** The [Lean recovery theorem](docs/RecoveryLean.md)
uses a single solution. Count its neighbors in decreasing order of
intersection dimension and omit empty bins. The sequence determines the
action up to relabeling. Lean also proves precisely what is lost if
the pair orbits are supplied without their geometric order. In degree
six, the groups of orders 24 and 48 give the same pair partition.
The [unordered decoder](docs/UnorderedLean.md) takes the counts in
any order, with repetitions, and the exponent of two in the permutation
image order. It recovers the unique tower or proves that the input is
impossible.

**What does one solution generate?** Adjoin its normalized coordinates
to the generic flag field. [All intermediate fields](docs/SolutionFieldLean.md)
form a chain, and the tower determines every degree. Its outermost layer
decides whether there is a quadratic subfield. Its innermost layer decides
whether the solution field has a nonidentity automorphism.

**Which permutations on the given solutions come from monodromy?**
The [labeled rank theorem](docs/RankTableLean.md) gives an exact Lean-verified
test. Preserve every pair intersection dimension. For each triple with
three equal pair dimensions, preserve its triple intersection dimension too.
This is equivalent to preserving intersection ranks on all subsets.

**How many triples are needed?** [The sharp bound](docs/RankQueriesLean.md)
counts one test per parent at every level of the form $(2j,j)$ with
$j\ge 2$. This is optimal even for adaptive access to individual triple ranks.
The same formula gives the index of monodromy in the group preserving all
pair dimensions. Each such parent doubles the index.

**Further results in written proofs.** The [compressed recursion](docs/Algorithm.md)
used in the Python calculator has a separate written proof. The Lean
algorithms use other counting methods. The [general pencil theorem](docs/BranchLevels.md)
finds a single moving flag step realizing the entire group. The general
pencil argument also remains outside Lean.

[Results, literature and open work](docs/ClassificationAudit.md) · [Adversarial review](docs/AdversarialReview.md) · [One-box proof](docs/OneBox.md)

For example four copies of $(2,2)$ on $\mathrm{Gr}(4,8)$ give six points.
The group is $S_4$ acting on pairs. Each of the six branch values on a
moving input pencil exchanges two pairs of solutions. Here are commands
for the profiles, action and pencil data. The first two arguments are
the row count and **width** of the partition rectangle.

~~~sh
python -B checks/schubert_profiles.py 4 4 2,2 2,2 2,2 2,2
python -B checks/schubert_group.py 4 4 2,2 2,2 2,2 2,2 --order
python -B checks/flag_pencil.py 4 4 2,2 2,2 2,2 2,2
~~~

**What if there are infinitely many solutions?** For a nonempty general
intersection of positive dimension, [the connectedness criterion](docs/Connected.md)
reduces the question to full symmetry and the ramification count after adding
single boxes. Its [one-box proof](docs/OneBox.md) is independent of the full
group classification. [Run the component calculator](checks/schubert_components.py).

**How we work.** Sean Rogers sets the questions and directs the research.
OpenAI Codex agents propose proofs, try to break them, and formalize statements
in Lean. Two reusable skills guide that work. `$research-team` separates the
proof, referee and verification roles. `$research-loop` tracks which implication
to tackle next. [See how a counterexample sharpens the pencil statement](RESEARCH_METHOD.md)
or go straight to [what Lean verifies](#what-lean-verifies).

## The special Schubert problem

Let $k,m\ge 1$, let $V=\mathbb C^{k+m}$ and choose an ordered list
$a=(a_1,\ldots,a_s)$ with $1\le a_j\le m$ and $\sum_j a_j=km$.
The input $K_j\subset V$ has dimension $h_j=m+1-a_j$. A solution is a
$k$-plane $H\subset V$ satisfying

$$
H\cap K_j\ne 0\qquad\text{for every }j.
$$

Each condition has codimension $a_j$ and represents a single-row Schubert
class $\sigma_{a_j}$. For transverse data the number of solutions is

$$
d=D(a),\qquad D(c)=\int_{\operatorname{Gr}(k,k+m)}\prod_j\sigma_{c_j}.
$$

One can compute $D(c)$ by counting ways to fill the $k$-by-$m$ rectangle
with successive horizontal strips of sizes $c_j$. Set $\sigma_0=1$ and
$\sigma_p=0$ for $p>m$.

## Monodromy and branching

**All inputs moving.** At every base point of the transverse locus, lifting
loops through the solution cover gives the full symmetric group $S_d$.
For $d>1$ the branch divisor is irreducible and rational. Here the divisor
is the reduced closure of the branch locus over the maximal finite open
of the incidence map that marks a line in each intersection. Over a general
branch value exactly one solution has ramification index two.

**One input moving.** Choose any position $i$. First choose the other
subspaces generally. Then choose a general flag $A\subset M$ of dimensions
$h_i-1$ and $h_i+1$. The intermediate spaces $A\subset K_i\subset M$
form a pencil $\mathbb P(M/A)\cong\mathbb P^1$. This includes $a_i=m$,
when $K_i$ is a moving line in a two-dimensional space.

The pencil still has monodromy $S_d$. When $d>1$, **every** branch
value has exactly one simply ramified solution and $d-2$ other solutions. A small loop
around it exchanges two solutions. The branch set is empty exactly when
$d=1$, equivalently when $s\le k+1$ or at least $k-1$ inputs are maximal.

**Why can any one input work?** For $d>1$ the local model at a simple
ramification point is $z\mapsto z^2$. At a general point of the branch
divisor, a nonzero normal covector restricts to a nonzero functional on
the tangent space of *each* input factor. Thus the chosen factor admits
a transverse motion that realizes a swap, even if it prescribes a point. The
[pencil argument](PENCIL.md) transports loops in families of pencils to
obtain all conjugates of that swap on a single general pencil. These
transpositions generate $S_d$.

In the literature, [Brooks, Martín del Campo and Sottile](https://arxiv.org/abs/1207.4280)
established an alternating-group lower bound for problems of lines, and
[Sottile and White](https://doi.org/10.14231/AG-2015-018) proved double
transitivity for special Schubert problems. The [monodromy manuscript](papers/monodromy/schubert-monodromy-pencils.pdf)
explains how the geometry of the branch divisor supplies transpositions.

## A formula for a general pencil in each input

Let $Y_i$ be the curve of pairs consisting of a pencil member and a solution
$H$. Write $g_i$ for its genus and $B_i$ for the number of distinct branch
values. Lower the moving part by one, retaining its position even if it
becomes zero. With $e_i$ the $i$th unit vector, set

$$
b=a-e_i,\qquad h=D(b,1),\qquad q_j=D(b+e_j).
$$

Here $D(b,1)$ appends a single box and $q_i=d$. The formulas are

$$
\boxed{\displaystyle g_i=1+(s-k)h-\sum_{j=1}^s q_j,\qquad
B_i=2(d+g_i-1).}
$$

The second equality is Riemann–Hurwitz. Each branch value contributes exactly
one to the ramification degree, so it counts distinct values here.

For the first row of the example, $h=5$ and all five $q_j$ equal two.
Thus $g_i=1+2\cdot5-10=1$ and $B_i=4$.

**Which input gives the most branching?** Moving a largest part maximizes
both invariants. For $a_i>a_j$ put $\delta=d-D(a+e_i-e_j)$. Then

$$
g_i-g_j\ge\max(0,\delta-1),\qquad
B_i-B_j=2(g_i-g_j),\qquad
B_i>B_j\ \Longleftrightarrow\ \delta\ge 2.
$$

The [genus guide](GENUS.md) also gives a test for genus zero using only the
parts of the list.

## What Lean verifies

The main theorems take the numerical hypotheses above. The proofs establish
the geometric generality conditions, including the order in which the fixed
inputs and moving flag are chosen. The monodromy action is on the actual
solution subspaces. Import `Gap` for the special Schubert and pencil results.

| Statement | Lean declaration in `Schubert.Special` |
| --- | --- |
| Degree, global loop action, reduced branch divisor and simple generic branching | [`schubert`](Schubert/SpecialSchubert.lean) |
| Full symmetric monodromy and simple branching on one general pencil | [`one_input`](Schubert/PenTheorem.lean) |
| Genus, distinct branch count and the Hurwitz equality | [`one_input_genus`](Schubert/BGenTheorem.lean) |
| Order, strictness criterion and quantitative lower bound | [`one_input_order`](Schubert/BKPTheorem.lean) · [`one_input_gap`](Gap.lean) |
| Genus-zero criterion and the all-divisor formula | [`one_input_minimum` and `one_input_divisors`](Schubert/BKPMinimal.lean) |
| Correctness of the executable triple $(d,g_i,B_i)$ | [`one_input_evaluate`](Schubert/BGenFinal.lean) |

**Scope.** Lean computes the degree in an [explicit Schubert presentation](Schubert/PresentationNumber.lean)
and [identifies it with the solution count](Schubert/SpecialDegree.lean).
The genus is the complex dimension of holomorphic one-forms, with a separate
Euler characteristic calculation. A general comparison with geometric Chow
rings or algebraic sheaf cohomology lies outside these proofs. The pencil
theorems cover single-row conditions and general pencils over $\mathbb C$.

The papers contain additional arguments, including an alternative curve proof
and the reduction of general projective-line problems to special conditions.
The table identifies the formal endpoints. It does not claim a formal
translation of every argument in the papers.

### Arbitrary partitions and independent flags

**Theorem checked in Lean.** Take a positive-degree problem in characteristic
zero with arbitrary partitions of total area $k(n-k)$. The generic
solutions over the product of full flag cells form a finite set of size
$d$. Theorem `ThreePlane.Place.classify_schubert` decides full symmetry on
the solution planes and the unmarked incidence lifts. [One automorphism
realizes the same permutation](checks/ThreeGlobalGuide.lean) under their
natural bijection. Distinct dimensions of pair intersections differ by at
least two. This gives full symmetry for $\min(k,n-k)\le3$ over any
characteristic-zero constant field.

* [Annihilator duality](ThreeDuality.md) transports both actions, conjugating the
  Galois group by a lift of the change of flag coordinates.
* [The geometry in small dimension](ThreeBridge.md) gives transitivity and shows that every
  divisorial inertia element acts trivially or by a single transposition.
  A collection of transpositions can still have several orbits.
* [The field argument](ThreeInfinity.md) proves that products of these
  inertia elements can match any Galois automorphism on a finite set of
  coordinates. This makes their action transitive. The proof bounds the
  order of mixed derivatives by rescaling at infinity. Lean checks two
  proofs of the separation step, by [Galois conjugates](ThreeGlobal/ScaleSeparation.lean)
  and by [minimal polynomials](ThreeGlobal/ScaleMinpoly.lean).
* [A nonreduced geometric fiber over a divisor exists exactly when $d>1$](ThreeGlobal.lean).
  At every such divisor the [number of distinct solutions](ThreeGlobal/Reduced.lean)
  drops by exactly one. No branch divisor needs to be supplied as input.

In every rank the [full geometric fiber at a divisor](ThreeGlobal/MovingDivisor.lean)
has only simple and double points. The [ordered-pair proof](ThreeGlobal/PairRigidity.lean)
shows that double transitivity rules out two simultaneous double points.
This gives the Grassmannian case of [Sottile and Yahl's dichotomy](https://arxiv.org/pdf/2108.07905#page=30).
See the [ramification proof and limitations](ThreeDuality.md).

This Lean result concerns the universal flag family. The [written proof for
moving a flag step](docs/BranchLevels.md) goes beyond it. The all-rank Lean
theorem does not compare the Galois action with analytic path lifting. See the
[checked signatures](three-global-evidence/statements.txt) and
[internal incidence review](ThreeFinalReview.md).

## Papers and proof guides

| Research document | Files | Guide |
| --- | --- | --- |
| Full symmetric monodromy for special Schubert problems | [PDF](papers/monodromy/schubert-monodromy-pencils.pdf) · [LaTeX](papers/monodromy/schubert-monodromy-pencils.tex) | [Global proof](FORMALIZATION.md) · [One moving input](PENCIL.md) |
| Genus and branching of one-input Schubert pencils | [PDF](papers/genus/Schubert-pencil-genus.pdf) · [LaTeX](papers/genus/Schubert-pencil-genus.tex) | [Formulas, comparisons and proofs](GENUS.md) |
| Internal review of the branch and pencil arguments | [PDF](papers/branch-review/schubert-branch-review.pdf) · [LaTeX](papers/branch-review/schubert-branch-review.tex) | [Exact checks](papers/branch-review/README.md) |

These are research drafts and internal checks. The December 19 manuscript
and its branch review describe the formalization at that date. The current
library also proves the geometric theorems listed above. OpenAI Codex
contributed to the research, writing and Lean development. External peer
review and priority are separate questions.

## Reproduce the example

From the repository root, the Python calculator needs only the standard
library. It uses **one-based** input positions.

```sh
python -B checks/branch_euler.py 3 2 1 2 1 1 1 1
python -B checks/branch_euler.py 3 2 2 2 1 1 1 1
```

The first three fields are `d=2 genus=1 branches=4` and
`d=2 genus=0 branches=2`. Lean uses **zero-based** positions.
After building, try the following in a Lean file or run
`lake env lean PencilExample.lean` for the geometric statements.

```lean
import Gap

#eval Schubert.BEval.evaluate 3 2 ![2,1,1,1,1] 0  -- (2, 1, 4)
#eval Schubert.BEval.evaluate 3 2 ![2,1,1,1,1] 1  -- (2, 0, 2)
```

## Build and verify

### Automated checks

[Verify Lean](https://github.com/sean-rogers-t/schubert-monodromy/actions/workflows/lean.yml)
runs on pushes to `main` and pull requests targeting `main`. Use **Run workflow**
on that page for a manual check. The [workflow](.github/workflows/lean.yml)
builds both libraries from source with the pinned toolchain, checks the
declared theorem dependencies, and replays the proof terms for every library
module. It also runs the [full flag-cell verifier](checks/verify_three_global.py), checks the public guides and the pencil example, then compares
the Lean evaluator with an independent inverse Pieri calculation.

The live checks use the sources in the commit under test. The archived
verification record below describes the original snapshot.

### Local verification

Use Git and Elan. On Windows, choose a short checkout path and run the checks
sequentially to limit memory use. The [toolchain](lean-toolchain) and [Mathlib dependency](lake-manifest.json)
are pinned to version 4.37.1. Run these commands from the repository root.

```sh
lake exe cache get Gap.lean ThreeGlobal.lean
lake build
lake env lean Guide.lean
lake env lean GenusGuide.lean
lake env lean PencilExample.lean
lake env lean checks/AllDependencies.lean
lake env lean --run checks/ReplayProject.lean Gap
lake env python -B checks/verify_three_global.py
```

The flag-cell checker also accepts `--jobs 2` where enough memory is
available for two simultaneous single-threaded Lean processes. It waits
for all local imports of each module before compiling it. The consumers,
dependency checks and replay still run in order after compilation.

The [flag-cell verification record](three-global-evidence/verification.txt)
covers a clean build of 1,164 project modules with warnings as errors.
The [source manifest](three-global-evidence/sources.json) identifies all
1,173 inputs. The replay log counts 13,717 declaration entries, including
repeated names and generated helpers. The [dependency check](three-global-evidence/explicit.txt)
started from all 13,674 distinct safe declarations. It reached only
`propext`, `Classical.choice` and `Quot.sound` as axioms.

A [separate check](docs/ClassificationChecks.md) starts with a
[Mathlib-only specification](checks/ClassificationStatement.lean) and
[proves it from the coordinate theorems](checks/ClassificationConsumer.lean).
It rebuilds the library, then replays the [exported proof dependencies](three-global-evidence/classification.json)
of 29 selected results from an empty Lean kernel environment, including
the Mathlib declarations they use. With Python 3.10 or later and a matching
flag-cell source manifest, run `lake env python -B checks/verify_classification_export.py --jobs 2`.

Counts overlap with the earlier library.
The [independent internal audit](docs/UniformAudit.md) expands the scheme
and the two actions, and checks expression dependencies independently.

The [verification record](verification-genus.txt) covers **914 library modules**.
The [kernel replay](verification-genus/replay.txt) checked **9,402 constant entries**.
The [dependency audit](checks/AllDependencies.lean) examined **7,270 theorem
declarations** and allowed only `propext`, `Classical.choice` and `Quot.sound`.
The [global](Audit.lean) and [genus](GenusAudit.lean) audits print dependencies
for selected statements.

* `python -B checks/verify_classification_record.py` checks source digests, recorded coverage and theorem provenance for the classification without rerunning Lean.
* `python -B checks/verify_record.py` matches the sources to the saved SHA-256 digests and replay log. It does not run Lean.
* `lake env python -B checks/branch_cross.py` compares Lean with an independent inverse Pieri calculation.
* `lake env python -B checks/fresh_genus.py --workers 1` rebuilds the project modules in a new directory and replays them using the existing external dependencies.
* In PowerShell, `./VerifyGenus.ps1 -Controls` runs the integrated checks and sample computations. Use Python 3.11 with SymPy for the polynomial checks. The `-Quick` option skips kernel replay.
