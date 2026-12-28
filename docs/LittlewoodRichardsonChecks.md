# Checking the Littlewood–Richardson monodromy calculation

[The theorem](LittlewoodRichardsonLean.md) · [Two-row algorithm](LRTwoRows.md) · [Multiplication](LRMultiplication.md) · [Binary inputs](LRCounting.md)

## What was checked

The project run used Lean 4.37.1 with warnings treated as errors. It started with an empty project build directory, used the pinned external packages, then revalidated matching receipts and rebuilt changed modules as the proofs evolved. No partition-check project objects were used as seeds. In the final pass 1,576 compiled modules were revalidated and seven recompiled. Kernel checks ran again on the full selected graph.

| Check | Final result | Record |
|---|---:|---|
| Fingerprinted inputs including scripts and configuration | 1,606 | [Manifest](../lr-evidence/sources.json) |
| Earlier project modules, new LR modules, consumer modules | 1,267 + 298 + 18 | [Build summary](../lr-evidence/passed.json) |
| Replayed modules | 1,583 | [Replay log](../lr-evidence/replay.txt) |
| Constant entries read | 23,762 | 23,650 safe and 112 generated or excluded |
| Stored theorem bodies checked under fresh names | 17,154 | [Theorem audit](../lr-evidence/bodies.txt) |
| Executable definitions and negative controls | 185 and 8 | [Executable audit](../lr-evidence/executable.txt) |
| Named project calls reached by the extra public solver traversal | 1,019 | Same executable audit |

The module and theorem counts include earlier mathematics imported by the solver. They are different from counts of new results. The only axioms reached by the safe project entries were `propext`, `Classical.choice` and `Quot.sound`. No rank-construction or LR oracle is a hypothesis of the public theorems.

The [first replay](../checks/LRReplay.lean) begins from external imports, checks names and rejects project axioms, then processes every selected project module after its dependencies. The [additional pass](../lr-evidence/bodies.lean) checks stored theorem bodies under new names even when the same theorem name occurs in different modules. The [compiled dependency traversal](../lr-evidence/executable.lean) starts from both the project definitions and the compiler's named calls. A separate restricted traversal starts from `LR.algorithm`, `LR.Pivot.algorithm` and `LR.Orbit.report`. It rejects references to the old general algebraic solver. This is a static check, with limits for dynamic callbacks and external implementations. It gives no formal correctness theorem for the Lean compiler, its interpreter, JSON parsing or the operating system.

### Read the consumer statements first

* [`LRMonodromy.lean`](../checks/LRMonodromy.lean) compares the solver to actual subspaces satisfying flag incidence, including equality of permutation images in both directions. It supplies an incidence presentation and quantifies over every presentation with the specified minor equations.
* [`LRExtremal.lean`](../checks/LRExtremal.lean) checks the optimized front end against the same independent specification. The degree bound and its equality criterion apply to any permitted pivot on either short side.
* [`LRTable.lean`](../checks/LRTable.lean) checks the factorization, geometric coefficient identification and two-row filling connection. The upper-level action argument uses the [earlier classification](ClassificationLean.md). An arithmetic test alone cannot establish the classification.

### Replay from an empty environment

The [export check](../checks/verify_lr_export.py) separately selected 26 theorems covering the specification, both permutation actions, two-row formula, sharp bound, pivot evaluation, support, reduction, arithmetic costs and orbit report. The export included 80,056 theorem bodies with dependencies, including those from Mathlib. Its axioms were exactly `Classical.choice`, `Quot.sound` and `propext`. The toolchain's `leanchecker-paranoid --from-export` accepted the export starting from an empty environment. Its output reported acceptance by the Lean default kernel. This check uses a separate replay path and shares Lean's kernel implementation.

The [export record](../lr-evidence/export.json) gives the complete root list and tool and export digests. The temporary export occupied 1,249,650,017 bytes. It can be regenerated locally using the command below. The exported closure is narrower in project roots and wider in external dependencies than the 1,583-module run. These counts overlap.

## Independent checks

The [numerical log](../lr-evidence/comparisons.txt) records comparisons of mathematical implementations and tests of the actual Lean programs.

* The two-row oracle enumerates chains of skew fillings and traces the compatible cuts backwards. It checked 137,992 cuts, 58,251 pivot identities and 58,247 applicable extremality comparisons. The latter include 86 sharp and 41,735 strict instances where the chosen pivot was smaller than the maximum. For two remaining labels the sharp criterion still holds. With just one remaining label the kernel is a delta at zero, so the binomial criterion requires its length hypothesis.
* The general coefficient run compares 6,605 fixture entries with Lean. The signed creation tests check 135,082 binary coefficients. The cumulative method is also checked at intermediate stages. In a $3\times60$ rectangle all 481 coefficients of the tested weighted product by $(2,1)$ matched literal LR tableaux. The independent profile implementation checks the compressed search against direct arm choices. Its reports distinguish the number of input cases from the size of implicitly counted search spaces.
* The reduction to distinct-label degrees was tested on 852 promised and 1,708 boundary inputs. Mutation tests exercise tie order, signed moment indices, live scans, predecessor order and trial scores. Lines reporting a detected mutation in the logs describe an expected difference from an intentionally damaged calculation.
* The JSON comparisons matched all **4,835 inputs in each mode**. They run the Lean interpreter on each mode. They use a separate LR implementation for 3,094 balanced unordered quadruples of nonempty shapes in $4\times4$ with separate flags, 18 additional higher-rank problems, and 1,716 skew-chain inputs in both short orientations. Seven further cases include wide inputs and invalid diagrams. They also exercise very large decimal inputs, both orders of nested actions and malformed partitions. The reference uses the same underlying classification and pair criteria, so these are independent implementation tests.
* A [separate arithmetic check](../checks/test_lr_alternate.cjs) compares literal ballot tableaux and Schur alternants with the triangular recurrence, and compares top counts with diagonal splitting. The [output](../lr-evidence/alternate.txt) includes 38,021 two-row multisets, 33,597 legal collision cases, 103,376 graded triples and the full multisets tested in the $4\times4$ and $4\times5$ rectangles.

## Where the proposed shortcuts fail

The following small inputs were used to challenge the proof. They are diagnostic examples. The general proofs use arbitrary lists and dimensions.

1. **Check initial nonemptiness.** In $4\times4$, use $(1),(1),(2,1,1,1),(4,2,2,1)$. The third condition forces the solution plane into its flag's hyperplane and the fourth forces it to contain another flag's line. These are incompatible for generic flags. Nevertheless the candidate whose selected one-based row jumps are $24,34,34,13$ passes the two support tests and Euler balance. Calling the meeting test alone would report an orbit on an empty set.
2. **Keep Euler balance.** The $4\times4$ list $(1),(2,1),(3,2,1),(3,2,1)$ has degree eight. At the candidate with jumps $4,4,1,4$, both products survive but the Euler score is one. Each product in this test records only a one-sided existence condition.
3. **Keep both supports.** For $(1,1),(1,1),(2,1,1),(3,3,2)$ in $4\times4$, the candidate $24,24,34,23$ fails only the right support. For $(1,1),(2,1),(2,1),(3,3,2)$ the candidate $34,34,14,23$ fails only the left. Positive support can be required below top degree.
4. **Keep the reduction data.** The two nested examples in $4\times6$ in the [main guide](LittlewoodRichardsonLean.md#read-four-outputs) have the same degree, intersection dimensions and nearest jumps, but the auxiliary degree pairs are $(3,3)$ and $(2,6)$. The orders of the two levels differ.
5. **Count positive gaps carefully.** A family with raw gaps $(2,2,2,2,0)$ has degree three. With pivot two, the raw binomial bound is six and the filtered bound is three. The algorithm's active-charge estimate requires at least three positive gaps. An arbitrary third flag with zero gap does not suffice.

The flag geometry, multiplication recurrences, cost estimates, and input interface received separate source reviews. Tests of arithmetic formulas and finite examples do not substitute for the geometric arguments. The independent reviews here are internal. No external review or priority claim is implied.
## Measured costs and a counterexample to a tempting shortcut

The [Lean measurement](../checks/bench_lr.lean) is a separate executable. A [driver](../checks/bench_lr.py) runs three fresh interpreted sessions with one Lean thread. The numbers below are medians. Each timer covers the evaluation between two clock reads. It excludes import time, startup, reading the input and printing. The baseline in the two-row table is the adaptive three-route plan from this project. These timings measure this machine and these inputs only.

Take 32 distinct gaps $10^{160}+j$ for $1\le j\le32$, together with $2,7,40$. Put $S$ equal to their sum and add the gap $S-2h$. This is a problem on $\operatorname{Gr}(2,S-h+2)$ with 36 positive one-part labels. The maximum gap leaves just three active shifts for every tested value of $h$. Both solvers had to return the same exact degree. The driver independently recomputed it by a positive sum
$
 \sum_{i=0}^2\sum_{j=0}^7\sum_{\substack{0\le z\le40\\ i+j+z\le h}}
 \binom{h-i-j-z+30}{30}.
$
Indeed, the 32 long rows act as untruncated geometric series through degree $h$ and the first difference removes one series.

| $h$ | Earlier charge | Pivot charge | Earlier time | Pivot time |
|---:|---:|---:|---:|---:|
| 41 | 2,647 | 210 | 9.763 ms | 2.708 ms |
| 410 | 24,803 | 210 | 76.810 ms | 0.757 ms |
| 4,100 | 246,203 | 210 | 777.635 ms | 0.799 ms |
| 41,000 | 2,460,203 | 210 | 7,927.130 ms | 0.793 ms |

The first row includes first-use effects in each process. The $h=41{,}000$ case illustrates the effect of discarding all but three shifts. The predicted charge is constant in this range. Individual arithmetic operations can still become more expensive as the input grows.

The [full measurement log](../lr-evidence/bench.txt) also contains four higher-rank examples. Computing only the orbit report can take longer than computing all levels. For four copies of $(3,3,3)$ in $6\times6$, the full solver took 0.406 ms and the orbit report took 1,720.738 ms. The full path benefits from the specialized four-rectangle reduction. The orbit path tests support and meeting centers directly. They answer different questions, and neither runtime dominates by the proved estimates. When the actual action is wanted, run the full calculation directly.

To repeat the measurements after the verified build, run `lake env python -B checks/bench_lr.py` with the same `--work-dir` if applicable.

## Reproduce

Use the repository root, the pinned Lean toolchain and matching Mathlib packages. Python 3.10 or later is needed. The separate arithmetic comparison uses Node.js 18 or later. The consistency check works without downloaded Lean artifacts.

```sh
python -B checks/verify_lr_record.py
```

To verify the proofs directly, select a fresh work directory with sufficient space for the entire project closure. The following uses `.lake/lr-check`. On an interrupted build, add `--resume` to reuse only outputs matching the source and dependency receipts. Both kernel passes always rerun on a full verification.

```sh
lake env python -B checks/verify_lr.py --fresh --plan
lake env python -B checks/verify_lr.py --fresh --jobs 2 --expect-sources 6c1a80212f452ac47b58c9e705df9f714df6e7727b0594b6db16702b69f6cf42
lake env python -B checks/verify_lr.py --check-record
lake env python -B checks/verify_lr_export.py
lake env python -B checks/test_lr_all.py
node checks/test_lr_alternate.cjs
```

If the build is on a separate local drive, supply the same `--work-dir PATH` to all build-dependent commands. The checked scripts isolate the project search path from other project builds. The default build mode without `--fresh` can reuse a local partition build only when its receipts and the archived fingerprint agree. The checks here used `--fresh`. The archived receipt digests do not include the large object files.

For an immediate arithmetic-only test without a Lean build, use `python -B checks/test_lr_all.py --arithmetic-only`. For interactive use, the [launcher](../checks/lr_calc.py) takes care of the verified project path in the same Lake environment.

```sh
lake env python -B checks/lr_calc.py --file checks/lr_examples.json
lake env python -B checks/lr_calc.py --orbits --file checks/lr_examples.json
```

The [exact answers](../lr-evidence/examples.json) and [orbit reports](../lr-evidence/orbits.json) cover the same eight examples. The launcher writes the verification summary to standard error and the JSON result to standard output.

The [record checker](../checks/verify_lr_record.py) compares the source manifest, report contents, generated checker sources, artifact receipt digests and supplementary tests. It does not execute Lean or authenticate a remote build. The optional `--index` check also compares Git blobs after staging. A byte change, including line endings, can change the fingerprint. These are local checks on this branch. The workflow badge on the repository homepage reports the separate main-branch configuration.
