# Verifying and running the Lean partition algorithms

## Using the calculator

Start in the repository root with the dependencies for the pinned
Lean version already available. Use LF line endings for the recorded
inputs. The verifier uses Python 3.10 or later. The full verification
also creates the local build needed by the command. To build only
the modules in a new checkout, run

~~~sh
lake env python -B checks/verify_partitions.py --compile-only
~~~

To update an existing trusted build after a source change, add
`--resume`. Compile-only mode omits the tests and kernel replay.
The launcher uses the local compiled files. It does not refresh them
or authenticate them on each call.

~~~sh
lake env python -B checks/run_partitions.py 4 4 '[[2,2],[2,2],[2,2],[2,2]]'
lake env python -B checks/run_partitions.py 4 6 '[[2,2,2],[1],[4],[2,2,2],[1],[4],[1],[1]]'
lake env python -B checks/run_partitions.py 2 2 '[[2],[1,1]]'
lake env python -B checks/run_partitions.py 0 1 '[[],[]]'
~~~

The arguments are the row count $k$, the width $m$ and a JSON list
of partitions in weakly decreasing order **within** each label. The
ambient dimension is $k+m$. Label positions are independent, including
repeated or empty partitions. Omit final zeros or supply them within
the allowed height. For the first two calls the distinction is

| Degree | Positive distances, counts per solution | Inner-first levels | Image order |
| ---: | --- | --- | ---: |
| 6 | 4, 1 | (4,2) | 24 |
| 6 | 1, 4 | (2,1), (3,1) | 48 |

`ordered_counts` lists off-diagonal valencies in increasing order of
attained distance. Multiply by the degree to obtain ordered-pair totals
for these bins. The third call gives a valid empty fiber. The fourth
gives degree one with an empty list of levels and image order one.

The [command](../checks/RunPartitions.lean) calls
`ThreePlane.Compute.byPartitions`. On ill-formed command syntax, including
invalid JSON or a negative row length, it writes a parsing error and
exits with status 2. A mathematically invalid input of the correct data
type gives a JSON validation failure and exits with status 0. All label
and row indices are zero-based. Use an arbitrary-precision integer parser
for large answers.

The optional equation mode calls `Resolvent.fromPartitions`. For example

~~~sh
lake env python -B checks/run_partitions.py --equation 0 0 '[]'
~~~

This gives the equation $Z=0$ for one point. The output lists the
nonzero terms by power of $Z$, in no prescribed order. Each coefficient
is a numerator and denominator. Each is a sum of integer multiples of
words in the strict lower entries of the flags. A variable is a zero-based
`[label,column,row]` triple, with column less than row. The empty word
has value one. See the [polynomial theorem](SchubertEquationLean.md).
The equation need not be monic. No root coordinates are serialized.

**Time and memory.** The special combinatorial paths can handle large
examples. The general methods prove termination without a practical
resource bound. In particular a small tower or a fast classification
does not imply that producing its equation will fit in memory.

## Reproducing verification

For a new build directory, use

~~~sh
lake env python -B checks/verify_partitions.py
lake env python -B checks/verify_partition_examples.py
python -B checks/verify_partition_record.py
python -B checks/verify_classification_record.py
~~~

If the directory `.lake/partition-check` already exists, use
`--resume` on the first command. It validates source, toolchain, build
settings and output hashes for the project modules, invalidating
dependent receipts when required. Consumer receipts depend on the
whole ordered test snapshot. Keep the same pinned external dependency
installation and compiler options, use a trusted local cache and run
one writer at a time. A fresh checkout with a new output directory
avoids any reuse of project receipts.

[The main driver](../checks/verify_partitions.py) checks the original
classification root and `ThreeGlobal.ExchangeResolventAction`.
It compiles the two dependency graphs and their consumers with warnings
as errors. It then runs two distinct checks using the pinned Lean kernel.

1. Replay the combined project in dependency order from external
   imports. Compare the full list of visited project modules with the
   source graph. The kernel replay machinery can omit unsafe or partial
   entries and can skip repeated theorem names.
2. Inspect the safe declarations and their dependencies, including the
   consumers. Reject project axioms or unexpected dependencies. Recheck
   each stored theorem under a fresh name in the imported environment,
   including repeated entries. This covers proof bodies the first pass
   might skip. It is not a second implementation of the kernel.

The [executable audit](../checks/PartitionExecutable.lean) also checks
the definitions used at runtime. It follows project declarations and
the named calls in compiled intermediate code separately. Mathematical
proofs can use noncomputable definitions. Live project code must have
executable implementations. The audit trusts Lean's compiler,
interpreter and external libraries. It does not prove the correctness
of the runtime, JSON formatting, operating system or external callbacks.


## What passed on this branch

The [archived summary](../partition-evidence/passed.json) covers 1,380
project modules plus 40 consumer modules, 19,370 project entries in
the first replay and 14,799 stored theorem bodies in the second pass.
The complete run used a separate build directory, initially empty,
with digest-checked continuations. The two project roots share most
of their graph. The [input manifest](../partition-evidence/sources.json)
contains 1,430 SHA-256 digests. The executable audit checked 129
entry points and eight negative controls.

The [supplemental script](../checks/verify_partition_examples.py)
separately builds the five rectangle proof files and the JSON
adapter in a temporary directory above that library. It rechecks
127 stored theorem bodies of the five proof files, audits 11
additional executable entry points and checks six parser and formatter
results. See the [separate record](../partition-evidence/examples.json).
Its proof count is additional to the 14,799 above. Both dependency
checks reported only `propext`, `Classical.choice` and `Quot.sound`.
The [inverse search](OptimalRectangle.md) is a Lean interface.

The last two commands in the reproduction instructions compare the
archived records with the sources. They do not compile or replay any
proofs. Add `--index` to the partition record checker to compare the
recorded inputs with the exact Git index bytes. The records are local
build evidence. They are separate from continuous integration on
`main` and from independent external review.

For independent finite checks run

~~~sh
python -B -m checks.partition_fixtures
python -B -m checks.verify_valencies quick
python -B checks/degree_limits.py
python -B checks/rectangle_counts.py
~~~

The first checks the examples against the separate Python calculator,
including the marked-row reset and an adjacent degree which does not
decrease. The other checks include synthetic arm tests, independently
enumerated distances, the small-degree arity threshold and exact counts
of inverse-search candidates. These calculations are diagnostic.
None supplies a runtime hypothesis to
the Lean classifier. There is no general Lean correctness theorem for
the separate Python Littlewood–Richardson implementation.

## Where to read the proofs

* [Raw inputs, two algorithms and effective elimination](PartitionAlgorithmLean.md)
* [Observation windows](LocalMonodromyLean.md) and [sharp arity at fixed degree](DegreeMonodromyLean.md)
* [Counting with canonical frames](ScalarMonodromyLean.md) and [the irreducible equation](SchubertEquationLean.md)
* [Minimum size and the inverse problem](OptimalRectangle.md)
