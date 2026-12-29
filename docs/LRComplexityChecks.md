# Verification of the LR structural complexity results

[Mathematical statements](LRComplexity.md) · [Lower bounds](LRComplexityLower.md) · [All prices](LRPriceSweep.md) · [Archived outputs](../complexity-evidence/)

## Scope of verification

The main source fingerprint is

```
6d3e5d7a9b4eedc8619ca20b26733b2b2ac1bd9a13bc6cbf9082b40357a220d4
```

The isolated run used Lean 4.37.1, one compiler thread, and warnings as errors. The 1,583 earlier modules and consumers came from the previously verified clean LR build. Their artifacts and receipts were copied into a new directory, checked against the baseline fingerprint and revalidated through the dependency graph. The 107 additional proof modules and nine new consumers were compiled there. The main plan's inherited `fresh` and `seeded` fields describe its baseline verifier mode. **This session reused the validated LR baseline**. It did not recompile all earlier files from scratch.

* [Source index](../complexity-evidence/sources.json) and [receipt digests](../complexity-evidence/artifacts.json) cover 1,730 inputs and 1,699 Lean files in the main run.
* The [independent statement consumer](../checks/ComplexityConsumer.lean) instantiates the original explicit generic flag and incidence specifications with **both** new solvers. It checks the output including malformed and zero cases, uniqueness of tower lists for incidence lifts, and the two expanded complexity inequalities. The optional solver reduces to the same answer by its own equality theorem. The extra prices require no trusted input oracle.
* A fresh kernel traversed the import graph with 26,718 entries, 26,578 safe and 140 generated or excluded. The dependency and body checks covered 19,337 project-indexed theorems and rechecked 19,419 stored theorem bodies under new names. The only axioms were `Classical.choice`, `propext` and `Quot.sound`. [Full report](../complexity-evidence/passed.json).
* The executable audit checked 208 definitions and eight negative controls. The [restricted call traversal](../complexity-evidence/guard.txt) reached 1,540 named project calls including the new entry points. A [separate compiler check](../checks/run_complexity_tensor.lean) examined sharing of the three tensor preparations and deferred route selection. These are tests of this compiler's intermediate representation. They do not prove a heap bound or a universal theorem about compiler optimization.
* The [main export](../complexity-evidence/export.json) selected 49 named results, including the explicit consumers, the separation and charge theorems, tensor compression, and the interval tests. The 1,278,528,793-byte export contained 81,099 theorems including dependencies. A separate `leanchecker-paranoid --from-export` invocation accepted this closure starting with an empty environment. The verifier inspected the exported bodies and axioms and revalidated inputs, artifacts and reports after replay. The large proof stream is regenerated on demand.

### Supplemental checks

These two runs have separate receipts and are outside the main module count. Counts of dependencies overlap across exports.

| Source | Subject | Selected roots | Theorems in export |
|---|---|---:|---:|
| [BlockRecurrence](../checks/BlockRecurrence.lean) | Word counts, first-coordinate recurrence, exact division and reference evaluator for powers of the quadratic complete homogeneous polynomial | 10 | [3,230](../complexity-evidence/recurrence.json) |
| [PriceLimit](../checks/PriceLimit.lean) | Suffix inequality, automatic passes, harmless vertical price and simultaneous list pruning | 8 | [2,612](../complexity-evidence/cutoff.json) |

Both compiled in fresh output directories with warnings as errors, then passed the separate checker with the same three axioms. [PriceExample](../checks/PriceExample.lean) additionally checks by execution that a price of $3/2$ improves the interval count from two to one for the degree-60 problem, including the actual solver result.

## Independent numerical comparisons

These tests target possible mistakes in the definitions and in transferring the mathematics to software. They are separate from the uniform Lean proofs.

| Question | Independent check |
|---|---|
| Do the two coefficient sweeps give LR coefficients? | [Python](../checks/verify_complexity_tensor.py) compared 658,489 triples in 13 boxes with direct ballot tableaux. Smaller Lean fixtures check dense and compressed routes. [Output](../complexity-evidence/checkTensor.txt) |
| Are the lower-bound requests real? | Three [instrumented small runs](../complexity-evidence/checkSep.txt) distinguish inspected from reserved right grades. The uniform lower bound uses the former. |
| Are distinct-row scores and signs correct? | [Signed enumeration](../complexity-evidence/checkScreen.txt) tested 148,863 subsets, 21,021 maxima, 6,692 tied cutoffs and 18,320 negative scores. The Lean batch adapter matched 77 jobs including 25 classification answers. |
| Are the marked floors and intervals correct? | [Lean output](../complexity-evidence/windows.jsonl) and [Python](../checks/check_windows.py) agreed on the maximum marked floor, entire surviving set and optimal interval count for every balanced unordered four-by-four input without empty labels. |
| Are prices missed between crossings? | [Subset oracle](../checks/check_price_sweep.py) checked all actual crossings plus midpoints and a tail sample against the adjacent-swap method in that census and 497 more inputs. The continuous conclusion follows from the written affine-piece argument. |
| Does the proposed two-block formula give the degree? | [Direct powering, block exchange and original and residual LR products](../complexity-evidence/blocks.txt). The code uses hook lengths for singleton completions. |

Among 12,800 balanced multisets, 3,101 have degree zero and 2,413 degree one. Of the remaining 7,286 the numbers certified as full symmetric by the respective tests are

| Test | Certified |
|---|---:|
| Separate row estimates | 4,541 |
| Sorted distinct rows | 4,919 |
| Sorted rows with sample prices | 5,316 |
| Sorted rows with all marked lower bounds | 6,984 |
| All marks and the sample prices | 7,092 |

All 14 problems with multiple off-diagonal orbits were left for the general calculation. The other 180 undecided cases have a single off-diagonal orbit. In this box the sample attains the full price test by the [crossing argument](LRPriceSweep.md). More prices alone cannot recover the 180. The count uses a single orientation and the stated profile tests. It is not a runtime comparison of whole solvers.

## Reproduction

From the checkout root, with the pinned Lake packages available, compare the portable evidence against the exact source bytes with

```text
python -B checks/check_complexity_record.py
```

Adding `--index` also checks the staged Git blobs. Neither mode runs Lean. To build **all** main inputs from scratch, use an empty dedicated directory, for example

```text
lake env python -B checks/verify_complexity.py --work-dir .lake/cost-proof
lake env python -B checks/verify_complexity.py --work-dir .lake/cost-proof --check-record --expect-sources 6d3e5d7a9b4eedc8619ca20b26733b2b2ac1bd9a13bc6cbf9082b40357a220d4
lake env python -B checks/verify_complexity.py --work-dir .lake/cost-proof --export leanchecker-paranoid
lake env python -B checks/check_price_proof.py --work-dir .lake/cost-proof
lake env python -B checks/check_block_proof.py
```

On a new run one can supply `--import-base PATH` to the first command to reuse a verified clean LR directory as done here. Use `--resume` for an interrupted build. Outputs are revalidated by content. An intentional source edit requires a new verification record.

```text
python -B checks/verify_complexity_tensor.py
python -B checks/verify_complexity_separation.py
python -B checks/verify_complexity_screen.py --compare complexity-evidence/screen.json
python -B checks/verify_complexity_windows.py
python -B checks/check_windows.py --check complexity-evidence/windows.jsonl
python -B checks/check_price_sweep.py
python -B checks/check_block_degrees.py --check
```

To regenerate the two Lean datasets, first use the corresponding Python scripts with `--emit INPUT`. In a Lake shell put the verified build directory first on `LEAN_PATH`. Run `lean -j1 -DwarningAsError=true --run checks/run_complexity_screen.lean INPUT` capturing standard output as UTF-8 JSON, or `lean -j1 -DwarningAsError=true --run checks/run_windows.lean INPUT OUTPUT` for the JSON lines. Then compare the new files by the commands above with their paths substituted. Check the separate compiler assertions with `lean -j1 -DwarningAsError=true checks/run_complexity_tensor.lean`.

## What remains open

The default solver's structural charges are proved. The complete cost of finding all prices and the geometric shortcut in Section 4 of the lower-bound note remain written arguments. The stronger lower bounds for the two screened implementations still need formal proofs of the entire dispatch on the replacement inputs. The lower bound on the unscreened implementation is unconditional for its specified count. It leaves open faster algorithms, including ones with a uniform polynomial exponent in the unary size. None of these tests establishes external mathematical validation or novelty.
