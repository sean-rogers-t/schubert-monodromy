# What the classification checks establish

This is a record of internal checks. The result is an algebraic monodromy theorem for ordinary Grassmannians with independent generic flags. [The proof guide](ClassificationLean.md) gives the statement and mathematical argument. The [literature audit](ClassificationAudit.md) separates the project deductions from the published inputs. Nothing in this record establishes priority or external review.

## An independent statement to inspect first

[ClassificationStatement.lean](../checks/ClassificationStatement.lean) imports only Mathlib. It can be checked without compiling the project. Read the definitions from `FullTower` through `Moves`, then the propositions `Forward` and `Classification`. In particular, there is no parameter for a synchronized partition, geometric test, swap, transitivity assumption or bound on rank.

* The flags have one free coordinate per triple of label, column and row with column strictly before row. They are lower unitriangular, so their first $d$ columns span the $d$th flag subspace. Labels with equal partitions use distinct variables. The plane inequalities, area and field action are written in the file. A single automorphism over the rational function field has to work at every plane and every coordinate.
* `Forward` gives finiteness and uses **nonemptiness** of the actual set of planes to conclude the action is a full tower. In particular positive cardinality does not serve as an implicit finiteness assumption here.
* `FullTower` acts on the point labels themselves. A step uses one bijection, an allowed permutation of the parents and an arbitrary function from parents to letter permutations. The membership test gives the image of each subset. The Mathlib-only proof `every_choice` builds the permutation for **each** independent tuple and proves uniqueness. The equivalence in `step` forces the full image in both directions.
* `Classification` tests a predicate on permutations with no group assumptions. One proper shape with nonempty partitions works over every allowed field. Its labeling may vary with the field. In contrast, the forward theorem also allows zero-width and zero-height rectangles, repeated conditions and empty partitions. The empty tower acts on one point.

[ClassificationConsumer.lean](../checks/ClassificationConsumer.lean) proves both propositions and the corresponding results for arbitrary presentations of the determinantal incidence. `full_iff` removes the previous Boolean switch entirely. From an independent family of motions one obtains a family constant on equality classes. Conversely the previous partition is forced to be equality, so its constancy condition imposes no restriction.

The incidence version asks for a closed immersion into the product of the flag cell with the Grassmannian. [The raw test](../checks/ThreeGlobalRaw.lean) gives the factorization condition over every affine test ring, using the appropriate minors on the suffix of the inverse flag matrix. With determinant one, the adjugate works over any such ring. `incidence_classification` proves existence of a presentation and requires the same permutation image on **every** presentation. Existence prevents a vacuous converse.

This is an independent way to state and apply the result. The proofs share the main library's underlying mathematics.

## Where a false positive could have entered

| Risk | Check and resolution |
|---|---|
| Extra frame coordinates change the Galois group | [Field comparison](../ThreeGlobal/ExchangeBridgeField.lean) gives extension fixing the free variables and restriction in the reverse direction. [Packet comparison](../ThreeGlobal/ExchangeBridge.lean) is bijective on solutions and intertwines whole permutations. |
| The action on the incidence scheme has the wrong direction | A lift is precomposed with $\operatorname{Spec}(\sigma)$. Its plane has each vector transformed by $\sigma$. [Equivariance](../ThreeBridge/SchemeAction.lean) uses the same automorphism on both objects. The split geometric generic fiber computation is separate from the equivariance argument. |
| One assumed a marked field on the other side | [Orientation](../ThreeGlobal/ExchangeGaugeChoice.lean) obtains absolute primality and regularity at the nearest free mark on **one** side. The [construction](../ThreeGlobal/ExchangeRankConstruction.lean) chooses one field and one independent tested family before supplying either direction of a comparison. |
| A change of frame destroys exact rank or a special evaluation | The [covariance proof](RankTests.md) transports exact-rank witnesses and their inverses, uses inverse polynomial substitutions for the unit, then continues cleared polynomial identities. It does not divide by specialized coefficients. |
| An arbitrary projection or rigid mark was used | [The weight argument](RankTests.md#3-why-a-marked-weight-is-zero) selects a projection whose derivative can be kept zero. A two-dimensional counterexample rules out an unrestricted choice. [Witness bounds](../ThreeGlobal/ExchangeObserveRank.lean) quantify over all preserved subspaces of the witness rank. |
| Specialization hides a zero coefficient vector | [Specialization](../ThreeGlobal/ExchangeGaugeRules.lean) transports coefficient minors of the longer pair over one common model. The [exterior rectangle](../ThreeGlobal/ExchangeExterior.lean) locates the lost relation before the two compensating changes. Nonzero reference polynomials are checked separately where a line is required. |
| Independence entered as a premise | [Rank induction](../ThreeGlobal/ExchangeRankInduction.lean) uses strictly smaller degree. [Signed comparison](../ThreeGlobal/ExchangeWreathColorStep.lean) begins with simultaneous motions on a possibly linked class. Mutual rank descent first excludes internal moves. The preceding full layer and its signs then exclude residual links, including complementary subsets. |
| An abstract isomorphism was mistaken for the action | The standalone equivalences are between predicates on permutations under one fixed labeling. The check on $\mathrm{Gr}(6,12)$ with two $(5)$ conditions, two $(1,1,1,1,1)$ conditions and four $(2,2)$ conditions gives twelve points and $2\cdot24^2=1{,}152$ permutations. [IndependentPrimary](../checks/ThreeGlobalRaw.lean) also tests the zero-dimensional boundary. |

## Dependency map

~~~text
exact-rank incidence, free marks and critical divisors
              ↓
covariance → weight and differential → tests on either side
              ↓                                 ↓
exterior rectangle and specialization → rankConstruction
                                                ↓
packet bridge + rank induction + signed comparison
              ↓
schubert_full  +  realize_both (separate construction)
              ↓
schubert_occurs_iff and schubert_classification
    ├── coordinate statement and arbitrary determinantal presentations
    ├── partition support and ordered counts → six-point ambiguity
    ├── pair and triple ranks → labeled action → sharp tests
    │                              ↓
    │                     arithmetic comparison and regularity
    ├── unordered counts + valuation → recognition and realization
    └── point stabilizer + partitions → subfields of one solution
~~~

The unconditional application of the earlier reduction `schubert_full_of_rank` supplies the term `rankConstruction K ar`. A dependency on the **proof** of this proposition is expected. No argument of this type is requested of a caller. The [raw consumer](../checks/ThreeGlobalRaw.lean) rejects a forward dependency graph missing that proof, and rejects a realization proof depending on it.

[The type audit](../checks/ClassificationTypes.lean) starts two traversals for each result. The first follows the theorem type and definitions it uses. The second also follows the proof body. The old conditional lemma is a positive control. The [results](../three-global-evidence/classification-types.txt) show the proposition in its type, and neither the proposition nor its proof in the types of the public endpoints. The forward proofs reach the proved rank construction. The separate realization proof reaches neither. For the two standalone plane statements, the audit additionally rejects any project definition outside the Mathlib-only file.

## Verification record

Two different checks cover different declarations. Both use the pinned Lean 4.37.1 toolchain.

**The whole project rooted at ThreeGlobal.** [The standard checker](../checks/verify_three_global.py) follows local imports, builds them into an empty output directory, runs the consumer checks, and [replays the project entries](../checks/ReplayThreeGlobal.lean) in an environment containing only external imports. It rejects project modules in that starting environment. The [source manifest](../three-global-evidence/sources.json) has 1,164 library files plus five Lean checks, the verifier and three toolchain or package files. See [build and replay](../three-global-evidence/verification.txt) and [declaration and dependency record](../three-global-evidence/explicit.txt).

The replay log counts entries rather than theorems. Its 13,717 entries contain 23 repeated theorem names with the same types. Of the 13,694 distinct names, 20 are generated unsafe or partial helpers excluded by Lean's replay filter. The audit starts at **all 13,674 safe declarations** including 10,210 theorems. It follows types and bodies into external libraries. None reaches an excluded project helper. The resulting 82,564 constants use only `propext`, `Classical.choice` and `Quot.sound`. The checks reject a project axiom outright.

**Counting theorem bodies.** The ordinary declaration audit attributes 10,206 theorem names to project modules. The remaining four are shared with Mathlib. They are `Nat.factorial.eq_1`, `Nat.factorial.eq_2`, `Nat.factorial.eq_def` and `MvPolynomial.mkDerivation.congr_simp`. Counting all 23 repeated entries gives 10,233 theorem bodies. A [supplementary check](../checks/ClassificationBodies.lean) gave each body a fresh name and checked it again, verifying its type and universe parameters against the registered theorem. This [body check](../three-global-evidence/classification-bodies.txt) uses the completed imports. The project replay above checks dependency order, which this extra test alone cannot establish.

Here are the project-only counts for four separate traversals. Each row includes its starting declaration. The rows overlap.

| Root | Constants | Modules |
|---|---:|---:|
| `Exchange.rankConstruction` | 3,014 | 377 |
| `Place.schubert_full` | 5,802 | 611 |
| `Exchange.Realize.realize_both` | 2,331 | 234 |
| `Place.schubert_classification` | 6,632 | 692 |

**Selected proofs all the way to an empty kernel.** [The export checker](../checks/verify_classification_export.py) compiles the standalone statement before any project source. It compiles the library and consumers, exports 29 named results with their dependencies and checks the theorem names, proof bodies and axiom list. It then sends the full export, including the relevant Mathlib proofs, to Lean's kernel starting from an empty environment. The [record](../three-global-evidence/classification.json) identifies the roots, the digest of the standard source manifest, the four extra inputs, the type report and the export digest. The script regenerates the temporary export for replay and discards it after verification.

The two clean builds used the same 1,173 inputs for the project and its standard checks. We compared all 5,820 generated library files by SHA-256, including the private object data. The files matched byte for byte on this machine. The selected proof export includes 57,965 theorem names across the project and its imported dependencies.

**Why an earlier export differed.** A preliminary run using local incremental objects gave a different file digest. We compared all 18,667,496 records with the export made using the clean library. There was one difference. The regular reduction hint on `ThreePlane.Pair.pointedStalkEquiv` changed from 17 to 18. That number guides the kernel's unfolding order. The definition's type and value, every theorem statement and every proof body were unchanged. Both versions passed replay. The saved record is for the clean build.

The separate verification paths test different failure modes. They share the Lean kernel. The bundled `lean4lean` program could not read the object header for this toolchain. We make no claim of acceptance by a second implementation of the type checker. As a negative control, both `leanchecker` and `leanchecker-paranoid` accepted an export of `Nat.add_assoc` and rejected a scratch copy with its proof body replaced by its proposition. This is a control for the replay command, independent of the mathematical examples.

**Binding the independent statement to the proof file.** We exported `OrdinarySchubert.Forward`, `OrdinarySchubert.Classification` and `OrdinarySchubert.every_choice` separately from the Mathlib-only module. The [comparison](../checks/CompareClassificationExports.lean) parses both exports with Lean and checks equality of the stored declarations in the `OrdinarySchubert` namespace of the smaller export. All 16 agreed. It then checks that the two proof entries are theorems whose types are exactly the two standalone propositions. See the [signature record](../three-global-evidence/classification-signature.txt). Each export also passed its own replay. The compressed post-push proof file was decompressed and replayed in a directory containing only that export, with no project or Mathlib search path.

## Reproduction

For a quick consistency check run `python -B checks/verify_classification_record.py` from the checkout root. It matches the source fingerprints, build and replay coverage, theorem counts, selected roots and recorded rank dependencies. It reads the saved results without running Lean. The two builds below check proofs.

Use Python 3.10 or later and a clean Lake environment with the pinned toolchain and cached Mathlib dependencies. Start at the checkout root. Use one worker instead of two if memory is tight.

~~~sh
lake env lean -j1 -DwarningAsError=true checks/ClassificationStatement.lean
lake env python -B checks/verify_three_global.py --jobs 2
lake env python -B checks/verify_classification_export.py --jobs 2
~~~

The standard check and the selected-proof check each rebuild the project library using the external package cache. The second check requires a matching source manifest from the first. Parallel build logs can list independent modules in different orders. Compare per-module replay counts, source digests, theorem statements and axioms. The export digest identifies the particular encoded proof file checked in that run.

For the supplementary body check, run `lean -j1 -DwarningAsError=true checks/ClassificationBodies.lean` in an environment where the compiled `ThreeGlobal` library and its dependencies are on `LEAN_PATH`. The check reads the full imported module data. Our run used the saved objects from the clean project build, with their digests checked before loading. Both ordinary verification scripts remove their temporary build directories when they exit.

For the optional signature comparison, use the pinned `leanexport` with the compiled checks on `LEAN_PATH`. The statement export uses module `checks.ClassificationStatement` with the three names above after `--`. The proof export uses `checks.ClassificationConsumer` with all the names in `export.roots` from [classification.json](../three-global-evidence/classification.json). Save the streams as `statement.ndjson` and `proof.ndjson`. Run `lean -j1 -DwarningAsError=true --run checks/CompareClassificationExports.lean statement.ndjson proof.ndjson`. This comparison checks the connection between the two files. Kernel acceptance is a separate check.

## Resolution and limits

There is no outstanding rank-construction or synchronization hypothesis in the requested generic classification. The [tower recovery theorem](RecoveryLean.md) also identifies a limit to the proposed inverse problem. The whole invariant-partition lattice together with the **unlabeled** partition of ordered pairs cannot distinguish the order-24 action of $S_4$ on pairs from the order-48 action preserving three pairs. The geometric order of the intersection bins resolves the ambiguity. With only the multiset of counts, [the exponent of two in the image order](UnorderedLean.md) suffices.

The classification concerns Galois permutations at the generic flags. Identifying them with complex path monodromy, proving a numerical specialization has the same image, or verifying the [calculation from input partitions](Algorithm.md) end to end would each require further arguments. None is a hypothesis in the classification.
