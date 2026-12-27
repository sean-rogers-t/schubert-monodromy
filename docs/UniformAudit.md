# Independent internal audit of the general-flag theorems

**Checked source** · [952a528](https://github.com/sean-rogers-t/schubert-monodromy/commit/952a528f89f48645b58cf14d1863b1627363401c) · [Expanded Lean check](../checks/ThreeGlobalRaw.lean) · [Mathematical proof guide](../ThreeDuality.md)

## What was checked

Consider ordinary Grassmannian problems on $\mathrm{Gr}(k,k+m)$ for a finite list of partitions in the $k\times m$ rectangle of total size $km$. Allow repetitions, zero rows and degenerate rectangles. Work over algebraically closed constants of characteristic zero and take independent full flags. Assume a nonempty geometric generic solution set.

1. Every permutation occurs if $\min(k,m)\le 3$.
2. In every rank every permutation occurs if and only if the action is transitive on ordered pairs of distinct solutions. This last condition is a universal implication, vacuously true in degree one.
3. The statements apply both to subspaces and to lifts to the closed, unmarked incidence scheme.

One reviewer reconstructed the geometric argument and inspected its most vulnerable steps. Another checked the encoded objects and wrote a separate Lean consumer. These are internal checks using the same proof library. They do not constitute external peer review.

## Matching the statement to the problem

In [ExplicitFlagAudit.raw](../checks/ThreeGlobalRaw.lean) the hypotheses and plane-action conclusion are expanded using field extensions, matrix entries, ranks of subspaces and permutations. The free parameters are the strict lower entries of the individual unitriangular matrices. The proof checks their algebraic independence and the finiteness of the solution set. In one-based indexing the $j$th inequality uses step $m+j-\lambda^i_j$. The bound $\lambda^i_j\le m$ makes natural-number subtraction harmless. The Galois action applies the **same** field automorphism to all coordinates of all solutions.

The representing Grassmannian uses quotient rank $m$, hence subspace rank $k$. The test in `minorTest` uses rows after that step in the inverse flag matrix. The determinants of size $k-j+1$ vanish on all choices of vectors of the summand. The inverse is the adjugate because the determinant is one. `minors` checks both directions of the comparison with padded rows. `unmarked` tests the factorization property on all affine test rings, including those with nilpotents. `all_presentations` transports the result to any closed immersion with that factorization property. `audit` checks the natural equivariance and the splitting of the entire geometric generic fiber as the spectrum of a product of copies of the algebraically closed field. The latter isomorphism need not choose canonical labels.

## Vulnerable steps in the proof

* **Changing the flags under duality.** Annihilation moves the input flags. The inverse transpose with reversed indices defines an involution on their coordinate field. Lifting this involution to the closure and applying the inverse lift moves the answer back. The automorphism acting on solutions is conjugated by this lift. The argument never requires the lift itself to have order two.
* **Exact marks in codimension one.** Excess at mark $j$ forces the actual jumps at $j$ and $j+1$ to be early. A last-mark excess is impossible. The two-box cost rules out excess over a divisor. It permits an early jump at an unmarked position.
* **The moving-line argument.** The normal functional still obstructs transversality along the line. Specialization places the nonzero moving prime inside the initial height-one prime, hence the primes agree. This transfers finiteness to the moving field. Both planes solve the moving problem, so the difference of their normalized coordinates is algebraic over that field. A nonzero such difference $tc$ specializes to zero. Removing powers of the indeterminate from an algebraic relation and clearing denominators gives a nonzero constant coefficient in the moving coordinate ring that vanishes at the initial tuple. Equality of kernels precludes this. See [MovingContact](../ThreeGlobal/MovingContact.lean) and [MovingLine](../ThreeGlobal/MovingLine.lean).
* **Two simultaneous double points.** One must work in the uncompleted ordered-pair stalk. The tensor square of the free trait algebra embeds into its separable generic fiber. The difference of two pullbacks distinguishes the two points and removes the diagonal there. Double transitivity leaves a single generic off-diagonal prime, giving a local domain. Geometric branch separation could lose this property. The independent vertical tangent directions force incomparable elements. [PairRigidity](../ThreeGlobal/PairRigidity.lean) instead obtains comparability from the homogeneous residual equations after adjoining generic frames. This comparison uses the exact-mark pivot on local rings and the pointed functor, so it retains nilpotents.
* **Global conclusion.** The [infinity argument](../ThreeInfinity.md) supplies density of the divisorial inertia action. The ordered-pair step bounds each divisorial loss by one. No separate transposition or chosen branch divisor is assumed. The mathematical reviewer checked the final reduction and used the alternative purity argument over affine space as a cross-check. The Lean rebuild includes the project's separate proof at infinity.

## Trust and reproducibility

The clean baseline check rebuilt 366 project modules from source with pinned Lean 4.37.1, checked dependencies of 3,893 theorems, and ran kernel replay on modules containing 5,275 constant entries. There were 5,269 distinct names. Repeated generated entries and a generated partial recursion helper explain why an entry count should not be interpreted as a count of independent proofs. The consumer separately walks actual declaration dependencies and rejects any project axiom or use of the partial helper in the audited statements. Only `propext`, `Classical.choice` and `Quot.sound` occurred as axiom dependencies. Lean and imported external libraries remain trusted.

To rerun the baseline library check with dependencies installed, use

```sh
lake env python -B checks/verify_three_global.py
```

The [historical records](../three-global-evidence/baseline/) preserve the original verification from commit `952a528` and the [clean rebuild](../three-global-evidence/baseline/clean.txt) from `e36a230`. At baseline the additional raw consumer was run against copies of the fresh build outputs. The current verifier runs that consumer directly on the fresh build before the dependency audit and kernel replay. Its [report](../three-global-evidence/explicit.txt) includes the transitive expression walk.

The [live verification record](../three-global-evidence/verification.txt) tracks the current theorem set. The counts above describe the baseline before adding the profile criterion. This audit concerns the geometric generic action. Comparison with analytic loops, specialized flags, arithmetic specializations and other flag manifolds requires additional arguments.

## Relation to published questions

The general-rank implication addresses the ordinary Grassmannian geometric case of [Sottile and Yahl, §6.4, Conjecture 18](https://doi.org/10.1016/j.exmath.2025.125731) ([preprint, Conjecture 24](https://arxiv.org/pdf/2108.07905v2#page=30)). [Sottile and White, Theorems 5.1 and 5.2](https://content.algebraicgeometry.nl/2015-4/2015-4-018.pdf#page=14) establish double transitivity for special problems and three-planes. The all-rank implication promotes those results to symmetry in this setting. The library also has its own small-rank proof. The broader classification by groups acting on subsets and iterated wreath products is a separate question. No priority claim follows from this comparison.
