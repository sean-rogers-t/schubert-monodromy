# Genus and branching of one-input Schubert pencils

**The main answers** are the [formula](Schubert/BGenTheorem.lean), [comparison of any two moving choices](Schubert/BKPTheorem.lean) and [minimum-branching criterion](Schubert/BKPMinimal.lean). The [quantitative comparison](Gap.lean) further bounds the gain in genus. A [ten-page note](papers/genus/Schubert-pencil-genus.tex) gives the geometric proofs. [GenusGuide.lean](GenusGuide.lean) prints the exact statements, their geometric definitions and computed examples. The final verification record is [verification-genus.txt](verification-genus.txt).

## 1. A uniform formula

Take $V=\mathbb C^{k+m}$, $k,m\ge1$, and special Schubert conditions $1\le a_j\le m$, $1\le j\le s$, with $\sum_j a_j=km$. The problem asks for $k$-dimensional subspaces $H$ meeting each $(m+1-a_j)$-dimensional subspace $K_j$ nontrivially.

Choose **any** slot $i$. Fix the other inputs generally. Then take a general flag $A\subset M$ with dimensions $m-a_i$ and $m+2-a_i$. Move $K_i$ through the intermediate subspaces, parametrized by $\mathbb P(M/A)$. Denote by $Y_i$ the incidence of a member and an actual solution $H$ and by $\pi_i$ its projection onto the pencil. No choices of intersection lines are part of a point of $Y_i$.

For a list $c$ of weight $km$, write
$$
D(c)=\int_{\operatorname{Gr}(k,V)}\prod_j\sigma_{c_j}.
$$
Equivalently count chains of horizontal strips of sizes $c_j$ filling the $k$-by-$m$ rectangle. A horizontal strip has no two boxes in a column. Use $\sigma_0=1$ and $\sigma_p=0$ for $p>m$. In Lean the integral is taken in the project's [explicit Schubert presentation](Schubert/PresentationNumber.lean). The agreement with the number of planes is part of the [earlier work](Schubert/SpecialDegree.lean).

Set
$$
d=D(a),\qquad b=a-e_i,\qquad h=D(b,1),\qquad q_j=D(b+e_j).
$$
Keep every position of $b$ in the formulas below, including any new zero. In particular $q_i=d$. For the general pencil, the following two integers give the dimension of the holomorphic one-forms on $Y_i$ and the number of **distinct** branch values of $\pi_i$.
$$
\boxed{\begin{aligned}
g_i &= 1+(s-k)h-\sum_j q_j,\\[2pt]
B_i &= 2\left((s-k)h-\sum_{j\ne i}q_j\right)
     = 2(d+g_i-1).
\end{aligned}}
$$
Equivalent expressions are $2g_i-2=(s-k-m)h+\sum_j(b_j-1)q_j$ and $g_i=1-mh+\sum_j b_jq_j$. The formulas include $a_i=m$, when the moving subspace is a line. If all $a_j=1$ then $B_i=(k-1)(m-1)d$.

[Schubert.Special.one_input_genus](Schubert/BGenTheorem.lean) has only the numerical hypotheses above. It gives both the stationary-first statement and a simultaneous dense open of choices of the stationary inputs and the moving flag, arising from a scheme open in the ambient product. The open can depend on $i$. Its conclusion `BGen.Result` contains the prior [pencil theorem](PENCIL.md), a complex one-manifold on the original space, the actual holomorphic dimension, section growth, the common meromorphic differential degree, a finite CW structure with Euler sum $2-2g_i$, the branch cardinality and the Hurwitz equality. In particular all ordinary fibers have $d$ solutions and all exceptional fibers have $d-1$, with exactly one point of index two.

## 2. Which input should move?

A larger moving codimension gives weakly larger genus and weakly more branch values. For $a_i=x>y=a_j$ compute just one more number
$$
d'=D(a+e_i-e_j).
$$
[Schubert.Special.one_input_order](Schubert/BKPTheorem.lean) proves
$$
B_i-B_j=2(g_i-g_j)\ \ge0,\qquad
B_i>B_j\quad\Longleftrightarrow\quad d-d'\ge2.
$$
The sharper [quantitative theorem](Gap.lean) bounds the gain in the same ordinary degrees.
$
g_i-g_j\ge\max(0,d-d'-1).
$
Thus a largest part maximizes the branch count. Distinct part sizes can tie, even at positive genus. If $x=m$ then $d'=0$. If two sizes are equal their pencils have equal invariants by symmetry and the transfer test does not apply.

For each moving choice form $b$ as in Section 1. Delete its zeros and full entries. Let
$$
r=k-\#\{j:b_j=m\},\qquad n=\#\{j:0<b_j<m\}.
$$
[Schubert.Special.one_input_minimum](Schubert/BKPMinimal.lean) proves that $g_i>0$ exactly when

* $r\ge3$ and $n\ge r+2$, or
* $r=2$, $n\ge5$ and no retained part is $m-1$.

In all other cases $g_i=0$, equivalently $B_i=2d-2$. This test takes only the parts. The branch set is empty precisely when $d=1$, equivalently $s\le k+1$ or at least $k-1$ of the **original** entries equal $m$.

| $(k,m)$ | $a$ | moving size | $d$ | $h$ | $g_i$ | $B_i$ |
|---|---|---:|---:|---:|---:|---:|
| $(3,2)$ | $(2,1,1,1,1)$ | 2 | 2 | 5 | 1 | 4 |
| $(3,2)$ | $(2,1,1,1,1)$ | 1 | 2 | 2 | 0 | 2 |
| $(2,5)$ | $(3,3,2,1,1)$ | 3 | 4 | 7 | 1 | 8 |
| $(2,5)$ | $(3,3,2,1,1)$ | 2 | 4 | 6 | 1 | 8 |
| $(2,3)$ | $(1,1,1,1,1,1)$ | 1 | 5 | 5 | 1 | 10 |
| $(3,4)$ | $(3,3,2,2,1,1)$ | 3 | 7 | 17 | 7 | 26 |

[Two explicit pencils](docs/BranchPair.md) verify the first two rows through the very same ordinary tuple. The respective discriminants have degrees four and two.

## 3. The proofs and what was checked

### From the geometry to the number

On replacing $K_i$ by $M$ we get a one-dimensional intersection. On the general open every intersection is a line and every solution misses $A$. The line in $M$ recovers the unique pencil member. Thus lowering the one slot gives the correct curve, including when the lowered condition is automatic. A Plücker hyperplane section has degree $h$. Cutting the $j$th intersection line by a linear test has degree $q_j$. [BCut.general](Schubert/BCutGeneral.lean) supplies these auxiliary sections on a common open and [BGenLift](Schubert/BGenLift.lean) transfers the tested points back to the pencil.

The direct Lean proof augments the linearized equations with the velocity of the pencil. The Jacobian determinant has order $e-1$ at index $e$. Frame changes cancel after normalization by explicit powers of the determinants and line tests. Summing the [signed orders](Schubert/BValBalance.lean) gives
$$
0=B_i+(m+k-s)h+\sum_j(1-b_j)q_j-2d .
$$
The orders add even when different auxiliary cuts meet at a branch point. The [independent determinant audit](docs/BranchAudit.md) computes the same number using the normal bundles of the original inputs. [BranchGeometry](docs/BranchGeometry.md) gives the alternate scheme and adjunction proof, including a stronger statement about flags satisfying the older pencil theorem. The combined numerical Lean theorem is for general pencils.

Two independent arguments on the same curve give the analytic dimension and the CW count. The [trace argument](docs/BranchDimensions.md) first constructs a basis of meromorphic functions adapted to poles over an ordinary fiber. Its squared evaluation determinant has a simple zero at each branch value and no other zeros. Trace duality then computes the dimension of holomorphic differentials. The [cell proof](Schubert/BGenEuler.lean) instead lifts two hemispheres and computes a vertex deficit of one at each branch member.

### From the number to the comparisons

A derivation of the Vandermonde alternant gives $\sum_j(b_j+1)q_j=(s+m-k)h$ in [BAlt.identity](Schubert/BAltIdentity.lean). This converts the signed canonical formula into the two displayed answers in Section 1. The [weighted-path proof](Schubert/BKPFormula.lean) also gives $g_i=1-h+E$, where $E$ counts rectangle-filling paths with one extra box in one chosen step, weighted by the number of rows that step touches minus one. [BranchEuler](docs/BranchEuler.md) derives the same expression by coherent Euler characteristic.

[BranchBalance](docs/BranchBalance.md) proves monotonicity by moving a marked box through horizontal strips. It gives an entrywise nonnegative difference, a sharp prefix test for strictness and the genus-zero classification. [BranchOrderAudit](docs/BranchOrderAudit.md) checks the comparison independently by studying a two-row auxiliary curve. The [tableau argument](docs/BranchGap.md) proves the stronger lower bound again by an injection. In Lean, [Gap.bound](Gap/Bound.lean) proves the needed Euler inequality by induction with a distinguished row. [Special.one_input_gap](Gap.lean) gives the bound on the actual pencils with no extra assumptions. [BranchZeroAudit](docs/BranchZeroAudit.md) independently constructs canonical sections in the positive cases and rational parametrizations in the other cases.

### What is inherited and what is added

* **Prior project result.** The smooth local models, connectedness, degree and simple branching of the one-input theorem are essential. They precede the numerical work. The [previous proof guide](PENCIL.md) describes their dependencies.
* **Published inputs.** The intersection-theoretic proofs use classical transversality, adjunction, Riemann–Hurwitz and Pieri. [Buch and Ravikumar, equation (6)](https://arxiv.org/pdf/1005.2605#page=9) gives the $K$-Pieri rule used for the independent Euler argument. [Levinson, Section 5](https://arxiv.org/pdf/1504.06542#page=27) and [Gillespie and Levinson, Section 7](https://arxiv.org/pdf/1602.02375#page=29) provide precedents for Schubert curves with osculating flags. [Cid-Muñoz and Pedreira, Part I](https://arxiv.org/pdf/math/0005272#page=12) and [Part II](https://arxiv.org/pdf/math/0204166#page=8) give important rank-two antecedents. The last section of [BranchEuler](docs/BranchEuler.md) recovers the full plane-directrix family of [their subsequent classification, Theorem 2.2](https://arxiv.org/pdf/math/0201193#page=4) and identifies the corresponding projection degree and branch count. The hypotheses of [Pratt, Sodomaco and Sturmfels, Theorem 3.1](https://arxiv.org/pdf/2602.19563#page=9) require care for multiprojective Hurwitz degrees, as detailed in the determinant audit.
* **Deductions in this project.** The all-rank pencil formulas, the adjacent-degree criterion and the minimum-branching test are proved here under the stated hypotheses. The numerical bridge to weighted paths is formalized. The geometric arguments via adjunction, coherent Euler characteristics and the auxiliary curve are written proofs. The quantitative lower bound is independently formalized by horizontal-strip counting. The targeted source comparison establishes no claim of publication priority.
* **Scope.** No arbitrary-partition theorem, arbitrary nongeneral flag statement, positive-characteristic extension or Lean comparison with algebraic sheaf cohomology is claimed. A three-row negative control in [branch_order.py](checks/branch_order.py) shows why the auxiliary comparison cannot just be applied to arbitrary starting shapes.

## 4. Run an example or check everything

The [certified evaluator](Schubert/BEval.lean) takes a **zero-based** slot. [one_input_evaluate](Schubert/BGenFinal.lean) connects its output to the integral and the geometry. For example,

```lean
import Gap  -- includes the original Schubert project and the quantitative comparison
#eval Schubert.BEval.evaluate 3 2 ![2,1,1,1,1] 0   -- (2, 1, 4)
#eval Schubert.BEval.evaluate 3 2 ![2,1,1,1,1] 1   -- (2, 0, 2)
```

From the repository root, `python -B checks/verify_record.py` checks the saved project source digests and the replayed module list. This is a fast consistency check. Rechecking the proofs requires Lean.

From that directory with the pinned Lean toolchain, fetch Mathlib's cache if necessary. Use a short local path on Windows. The local project uses Lean and Mathlib 4.37.1. All commands are run from the directory containing the Lake manifest. Import `Schubert` for the formula and classification, or `Gap` for those results and the quantitative comparison.

```text
lake exe cache get
lake build
lake env lean GenusGuide.lean
lake env lean GenusAudit.lean
lake env lean checks/AllDependencies.lean
lake env lean checks/ReplayHeads.lean
lake env lean --run checks/ReplayProject.lean Gap
```

[VerifyGenus.ps1](VerifyGenus.ps1) checks the integrated build, consumer examples and dependencies and replays the project through the kernel. `-Quick` skips the replay. `-Fresh` performs a separate rebuild and replay using [fresh_genus.py](checks/fresh_genus.py), with no previous project objects on the import path. Use `-Workers 1` on machines with limited memory. `-CheckFiles` adds individual toolchain replays of all 179 added modules. [ReplayHeads.lean](checks/ReplayHeads.lean) is a shorter separate check calling the toolchain’s `replayFromImports` on 13 central modules. The external toolchain and dependency objects are shared. An isolated run can also be requested directly.

```text
lake env python -B checks/fresh_genus.py --workers 1
```

[PencilExample.lean](PencilExample.lean) demonstrates how to pass from the executable result to the actual geometric theorem. Run `lake env lean PencilExample.lean`. Its two proofs specialize the ordered general-pencil conclusions to degree two, with $(g,B)=(1,4)$ and $(0,2)$ for different moving inputs. This is a downstream consumer of the library.

The Python calculator uses a **one-based** moving position. For a separate arithmetic and geometric check, run

```text
python -B checks/branch_euler.py 3 4 1 3 3 2 2 1 1
python -B checks/branch_euler.py
python -B checks/branch_deletion.py
python -B checks/branch_order.py --large
python -B checks/branch_gap.py
python -B checks/pencil.py
python -B checks/branch_geometry.py
python -B checks/branch_pair.py
```

The first five use the standard library. [The tableau test](checks/branch_gap.py) includes weak and failed dominance, upper parts with multiple fillings and the hypothesis on the chosen extra box. The polynomial checks use SymPy. [BranchControl](docs/BranchControl.md) explains the explicit degree-five cover and the spurious factors in a naive discriminant. The last three checks use specific pencils. They test the argument independently and do not establish generality. The Lean proofs work uniformly in rank.

For a direct check across implementations, `lake env python -B checks/branch_cross.py` compares the executable Lean function at all positions in 67 small lists with the canonical degree obtained by deleting strips. It also checks the plane-directrix formulas by inverse Pieri.

To rebuild the standalone note, run `tectonic papers/genus/Schubert-pencil-genus.tex`. The [optional typesetting script](checks/note.py) uses Tectonic, pypdf and ReportLab to add the running headings and page numbers in the supplied PDF.
