# Generic flags over any characteristic-zero field

The geometric classification has an arithmetic consequence. Let $K$ be a field of characteristic zero and let $F=K(t)$, where $t$ lists all independent strict lower-triangular entries in the labeled flags. Let $E$ be an algebraic closure of $F$. Write $\Omega$ for the solution planes over $E$, and let $\pi$ be the action of $\mathrm{Aut}(E/F)$ on $\Omega$.

**Theorem.** Every permutation in the image can be realized by an automorphism fixing every element of $E$ algebraic over $K$. That same automorphism gives the prescribed motion on the actual incidence points. The two actions have the same kernel. Its fixed field $A$ is a finite Galois extension of $F$ with

$$
[A:F] = |\mathrm{im}\,\pi|,\qquad A\cap\overline K=K\quad\text{inside }E.
$$

Here $\overline K$ means the relative algebraic closure in $E$. Thus the splitting field is regular over $K$ in characteristic zero. When the degree is positive, the order on the right is computed by the full wreath tower. Geometric and arithmetic images coincide **on the same labels**. Changing $K$ to an unrelated characteristic-zero field preserves the permutation action up to relabeling, simultaneously preserving all intersection dimensions.

The independent flag variables are essential to the statement. In particular this does not give the group after substituting rational numbers for them. It concerns the finite permutation images. It does not identify the absolute Galois groups of two fields.

## The comparison

1. Extend constants from $K$ to an algebraic closure $L$ of $K$. Use the same flag variables on the two sides. Scalar extension takes the solution planes bijectively to the new solutions, with the same pair profiles. Injectivity can be read off from the diagonal profile. Field images of finite intersections preserve dimension. This yields the same table of ranks for all subsets, including the empty subset. See [ranks](../ThreeGlobal/ExchangeConstantsRanks.lean) and [algebraic comparison](../ThreeGlobal/ExchangeConstantsAlgebraic.lean).
2. Every arithmetic automorphism preserves the table. The geometric [labeled theorem](RankTableLean.md) puts its permutation in the image over $L$ on the corresponding labels. The reverse inclusion already follows from the algebraic comparison of the actions, possibly on different labels. The two finite images inject into each other. They have equal size, so the inclusion on the rank-preserving labels is an equality. This step avoids assuming that a permutation preserving pair ranks alone must be genuine.
3. The argument proves the labeled rank test over $K$. For arbitrary constants, even without a chosen field map, compare both systems with the one over $\mathbb Q$. A rank-preserving equivalence identifies the actions by the labeled test. The incidence equivalences follow from the same equivariant passage from a lift to its plane. See [solutions](../ThreeGlobal/ExchangeConstantsFlags.lean) and [incidence points](../ThreeGlobal/ExchangeConstants.lean).
4. For the stronger statement inside $E$, choose an identification over the original flag field with a closure after extending the constants algebraically. The flag entries correspond. The relative algebraic constants in $E$ map into the algebraically closed constant field on the other side. The geometric image realizes the required permutation there. Transport the witnessing automorphism back. It fixes the relative algebraic constants, and equivariance gives the same motion on incidence lifts. See [the simultaneous lift](../ThreeGlobal/ExchangeGenericFixed.lean).

## Why the fixed field has these properties

If $z\in A$ is algebraic over $K$, choose any $\sigma\in\mathrm{Aut}(E/F)$ and a constant-fixing $\tau$ with the same permutation. Then $\tau^{-1}\sigma$ belongs to the kernel. Hence $\sigma z=\tau z=z$. Infinite Galois theory puts $z$ in $F$. Rational functions in free variables introduce no new algebraic constants, so $z\in K$. Conversely all elements of $K$ are fixed and algebraic over $K$. The [field calculation](../ThreeGlobal/ExchangeGenericRegular.lean) includes both directions.

To see finiteness, choose bases for the finitely many solution planes. Fixing all basis coordinates pointwise is an open condition on the Galois group and forces the permutation to be trivial. The kernel is therefore open and normal. The infinite Galois correspondence supplies finiteness and normality of the fixed extension. Restriction gives the identification of its Galois group with the permutation image, including compatibility with each original automorphism. See [the finite Galois calculation](../ThreeGlobal/ExchangeGenericSplitting.lean).

There is a slightly stronger [independence statement](../ThreeGlobal/ExchangeGenericDisjoint.lean). Put $B=F(\overline K)$. Given two absolute automorphisms $\sigma,\tau$ over $F$, one can match $\sigma$ on $A$ and $\tau$ on $B$ simultaneously. Apply the constant-fixing result to $\tau^{-1}\sigma$ and compose on the left by $\tau$. In particular $A\cap B=F$. See `arithmetic_independent` and `arithmetic_intersection`.

## Lean entry points

Import `ThreeGlobal`. The following declarations use `ThreePlane.Place`.

| Theorem | Conclusion |
|---|---|
| `arithmetic_classification` | Exactly the full towers occur. Each is realized on both actions by one proper shape over every characteristic-zero field. |
| `arithmetic_regular_realization` | A finite Galois extension regular over the constants for every allowed image, with the restriction map giving the finite action. |
| `arithmetic_splitting_degree` | One ordered row determines the degree of the splitting field over the flag field. |
| `arithmetic_occurs_iff` | Exact classification for any one fixed field. |
| `arithmetic_degree`, `arithmetic_tower` | The generic degree is independent of constants. A positive-degree problem has a unique list read from any row. |
| `arithmetic_recovery`, `arithmetic_rank_queries` | Comparison up to relabeling and the sharp triple test count on both actions. |
| `arithmetic_fixed_constants` | One constant-fixing automorphism with both specified permutations. |
| `arithmetic_kernel`, `arithmetic_regular`, `arithmetic_splitting` | The common kernel, absence of new algebraic constants and the finite Galois group. |

The [tower comparison](../ThreeGlobal/ExchangeGenericTower.lean) and [realization](../ThreeGlobal/ExchangeGenericArithmetic.lean) transport the geometric theorems. They use the geometric classifier for existence and necessity, and the rank criterion for descent to the arithmetic image. These are project deductions. The general Galois and field-theoretic facts are inputs from Mathlib and the earlier project modules. The [explicit consumer](../checks/ThreeGlobalRaw.lean), `ExplicitArithmeticAudit`, tests both actions using literal flag coordinates and the same representative fixing the algebraic constants. A separate local check used the relative algebraic closure inside the original ambient field in place of a chosen extension of constants. These checks give no assertion of publication priority or external review.
