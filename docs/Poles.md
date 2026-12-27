# Bounding earlier branch degrees and separating solutions by a function

These are further written consequences of [the branch divisor calculation](BranchLevels.md) and [the full permutation action](Full.md), under the same hypotheses. Order the levels from outermost to innermost. Let $B$ be the flag base and $D_a$ the unique reduced branch divisor at level $a$. Put
$$
 M_a=\binom{N_a}{j_a},\qquad c_a=\binom{N_a-2}{j_a-1},\qquad
 u_a=c_a\prod_{\ell>a}M_\ell .
$$
Use $K$ for the function field of $B$. Inertia at $D_a$ exchanges $u_a$ pairs of solutions, formed by a single letter transposition at one parent and conjugation. At every level [the pole construction](BranchLevels.md) gives a function $z$ in the solution field, regular away from the corresponding ramified prime on the full marked incidence, of order $-1$ on that prime. The construction using separate semi-invariants does not require a choice of moving step or verticality. Verticality is used only in its application to constants.

## 1. A quantitative form from differences of conjugates

There is also a direct inequality for each earlier $r<a$, valid coefficient by coefficient in the simple-line basis of the Picard group.
$$
 \boxed{\qquad
 2j_r(N_r-j_r)\,[D_a]\ \ge
                  \binom{N_r-2}{j_r-1}\,[D_r].
 \qquad}                                                    \tag{1}
$$
In particular this gives a third proof of support nesting. Here is a proof including the adjustment for a general subset level.

First apply the argument to the original cover, with polar function $z$ of [BranchLevels §5.1](BranchLevels.md). Write $z_H$ for its conjugate at a sheet $H$. At a prolongation over $D_a$, the valuations of these functions are $-1$ precisely at the sheets moved by the inertia involution and are nonnegative at the other sheets. This follows from the unique pole prime and the indices computed in that section. At all primes away from $D_a$ they are regular.

Let $\mathcal P_r$ consist of *unordered* pairs of sheets that first differ at level $r$ by one exchange. Every sheet occurs in
$$
             v_r=j_r(N_r-j_r)\prod_{\ell>r}M_\ell
$$
of these pairs. For each such pair $H,P$ one has $z_H\ne z_P$. Indeed choose a prolongation over $D_a$ with an inertia generator moving $H$, which is possible by conjugacy. Since $r<a$, the sheet $P$ is under a different parent at level $a$, so its valuation is nonnegative. Form a nonzero rational function on $B$ by taking the invariant product
$$
                   W_r=\prod_{\{H,P\}\in\mathcal P_r}
                                    (z_H-z_P)^2 .
$$
At a prolongation over $D_a$, no pair in this product has both endpoints moved. Exactly $2u_a v_r$ pairs have one moved endpoint, so the normalized valuation upstairs of the whole product is at least $-4u_a v_r$. The resulting valuation downstairs is at least $-2u_a v_r$. At a prolongation over $D_r$ all the values of $z$ are regular. In every transposed pair their residues agree by inertia. There are $u_r$ such pairs in $\mathcal P_r$, so the squared product vanishes downstairs to order at least $u_r$. This proves that
$$
                         2u_a v_r[D_a]-u_r[D_r]
$$
is effective. Every general simple line thus has nonnegative degree against it. Substituting the formulas and cancelling $\prod_{\ell>r}M_\ell$ gives (1) with an extra factor $u_a$ on the left.

To remove the extra factor, replace the original cover by the prefix through level $a$, then use the adjacent subset problems repeatedly until this bottom level is the natural letter action $(N_a,1)$. All are finite balanced subobject problems over the same independent arrows, by [Full §7](Full.md) and the complete-component reduction. They give smooth marked models over the same B. In particular the proof of (1) applies to the replacement, using its own rank polynomial. The earlier levels are unchanged, and the divisors $D_r,D_a$ are unchanged as well. For the prefix this follows by projection of inertia to its faithful action on that prefix, and for the adjacent replacements by the use of the same actual letters, with unchanged splitting field and transposition types. The new $u_a$ is one. Applying the preceding inequality yields (1).

This proof does not require a claim that the chosen ratio is a primitive element. Distinctness only on the specified set of pairs follows from their different pole valuations at a suitable prolongation.

## 2. A primitive element with controlled coefficients

Take $a$ to be the bottom level, so $u_a=c_a$ and $d$ is the number of leaves. The following also works for any prefix by using its own last level. Replace the last level by its natural letter action, keeping the same splitting field and outer levels as in §1. Use the pole function on this **replacement**. Denote its conjugates by $f_{P,i}$ for the letter $i$ at parent $P$. On the original set of leaves put
$$
                       z_{P,A}=\sum_{i\in A}f_{P,i}.
$$
The assignment is equivariant. These functions are **pairwise distinct**, even for two complementary subsets. To prove this, take a prolongation at $D_a$ whose inertia is the transposition of any chosen letters $i,j$ at a specified parent. Such a prolongation exists by conjugacy. Only $f_{P,i}, f_{P,j}$ have poles, both simple upstairs. Their sum is regular since it is fixed by inertia and its value is at least $-1$, hence at least zero by evenness. Thus they have opposite nonzero principal parts. To distinguish $A$ and $A'$ over the same parent choose $i\in A\setminus A'$ and $j\in A'\setminus A$. Their sums have opposite poles, distinct in characteristic zero. For different parents take a cut with $i\in A,j\notin A$. The sum at the other parent is regular.

The stabilizer of a root $z_{P,A}$ is therefore precisely its leaf stabilizer. In particular the root generates the solution field for that leaf. In the monic polynomial
$$
        \prod_{P,A}(T-z_{P,A})=\sum_{\ell=0}^d e_\ell T^{d-\ell}
$$
each $e_\ell$ belongs to $K$ and has no divisorial pole except possibly at $D_a$. There its pole order is at most $\min(c_a,\lfloor\ell/2\rfloor)$, and is **exactly** $c_a$ at $\ell=2c_a$. Indeed precisely $2c_a$ sums have simple poles at any given prolongation. The only term of greatest pole order in the indicated coefficient is the product over all these sums, and one divides the upstairs order by two.

Thus multiplying by the $c_a$-th power of the canonical section of $D_a$ gives a polynomial with coefficients in $H^0(B,\mathcal O_B(c_a D_a))$, without a common divisorial factor. Here we use normality to extend sections across codimension two. This proves an existence statement for a primitive equation. It does not identify the discriminant of that particular equation with the branch divisor, since roots of a generator may coincide over unramified points.
