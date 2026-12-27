# What an unordered row of counts determines

Choose any one solution $P$. For each dimension $i$ count the solutions $Q\ne P$ with $\dim(P\cap Q)=i$. Remove empty bins, then forget which count came from which dimension. **Keep repeated counts.** Denote the resulting multiset by $C$.

For full towers, $C$ carries precisely the same information as the whole pair-orbit partition with unnamed colors, up to relabeling. Expand every level $(4,2)$ to $(2,1),(3,1)$, innermost first. Two actions have the same $C$ if and only if their expanded lists agree. If the common expansion contains $m$ occurrences of the adjacent pair $(2,1),(3,1)$, exactly $2^m$ permutation actions up to relabeling give $C$. Every one occurs on both generic solution and incidence fibers. The exponent $v_2$ of two in the **permutation image order** recovers all the missing choices.

The [written proof](Unordered.md) explains the combinatorics. The checked proof below uses different arithmetical reductions in a few places and yields a total decoder. This is a project deduction from the [classification](ClassificationLean.md), its [arithmetic extension](ArithmeticLean.md) and [ordered recovery](RecoveryLean.md). No claim of publication priority or external review is intended.

## Executable test

~~~lean
import ThreeGlobal
open ThreePlane.Exchange.Wreath

#eval Unordered.decode [4,1]           -- some [(2,1),(3,1)]
#eval decodeUnordered [4,1] 3          -- some [(4,2)]
#eval decodeUnordered [1,4] 4          -- some [(2,1),(3,1)]
#eval decodeUnordered [1,4,6,24] 23    -- none
~~~

The two degree-six possibilities have orders 24 and 48. For $[1,4,6,24]$ the admissible valuations are $21,22,27,28$. Knowing simply how many layers were compressed would not recover their positions.

* [Unordered.decode](../ThreeGlobal/ExchangeUnorderedRead.lean) returns the unique expanded list or rejects an impossible row.
* [decodeUnordered](../ThreeGlobal/ExchangeUnorderedDecode.lean) takes the row and the valuation and returns the exact list or rejects.
* [schubert_unordered_iff](../ThreeGlobal/ExchangeUnordered.lean) proves an exact occurrence theorem for the returned list. Each accepted input admits one proper shape with nonempty partitions working over all characteristic-zero fields. The flags are independent variables. The rejection theorem `schubert_unordered_none` allows every ordinary shape at a fixed such field.
* [schubert_unordered_compare](../ThreeGlobal/ExchangeUnorderedFlags.lean) compares two geometric problems, even in different dimensions or over different constant fields. Their incidence actions satisfy the same criterion.

## Why there is no permutation search

For a local layer $(a+b,a)$ with $1\le a\le b$, the counts are

$$
L(u)=\binom au\binom bu,\quad 1\le u\le a,\qquad
D=1+\sum L(u)=\binom{a+b}a.
$$

Every later entry is a positive multiple of $D$. The filter of entries below $D$ must be exactly the local multiset. The [formal prefix test](../ThreeGlobal/ExchangeUnorderedFits.lean) adds two conditions when $a=1$. Every entry left after removing $b$ must be divisible by $b+1$. If $b=1$ and the new minimum is repeated, that minimum before division must equal 20. Indeed the only possible repeated first minimum of a tower is 10, from $(a,b)=(2,5)$.

The [uniqueness proof](../ThreeGlobal/ExchangeUnorderedHead.lean) works for any multiset passing this local test for two proposed levels, both with $(4,2)$ excluded. It never presumes that the unprocessed tail is a true tower. Comparing filters makes the shorter local block a submultiset of the longer. At equal length, the sum determines the degree, so the alphabet sizes coincide. The exclusion of unequal lengths uses the following steps.

1. The local counts have no interior minimum below both endpoints of an interval. [The two smallest counts](../ThreeGlobal/ExchangeUnorderedMin.lean) are $\binom ba,ab$ in gaps $b-a\le2$ for $a\ge2$. Otherwise they are $ab,\min\{L(2),L(a)\}$. These are counts with multiplicities.
2. A [shorter singleton](../ThreeGlobal/ExchangeUnorderedSingle.lean) in the balanced case $a=b\ge3$ would leave $a^2$ twice at the new minimum. This would force $a^2=20$. For other gaps, divisibility fails. When $L(2)=L(1)$ the second copy survives erasing one entry.
3. For two nonsingletons, compare the first two counts. With longer gap two and shorter parameters $p,q$ with $q\ge p+3$, [the triangular argument](../ThreeGlobal/ExchangeTriangular.lean) forces $p=3,q=7,a=5$ before testing membership. The missing 63 rules that out. Merely comparing minima would fail here.
4. In the high-gap case $pq=ab$, the shorter second exchange count is greater than $ab$ but smaller than every interior entry from 2 through $a-1$. The [last-entry exclusion](../ThreeGlobal/ExchangeTail.lean) uses a rising product to force $a\mid24$ for gaps three through five. For larger gaps compare $\binom{a-2+(b-a)}{a-2}$ with $\binom a2^2$. The monotone ratio leaves just five parameter pairs, discharged by integer identities. The finite checks come after proved bounds in arbitrary rank.

For each proposed length $a$, if the row minimum is $w$, it suffices to try $b=a,a+1,a+2$ or $\lfloor w/a\rfloor$. A successful step removes $a$ entries, then divides the rest by $D$. With $l$ input entries this uses [at most $2l(l+1)$ proposals](../ThreeGlobal/ExchangeUnorderedBudget.lean), including for invalid inputs. This counts candidate levels, without a bound on the cost of the integer arithmetic. Re-encoding and testing the original multiset is essential. For example $[3,6,11]$ passes the first prefix test but the reconstructed row would be $[3,6,10]$.

## Why one valuation suffices

Let $D'$ be the degree of the still unprocessed outer tail *after* a potential replacement. Replacing $(4,2)$ by $(2,1),(3,1)$ changes 24 to 48 independently at $D'$ parents. Its cost in the valuation is exactly $D'$. The total contribution of all subsequent replacements is strictly below $D'$ by [the order-loss bound](../ThreeGlobal/ExchangeRecoverLoss.lean). Thus when reading the expansion from the inside out, compress a candidate pair exactly when the remaining loss is at least $D'$. Deduct its cost and continue. Reject excess valuation or leftover loss.

The [statistics pass](../ThreeGlobal/ExchangeCompressStats.lean) computes the valuation without building the group order. At each level use $v_2(N!)=N-s_2(N)$, with $s_2$ the binary digit sum, and the multiplicative recurrence for binomial coefficients. The [scan](../ThreeGlobal/ExchangeCompressScan.lean) and [validation](../ThreeGlobal/ExchangeCompressDecode.lean) reverse all and only the allowed substitutions. Together with the multiset result this proves that the $2^m$ possible groups yield exactly $2^m$ distinct feasible valuations for a given row. The ambient presenting group can have a kernel. Using its order in place of the image order would give the wrong statistic.

## Checks

The [independent consumer](../checks/ThreeGlobalRaw.lean) uses direct flag entries and counts. See the declarations under `ExplicitUnorderedAudit` and the kernel-checked regression cases under `ExplicitUnorderedRegression`. A separate local calculation enumerated point-stabilizer orbits in explicit permutation groups for targeted examples and checked the degree-six ambiguity twice in the same list. These tests corroborate the general argument. They supply none of the classification hypotheses.

Replacing a multiset by a set changes the question. For instance $[(8,4)]$ gives $[16,36,16,1]$ while $[(2,1),(9,1),(3,1)]$ gives $[1,16,36]$. They have the same set of counts and even different degrees. The theorem here requires the multiplicities.
